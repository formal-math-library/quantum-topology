import Canon.Lemmas.QuantumAffine.DegreeOne
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The adjoint action of a quantum group inside an algebra

Units `k i` and elements `e i`, `f i` of an algebra with the relations of the
Chevalley generators act on it by `y ↦ (e y - y e) k⁻¹` and `y ↦ f y - k⁻¹ y k f`; the weight
spaces are those of the conjugation by the `k i`.

## Main statements

* `QuantumAffine.ChevalleyTriples.string_adjoint`: in a finite-dimensional algebra each node gives
  a string.
-/

open Module QuantumGroup

namespace QuantumAffine

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The operator `y ↦ (e y - y e) k⁻¹`. -/
def adRaise (e : A) (k : Aˣ) : End ℂ A :=
  LinearMap.mulRight ℂ ((k⁻¹ : Aˣ) : A) ∘ₗ (LinearMap.mulLeft ℂ e - LinearMap.mulRight ℂ e)

/-- The operator `y ↦ f y - k⁻¹ y k f`. -/
def adLower (f : A) (k : Aˣ) : End ℂ A :=
  LinearMap.mulLeft ℂ f -
    LinearMap.mulRight ℂ ((k : A) * f) ∘ₗ LinearMap.mulLeft ℂ ((k⁻¹ : Aˣ) : A)

/-- The value of `adRaise`. -/
theorem adRaise_apply (e : A) (k : Aˣ) (y : A) :
    adRaise e k y = (e * y - y * e) * ((k⁻¹ : Aˣ) : A) := by
  simp [adRaise]

/-- The value of `adLower`. -/
theorem adLower_apply (f : A) (k : Aˣ) (y : A) :
    adLower f k y = f * y - ((k⁻¹ : Aˣ) : A) * y * ((k : A) * f) := by
  simp [adLower, mul_assoc]

/-- Conjugation by a unit. -/
def adCartan (k : Aˣ) : End ℂ A :=
  LinearMap.mulRight ℂ ((k⁻¹ : Aˣ) : A) ∘ₗ LinearMap.mulLeft ℂ (k : A)

/-- Scalars through conjugation, inverted. -/
theorem inv_mul_smul {k : Aˣ} {y : A} {c : ℂˣ} (h : (k : A) * y = (c : ℂ) • (y * k)) :
    ((k⁻¹ : Aˣ) : A) * y = ((c⁻¹ : ℂˣ) : ℂ) • (y * ((k⁻¹ : Aˣ) : A)) := by
  have := congrArg (fun z => ((k⁻¹ : Aˣ) : A) * z * ((k⁻¹ : Aˣ) : A)) h
  simp only [mul_smul_comm, smul_mul_assoc, ← mul_assoc, Units.inv_mul, one_mul,
    Units.mul_inv_cancel_right] at this
  rw [this, smul_smul, Units.inv_mul, one_smul]

variable {I : Type} [Fintype I] (C : CartanDatum I) (v : I → ℂˣ)

/-- The weight space of `μ` for the conjugation by the `k i`. -/
def adWeight (k : I → Aˣ) (μ : I → ℤ) : Submodule ℂ A :=
  ⨅ i, End.eigenspace (adCartan (k i)) ((v i ^ C.toWeight μ i : ℂˣ) : ℂ)

variable {C v}

/-- Membership of a weight space. -/
theorem mem_adWeight {k : I → Aˣ} {μ : I → ℤ} {y : A} : y ∈ adWeight C v k μ ↔
    ∀ i, (k i : A) * y = ((v i ^ C.toWeight μ i : ℂˣ) : ℂ) • (y * k i) := by
  simp only [adWeight, Submodule.mem_iInf, End.mem_eigenspace_iff, adCartan, LinearMap.comp_apply,
    LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
  refine forall_congr' fun i => ⟨fun h => ?_, fun h => ?_⟩
  · rw [← smul_mul_assoc, ← h, Units.inv_mul_cancel_right]
  · rw [h, smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one]

/-- The weights of products add. -/
theorem mul_mem_adWeight {k : I → Aˣ} {μ ν : I → ℤ} {y z : A} (hy : y ∈ adWeight C v k μ)
    (hz : z ∈ adWeight C v k ν) : y * z ∈ adWeight C v k (μ + ν) := by
  rw [mem_adWeight] at *
  intro i
  rw [← mul_assoc, hy i, smul_mul_assoc, mul_assoc, hz i, mul_smul_comm, smul_smul, ← mul_assoc,
    C.toWeight_add, Pi.add_apply, zpow_add, Units.val_mul]

/-- The units have weight zero. -/
theorem units_mem_adWeight {k : I → Aˣ} (hk : ∀ i j, Commute (k i) (k j)) (i : I) :
    ((k i : A) ∈ adWeight C v k 0) ∧ (((k i)⁻¹ : Aˣ) : A) ∈ adWeight C v k 0 := by
  constructor <;> rw [mem_adWeight] <;> intro j <;>
    rw [C.toWeight_zero, Pi.zero_apply, zpow_zero, Units.val_one, one_smul, ← Units.val_mul,
      ← Units.val_mul]
  · rw [(hk j i).eq]
  · rw [((hk j i).inv_right).eq]

variable [DecidableEq I]

omit [DecidableEq I] in
/-- The weight spaces are independent. -/
theorem iSupIndep_adWeight (hC : C.IsFiniteType)
    (hv : ∀ i, ¬ IsOfFinOrder (v i)) {k : I → Aˣ} (hk : ∀ i j, Commute (k i) (k j)) :
    iSupIndep (adWeight C v k) := by
  have hcomm : Pairwise fun i j => Commute (adCartan (k i)) (adCartan (k j)) := fun i j _ => by
    refine LinearMap.ext fun y => ?_
    simp only [adCartan, End.mul_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply]
    simp only [← mul_assoc, ← Units.val_mul, (hk i j).eq]
    simp only [mul_assoc, ← Units.val_mul, ((hk i j).inv_left.inv_right).eq]
  have hind := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun i => adCartan (k i)) fun i j φ => by
      rcases eq_or_ne j i with rfl | h
      · exact End.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) φ
      · exact End.mapsTo_maxGenEigenspace_of_comm (hcomm h) φ
  refine (hind.comp (f := fun μ i => ((v i ^ C.toWeight μ i : ℂˣ) : ℂ)) ?_).mono fun μ => ?_
  · intro μ ν h
    refine hC.toWeight_injective (funext fun i => ?_)
    exact injective_zpow_iff_not_isOfFinOrder.2 (hv i) (Units.ext (congrFun h i))
  · exact iInf_mono fun i => End.eigenspace_le_maxGenEigenspace

/-- The relations of the Chevalley generators inside an algebra. -/
structure ChevalleyTriples (C : CartanDatum I) (v : I → ℂˣ) (k : I → Aˣ) (e f : I → A) : Prop where
  /-- The units commute. -/
  k_comm : ∀ i j, Commute (k i) (k j)
  /-- The weight of the raising elements. -/
  e_mem : ∀ i, e i ∈ adWeight C v k (Pi.single i 1)
  /-- The weight of the lowering elements. -/
  f_mem : ∀ i, f i ∈ adWeight C v k (-Pi.single i 1)
  /-- The symmetry of the parameters. -/
  symm : ∀ i j, v i ^ C.cartan i j = v j ^ C.cartan j i
  /-- The commutators. -/
  comm : ∀ i j, e i * f j - f j * e i =
    if i = j then ((v i : ℂ) - ((v i)⁻¹ : ℂˣ))⁻¹ • ((k i : A) - ((k i)⁻¹ : Aˣ)) else 0

namespace ChevalleyTriples

variable {k : I → Aˣ} {e f : I → A} (H : ChevalleyTriples C v k e f)

omit [Ring A] [Algebra ℂ A] in
/-- The weight of a simple root. -/
theorem toWeight_single_apply (i j : I) : C.toWeight (Pi.single j 1) i = C.cartan i j := by
  rw [C.toWeight_single]; rfl

include H

/-- `e j` past a unit. -/
theorem k_mul_e (i j : I) : (k i : A) * e j = ((v i ^ C.cartan i j : ℂˣ) : ℂ) • (e j * k i) := by
  rw [← toWeight_single_apply]; exact mem_adWeight.1 (H.e_mem j) i

/-- `f j` past a unit. -/
theorem k_mul_f (i j : I) :
    (k i : A) * f j = ((v i ^ (-C.cartan i j) : ℂˣ) : ℂ) • (f j * k i) := by
  have := mem_adWeight.1 (H.f_mem j) i
  rwa [C.toWeight_neg, Pi.neg_apply, toWeight_single_apply] at this

/-- The weight of `(e y - y e) k⁻¹`. -/
theorem adRaise_mem (i : I) {μ : I → ℤ} {y : A} (hy : y ∈ adWeight C v k μ) :
    adRaise (e i) (k i) y ∈ adWeight C v k (μ + Pi.single i 1) := by
  rw [adRaise_apply, ← add_zero (μ + _)]
  refine mul_mem_adWeight (sub_mem ?_ (mul_mem_adWeight hy (H.e_mem i)))
    (units_mem_adWeight H.k_comm i).2
  rw [add_comm]
  exact mul_mem_adWeight (H.e_mem i) hy

/-- The weight of `f y - k⁻¹ y k f`. -/
theorem adLower_mem (i : I) {μ : I → ℤ} {y : A} (hy : y ∈ adWeight C v k μ) :
    adLower (f i) (k i) y ∈ adWeight C v k (μ - Pi.single i 1) := by
  obtain ⟨hk, hk'⟩ := units_mem_adWeight (C := C) (v := v) H.k_comm i
  rw [adLower_apply, sub_eq_add_neg μ]
  refine sub_mem ?_ ?_
  · rw [add_comm]; exact mul_mem_adWeight (H.f_mem i) hy
  · simpa using mul_mem_adWeight (mul_mem_adWeight hk' hy) (mul_mem_adWeight hk (H.f_mem i))

/-- Raising and lowering at two nodes commute up to the commutator of the generators. -/
theorem adRaise_adLower (i j : I) (y : A) :
    adRaise (e i) (k i) (adLower (f j) (k j) y) - adLower (f j) (k j) (adRaise (e i) (k i) y) =
      (e i * f j - f j * e i) * y * ((k i)⁻¹ : Aˣ) +
        ((k j)⁻¹ : Aˣ) * y * (k j : A) * (f j * e i - e i * f j) * ((k i)⁻¹ : Aˣ) := by
  set c : ℂˣ := v j ^ C.cartan j i with hc
  have hKe : ∀ z : A, ((k j)⁻¹ : Aˣ) * (e i * z) =
      ((c⁻¹ : ℂˣ) : ℂ) • (e i * (((k j)⁻¹ : Aˣ) * z)) := fun z => by
    rw [← mul_assoc, inv_mul_smul (H.k_mul_e j i), smul_mul_assoc, mul_assoc]
  have hek : ∀ z : A, e i * ((k j : A) * z) = ((c⁻¹ : ℂˣ) : ℂ) • ((k j : A) * (e i * z)) :=
    fun z => by
      rw [← mul_assoc (k j : A), H.k_mul_e j i, smul_mul_assoc, smul_smul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, one_smul, mul_assoc]
  have hKf : ((k i)⁻¹ : Aˣ) * ((k j : A) * f j) =
      (c : ℂ) • ((k j : A) * (f j * ((k i)⁻¹ : Aˣ))) := by
    rw [← mul_assoc, ← Units.val_mul, ((H.k_comm i j).inv_left).eq, Units.val_mul, mul_assoc,
      inv_mul_smul (H.k_mul_f i j), mul_smul_comm, zpow_neg, inv_inv, H.symm i j]
  simp only [adRaise_apply, adLower_apply, mul_sub, sub_mul, mul_assoc]
  simp only [hKe, hek, hKf, mul_smul_comm, smul_smul, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, one_smul]
  abel

/-- The commutator of raising and lowering at one node on a weight space. -/
theorem comm_adjoint (hv : ∀ i, ¬ IsOfFinOrder (v i)) (i : I) {μ : I → ℤ} {y : A}
    (hy : y ∈ adWeight C v k μ) :
    adRaise (e i) (k i) (adLower (f i) (k i) y) - adLower (f i) (k i) (adRaise (e i) (k i) y) =
      qInt (v i) (C.toWeight μ i) • y := by
    rw [H.adRaise_adLower, ← neg_sub (e i * f i), H.comm i i, if_pos rfl]
    set n := C.toWeight μ i
    set w := ((v i : ℂ) - ((v i)⁻¹ : ℂˣ))⁻¹
    have e1 : (k i : A) * y * ((k i)⁻¹ : Aˣ) = ((v i ^ n : ℂˣ) : ℂ) • y := by
      rw [mem_adWeight.1 hy i, smul_mul_assoc, Units.mul_inv_cancel_right]
    have e2 : (((k i)⁻¹ : Aˣ) : A) * y * (k i : A) = ((v i ^ (-n) : ℂˣ) : ℂ) • y := by
      rw [inv_mul_smul (mem_adWeight.1 hy i), smul_mul_assoc, Units.inv_mul_cancel_right, zpow_neg]
    have hw : (v i : ℂ) - ((v i)⁻¹ : ℂˣ) ≠ 0 := by
      rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hv i)
    have hn : qInt (v i) n = w * (((v i ^ n : ℂˣ) : ℂ) - ((v i ^ (-n) : ℂˣ) : ℂ)) := by
      rw [← sub_inv_mul_qInt (v i) n, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]
    simp only [smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul, mul_sub, sub_mul,
      Units.mul_inv_cancel_right, e1, e2]
    rw [inv_mul_smul (mem_adWeight.1 hy i), smul_mul_assoc, ← zpow_neg]
    rw [hn]
    module

/-- Raising and lowering at two nodes commute. -/
theorem comm_adjoint_ne {i l : I} (h : i ≠ l) (y : A) :
    adRaise (e i) (k i) (adLower (f l) (k l) y) = adLower (f l) (k l) (adRaise (e i) (k i) y) := by
  rw [← sub_eq_zero, H.adRaise_adLower, H.comm i l, if_neg h, ← neg_sub (e i * f l), H.comm i l,
    if_neg h]
  simp

/-- In a finite-dimensional algebra the adjoint action gives a string at each node. -/
theorem string_adjoint [FiniteDimensional ℂ A] (hC : C.IsFiniteType)
    (hv : ∀ i, ¬ IsOfFinOrder (v i)) (i : I) :
    WeightString (v i) (adWeight C v k) (Pi.single i 1) (corootHom C i) (adRaise (e i) (k i))
      (adLower (f i) (k i)) where
  indep := iSupIndep_adWeight hC hv H.k_comm
  ev_root := by rw [corootHom_apply, toWeight_single_apply, C.cartan_diag]
  raise_mem _ _ hy := H.adRaise_mem i hy
  lower_mem _ _ hy := H.adLower_mem i hy
  comm _ _ hy := H.comm_adjoint hv i hy
  raise_nilpotent μ y hy := exists_pow_eq_zero_of_iSupIndep (iSupIndep_adWeight hC hv H.k_comm)
    (c := fun n : ℕ => μ + (n : ℤ) • Pi.single i 1)
    (fun a b h => by simpa using congrFun h i) fun n => by
      induction n with
      | zero => simpa using hy
      | succ n ih =>
        rw [pow_succ', End.mul_apply, Nat.cast_succ, add_smul, one_smul, ← add_assoc]
        exact H.adRaise_mem i ih
  lower_nilpotent μ y hy := exists_pow_eq_zero_of_iSupIndep (iSupIndep_adWeight hC hv H.k_comm)
    (c := fun n : ℕ => μ - (n : ℤ) • Pi.single i 1)
    (fun a b h => by simpa using congrFun h i) fun n => by
      induction n with
      | zero => simpa using hy
      | succ n ih =>
        rw [pow_succ', End.mul_apply, Nat.cast_succ, add_smul, one_smul, ← sub_sub]
        exact H.adLower_mem i ih

end ChevalleyTriples

end QuantumAffine
