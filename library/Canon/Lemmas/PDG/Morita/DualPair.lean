import Canon.Lemmas.LinearAlgebra.BasisFiber
import Canon.Lemmas.PDG.Morita.Ground
import Canon.Lemmas.PDG.Morita.TensorFunctor
import Canon.Lemmas.PDG.EulerCharacteristic
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Dual p-complexes

Over the ground ring a `PDG.Mod.DualPair P Q` is a pairing of two p-complexes with a finite
family of homogeneous vectors that inverts it. It makes `P ⊗ -` left adjoint to `Q ⊗ -`
(`PDG.Mod.DualPair.adjunction`), and also right adjoint, by symmetry. Every finite-dimensional
p-complex has a dual (`PDG.Mod.exists_dualPair`).
-/

noncomputable section

open CategoryTheory Module TensorProduct Finset

namespace PDG.Mod

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {B : Alg k p δ}

/-- A pairing of two p-complexes with a finite homogeneous family that inverts it. -/
structure DualPair (P Q : Mod B) where
  /-- The index set. -/
  ι : Type
  [isFintype : Fintype ι]
  /-- The vectors in the first complex. -/
  left : ι → P.carrier
  /-- The vectors in the second complex. -/
  right : ι → Q.carrier
  /-- The degree of a vector. -/
  deg : ι → ℤ
  /-- The pairing. -/
  pairing : P.carrier →ₗ[k] Q.carrier →ₗ[k] k
  /-- The vectors in the first complex are homogeneous. -/
  left_mem : ∀ i, left i ∈ P.grading (deg i)
  /-- The vectors in the second complex have the opposite degrees. -/
  right_mem : ∀ i, right i ∈ Q.grading (-deg i)
  /-- The family recovers the first complex. -/
  sum_left : ∀ x, ∑ i, pairing x (right i) • left i = x
  /-- The family recovers the second complex. -/
  sum_right : ∀ y, ∑ i, pairing (left i) y • right i = y
  /-- The pairing kills the differential. -/
  pairing_d : ∀ x y, pairing (P.d x) y + pairing x (Q.d y) = 0
  /-- The pairing has degree zero. -/
  pairing_degree : ∀ i j, i + j ≠ 0 → ∀ x ∈ P.grading i, ∀ y ∈ Q.grading j, pairing x y = 0

instance {P Q : Mod B} (D : DualPair P Q) : Fintype D.ι := D.isFintype

namespace DualPair

variable {P Q : Mod B} (D : DualPair P Q)

/-- The pairing with the two sides exchanged. -/
def symm : DualPair Q P where
  ι := D.ι
  left := D.right
  right := D.left
  deg i := -D.deg i
  pairing := D.pairing.flip
  left_mem := D.right_mem
  right_mem i := (neg_neg (D.deg i)).symm ▸ D.left_mem i
  sum_left := D.sum_right
  sum_right := D.sum_left
  pairing_d y x := (add_comm _ _).trans (D.pairing_d x y)
  pairing_degree i j h y hy x hx := D.pairing_degree j i (by rwa [add_comm]) x hx y hy

/-- The sum of the tensors of the family is killed by the differential. -/
theorem sum_tensor_d :
    (∑ i, Q.d (D.right i) ⊗ₜ[k] D.left i) + ∑ i, D.right i ⊗ₜ[k] P.d (D.left i) = 0 := by
  have h1 : ∀ i, Q.d (D.right i) ⊗ₜ[k] D.left i =
      -∑ j, D.right j ⊗ₜ[k] (D.pairing (P.d (D.left j)) (D.right i) • D.left i) := by
    intro i
    conv_lhs => rw [← D.sum_right (Q.d (D.right i))]
    rw [sum_tmul, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [eq_neg_of_add_eq_zero_right (D.pairing_d (D.left j) (D.right i)),
      TensorProduct.smul_tmul, neg_smul, tmul_neg]
  rw [sum_congr rfl fun i _ => h1 i, sum_neg_distrib, sum_comm]
  simp only [← tmul_sum, D.sum_left, neg_add_cancel]

/-- Inserting the family. -/
def unitMap (V : Type*) [AddCommGroup V] [_root_.Module k V] :
    V →ₗ[k] Q.carrier ⊗[k] (P.carrier ⊗[k] V) :=
  ∑ i, (TensorProduct.mk k _ _ (D.right i)).comp (TensorProduct.mk k _ _ (D.left i))

/-- The value of inserting the family. -/
theorem unitMap_apply {V : Type*} [AddCommGroup V] [_root_.Module k V] (v : V) :
    D.unitMap V v = ∑ i, D.right i ⊗ₜ[k] (D.left i ⊗ₜ[k] v) := by
  simp [unitMap]

/-- Contracting by the pairing. -/
def counitMap (V : Type*) [AddCommGroup V] [_root_.Module k V] :
    P.carrier ⊗[k] (Q.carrier ⊗[k] V) →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ
    TensorProduct.map (TensorProduct.lift D.pairing) LinearMap.id ∘ₗ
      (TensorProduct.assoc k _ _ _).symm.toLinearMap

/-- The value of contracting on a pure tensor. -/
@[simp]
theorem counitMap_tmul {V : Type*} [AddCommGroup V] [_root_.Module k V] (x : P.carrier)
    (y : Q.carrier) (v : V) : D.counitMap V (x ⊗ₜ[k] (y ⊗ₜ[k] v)) = D.pairing x y • v := by
  simp [counitMap]

/-- The first triangle identity, on elements. -/
theorem counitMap_lTensor_unitMap {V : Type*} [AddCommGroup V] [_root_.Module k V]
    (t : P.carrier ⊗[k] V) :
    D.counitMap (P.carrier ⊗[k] V) ((D.unitMap V).lTensor P.carrier t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x v =>
    simp only [LinearMap.lTensor_tmul, D.unitMap_apply, tmul_sum, map_sum, D.counitMap_tmul,
      TensorProduct.smul_tmul']
    rw [← sum_tmul, D.sum_left]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The second triangle identity, on elements. -/
theorem lTensor_counitMap_unitMap {V : Type*} [AddCommGroup V] [_root_.Module k V]
    (t : Q.carrier ⊗[k] V) :
    (D.counitMap V).lTensor Q.carrier (D.unitMap (Q.carrier ⊗[k] V) t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul y v =>
    simp only [D.unitMap_apply, map_sum, LinearMap.lTensor_tmul, D.counitMap_tmul,
      ← TensorProduct.smul_tmul]
    rw [← sum_tmul, D.sum_right]
  | add a b ha hb => simp only [map_add, ha, hb]

variable [Fact p.Prime] [CharP k p] (hB : Function.Bijective (algebraMap k B.carrier))

/-- The unit. -/
def unitHom (V : Mod B) : V ⟶ Q.tensorMod (P.tensorMod V) where
  toLinearMap := Ground.toLinear hB (M := V.carrier) (N := (Q.tensorMod (P.tensorMod V)).carrier)
    (D.unitMap V.carrier)
  map_mem n v hv := by
    change D.unitMap V.carrier v ∈
      Submodule.tensorGrading Q.grading (Submodule.tensorGrading P.grading V.grading) n
    rw [D.unitMap_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    have := Submodule.tmul_mem_tensorGrading (k := k) (D.right_mem i)
      (Submodule.tmul_mem_tensorGrading (k := k) (D.left_mem i) hv)
    rwa [neg_add_cancel_left] at this
  map_d v := by
    have e : ∀ (y : Q.carrier) (x : P.carrier),
        (Q.tensorMod (P.tensorMod V)).d (y ⊗ₜ[k] (x ⊗ₜ[k] v)) =
          Q.d y ⊗ₜ[k] (x ⊗ₜ[k] v) + y ⊗ₜ[k] (P.d x ⊗ₜ[k] v) + y ⊗ₜ[k] (x ⊗ₜ[k] V.d v) := by
      intro y x
      change Q.d y ⊗ₜ[k] (x ⊗ₜ[k] v) + y ⊗ₜ[k] (P.d x ⊗ₜ[k] v + x ⊗ₜ[k] V.d v) = _
      rw [tmul_add, add_assoc]
    change D.unitMap V.carrier (V.d v) =
      (Q.tensorMod (P.tensorMod V)).d (D.unitMap V.carrier v)
    have h := congrArg (fun t => TensorProduct.assoc k Q.carrier P.carrier V.carrier (t ⊗ₜ[k] v))
      D.sum_tensor_d
    simp only [add_tmul, sum_tmul, map_add, map_sum, TensorProduct.assoc_tmul, zero_tmul,
      map_zero] at h
    rw [D.unitMap_apply, D.unitMap_apply]
    refine Eq.trans ?_ (map_sum (Q.tensorMod (P.tensorMod V)).d _ _).symm
    refine Eq.trans ?_ (sum_congr rfl fun i _ => e _ _).symm
    have final : ∑ i, D.right i ⊗ₜ[k] (D.left i ⊗ₜ[k] V.d v) =
        ∑ i, (Q.d (D.right i) ⊗ₜ[k] (D.left i ⊗ₜ[k] v) +
          D.right i ⊗ₜ[k] (P.d (D.left i) ⊗ₜ[k] v) +
          D.right i ⊗ₜ[k] (D.left i ⊗ₜ[k] V.d v)) := by
      rw [sum_add_distrib, sum_add_distrib, h, zero_add]
    exact final

/-- The counit. -/
def counitHom (V : Mod B) : P.tensorMod (Q.tensorMod V) ⟶ V where
  toLinearMap := Ground.toLinear hB (M := (P.tensorMod (Q.tensorMod V)).carrier) (N := V.carrier)
    (D.counitMap V.carrier)
  map_mem n t ht := by
    refine Submodule.tensorGrading_induction (p := fun t => D.counitMap V.carrier t ∈ V.grading n)
      (by simp) (fun a b hab x hx s hs => ?_) (fun s t hs ht => by
        rw [map_add]; exact add_mem hs ht)
      (fun c t ht => by rw [map_smul]; exact Submodule.smul_mem _ c ht) ht
    refine Submodule.tensorGrading_induction
      (p := fun s => D.counitMap V.carrier (x ⊗ₜ[k] s) ∈ V.grading n)
      (by simp) (fun i j hij y hy v hv => ?_) (fun s t hs ht => by
        rw [tmul_add, map_add]; exact add_mem hs ht)
      (fun c t ht => by rw [tmul_smul, map_smul]; exact Submodule.smul_mem _ c ht) hs
    rw [D.counitMap_tmul]
    rcases eq_or_ne (a + i) 0 with h | h
    · rw [show n = j by omega]
      exact Submodule.smul_mem _ _ hv
    · rw [D.pairing_degree a i h x hx y hy, zero_smul]
      exact zero_mem _
  map_d t := by
    change D.counitMap V.carrier ((P.tensorMod (Q.tensorMod V)).d t) =
      V.d (D.counitMap V.carrier t)
    have e : ∀ (x : P.carrier) (y : Q.carrier) (v : V.carrier),
        D.counitMap V.carrier ((P.tensorMod (Q.tensorMod V)).d (x ⊗ₜ[k] (y ⊗ₜ[k] v))) =
          V.d (D.counitMap V.carrier (x ⊗ₜ[k] (y ⊗ₜ[k] v))) := by
      intro x y v
      change D.counitMap V.carrier
        (P.d x ⊗ₜ[k] (y ⊗ₜ[k] v) + x ⊗ₜ[k] (Q.d y ⊗ₜ[k] v + y ⊗ₜ[k] V.d v)) = _
      simp only [tmul_add, map_add, D.counitMap_tmul, map_smul]
      rw [← add_assoc, ← add_smul, D.pairing_d, zero_smul, zero_add]
    refine LinearMap.congr_fun (f := (D.counitMap V.carrier).comp (P.tensorMod (Q.tensorMod V)).d)
      (g := V.d.comp (D.counitMap V.carrier)) (TensorProduct.ext (LinearMap.ext fun x =>
        TensorProduct.ext' fun y v => e x y v)) t

/-- Tensoring with `P` is left adjoint to tensoring with `Q`. -/
def adjunction : P.tensorFunctor (B := B) ⊣ Q.tensorFunctor :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := D.unitHom hB
          naturality := fun V W f => hom_ext fun v => by
            change D.unitMap W.carrier (Hom.base f v) =
              ((Hom.base f).lTensor P.carrier).lTensor Q.carrier (D.unitMap V.carrier v)
            simp [D.unitMap_apply] }
      counit :=
        { app := D.counitHom hB
          naturality := fun V W f => hom_ext fun t => by
            change D.counitMap W.carrier
              (((Hom.base f).lTensor Q.carrier).lTensor P.carrier t) =
                Hom.base f (D.counitMap V.carrier t)
            refine LinearMap.congr_fun (f := (D.counitMap W.carrier).comp _)
              (g := (Hom.base f).comp (D.counitMap V.carrier))
              (TensorProduct.ext' fun x s => ?_) t
            induction s using TensorProduct.induction_on with
            | zero => simp
            | tmul y v => simp
            | add a b ha hb => simp only [tmul_add, map_add, ha, hb] }
      left_triangle := by
        ext V : 2
        refine hom_ext fun t => ?_
        exact D.counitMap_lTensor_unitMap t
      right_triangle := by
        ext V : 2
        refine hom_ext fun t => ?_
        exact D.lTensor_counitMap_unitMap t }

end DualPair

/-- A finite-dimensional p-complex has a dual. -/
theorem exists_dualPair [Fact p.Prime] [CharP k p]
    (hB : Function.Bijective (algebraMap k B.carrier)) (P : Mod B)
    [FiniteDimensional k P.carrier] : ∃ Q : Mod B, Nonempty (DualPair P Q) := by
  classical
  let : DirectSum.Decomposition P.grading := P.isInternal.chooseDecomposition
  obtain ⟨b, deg, hb⟩ := PComplex.exists_homogeneous_basis P.grading
  let 𝒟 : ℤ → Submodule k (Dual k P.carrier) := fun n =>
    Submodule.span k (b.dualBasis '' ((fun i => -deg i) ⁻¹' {n}))
  let d' : Module.End k (Dual k P.carrier) := -P.d.dualMap
  have hmem : ∀ i, b.coord i ∈ 𝒟 (-deg i) := fun i =>
    Submodule.subset_span ⟨i, rfl, congrFun b.coe_dualBasis i⟩
  have hperp : ∀ n, ∀ φ ∈ 𝒟 n, ∀ j, j + n ≠ 0 → ∀ x ∈ P.grading j, φ x = 0 := by
    intro n φ hφ j hj x hx
    refine Submodule.span_induction (p := fun φ _ => φ x = 0) ?_ rfl
      (fun a c _ _ ha hc => by simp [ha, hc]) (fun c a _ ha => by simp [ha]) hφ
    rintro _ ⟨i, hi, rfl⟩
    rw [PComplex.piece_eq_span b deg hb j] at hx
    refine (Submodule.span_le (p := LinearMap.ker (b.dualBasis i))).2 ?_ hx
    rintro _ ⟨l, hl, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Basis.dualBasis_apply_self]
    rw [if_neg]
    rintro rfl
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hi hl
    omega
  have hd : ∀ n, ∀ φ ∈ 𝒟 n, d' φ ∈ 𝒟 (n + δ) := by
    intro n φ hφ
    refine Submodule.span_induction (p := fun φ _ => d' φ ∈ 𝒟 (n + δ)) ?_ (by simp)
      (fun a c _ _ ha hc => by simpa using add_mem ha hc)
      (fun c a _ ha => by simpa using Submodule.smul_mem _ c ha) hφ
    rintro _ ⟨i, hi, rfl⟩
    rw [← b.sum_dual_apply_smul_coord (d' (b.dualBasis i))]
    refine sum_mem fun l _ => ?_
    rcases eq_or_ne (d' (b.dualBasis i) (b l)) 0 with h0 | h0
    · rw [h0, zero_smul]
      exact zero_mem _
    · rcases eq_or_ne (deg l + δ + n) 0 with h | h
      · rw [show n + δ = -deg l by omega]
        exact Submodule.smul_mem _ _ (hmem l)
      · refine absurd ?_ h0
        change -(b.dualBasis i (P.d (b l))) = 0
        rw [hperp n _ (Submodule.subset_span ⟨i, hi, rfl⟩) _ h _ (P.map_mem _ _ (hb l)), neg_zero]
  have hpow : ∀ (j : ℕ) φ x, (d' ^ j) φ x = (-1 : k) ^ j * φ ((P.d ^ j) x) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro φ x
      rw [pow_succ', Module.End.mul_apply]
      change -((d' ^ j) φ (P.d x)) = _
      rw [ih, ← Module.End.mul_apply (P.d ^ j), ← pow_succ, pow_succ' (-1 : k)]
      ring
  let : _root_.Module B.carrier (Dual k P.carrier) :=
    _root_.Module.compHom _ (Ground.inverse hB).toRingHom
  have : IsScalarTower k B.carrier (Dual k P.carrier) := ⟨fun c a φ => by
    change Ground.inverse hB (c • a) • φ = c • Ground.inverse hB a • φ
    rw [Algebra.smul_def, map_mul, Ground.inverse_algebraMap, mul_smul]⟩
  let Q : Mod B :=
    { carrier := Dual k P.carrier
      grading := 𝒟
      d := d'
      isInternal := b.dualBasis.isInternal_span_image_fiber fun i => -deg i
      smul_mem := fun _ _ _ _ ha hm => Ground.smul_mem hB 𝒟 ha hm
      map_mem := hd
      leibniz := fun a φ => by
        obtain ⟨c, rfl⟩ := hB.2 a
        rw [Ground.d_eq_zero hB, zero_smul, zero_add, algebraMap_smul, algebraMap_smul, map_smul]
      pow_eq_zero := LinearMap.ext fun φ => LinearMap.ext fun x => by
        rw [hpow, P.pow_eq_zero]
        simp }
  exact ⟨Q, ⟨{
    ι := Fin (finrank k P.carrier)
    left := b
    right := b.coord
    deg := deg
    pairing := Dual.eval k P.carrier
    left_mem := hb
    right_mem := hmem
    sum_left := fun x => b.sum_repr x
    sum_right := fun φ => b.sum_dual_apply_smul_coord φ
    pairing_d := fun x φ => add_neg_cancel (φ (P.d x))
    pairing_degree := fun i j h x hx φ hφ => hperp j φ hφ i h x hx }⟩⟩

end PDG.Mod
