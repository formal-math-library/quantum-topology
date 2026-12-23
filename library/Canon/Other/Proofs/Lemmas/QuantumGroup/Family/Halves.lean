import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.WordPairing
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedCommutation
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Commutation
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightRepresentationSupport
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Braiding

/-!
# The two halves acting on a weight representation

Over a field the operators `E i`, and likewise the `F i`, of a weight representation of any root
datum give an action of the half of the quantum group, which shifts weights by the degree and
commutes with the other operators up to the skew derivations.

## Main definitions

* `Canon.WeightRepresentation.posAct`, `Canon.WeightRepresentation.negAct`: the two actions.
-/

noncomputable section

open Finsupp

namespace Canon.WeightRepresentation

open RootDatum.TriangularModel

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {K : Type u} [Field K] {q : Kˣ} (V : WeightRepresentation R q)

/-- The action of the half through the `E i`. -/
def posAct : Pos D q →ₐ[K] Module.End K V.space := Pos.lift V.E fun _ _ h => V.serre_E _ _ h

/-- The action of the half through the `F i`. -/
def negAct : Pos D q →ₐ[K] Module.End K V.space := Pos.lift V.F fun _ _ h => V.serre_F _ _ h

/-- A generator of the positive half acts by `E i`. -/
@[simp] lemma posAct_theta (i : I) : V.posAct (theta D q i) = V.E i := Pos.lift_theta _ _ i

/-- A generator of the negative half acts by `F i`. -/
@[simp] lemma negAct_theta (i : I) : V.negAct (theta D q i) = V.F i := Pos.lift_theta _ _ i

/-- A word of the positive half acts by the monomial in the `E i`. -/
lemma posAct_word (a : List I) : V.posAct (a.map (theta D q)).prod = V.monomialE a := by
  rw [monomialE, map_list_prod, List.map_map]
  simp [Function.comp_def]

/-- A word of the negative half acts by the monomial in the `F i`. -/
lemma negAct_word (a : List I) : V.negAct (a.map (theta D q)).prod = V.monomialF a := by
  rw [monomialF, map_list_prod, List.map_map]
  simp [Function.comp_def]

/-- An algebra homomorphism out of the half commutes with an element that scales the images of the
generators. -/
private lemma mul_hom_eq {A : Type*} [Ring A] [Algebra K A] {φ : Pos D q →ₐ[K] A} {g : A}
    {γ : I →₀ ℤ} (h : ∀ l, g * φ (theta D q l) =
      ((q ^ D.form γ (single l 1) : Kˣ) : K) • (φ (theta D q l) * g)) (y : Pos D q) :
    g * φ y = φ (Pos.twist D q γ y) * g := by
  induction y using Pos.induction with
  | algebraMap r => simp [Algebra.commutes]
  | theta l => rw [h, Pos.twist_theta, map_smul, smul_mul_assoc]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  | add a b ha hb => simp [mul_add, add_mul, ha, hb]

/-- The form at two simple roots is the symmetrised Cartan entry. -/
lemma form_single_single_eq (i l : I) :
    D.form (single i 1) (single l 1) = (D.d i : ℤ) * D.a i l := by
  simp [CartanDatum.dot]

/-- Integer powers of `q ^ d i`. -/
lemma qi_zpow_eq (i : I) (n : ℤ) : (q ^ D.d i) ^ n = q ^ ((D.d i : ℤ) * n) := by
  rw [← zpow_natCast q (D.d i), ← zpow_mul]

/-- `K i` past the positive half twists it. -/
lemma K_mul_posAct (i : I) (y : Pos D q) :
    V.K i * V.posAct y = V.posAct (Pos.twist D q (single i 1) y) * V.K i :=
  mul_hom_eq (fun l => by
    rw [posAct_theta, K_mul_E, form_single_single_eq, qi_zpow_eq]) y

/-- `K i⁻¹` past the positive half twists it backwards. -/
lemma Kinv_mul_posAct (i : I) (y : Pos D q) :
    V.Kinv i * V.posAct y = V.posAct (Pos.twist D q (-single i 1) y) * V.Kinv i :=
  mul_hom_eq (fun l => by
    rw [posAct_theta, Kinv_mul_E, map_neg, LinearMap.neg_apply, form_single_single_eq, qi_zpow_eq,
      mul_neg]) y

/-- `K i` past the negative half twists it backwards. -/
lemma K_mul_negAct (i : I) (y : Pos D q) :
    V.K i * V.negAct y = V.negAct (Pos.twist D q (-single i 1) y) * V.K i :=
  mul_hom_eq (fun l => by
    rw [negAct_theta, K_mul_F, map_neg, LinearMap.neg_apply, form_single_single_eq, qi_zpow_eq,
      mul_neg]) y

/-- `K i⁻¹` past the negative half twists it. -/
lemma Kinv_mul_negAct (i : I) (y : Pos D q) :
    V.Kinv i * V.negAct y = V.negAct (Pos.twist D q (single i 1) y) * V.Kinv i :=
  mul_hom_eq (fun l => by
    rw [negAct_theta, Kinv_mul_F, form_single_single_eq, qi_zpow_eq]) y

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

include hq

/-- The commutator of `E i` and `F i` is the difference of `K i` and its inverse, over
`q_i - q_i⁻¹`. -/
lemma E_mul_F_eq (i : I) :
    V.E i * V.F i = V.F i * V.E i +
      (((q ^ D.d i : Kˣ) : K) - ((q ^ D.d i : Kˣ)⁻¹ : Kˣ))⁻¹ • (V.K i - V.Kinv i) :=
  V.ext_weight fun μ v hv => by
    have h := V.E_F_self i μ v hv
    rw [sub_eq_iff_eq_add'] at h
    simp only [Module.End.mul_apply, h, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, V.K_apply i hv, V.Kinv_apply i hv, ← sub_smul, smul_smul]
    rw [show (((KValue R q i μ : Kˣ) : K) - (((KValue R q i μ)⁻¹ : Kˣ) : K)) =
        (((q ^ D.d i : Kˣ) : K) - ((q ^ D.d i : Kˣ)⁻¹ : Kˣ)) * qInt (q ^ D.d i) (R.coroot i μ) by
      rw [sub_inv_mul_qInt, zpow_neg]; rfl,
      inv_mul_cancel_left₀ (QuantumGroup.qi_sub_inv_ne_zero D hq i)]

/-- `E i` past the negative half leaves the two derivations. -/
lemma E_mul_negAct (i : I) (y : Pos D q) :
    V.E i * V.negAct y = V.negAct y * V.E i +
      (((q ^ D.d i : Kˣ) : K) - ((q ^ D.d i : Kˣ)⁻¹ : Kˣ))⁻¹ •
        (V.K i * V.negAct (Pos.leftDeriv D q i y) -
          V.negAct (Pos.rightDeriv D q i y) * V.Kinv i) := by
  classical
  refine QuantumGroup.commutator_hom i (fun y => ?_) (fun y => V.Kinv_mul_negAct i y)
    (fun l => ?_) y
  · rw [K_mul_negAct, Pos.twist_twist, neg_add_cancel, Pos.twist_zero]
  · rw [negAct_theta]
    split_ifs with h
    · subst h
      exact V.E_mul_F_eq hq l
    · rw [V.E_F_ne i l (Ne.symm h), add_zero]

/-- `F i` past the positive half leaves the two derivations. -/
lemma F_mul_posAct (i : I) (y : Pos D q) :
    V.F i * V.posAct y = V.posAct y * V.F i +
      (((q ^ D.d i : Kˣ) : K) - ((q ^ D.d i : Kˣ)⁻¹ : Kˣ))⁻¹ •
        (V.Kinv i * V.posAct (Pos.leftDeriv D q i y) -
          V.posAct (Pos.rightDeriv D q i y) * V.K i) := by
  classical
  refine QuantumGroup.commutator_hom i (fun y => ?_) (fun y => V.K_mul_posAct i y)
    (fun l => ?_) y
  · rw [Kinv_mul_posAct, Pos.twist_twist, neg_add_cancel, Pos.twist_zero]
  · rw [posAct_theta]
    split_ifs with h
    · subst h
      rw [V.E_mul_F_eq hq l, add_assoc, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero,
        add_zero]
    · rw [V.E_F_ne l i h, add_zero]

omit hq

/-- An element of degree `β` raises weights by the roots of `β`. -/
lemma posAct_mem {β : I →₀ ℤ} {y : Pos D q} (hy : y ∈ Pos.degreePart D q β) {μ : X}
    {v : V.space} (hv : v ∈ V.weightSpace μ) :
    V.posAct y v ∈ V.weightSpace (μ + R.rootHom β) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl, rfl⟩ := hy
    rw [posAct_word]
    induction a with
    | nil => simpa [monomialE] using hv
    | cons i a ih =>
      rw [Pos.wordDegree_cons, map_add, RootDatum.rootHom_single, one_smul, ← add_assoc,
        add_right_comm]
      exact V.E_mem i _ _ ih
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- Only finitely many degrees of the half act on a weight representation. -/
lemma finite_posAct_support (hinj : Function.Injective R.rootHom) :
    {β : I →₀ ℤ | ∃ y ∈ Pos.degreePart D q β, V.posAct y ≠ 0}.Finite := by
  classical
  obtain ⟨s, hs⟩ := V.exists_weights
  refine (((s ×ˢ s).image fun p => p.2 - p.1).finite_toSet.preimage hinj.injOn).subset ?_
  rintro β ⟨y, hy, hne⟩
  by_contra hβ
  refine hne (V.ext_weight fun μ v hv => ?_)
  by_contra hv0
  have h₁ := V.posAct_mem hy hv
  have hμ : μ ∈ s := by
    by_contra h
    rw [hs μ h, Submodule.mem_bot] at hv
    exact hv0 (by simp [hv])
  have hμ' : μ + R.rootHom β ∈ s := by
    by_contra h
    rw [hs _ h, Submodule.mem_bot] at h₁
    exact hv0 h₁
  exact hβ (Finset.mem_coe.2 (Finset.mem_image.2
    ⟨(μ, μ + R.rootHom β), Finset.mem_product.2 ⟨hμ, hμ'⟩, by simp⟩))

end Canon.WeightRepresentation

end
