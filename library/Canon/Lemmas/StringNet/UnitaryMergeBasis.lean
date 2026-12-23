import Canon.Lemmas.StringNet.UnitaryMerge
import Canon.Lemmas.StringNet.UnitaryTensor
import Canon.Lemmas.StringNet.ContractDress
import Canon.Lemmas.TensorCat.CStar.Decomposition

/-!
# Orthonormal vertices glued from two vertices

Let `B i`, for `i` in a finite type, be simple objects, one in each class, each with an exact
pairing with `A i` whose loop `ε† ≫ ε` is `d i`. Gluing the orthonormal bases of `𝟙 ⟶ B i ⊗ W₂`
and `𝟙 ⟶ A i ⊗ W₁` along `B i`, with a weight `r i` of squared absolute value `d i`, gives an
orthonormal basis of `𝟙 ⟶ W₁ ⊗ W₂`. The glued vertices are written with
`StringNet.contractLeg`, as in the erasure of an edge of a string net.

## Main results

* `StringNet.sum_mul_daggerInner_merge`: Parseval's identity for the glued vertices.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open scoped ComplexConjugate

namespace StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DaggerCategory C] [IsFusion ℂ C]
  [IsCStarFusion C]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [IsCStarFusion C] in
/-- The bending of a vertex by the dagger of a coevaluation is the mate of the vertex. -/
theorem contractLeg_dagger_coevaluation {X Y W : C} (p : ExactPairing X Y)
    (χ : 𝟙_ C ⟶ Y ⊗ W) : contractLeg (dagger p.coevaluation') χ = bendVertex p χ :=
  rfl

/-- The vertex glued from `φ : 𝟙 ⟶ X ⊗ W₂` and `χ : 𝟙 ⟶ Y ⊗ W₁` along `X`, with the strands of
`χ` on the left. -/
def mergeVertex {X Y W₁ W₂ : C} (p : ExactPairing X Y) (φ : 𝟙_ C ⟶ X ⊗ W₂)
    (χ : 𝟙_ C ⟶ Y ⊗ W₁) : 𝟙_ C ⟶ W₁ ⊗ W₂ :=
  φ ≫ bendVertex p χ ▷ W₂

variable {J : Type*} [Fintype J] {A B : J → C} [∀ i, Simple (B i)]
  (P : ∀ i, ExactPairing (B i) (A i)) (d : J → ℝ)
  (hd : ∀ i, dagger (P i).evaluation' ≫ (P i).evaluation' = ((d i : ℝ) : ℂ) • 𝟙 (𝟙_ C))
  (hne : ∀ i j, i ≠ j → IsEmpty (B i ≅ B j))

omit [Fintype J] in
include hd in
/-- Vertices merged along one strand. -/
theorem daggerInner_mergeVertex (i : J) {W₁ W₂ : C} (φ φ' : 𝟙_ C ⟶ B i ⊗ W₂)
    (χ χ' : 𝟙_ C ⟶ A i ⊗ W₁) :
    (d i : ℂ) * daggerInner (mergeVertex (P i) φ χ) (mergeVertex (P i) φ' χ') =
      daggerInner φ φ' * daggerInner χ χ' := by
  have := IsFusion.simple_unit ℂ C
  have h : daggerInner (mergeVertex (P i) φ χ) (mergeVertex (P i) φ' χ') =
      daggerInner φ φ' * daggerInner (bendVertex (P i) χ) (bendVertex (P i) χ') := by
    refine smul_id_injective ℂ (id_nonzero (𝟙_ C)) ?_
    dsimp only
    rw [← comp_dagger_eq_daggerInner_smul, mergeVertex, mergeVertex, dagger_comp,
      IsUnitaryFusion.dagger_whiskerRight, Category.assoc, ← comp_whiskerRight_assoc,
      comp_dagger_eq_daggerInner_smul (bendVertex (P i) χ) (bendVertex (P i) χ'),
      MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, comp_dagger_eq_daggerInner_smul, smul_smul, mul_comm]
  rw [h, mul_left_comm, daggerInner_bendVertex (P i) (d i) (hd i)]

omit [MonoidalLinear ℂ C] [Fintype J] in
include hne in
/-- Vertices merged along strands of different classes are orthogonal. -/
theorem daggerInner_mergeVertex_of_ne {i j : J} (hij : i ≠ j) {W₁ W₂ : C}
    (φ : 𝟙_ C ⟶ B i ⊗ W₂) (χ : 𝟙_ C ⟶ A i ⊗ W₁) (φ' : 𝟙_ C ⟶ B j ⊗ W₂)
    (χ' : 𝟙_ C ⟶ A j ⊗ W₁) :
    daggerInner (mergeVertex (P i) φ χ) (mergeVertex (P j) φ' χ') = 0 := by
  have h0 : bendVertex (P i) χ ≫ dagger (bendVertex (P j) χ') = 0 := by
    by_contra hne'
    have : Limits.HasKernels C := IsLocallyFinite.hasKernels ℂ C
    exact (hne i j hij).false (@asIso _ _ _ _ _ (isIso_of_hom_simple hne'))
  unfold daggerInner
  rw [endScalar_eq_zero_iff IsFusion.unit_end, mergeVertex, mergeVertex, dagger_comp,
    IsUnitaryFusion.dagger_whiskerRight, Category.assoc, ← comp_whiskerRight_assoc, h0,
    MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Fintype J] [∀ i, Simple (B i)] in
/-- Gluing the halves into which `f : B i ⟶ W₁` cuts a vertex gives its component along `f`. -/
theorem mergeVertex_cut (i : J) {W₁ W₂ : C} (ψ : 𝟙_ C ⟶ W₁ ⊗ W₂) (f : B i ⟶ W₁) :
    mergeVertex (P i) (ψ ≫ dagger f ▷ W₂) (dagger (P i).evaluation' ≫ A i ◁ f) =
      ψ ≫ (dagger f ≫ f) ▷ W₂ := by
  rw [mergeVertex, bendVertex_dagger_evaluation_comp, Category.assoc, ← comp_whiskerRight]

variable (r : J → ℂ) (hr : ∀ i, r i * conj (r i) = d i) (hd0 : ∀ i, d i ≠ 0)
  (hexh : ∀ (c : SimpleClass C), ∃ i, Nonempty (B i ≅ c.out))

include hd hne hr hd0 hexh in
/-- **Parseval's identity for glued vertices**: the vertices glued from orthonormal bases, with
weights `r`, are an orthonormal basis of the morphisms from the unit object to `W₁ ⊗ W₂`. -/
theorem sum_mul_daggerInner_merge {W₁ W₂ : C} (u w : 𝟙_ C ⟶ W₁ ⊗ W₂) :
    ∑ i, (r i * conj (r i)) * ∑ a, ∑ b,
      daggerInner u (mergeVertex (P i) (unitOnb (B i ⊗ W₂) a) (unitOnb (A i ⊗ W₁) b)) *
        conj (daggerInner w (mergeVertex (P i) (unitOnb (B i ⊗ W₂) a) (unitOnb (A i ⊗ W₁) b))) =
      daggerInner u w := by
  classical
  have := IsFusion.simple_unit ℂ C
  let S : (𝟙_ C ⟶ W₁ ⊗ W₂) → Prop := fun w =>
    ∑ i, (r i * conj (r i)) * ∑ a, ∑ b,
      daggerInner u (mergeVertex (P i) (unitOnb (B i ⊗ W₂) a) (unitOnb (A i ⊗ W₁) b)) *
        conj (daggerInner w (mergeVertex (P i) (unitOnb (B i ⊗ W₂) a) (unitOnb (A i ⊗ W₁) b))) =
      daggerInner u w
  have hsum : ∀ {ι : Type} (s : Finset ι) (g : ι → (𝟙_ C ⟶ W₁ ⊗ W₂)),
      (∀ i ∈ s, S (g i)) → S (∑ i ∈ s, g i) := by
    intro ι s g hg
    induction s using Finset.induction_on with
    | empty => simp [S, daggerInner, endScalar_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have h1 := hg a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
      simp only [S, daggerInner_add_left, daggerInner_add_right, map_add, mul_add,
        Finset.sum_add_distrib] at h1 h2 ⊢
      rw [h1, h2]
  have hsmul : ∀ (c : ℂ) g, S g → S (c • g) := by
    intro c g hg
    simp only [S, daggerInner_smul_left, daggerInner_smul_right, map_mul] at hg ⊢
    rw [← hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hbase : ∀ i a b,
      S (mergeVertex (P i) (unitOnb (B i ⊗ W₂) a) (unitOnb (A i ⊗ W₁) b)) := by
    intro i a b
    simp only [S]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single a, Finset.sum_eq_single b]
    · have h := daggerInner_mergeVertex P d hd i (unitOnb (B i ⊗ W₂) a) (unitOnb (B i ⊗ W₂) a)
        (unitOnb (A i ⊗ W₁) b) (unitOnb (A i ⊗ W₁) b)
      rw [daggerInner_unitOnb, daggerInner_unitOnb, if_pos rfl, if_pos rfl, one_mul] at h
      rw [hr, mul_left_comm, conj_daggerInner, h, mul_one]
    · intro b' _ hb
      have h := daggerInner_mergeVertex P d hd i (unitOnb (B i ⊗ W₂) a) (unitOnb (B i ⊗ W₂) a)
        (unitOnb (A i ⊗ W₁) b) (unitOnb (A i ⊗ W₁) b')
      rw [daggerInner_unitOnb (A i ⊗ W₁) b b', if_neg hb.symm, mul_zero] at h
      rw [(mul_eq_zero.1 h).resolve_left (by exact_mod_cast hd0 i)]
      simp
    · simp
    · intro a' _ ha
      refine Finset.sum_eq_zero fun b' _ => ?_
      have h := daggerInner_mergeVertex P d hd i (unitOnb (B i ⊗ W₂) a) (unitOnb (B i ⊗ W₂) a')
        (unitOnb (A i ⊗ W₁) b) (unitOnb (A i ⊗ W₁) b')
      rw [daggerInner_unitOnb (B i ⊗ W₂) a a', if_neg ha.symm, zero_mul] at h
      rw [(mul_eq_zero.1 h).resolve_left (by exact_mod_cast hd0 i)]
      simp
    · simp
    · intro j _ hj
      refine mul_eq_zero.2 (Or.inr (Finset.sum_eq_zero fun a' _ =>
        Finset.sum_eq_zero fun b' _ => ?_))
      rw [daggerInner_mergeVertex_of_ne P hne hj.symm]
      simp
    · simp
  obtain ⟨D⟩ := nonempty_isometricDecomposition W₁
  have key : ∀ a : D.J, S (w ≫ (dagger (D.v a) ≫ D.v a) ▷ W₂) := by
    intro a
    obtain ⟨i, ⟨e⟩⟩ := hexh (D.cls a)
    obtain ⟨c, hc, he⟩ := exists_smul_isometry_of_ne_zero (S := B i) (f := e.hom)
      (fun h => id_nonzero (B i) (by rw [← e.hom_inv_id, h, Limits.zero_comp]))
    have he' : dagger (c • e.hom) ≫ (c • e.hom) = 𝟙 (D.cls a).out := by
      have hi : IsIso (c • e.hom) :=
        ⟨c⁻¹ • e.inv, by simp [Linear.smul_comp, Linear.comp_smul, smul_smul, hc],
          by simp [Linear.smul_comp, Linear.comp_smul, smul_smul, hc]⟩
      rw [← IsIso.inv_eq_of_hom_inv_id he, IsIso.inv_hom_id]
    have hdec : dagger (D.v a) ≫ D.v a =
        dagger ((c • e.hom) ≫ D.v a) ≫ ((c • e.hom) ≫ D.v a) := by
      rw [dagger_comp, Category.assoc, ← Category.assoc (dagger (c • e.hom)), he',
        Category.id_comp]
    rw [hdec, ← mergeVertex_cut P i w ((c • e.hom) ≫ D.v a), mergeVertex,
      ← sum_daggerInner_smul_unitOnb (w ≫ dagger ((c • e.hom) ≫ D.v a) ▷ W₂),
      ← sum_daggerInner_smul_unitOnb (dagger (P i).evaluation' ≫ A i ◁ ((c • e.hom) ≫ D.v a))]
    simp only [Preadditive.sum_comp, Linear.smul_comp, bendVertex_sum_smul, sum_whiskerRight,
      MonoidalLinear.smul_whiskerRight, Preadditive.comp_sum, Linear.comp_smul, Finset.smul_sum]
    exact hsum _ _ fun x _ => hsum _ _ fun y _ => hsmul _ _ (hsmul _ _ (hbase i y x))
  have h := hsum Finset.univ (fun a => w ≫ (dagger (D.v a) ≫ D.v a) ▷ W₂) fun a _ => key a
  rw [← Preadditive.comp_sum, ← sum_whiskerRight, D.sum_dagger_comp, id_whiskerRight,
    Category.comp_id] at h
  exact h

end StringNet
