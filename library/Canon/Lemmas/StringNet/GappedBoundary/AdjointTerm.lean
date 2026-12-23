/-
The terms of the Levin-Wen model with boundary are self-adjoint.
-/
import Canon.Lemmas.StringNet.GappedBoundary.AdjointLoop
import Canon.Lemmas.StringNet.GappedBoundary.ColourPositivity
import Canon.Lemmas.StringNet.GappedBoundary.PlaquetteTerm
import Canon.Lemmas.TensorCat.RegularModuleTrace

/-!
# The terms are self-adjoint

* `StringNet.SurfaceLattice.isAdjoint_term`: every term of the model is self-adjoint.
-/

universe v u v₂ u₂

noncomputable section

namespace StringNet.SurfaceLattice

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat TensorCat.GappedBoundary
open DaggerCategory
open PivotalCategoryB (scalarDim)
open scoped ComplexOrder

attribute [local instance] Classical.propDecidable

section Colour

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [IsModuleCategory k C M] [IsSemisimple M] [Fintype (SimpleClass C)] [Fintype (SimpleClass M)]
  {V W E : Type*} {L : SurfaceLattice V W E} [Fintype W] [Fintype E]

/-- Loops of isomorphic colours are equal. -/
theorem plaquetteLoop_congr (p : L.Plaquette) {X Y : C} (h : Nonempty (X ≅ Y)) :
    L.plaquetteLoop k C M p X = L.plaquetteLoop k C M p Y := by
  rw [plaquetteLoop_eq_onePlaquette, plaquetteLoop_eq_onePlaquette]
  refine colourOperator_congr (L.trivialOutside_onePlaquette p X (fun _ => id) fun _ => id)
    (L.trivialOutside_onePlaquette p Y (fun _ => id) fun _ => id) fun q => ?_
  by_cases hq : q = p
  · simp only [onePlaquette, if_pos hq]
    exact h
  · simp only [onePlaquette, if_neg hq]
    exact ⟨Iso.refl _⟩

end Colour

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {M : Type u₂} [Category.{v₂} M]
  [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M]
  [IsCStarModuleCategory C M] {V W E : Type*} (L : SurfaceLattice V W E)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The term of a bulk vertex is self-adjoint. -/
theorem isAdjoint_vertexTerm (v : V) :
    (L.spaceInner (C := C) (M := M)).IsAdjoint (L.vertexTerm ℂ C M v) (L.vertexTerm ℂ C M v) := by
  have := L.finite_edge
  have := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := (IsUnitaryModuleCategory.isLocallyFinite_and_finite C M).2
  let _ := Fintype.ofFinite (SimpleClass C)
  let _ := Fintype.ofFinite (SimpleClass M)
  let _ := Fintype.ofFinite E
  rw [vertexTerm, finsum_eq_sum_of_fintype]
  refine .sum _ fun l _ => L.isAdjoint_siteMap (fun e => isAdjoint_relabel _ _)
    (fun _ => .one) (fun v' => ?_) fun _ => .one
  rcases eq_or_ne v' v with rfl | h
  · rw [Function.update_self]
    exact .single_proj (f := LinearMap.id) (g := LinearMap.id) fun _ _ => rfl
  · rw [Function.update_of_ne h]
    exact .one

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The term of a boundary vertex is self-adjoint. -/
theorem isAdjoint_boundaryVertexTerm (w : W) :
    (L.spaceInner (C := C) (M := M)).IsAdjoint (L.boundaryVertexTerm ℂ C M w)
      (L.boundaryVertexTerm ℂ C M w) := by
  have := L.finite_edge
  have := L.finite_boundaryVertex
  have := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := (IsUnitaryModuleCategory.isLocallyFinite_and_finite C M).2
  let _ := Fintype.ofFinite (SimpleClass C)
  let _ := Fintype.ofFinite (SimpleClass M)
  let _ := Fintype.ofFinite ((E → SimpleClass C) × (W → SimpleClass M))
  rw [boundaryVertexTerm, finsum_eq_sum_of_fintype]
  refine .sum _ fun l _ => L.isAdjoint_siteMap (fun e => isAdjoint_relabel _ _)
    (fun w' => isAdjoint_relabel _ _) (fun _ => .one) fun w' => ?_
  rcases eq_or_ne w' w with rfl | h
  · rw [Function.update_self]
    exact .single_proj (f := LinearMap.id) (g := LinearMap.id) fun _ _ => rfl
  · rw [Function.update_of_ne h]
    exact .one

variable [IsSpherical C] [IsSemisimple M] [Finite (SimpleClass M)]
  (hdim : ∀ X : C, Simple X → ∃ r : ℝ, 0 < r ∧ PivotalCategoryB.dim X = (r : ℂ) • 𝟙 (𝟙_ C))
  {Θ : ModuleTrace ℂ C M} (hΘ : ∃ r : ℝ, 0 < r ∧
    ∀ i : SimpleClass M, Θ.tr i.out (𝟙 i.out) = ((r * boundaryDim C i.out : ℝ) : ℂ))

include hΘ hdim in
/-- **The term of a plaquette is self-adjoint.** -/
theorem isAdjoint_plaquetteTerm (p : L.Plaquette) :
    (L.spaceInner (C := C) (M := M)).IsAdjoint (L.plaquetteTerm ℂ C M p)
      (L.plaquetteTerm ℂ C M p) := by
  have := L.finite_edge
  have := L.finite_boundaryVertex
  have := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  let _ := Fintype.ofFinite (SimpleClass M)
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite W
  have hpos := scalarDim_pos_of_dim_eq hdim
  have hreal : ∀ i : SimpleClass C, starRingEnd ℂ (scalarDim ℂ i.out) = scalarDim ℂ i.out :=
    fun i => Complex.conj_eq_iff_im.2 (Complex.pos_iff.1 (hpos i)).2.symm
  have hΛ : ∀ i : SimpleClass C,
      (regularModuleTrace ℂ C).tr i.out (𝟙 i.out) = (‖scalarDim ℂ i.out‖ : ℂ) := fun i => by
    rw [regularModuleTrace_id, Complex.norm_of_nonneg' (hpos i).le]
  have hsum : ∑ i : SimpleClass C, scalarDim ℂ i.out • L.plaquetteLoop ℂ C M p i.out =
      ∑ i : SimpleClass C, starRingEnd ℂ (scalarDim ℂ i.out) •
        L.plaquetteLoop ℂ C M p ((i.out)ᘁ : C) := by
    refine Fintype.sum_equiv (SimpleClass.dual_involutive ℂ).toPerm _ _ fun i => ?_
    obtain ⟨q⟩ := SimpleClass.nonempty_exactPairing_out_dual ℂ (SimpleClass.dual ℂ i)
    rw [SimpleClass.dual_dual] at q
    have e : i.out ≅ ((SimpleClass.dual ℂ i).outᘁ : C) := rightDualIso q inferInstance
    change _ = starRingEnd ℂ (scalarDim ℂ (SimpleClass.dual ℂ i).out) •
      L.plaquetteLoop ℂ C M p (((SimpleClass.dual ℂ i).out)ᘁ : C)
    rw [hreal, plaquetteLoop_congr p ⟨e⟩, PivotalCategoryB.scalarDim_eq_of_iso ℂ e,
      PivotalCategoryB.scalarDim_rightDual_of_isSpherical ℂ IsFusion.unit_end]
  have hsq : starRingEnd ℂ (∑ i : SimpleClass C, scalarDim ℂ i.out ^ 2)⁻¹ =
      (∑ i : SimpleClass C, scalarDim ℂ i.out ^ 2)⁻¹ := by
    simp only [map_inv₀, map_sum, map_pow, hreal]
  rw [plaquetteTerm, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  conv_rhs => rw [hsum, ← hsq]
  refine .smul (.sum _ fun i _ => .smul ?_ _) _
  obtain ⟨r, hr₀, hs⟩ := hdim i.out i.simple_out
  obtain ⟨μ, hμ₀, hμ, hμ'⟩ := exists_dagger_pivotalCoevaluation i.out hr₀.ne' hs
  exact isAdjoint_plaquetteLoop p i.out hΛ hΘ hμ₀ (isRightTrace_regularModuleTrace ℂ C) hμ hμ'

include hΘ hdim in
/-- **Every term of the model is self-adjoint.** -/
theorem isAdjoint_term (i : V ⊕ W ⊕ L.Plaquette) :
    (L.spaceInner (C := C) (M := M)).IsAdjoint (L.term ℂ C M i) (L.term ℂ C M i) := by
  rcases i with v | w | p
  exacts [L.isAdjoint_vertexTerm v, L.isAdjoint_boundaryVertexTerm w,
    L.isAdjoint_plaquetteTerm hdim hΘ p]

end StringNet.SurfaceLattice
