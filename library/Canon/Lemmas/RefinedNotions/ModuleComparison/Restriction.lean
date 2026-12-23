import Canon.Lemmas.InfinityCat.CartesianSquareReplace
import Canon.Lemmas.InfinityCat.Segal.FamilySegal

/-!
# Restriction of a family to one of its members

## Main definitions and results

* `RefinedNotions.IsFibreRestriction`: a map from a family to a member with Cartesian edges to the
  identity.
* `RefinedNotions.IsFibreRestriction.isInvertibleEdge_app`: it inverts Cartesian edges.
* `RefinedNotions.IsFibreRestriction.isCoCartesianEdge_app`: it keeps coCartesian edges of the member.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace RefinedNotions

variable {X S : SSet.{u}}

/-- A map `R` from a family of symmetric monoidal infinity-categories to its member at `s₀`, with a
transformation `ρ` from `R` to the identity whose edges are Cartesian and keep the positions: a
restriction of scalars. -/
structure IsFibreRestriction (p : X ⟶ S ⊗ NFin.{u}) (s₀ : S _⦋0⦌)
    (R : X ⟶ (fibre (p ≫ fst S NFin.{u}) s₀ : SSet.{u})) (ρ : X ⊗ Δ[1] ⟶ X) : Prop where
  start : ι₀ ≫ ρ = R ≫ (fibre (p ≫ fst S NFin.{u}) s₀).ι
  target : ι₁ ≫ ρ = 𝟙 X
  comp_snd : ρ ≫ p ≫ snd S NFin.{u} = fst X Δ[1] ≫ p ≫ snd S NFin.{u}
  isCartesianEdge x : SSet.IsCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ ρ))

namespace IsFibreRestriction

variable {p : X ⟶ S ⊗ NFin.{u}} {s₀ : S _⦋0⦌} {R : X ⟶ (fibre (p ≫ fst S NFin.{u}) s₀ : SSet.{u})}
  {ρ : X ⊗ Δ[1] ⟶ X} (h : IsFibreRestriction p s₀ R ρ)
include h

theorem comp_proj : R ≫ familyFibreProj p s₀ = p ≫ snd S NFin.{u} := by
  rw [familyFibreProj, ← Category.assoc, ← h.start, Category.assoc, h.comp_snd, ι₀_fst_assoc]

variable [Quasicategory S]

/-- **Restriction inverts Cartesian edges** that keep the positions. -/
theorem isInvertibleEdge_app (hp : InnerFibration p) {x y : X _⦋0⦌} (e : Edge x y)
    (he : SSet.IsCartesianEdge p e.edge) {n : NFin.{u} _⦋0⦌}
    (hn : (p.app _ e.edge).2 = NFin.{u}.σ 0 n) : IsInvertibleEdge (e.map R) := by
  have := quasicategory_tensor_NFin S
  have sq := isPullback_familyFibre p s₀
  have : InnerFibration (familyFibreProj p s₀) := ⟨MorphismProperty.of_isPullback sq hp.mem⟩
  refine IsCartesianEdge.isInvertibleEdge_of_degenerate this _ (IsCartesianEdge.of_isPullback sq ?_)
    (s := n) ?_
  · have := isCartesianEdge_app_start hp ρ e.edge (by rwa [h.target]) h.isCartesianEdge
    rwa [h.start] at this
  · exact (congrArg (fun φ => φ.app _ e.edge) h.comp_proj).trans hn

omit [Quasicategory S] in
/-- The edges of `ρ` keep the positions. -/
theorem app_component_snd (x : X _⦋0⦌) :
    (p.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ ρ))).2 =
      NFin.{u}.σ 0 (p.app _ x).2 := by
  refine (SSet.yonedaEquiv_comp (lift (SSet.const x) (𝟙 Δ[1]) ≫ ρ) (p ≫ snd _ _)).symm.trans ?_
  rw [Category.assoc, h.comp_snd, lift_fst_assoc, const_comp]
  exact yonedaEquiv_const_one _

omit [Quasicategory S] in
/-- The edges of `ρ` over the member at `s₀` lie over degenerate edges. -/
theorem app_component (hs₀ : ∀ f : S _⦋1⦌, S.δ 1 f = s₀ → S.δ 0 f = s₀ → f = S.σ 0 s₀) {x : X _⦋0⦌}
    (hx : (p.app _ x).1 = s₀) : p.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ ρ)) =
      (S ⊗ NFin.{u}).σ 0 (p.app _ x) := by
  let a : X _⦋1⦌ := SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ ρ)
  have h₁ : S.δ 1 (p.app _ a).1 = s₀ := (congrArg Prod.fst (δ_naturality_apply p 1 a)).symm.trans
    ((congrArg (fun y => (p.app _ y).1) ((δ_one_component ρ x).trans
      (congrArg (fun φ => φ.app _ x) h.start))).trans
        ((vertex_mem_fibre_iff _ _ _).1 (R.app _ x).2))
  have h₀ : S.δ 0 (p.app _ a).1 = s₀ := (congrArg Prod.fst (δ_naturality_apply p 0 a)).symm.trans
    ((congrArg (fun y => (p.app _ y).1) ((δ_zero_component ρ x).trans
      (congrArg (fun φ => φ.app _ x) h.target))).trans hx)
  exact congrArg₂ Prod.mk ((hs₀ _ h₁ h₀).trans (congrArg (S.σ 0) hx.symm)) (h.app_component_snd x)

/-- **Restriction keeps the coCartesian edges** of the member at `s₀`. -/
theorem isCoCartesianEdge_app (hp : InnerFibration p)
    (hs₀ : ∀ f : S _⦋1⦌, S.δ 1 f = s₀ → S.δ 0 f = s₀ → f = S.σ 0 s₀) {e : X _⦋1⦌}
    (he : IsCoCartesianEdge p e) (hes : (p.app _ e).1 = S.σ 0 s₀) :
    IsCoCartesianEdge (familyFibreProj p s₀) (R.app _ e) := by
  have := quasicategory_tensor_NFin S
  have := hp
  have : Quasicategory X := quasicategory_of_innerFibration p
  let F := fibre (p ≫ fst S NFin.{u}) s₀
  have key : AreNaturallyEquivalent (F.ι ≫ R ≫ F.ι) F.ι := by
    refine ⟨F.ι ▷ Δ[1] ≫ ρ, by rw [ι₀_comp_assoc, h.start], by rw [ι₁_comp_assoc, h.target,
      Category.comp_id], fun x => ?_⟩
    rw [lift_whiskerRight_assoc, const_comp]
    exact IsCartesianEdge.isInvertibleEdge_of_degenerate hp _ (h.isCartesianEdge _)
      (h.app_component hs₀ ((vertex_mem_fibre_iff _ _ _).1 x.2))
  exact IsCoCartesianEdge.of_isPullback (isPullback_familyFibre p s₀)
    (IsCoCartesianEdge.of_areNaturallyEquivalent hp key.symm
      (e := (⟨e, mem_fibre_of_app_eq (SimplexCategory.σ 0) hes⟩ : (F : SSet.{u}) _⦋1⦌)) he)

end IsFibreRestriction

end RefinedNotions
