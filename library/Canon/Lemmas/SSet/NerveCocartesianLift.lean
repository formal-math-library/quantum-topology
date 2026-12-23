import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# A necessary condition for coCartesian edges of nerves

For a functor `P : D ⥤ E` of small categories and a morphism `a : x ⟶ y` of `D` whose edge in
the nerve of `D` is coCartesian for the map of nerves induced by `P`, every morphism
`g : x ⟶ z` over a composite `P a ≫ β` factors as `a ≫ h` with `P h = β`
(`SSet.exists_lift_of_isCocartesianEdge_nerveMap`): the left horn `Λ[2, 0]` spanned by `a` and
`g` has a filler over the triangle `(P a, β)`. The same holds for the nerves lifted to the same
universe (`SSet.exists_lift_of_isCocartesianEdge_uliftFunctor_nerveMap`). So an edge without such
factorisations is not coCartesian.
-/

open CategoryTheory Simplicial Opposite Limits

namespace SSet

variable {D E : Type} [Category.{0} D] [Category.{0} E]

/-- If the edge of a morphism `a : x ⟶ y` is coCartesian for the map of nerves induced by a
functor `P`, then every morphism `g : x ⟶ z` whose image factors as `P a ≫ β` factors as
`a ≫ h` with `P h = β`: the left horn `Λ[2, 0]` with the edges `a` and `g` has a filler over
the triangle `(P a, β)`. -/
theorem exists_lift_of_isCocartesianEdge_nerveMap (P : D ⥤ E) {x y z : D} (a : x ⟶ y)
    (hc : IsCocartesianEdge (nerveMap P) (ComposableArrows.mk₁ a : (nerve D) _⦋1⦌))
    (g : x ⟶ z) (β : P.obj y ⟶ P.obj z) (hβ : P.map a ≫ β = P.map g) :
    ∃ h : y ⟶ z, a ≫ h = g ∧ P.map h = β := by
  let ea : Δ[1] ⟶ nerve D := yonedaEquiv.symm (ComposableArrows.mk₁ a)
  let eg : Δ[1] ⟶ nerve D := yonedaEquiv.symm (ComposableArrows.mk₁ g)
  have hcompat : stdSimplex.δ (1 : Fin 2) ≫ ea = stdSimplex.δ (1 : Fin 2) ≫ eg :=
    (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      ((congrArg yonedaEquiv.symm (ComposableArrows.ext₀
        (F := (nerve D).δ 1 (ComposableArrows.mk₁ a))
        (G := (nerve D).δ 1 (ComposableArrows.mk₁ g)) rfl)).trans
        (stdSimplex.δ_comp_yonedaEquiv_symm _ _).symm)
  let σ : (Λ[2, 0] : SSet.{0}) ⟶ nerve D := horn₂₀.isPushout.desc ea eg hcompat
  let τ : Δ[2] ⟶ nerve E := yonedaEquiv.symm (ComposableArrows.mk₂ (P.map a) β)
  have he : horn.edge.{0} 2 0 0 1 (Fin.zero_le _) (by decide) = yonedaEquiv horn₂₀.ι₀₁ :=
    Subtype.ext (stdSimplex.ext _ _ (by decide))
  have hedge : σ.app _ (horn.edge 2 0 0 1 (Fin.zero_le _) (by decide)) =
      ComposableArrows.mk₁ a := by
    rw [he, ← yonedaEquiv_comp, horn₂₀.isPushout.inl_desc]
    exact Equiv.apply_symm_apply _ _
  have sq : CommSq σ Λ[2, 0].ι (nerveMap P) τ := ⟨by
    refine horn₂₀.isPushout.hom_ext ?_ ?_
    · rw [horn₂₀.isPushout.inl_desc_assoc, horn.ι_ι_assoc]
      erw [stdSimplex.δ_comp_yonedaEquiv_symm, yonedaEquiv_symm_comp]
      rw [nerve.δ₂_mk₂_eq]
      exact congrArg yonedaEquiv.symm (nerveMap_app_mk₁ P a)
    · rw [horn₂₀.isPushout.inr_desc_assoc, horn.ι_ι_assoc]
      erw [stdSimplex.δ_comp_yonedaEquiv_symm, yonedaEquiv_symm_comp]
      rw [nerve.δ₁_mk₂_eq, hβ]
      exact congrArg yonedaEquiv.symm (nerveMap_app_mk₁ P g)⟩
  obtain ⟨⟨l, hl, hr⟩⟩ := hc 0 σ τ hedge sq
  obtain ⟨s, rfl⟩ := yonedaEquiv.symm.surjective l
  obtain ⟨X₀, X₁, X₂, s₀, s₁, rfl⟩ := ComposableArrows.mk₂_surjective s
  have h1 : ComposableArrows.mk₁ s₀ = ComposableArrows.mk₁ a := by
    have := congrArg (fun φ => horn₂₀.ι₀₁ ≫ φ) hl
    simp only [horn.ι_ι_assoc, σ, horn₂₀.isPushout.inl_desc] at this
    erw [stdSimplex.δ_comp_yonedaEquiv_symm] at this
    rw [nerve.δ₂_mk₂_eq] at this
    exact yonedaEquiv.symm.injective this
  have h2 : ComposableArrows.mk₁ (s₀ ≫ s₁) = ComposableArrows.mk₁ g := by
    have := congrArg (fun φ => horn₂₀.ι₀₂ ≫ φ) hl
    simp only [horn.ι_ι_assoc, σ, horn₂₀.isPushout.inr_desc] at this
    erw [stdSimplex.δ_comp_yonedaEquiv_symm] at this
    rw [nerve.δ₁_mk₂_eq] at this
    exact yonedaEquiv.symm.injective this
  have h3 : Arrow.mk (P.map s₁) = Arrow.mk β := by
    erw [yonedaEquiv_symm_comp] at hr
    exact congrArg (fun F : ComposableArrows E 2 => Arrow.mk (F.map' 1 2))
      (yonedaEquiv.symm.injective hr)
  have h1' : Arrow.mk s₀ = Arrow.mk a :=
    congrArg (fun F : ComposableArrows D 1 => Arrow.mk F.hom) h1
  have h2' : Arrow.mk (s₀ ≫ s₁) = Arrow.mk g :=
    congrArg (fun F : ComposableArrows D 1 => Arrow.mk F.hom) h2
  obtain ⟨rfl, rfl, h1''⟩ := (Arrow.mk_eq_mk_iff _ _).1 h1'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h1''
  subst h1''
  obtain ⟨hu, rfl, h2''⟩ := (Arrow.mk_eq_mk_iff _ _).1 h2'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h2''
  exact ⟨s₁, h2'', (Arrow.mk_inj _ _).1 h3⟩

/-- The map from a simplicial set to its lift to the same universe. -/
def uliftUp (X : SSet.{0}) : X ⟶ uliftFunctor.{0}.obj X where
  app _ := TypeCat.ofHom ULift.up

/-- The map from the lift of a simplicial set to the same universe back to it. -/
def uliftDown (X : SSet.{0}) : uliftFunctor.{0}.obj X ⟶ X where
  app _ := TypeCat.ofHom ULift.down

/-- An edge whose lift is coCartesian for the lifted map is coCartesian. -/
theorem isCocartesianEdge_of_uliftFunctor_map {X Y : SSet.{0}} (p : X ⟶ Y) (e : X _⦋1⦌)
    (h : IsCocartesianEdge (uliftFunctor.{0}.map p) (ULift.up e)) : IsCocartesianEdge p e := by
  intro n σ τ he sq
  have w : (σ ≫ uliftUp X) ≫ uliftFunctor.{0}.map p = Λ[n + 2, 0].ι ≫ τ ≫ uliftUp Y := by
    rw [← Category.assoc, ← sq.w]
    rfl
  obtain ⟨⟨l⟩⟩ := h n (σ ≫ uliftUp X) (τ ≫ uliftUp Y) (congrArg ULift.up he) ⟨w⟩
  refine CommSq.HasLift.mk' (CommSq.LiftStruct.mk (l.l ≫ uliftDown X) ?_ ?_)
  · rw [← Category.assoc, l.fac_left]
    rfl
  · have h1 : (l.l ≫ uliftDown X) ≫ p = (l.l ≫ uliftFunctor.{0}.map p) ≫ uliftDown Y := rfl
    rw [h1, l.fac_right]
    rfl

/-- The version of `exists_lift_of_isCocartesianEdge_nerveMap` for the nerves lifted to the same
universe. -/
theorem exists_lift_of_isCocartesianEdge_uliftFunctor_nerveMap (P : D ⥤ E) {x y z : D}
    (a : x ⟶ y)
    (hc : IsCocartesianEdge (uliftFunctor.{0}.map (nerveMap P))
      (ULift.up (ComposableArrows.mk₁ a)))
    (g : x ⟶ z) (β : P.obj y ⟶ P.obj z) (hβ : P.map a ≫ β = P.map g) :
    ∃ h : y ⟶ z, a ≫ h = g ∧ P.map h = β :=
  exists_lift_of_isCocartesianEdge_nerveMap P a
    (isCocartesianEdge_of_uliftFunctor_map _ _ hc) g β hβ

end SSet
