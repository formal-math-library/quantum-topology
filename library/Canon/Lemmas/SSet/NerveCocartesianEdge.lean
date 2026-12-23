import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.SSet.HornStdSimplex

/-!
# CoCartesian edges of nerves, in every universe

For a functor `P : E ⥤ B` of small categories and a morphism `f` of `E` that is coCartesian over
`B` in the sense of ordinary category theory, the edge of `f` in the nerve of `E`, lifted to any
universe, is coCartesian for the map induced by `P`
(`SSet.isCocartesianEdge_uliftFunctor_nerveMap`); isomorphisms are such morphisms
(`SSet.isCocartesianEdge_uliftFunctor_nerveMap_of_isIso`).

In a product `Δ[1] ⊗ X`, an edge whose first component is the edge `0 → 1` is not coCartesian for
the projection to `X` followed by any map (`SSet.not_isCocartesianEdge_snd_comp`).
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits Finset

namespace SSet

attribute [local instance] uliftCategory

section ULiftNerve

variable {E B : Type} [Category.{0} E] [Category.{0} B]

/-- The nerve of `ULift E`, mapped to the lift of the nerve of `E`. -/
def nerveULiftHom (E : Type) [Category.{0} E] :
    nerve (ULift.{u} E) ⟶ uliftFunctor.{u}.obj (nerve E) where
  app _ := TypeCat.ofHom fun s => ULift.up (s ⋙ ULift.downFunctor)
  naturality _ _ _ := rfl

/-- The lift of the nerve of `E`, mapped to the nerve of `ULift E`. -/
def nerveULiftInv (E : Type) [Category.{0} E] :
    uliftFunctor.{u}.obj (nerve E) ⟶ nerve (ULift.{u} E) where
  app _ := TypeCat.ofHom fun s => s.down ⋙ ULift.upFunctor
  naturality _ _ _ := rfl

/-- The map `nerveULiftInv E` followed by `nerveULiftHom E` is the identity of the lift of the nerve
of `E`. -/
theorem nerveULiftInv_hom (E : Type) [Category.{0} E] :
    nerveULiftInv.{u} E ≫ nerveULiftHom E = 𝟙 _ := rfl

/-- For a functor `P : E ⥤ B`, the map `nerveULiftInv E` followed by the map of nerves of the lifted
functor `ULift E ⥤ ULift B` is the lift of the map of nerves of `P` followed by `nerveULiftInv B`.
-/
theorem nerveULiftInv_nerveMap (P : E ⥤ B) :
    nerveULiftInv.{u} E ≫ nerveMap (ULift.downFunctor ⋙ P ⋙ ULift.upFunctor) =
      uliftFunctor.{u}.map (nerveMap P) ≫ nerveULiftInv B := rfl

/-- For a functor `P : E ⥤ B`, the map of nerves of the lifted functor `ULift E ⥤ ULift B` followed
by `nerveULiftHom B` is `nerveULiftHom E` followed by the lift of the map of nerves of `P`. -/
theorem nerveMap_nerveULiftHom (P : E ⥤ B) :
    nerveMap (ULift.downFunctor ⋙ P ⋙ ULift.upFunctor) ≫ nerveULiftHom.{u} B =
      nerveULiftHom E ≫ uliftFunctor.{u}.map (nerveMap P) := rfl

/-- The edge of a morphism `f` of `E` that is coCartesian over `B`, in the sense of ordinary
category theory, is a coCartesian edge of the nerve of `E`, lifted to any universe, for the map
induced by `P : E ⥤ B`. -/
theorem isCocartesianEdge_uliftFunctor_nerveMap (P : E ⥤ B) {x y : E} (f : x ⟶ y)
    (hf : ∀ ⦃z : E⦄ (g : x ⟶ z) (w : P.obj y ⟶ P.obj z), P.map f ≫ w = P.map g →
      ∃! h : y ⟶ z, P.map h = w ∧ f ≫ h = g) :
    IsCocartesianEdge (uliftFunctor.{u}.map (nerveMap P))
      (ULift.up (ComposableArrows.mk₁ f)) := by
  intro n σ τ hσ sq
  obtain ⟨l, hl₁, hl₂⟩ := InfinityCat.exists_lift_horn_zero_of_isCoCartesian
    (ULift.downFunctor ⋙ P ⋙ ULift.upFunctor) (x := ULift.up.{u} x) (y := ULift.up.{u} y) f
    (fun z g w hw => hf (z := z.down) g w hw) n (σ ≫ nerveULiftInv E) (τ ≫ nerveULiftInv B)
    (by rw [Category.assoc, nerveULiftInv_nerveMap, ← Category.assoc, sq.w, Category.assoc]) _
    (by
      change (nerveULiftInv E).app _ (σ.app _ _) = _
      rw [hσ]
      exact ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)))
  refine ⟨⟨⟨l ≫ nerveULiftHom E, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, hl₁, Category.assoc, nerveULiftInv_hom, Category.comp_id]
  · rw [Category.assoc, ← nerveMap_nerveULiftHom, ← Category.assoc, hl₂, Category.assoc,
      nerveULiftInv_hom, Category.comp_id]

/-- The edge of an isomorphism of `E` is coCartesian for the map induced on nerves by any
functor `P : E ⥤ B`. -/
theorem isCocartesianEdge_uliftFunctor_nerveMap_of_isIso (P : E ⥤ B) {x y : E} (f : x ⟶ y)
    [IsIso f] :
    IsCocartesianEdge (uliftFunctor.{u}.map (nerveMap P))
      (ULift.up (ComposableArrows.mk₁ f)) :=
  isCocartesianEdge_uliftFunctor_nerveMap P f fun z g w hw => by
    refine ⟨inv f ≫ g, ⟨?_, IsIso.hom_inv_id_assoc f g⟩, fun h hh => ?_⟩
    · rw [P.map_comp, ← hw, ← Category.assoc, ← P.map_comp, IsIso.inv_hom_id, P.map_id,
        Category.id_comp]
    · rw [← hh.2, IsIso.inv_hom_id_assoc]

end ULiftNerve

section Product

open HornStdSimplex

/-- In `Δ[1] ⊗ X`, the edge `(0 → 1, a)` with `a` any edge of `X` is not coCartesian for the
projection to `X` followed by any map `r`: the horn with edges `(0 → 1, a)` and `(0 → 0, a)`
lies over a degenerate simplex of `X` and has no filler, since `hornTwoZeroOne` has none. -/
theorem not_isCocartesianEdge_snd_comp {X S : SSet.{u}} (r : X ⟶ S) (a : Δ[1] ⟶ X) :
    ¬ IsCocartesianEdge (snd (Δ[1] : SSet.{u}) X ≫ r) (yonedaEquiv (lift (𝟙 Δ[1]) a)) := by
  intro hc
  have he : horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide) = yonedaEquiv horn₂₀.ι₀₁ :=
    Subtype.ext (stdSimplex.ext _ _ (by decide))
  have h01 : horn₂₀.ι₀₁.{u} ≫ Λ[2, 0].ι ≫ stdSimplex.map (SimplexCategory.σ 1) = 𝟙 _ := by
    rw [horn.ι_ι_assoc, CosimplicialObject.δ]
    erw [← Functor.map_comp]
    rw [← stdSimplex.map_id]
    congr 1
    ext i : 3
    fin_cases i <;> rfl
  have sq : CommSq (lift hornTwoZeroOne (Λ[2, 0].ι ≫ stdSimplex.map (SimplexCategory.σ 1) ≫ a))
      Λ[2, 0].ι (snd (Δ[1] : SSet.{u}) X ≫ r) (stdSimplex.map (SimplexCategory.σ 1) ≫ a ≫ r) :=
    ⟨by rw [lift_snd_assoc, Category.assoc, Category.assoc]⟩
  obtain ⟨⟨l, hl, -⟩⟩ := hc 0 _ _
    (by rw [he, ← yonedaEquiv_comp, comp_lift, hornTwoZeroOne, horn₂₀.isPushout.inl_desc,
      ← Category.assoc, ← Category.assoc, Category.assoc horn₂₀.ι₀₁, h01, Category.id_comp]) sq
  exact not_exists_fill_hornTwoZeroOne ⟨l ≫ fst _ _, by rw [← Category.assoc, hl, lift_fst]⟩

end Product

end SSet
