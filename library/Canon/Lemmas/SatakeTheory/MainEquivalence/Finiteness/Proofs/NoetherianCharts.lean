import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.ProductModules
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.RowFiniteness
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.SpectrumFunctions

/-!
# Sheaves with finitely generated sections on charts

Let `S` be an affine scheme with noetherian functions and `Y` a quasi-smooth stack.  A sheaf on
`S × Y` whose sections on the chart of a smooth point are finitely generated over the functions and
have degree zero is noetherian there.

* `SatakeTheory.noetherianSheaves_of_generators`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Simplicial Opposite SSet
  MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  CategoryTheory.Triangulated.CompactThick
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory

open CoarseFunctor LanglandsTheory MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours linearColours
  linear_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {S Y : Prestack k}
  {R : Type u} [CommRing R] [Algebra k R] [IsNoetherianRing R]

/-- **Noetherian sheaves on charts** from finitely many generating sections. -/
theorem noetherianSheaves_of_generators (hY : IsQuasiSmoothStack Y) {x : S.points _⦋0⦌}
    (hx : IsStronglyInitial x) (hR : S.proj.app _ x =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ (CommAlgCat.of k R)))
    {y : Y.points _⦋0⦌} (hy : IsSmoothPoint Y y)
    {E : StableHomotopy (isStableCategory_qcoh (prod S Y))} {p : ℕ}
    {s : Fin p → (unitObject (prod S (pointSlice Y y)) ⟶
      (hoPull (prod.map (𝟙 S) (pointSlice.toBase Y y))).obj E)}
    (hs : ∀ t, ∃ f : Fin p → End (unitObject (prod S (pointSlice Y y))), t = ∑ l, f l ≫ s l)
    (h₀ : ∀ n : ℤ, n ≠ 0 → Subsingleton ((unitObject (prod S (pointSlice Y y)))⟦n⟧ ⟶
      (hoPull (prod.map (𝟙 S) (pointSlice.toBase Y y))).obj E)) :
    noetherianSheaves hm (prod S (pointSlice Y y))
        ((pullbackColourMap hm (prod.map (𝟙 S) (pointSlice.toBase Y y))).obj
          ((toColours hm _).obj E)) ∧
      ∃ l : ℤ, ∀ m < l, ∀ f : (𝟙_ (ColoursQCoh hm (prod S (pointSlice Y y))))⟦m⟧ ⟶
        (pullbackColourMap hm (prod.map (𝟙 S) (pointSlice.toBase Y y))).obj
          ((toColours hm _).obj E), f = 0 := by
  let U := prod S (pointSlice Y y)
  let T := toColours hm U
  let : T.CommShift ℤ := (chosenColours hm U).commShift
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hm U
  let j := (toColoursPull hm (prod.map (𝟙 S) (pointSlice.toBase Y y))).app E
  have h (n : ℤ) (hn : n ≠ 0) : Subsingleton ((𝟙_ (ColoursQCoh hm U))⟦n⟧ ⟶
      (pullbackColourMap hm (prod.map (𝟙 S) (pointSlice.toBase Y y))).obj
        ((toColours hm _).obj E)) :=
    @Equiv.subsingleton _ _ (((Functor.FullyFaithful.ofFullyFaithful T).homEquiv.trans
      (((T.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso e).homCongr j)).symm) (h₀ n hn)
  refine ⟨fun m => ?_, 0, fun m hm' f => @Subsingleton.elim _ (h m hm'.ne) _ _⟩
  by_cases hm0 : m = 0
  · subst hm0
    obtain ⟨φ⟩ := nonempty_functions hx hR
    obtain ⟨z, hz, -⟩ := Tori.exists_dgPoint_of_isStronglyInitial hx hR
    obtain ⟨c, hc, -⟩ := exists_dgPoint_smoothSlice hy
    obtain ⟨B, β, hB, hβ, hfin⟩ := exists_functions_pointSlice hm hY hy
    have hρ : Function.Surjective (unitFunctions hm φ.toAlgHom) :=
      (colourFunction hm S).surjective.comp φ.surjective
    have := noetherianSheaves_unit_prod hz (fun n hn => subsingleton_unit_shift hx hR hn) hρ hc hβ
      hfin 0
    have : IsNoetherian (End (𝟙_ (ColoursQCoh hm U)))ᵐᵒᵖ
        (𝟙_ (ColoursQCoh hm U) ⟶ 𝟙_ (ColoursQCoh hm U)) :=
      isNoetherian_hom_of_full (𝟭 _) (Iso.refl _) ((shiftFunctorZero _ ℤ).app _)
    let A := (End (𝟙_ (ColoursQCoh hm U)))ᵐᵒᵖ
    let ψ : (𝟙_ (ColoursQCoh hm U) ⟶ 𝟙_ (ColoursQCoh hm U)) →ₗ[A] A :=
      { toFun := fun g => .op g, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have : IsNoetherianRing A :=
      isNoetherian_of_surjective ψ (LinearMap.range_eq_top.2 fun g => ⟨g.unop, rfl⟩)
    have : Module.Finite (End (unitObject U))ᵐᵒᵖ
        (unitObject U ⟶ (hoPull (prod.map (𝟙 S) (pointSlice.toBase Y y))).obj E) :=
      Module.Finite.of_surjective (Fintype.linearCombination (End (unitObject U))ᵐᵒᵖ s) fun t =>
        have ⟨g, hg⟩ := hs t
        ⟨fun l => .op (g l), hg.symm⟩
    have := finite_hom_of_full T e (j ≪≫ (shiftFunctorZero _ ℤ).symm.app _)
    infer_instance
  · have : Subsingleton (𝟙_ (ColoursQCoh hm U) ⟶ ((pullbackColourMap hm (prod.map (𝟙 S)
        (pointSlice.toBase Y y))).obj ((toColours hm _).obj E))⟦m⟧) :=
      @Equiv.subsingleton _ _ ((shiftEquiv' (ColoursQCoh hm U) (-m) m
        (neg_add_cancel m)).toAdjunction.homEquiv _ _).symm (h (-m) (neg_ne_zero.2 hm0))
    exact isNoetherian_of_finite _ _

end SatakeTheory

end
