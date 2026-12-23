import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentQuasiSmooth
import Canon.Lemmas.CategoryTheory.Triangulated.NoetherianObjects
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.FiniteHomology

/-!
# Coherence from maps to coproducts

A sheaf on a quasi-smooth stack that is bounded below has coherent values at smooth points as soon
as all maps from it to sheaves in high cohomological degrees are zero, and all maps to coproducts
with one bound factor through finitely many summands.

## Main results

* `SatakeTheory.factorsSumsIn_pullback`: these conditions on charts.
* `SatakeTheory.isCoherent_valueTuple`
-/

universe u w

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Simplicial Opposite SSet
  MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  CategoryTheory.Triangulated.CompactThick
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory

open CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  isTriangulatedColours hasCoproductsColours

/-- A functor whose right adjoint preserves coproducts and takes one class of objects to another
takes objects that are compact for the second class to such objects for the first. -/
theorem factorsSumsIn_obj {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    [HasCoproducts.{w} C] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [R.Additive]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R] {B : ObjectProperty C}
    [B.IsClosedUnderIsomorphisms] {X : C} (hX : factorsSumsIn.{w} B X) :
    factorsSumsIn.{w} (fun N => B (R.obj N)) (L.obj X) := fun J Y _ hY f => by
  obtain ⟨s, hs⟩ := hX (fun j => R.obj (Y j)) (B.prop_of_iso (asIso (sigmaComparison R Y)).symm hY)
    (adj.homEquiv _ _ f ≫ inv (sigmaComparison R Y))
  refine ⟨s, (adj.homEquiv _ _).injective ((adj.homEquiv_naturality_right f _).trans ?_)⟩
  have h := map_sigmaRestrict R Y s
  rw [← IsIso.inv_comp_eq] at h
  rw [← h, ← Category.assoc, ← Category.assoc, hs, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id]

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k}

/-- **Pushforward from the affine over a smooth point** preserves coproducts and bounds. -/
theorem exists_smoothSlice_pushforward {y : Y.points _⦋0⦌} (hy : IsSmoothPoint Y y) :
    ∃ (T : ColoursQCoh hm (pointSlice Y y) ⥤ ColoursQCoh hm Y)
      (_ : pullbackColourMap hm (pointSlice.toBase Y y) ⊣ T) (_ : T.Additive)
      (_ : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) T), ∀ (n : ℤ) (N),
        (∀ m, n ≤ m → ∀ f : (𝟙_ (ColoursQCoh hm (pointSlice Y y)))⟦m⟧ ⟶ N, f = 0) →
          ∀ F ∈ connectiveSheaves Y,
            ∀ f : ((hoToColours hm Y).obj (hoObj F))⟦n⟧ ⟶ T.obj N, f = 0 := by
  let v := pointSlice.toBase Y y
  let L := pullbackColourMap hm v
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  have hv : leftFibrations (Hom.points v) := pointSlice.leftFibrations_points Y y
  have hva : IsAffineMorphism (Hom.points v) := fun x => (hy.exists_initial x).imp fun _ h => h.1
  obtain ⟨T, adj, -⟩ := exists_affineProjection hm v hv hva
  obtain ⟨c, hc, -⟩ := exists_dgPoint_smoothSlice hy
  refine ⟨T, adj, adj.right_adjoint_additive, preservesCoproducts_affinePushforward hv hva adj,
    fun n N hN F hF f => (adj.homEquiv _ _).symm.injective ?_⟩
  have key (g : L.obj (((hoToColours hm Y).obj (hoObj F))⟦n⟧) ⟶ N) : g = 0 :=
    hom_eq_zero_of_unit_shift hc (l := n)
      (fun m hm f => (cancel_mono ((L.commShiftIso n).hom.app _)).1
        ((eq_zero_of_shift ((forall_unit_shift_hom_pullback_eq_zero_iff hc _).2 fun a =>
          hF _ a _ (by lia)) _).trans zero_comp.symm)) hN g
  exact (key _).trans (key _).symm

/-- **Pullback to the affine over a smooth point** keeps objects that are compact for bounded
sheaves. -/
theorem factorsSumsIn_pullback {y : Y.points _⦋0⦌} (hy : IsSmoothPoint Y y)
    {X : ColoursQCoh hm Y} (hX : factorsSumsIn.{u} (boundedSheaves hm Y) X) :
    factorsSumsIn.{u} (fun N => ∃ b : ℤ, ∀ n, b < n →
        ∀ f : (𝟙_ (ColoursQCoh hm (pointSlice Y y)))⟦n⟧ ⟶ N, f = 0)
      ((pullbackColourMap hm (pointSlice.toBase Y y)).obj X) := by
  obtain ⟨T, adj, _, _, hT⟩ := exists_smoothSlice_pushforward (hm := hm) hy
  exact fun J V _ ⟨b, hb⟩ => factorsSumsIn_obj adj hX V
    ⟨b, fun n hn => hT n _ fun m hm => hb m (by lia)⟩

/-- **Coherence from maps to coproducts.** -/
theorem isCoherent_valueTuple (hY : IsQuasiSmoothStack Y) (hΔ : HasAffineDiagonal Y.proj)
    {M : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hM : IsEventuallyCoconnective (connectiveSheaves Y) M)
    (hM₁ : ∃ b : ℤ, ∀ N : ColoursQCoh hm Y, (∀ n, b < n → ∀ F ∈ connectiveSheaves Y,
        ∀ f : ((hoToColours hm Y).obj (hoObj F))⟦n⟧ ⟶ N, f = 0) →
      ∀ f : (hoToColours hm Y).obj (hoObj M) ⟶ N, f = 0)
    (hM₂ : factorsSumsIn.{u} (boundedSheaves hm Y) ((hoToColours hm Y).obj (hoObj M)))
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (a) :
    ((valueTuple Y M y.1).obj a).toDGModule.IsCoherent := by
  let v := pointSlice.toBase Y y.1.1.1
  let c := pointSlice.identityDGPoint Y y.1
  have hc : IsStronglyInitial c :=
    pointSlice.isStronglyInitial_identityDGPoint Y y.1 (isEquivalence_toAnimated k)
  have hcy : (dgPointsMap v).app _ c = y.1 := pointSlice.dgPointsMap_identityDGPoint Y y.1
  have hy : IsSmoothPoint Y y.1.1.1 := isSmoothPoint_of_mem_smoothPoints y
  have := locallySmallColours hm (isPerfectArtinStack_of_isStronglyInitial hc)
  have hO := factorsFiniteSums_unit (hm := hm) hc
  have hO' (n) := unit_shift_hom_unit_eq_zero (hm := hm) hc (n := n)
  obtain ⟨b, hb⟩ : ∃ b : ℤ, ∀ n, b < n → ∀ a,
      ((valueTuple Y M y.1).obj a).toDGModule.HomologyVanishes n := by
    obtain ⟨b, hb⟩ := hM
    rw [← (isTStructure_smoothPoints (hY.isArtinStack hΔ)).coconnective_eq_rightOrthogonal] at hb
    obtain ⟨M', hM', hs⟩ := hb
    exact ⟨b, fun n hn => (homologyVanishes_valueTuple_iff_of_isShift hs y.1 n).2
      fun a => hM' y.1 hy a _ (by lia)⟩
  obtain ⟨l, hl⟩ : ∃ l : ℤ, ∀ m < l, ∀ a,
      ((valueTuple Y M y.1).obj a).toDGModule.HomologyVanishes m := by
    obtain ⟨T, adj, _, _, hT⟩ := exists_smoothSlice_pushforward (hm := hm) hy
    obtain ⟨b, hb⟩ := hM₁
    refine ⟨b + 1, fun m hm => hcy ▸ (forall_unit_shift_hom_pullback_eq_zero_iff hc v).1 <|
      eq_zero_of_forall_degrees hO hO' (fun N hN f => (adj.homEquiv _ _).injective ?_) hm⟩
    have h := hb (T.obj N) fun n hn => hT n N fun m hm => hN m (by lia)
    exact (h _).trans (h _).symm
  obtain ⟨hA, hA'⟩ := noetherian_isCoherent_smoothPoints hY y
  have hA₀ : IsNoetherianRing (algebraOf ((dgPoints.algebra _).app _ c)).1.zeroHomology := hA
  refine ⟨⟨l, b, fun n hn => hn.elim (fun h => hl n h a) fun h => hb n h a⟩, fun n => ?_⟩
  have := isNoetherian_of_factorsSumsIn hO (fun _ => isZero_of_forall_unit_shift_hom_eq_zero hc) hO'
    (isNoetherian_unit_shift_hom hc hA'.2) (factorsSumsIn_pullback hy hM₂) n
  exact (hcy ▸ (hasFiniteHomology_iff_finite_unit_shift_hom_pullback (hm := hm) hc v (M := M)
    (n := n)).2 inferInstance) a

end SatakeTheory

end
