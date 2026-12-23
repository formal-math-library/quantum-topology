import Canon.Bridge.Proofs.DerivedGeometry.ArtinStackTStructure
import Canon.Bridge.Proofs.DerivedGeometry.SmoothDescentTStructure
import Canon.DerivedGeometry.SmoothDescent.Proofs.Clauses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.GraphBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.StructureSheafMaps
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.AffineSections
import Canon.SatakeTheory.EventuallyCoconnective

/-!
# Sheaves bounded below on a smooth atlas

A sheaf on an Artin stack is bounded below as soon as its pullback to a smooth atlas is. Let the
atlas of a perfect Artin stack consist of finitely many affine schemes with perfect graphs. Then a
sheaf is bounded below if all compact sheaves see it so: their suspensions of high order have only
zero maps to it.

## Main results

* `SatakeTheory.CoarseFunctor.isEventuallyCoconnective_of_isSmoothAtlas`: descent.
* `SatakeTheory.CoarseFunctor.isEventuallyCoconnective_of_graph`: detection by compact sheaves.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory InfinityCat InfinityCat.Operators
  InfinityFoundations DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral.RankOne
  CategoryTheory.Triangulated.CompactThick
open InfinityCat.SymmetricMonoidalInfinityCategory
open SatakeTheory.DerivedFoundations (exists_isShift)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- **Sheaves bounded below on a smooth atlas** are bounded below. -/
theorem isEventuallyCoconnective_of_isSmoothAtlas (hY : IsArtinStack Y) {ι : Type (u + 1)}
    {v : ι → Y.points _⦋0⦌} (hv : IsSmoothAtlas Y v) {N : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {b : ℤ}
    (h : ∀ i, ∃ w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, Nonempty (hoObj w.1.1 ≅ hoObj (v i)) ∧
      ∀ a, ∀ n : ℤ, b < n → ((valueTuple Y N w).obj a).toDGModule.HomologyVanishes n) :
    IsEventuallyCoconnective (connectiveSheaves Y) N := by
  obtain ⟨P, Q, hPQ, hP⟩ := exists_isTStructure_eq_atlas (isEquivalence_toAnimated k)
    (isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_isArtinStack Y hY)
  obtain ⟨rfl, rfl⟩ := hP ι v hv
  have hC := isStableCategory_qcoh Y
  obtain ⟨N', hN'⟩ := exists_isShift hC (-(b.toNat : ℤ)) N
  have hs := (hN' N').2 ⟨Iso.refl _⟩
  refine ⟨b.toNat, N', ?_, neg_neg (b.toNat : ℤ) ▸ hs.neg hC⟩
  rw [connectiveSheaves_eq_atlasConnective hv, ← hPQ.coconnective_eq_rightOrthogonal]
  intro i
  obtain ⟨w, hw, hN⟩ := h i
  refine ⟨w, hw, fun a n hn => (homologyVanishes_valueTuple_iff_of_isShift hs w n).2
    (fun a => hN a _ (by lia)) a⟩

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh pretriangulated_hoQCoh
  preadditiveColours hasShiftColours

/-- A sheaf on an affine prestack that the structure sheaf sees as bounded below has no homology in
high degrees. -/
theorem exists_forall_homologyVanishes {S : Prestack k} {y : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (hy : IsStronglyInitial y) {M : (QCoh S : SSet.{u + 1}) _⦋0⦌}
    (hM : boundedMapsTo ((hoToColours hm S).obj (hoObj M)) (𝟙_ (ColoursQCoh hm S))) :
    ∃ b : ℤ, ∀ n, b < n → ∀ a, ((valueTuple S M y).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨b, hb⟩ := hM
  refine ⟨b, fun n hn => ?_⟩
  have hS := isStableCategory_qcoh S
  obtain ⟨K, hK⟩ := exists_isShift hS n (structureSheaf S)
  have hs := (hK K).2 ⟨Iso.refl _⟩
  refine (subsingleton_hom_iff_homologyVanishes hy hs).1 ?_
  let E := hoToColours hm S
  have : E.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hm S)
  let : E.CommShift ℤ := (chosenColours hm S).commShift
  let O : hoFunctor.obj (underlyingSSet (qcohMonoidal hm S)) := hoObj (structureSheaf S)
  obtain ⟨e⟩ : Nonempty (E.obj O ≅ 𝟙_ _) := nonempty_objColour_iso_unit
    (C := qcohMonoidal hm S) ((isUnitVertex_structureSheaf S).isUnitObject
      (isSymmetricMonoidal_qcohProj hm S))
  obtain ⟨i⟩ := (isShift_iff (suspensionHoQCoh hm S) hS n _ K).1 hs
  let j : E.obj (hoObj K) ≅ (𝟙_ (ColoursQCoh hm S))⟦n⟧ :=
    E.mapIso i.symm ≪≫ (E.commShiftIso n).app O ≪≫ (shiftFunctor _ n).mapIso e
  have : Subsingleton (E.obj (hoObj K) ⟶ E.obj (hoObj M)) :=
    (j.homCongr (Iso.refl _)).subsingleton_congr.2 ⟨fun f g => (hb n hn f).trans (hb n hn g).symm⟩
  exact E.map_injective.subsingleton

/-- **Sheaves that compact sheaves see as bounded below** are bounded below on a perfect Artin stack
with a smooth atlas by finitely many affine schemes with perfect graphs. -/
theorem isEventuallyCoconnective_of_graph {Y : Prestack k} (hY : IsPerfectArtinStack Y)
    {ι : Type (u + 1)} [Finite ι] {S : ι → Prestack k} {z : ∀ i, (S i).points _⦋0⦌}
    (hz : ∀ i, IsStronglyInitial (z i)) {A : ι → CommAlgCat.{u} k}
    (hA : ∀ i, (S i).proj.app _ (z i) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ (A i)))
    {s : ∀ i, S i ⟶ Y} (hs : IsSmoothAtlas Y fun i => (Hom.points (s i)).app _ (z i))
    (hR : ∀ i, ∃ (R : ColoursQCoh hm (S i) ⥤ ColoursQCoh hm (prod (S i) Y))
      (_ : pullbackColourMap hm (prod.lift (𝟙 (S i)) (s i)) ⊣ R) (P : _),
        Nonempty (ExactPairing (R.obj (𝟙_ _)) P))
    {N : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hN : factorsFiniteSums.{u} (ColoursQCoh hm Y) ≤
      boundedMapsTo ((hoToColours hm Y).obj (hoObj N))) :
    IsEventuallyCoconnective (connectiveSheaves Y) N := by
  have key (i) : ∃ (b : ℤ) (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌),
      Nonempty (hoObj w.1.1 ≅ hoObj ((Hom.points (s i)).app _ (z i))) ∧
        ∀ n, b < n → ∀ a, ((valueTuple Y N w).obj a).toDGModule.HomologyVanishes n := by
    obtain ⟨y, hy, -⟩ := Tori.exists_dgPoint_of_isStronglyInitial (hz i) (hA i)
    obtain ⟨R, adj, hP⟩ := hR i
    have h := boundedMapsTo_pullback_of_graph hy
      (fun n hn => subsingleton_unit_shift_hom_unit (hz i) (hA i) hn) hY adj hP hN
    let e : hoToColours hm Y ⋙ pullbackColourMap hm (s i) ≅
        sheafPullback (s i) ⋙ hoToColours hm (S i) :=
      underlyingToColoursIso (C := qcohMonoidal hm Y) (D := qcohMonoidal hm (S i))
        (isSymMonFunctor_pullback hm (s i))
    obtain ⟨b, hb⟩ := exists_forall_homologyVanishes hy (M := (underlyingPullback (s i)).app _ N)
      (boundedMapsTo_of_iso (e.app (hoObj N)) h)
    refine ⟨b, (dgPointsMap (s i)).app _ y, ?_, fun n hn => ?_⟩
    · obtain ⟨f⟩ := (hz i).nonempty_edge y.1.1
      have hf := (hz i).isInvertibleEdge
        ((isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) (S i)).isStronglyInitial_app hy) f
      exact nonempty_iso_of_isInvertibleEdge (f.map (Hom.points (s i))) (hf.map _)
    · rw [← valueTuple_pullback]
      exact hb n hn
  choose b w hw hb using key
  obtain ⟨c, hc⟩ := (Set.finite_range b).bddAbove
  exact isEventuallyCoconnective_of_isSmoothAtlas hY.1 hs (b := c) fun i =>
    ⟨w i, hw i, fun a n hn => hb i n ((hc ⟨i, rfl⟩).trans_lt hn) a⟩

end SatakeTheory.CoarseFunctor

end
