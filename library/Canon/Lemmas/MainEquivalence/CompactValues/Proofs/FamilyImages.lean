import Canon.Lemmas.MainEquivalence.CompactValues.NoetherianFamilies
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.NeighbourBaseChange
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.NeighbourImages

/-!
# Points in a family with a flat neighbour

A point over a field that lies flat over a family has the values of the structure sheaf as soon as
the family has a flat neighbour that retracts to it.

## Main results

* `SatakeTheory.MainEquivalence.pointImages_le_of_flatFamily`
* `SatakeTheory.MainEquivalence.exists_isStronglyInitial_of_isPullback`: affine families over affine
  schemes are affine.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat Pretriangulated

noncomputable section

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat SatakeTheory.CoarseFunctor

/-- **Affine families over affine schemes** are affine. -/
theorem exists_isStronglyInitial_of_isPullback {k : Type u} [CommRing k] [Algebra ℚ k]
    {U V R S : Prestack k} (hT : InfinityCat.IsEquivalence (toAnimated k)) {g : U ⟶ V}
    (hg : leftFibrations (Hom.points g)) (hg' : IsAffineMorphism (Hom.points g)) {a : R ⟶ U}
    {f : R ⟶ S} {b : S ⟶ V}
    (sq : IsPullback (Hom.points a) (Hom.points f) (Hom.points g) (Hom.points b))
    {x : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hx : IsStronglyInitial x) :
    ∃ y : (dgPoints R : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints R
  have := quasicategory_dgPoints S
  have h := isAffineMorphismWith_dgPointsMap hT (S := Set.univ) (fun _ _ _ => trivial)
    (fun _ _ => trivial) hg ⟨inferInstance, V.property, by
      rw [Hom.points_proj]
      exact U.property, fun y => (hg' y).imp fun c hc => ⟨hc, trivial⟩⟩ sq
  obtain ⟨v, -, hv, -⟩ := h.exists_edge_pullback (T := (dgPoints S : SSet.{u + 1})) (π := 𝟙 _)
    (fun _ _ _ => by trivial) (fun _ _ => by trivial) (leftFibrations_dgPointsAlgebra S)
    (MorphismProperty.id_mem leftHornInclusions.rlp _) hx
  exact ⟨_, (isStronglyInitial_app_iff_of_isIso (pullback.snd (𝟙 _) (dgPointsMap f)) v).2 hv⟩

attribute [local instance] DivisionRing.toRatAlgebra linearModules

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k} (hY : IsPerfectArtinStack Y)
  {ι : Z ⟶ Y} {ι' : _ ⥤ _} (adjι : hoPull ι ⊣ ι') {D : SSet.{u + 1}}
  {hD : IsStableCategory D} (hD' : SSet.IsCocomplete.{u} D) {c : D ⟶ QCoh Y}
  (hc : SSet.PreservesSmallColimits.{u} c)
  {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy hD}
  (adj : e ⊣ StableHomotopy.map hD (isStableCategory_qcoh Y) c)

include hY adjι hD' hc adj

/-- **Points in a family with a flat neighbour.**  Let `r` and `s` be points over `Q` and `B` of a
stack `Z` over `Y` that agree over an algebra `C` that is flat over `Q` and retracts to `B`.  A left
adjoint `e` is bijective on the maps from the structure sheaf to direct images from a point over a
field that is flat over `B`, if its values at the direct image of `Q` are the sections on `Z` of
that of `Q`, as modules over the functions. -/
theorem pointImages_le_of_flatFamily {Q C B L : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {φ : Q.1 ⟶ C.1} {χ : B.1 ⟶ C.1} {ψ : C.1 ⟶ B.1} {κ : B.1 ⟶ L.1}
    {r s t v : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    (hr : (dgPoints.algebra Z).app _ r = algebraVertex Q)
    {i : SSet.Edge r v} (hi : (dgPoints.algebra Z).app _ i.edge = (algebraEdge φ).edge)
    {j : SSet.Edge s v} (hj : (dgPoints.algebra Z).app _ j.edge = (algebraEdge χ).edge)
    {l : SSet.Edge s t} (hl : (dgPoints.algebra Z).app _ l.edge = (algebraEdge κ).edge)
    (hφ : IsFlatMap φ) (hψ : Nonempty (extendScalars χ ⋙ extendScalars ψ ≅ 𝟭 _))
    (hκ : IsFlatMap κ) (hL : IsField (zeroHomology L.1))
    (hL' : ∀ n : ℤ, n ≠ 0 → ∀ f : (freeModule L)⟦n⟧ ⟶ freeModule L, f = 0)
    [∀ n : ℤ, Module.Finite (zeroHomology Q.1) ((freeModule Q)⟦n⟧ ⟶ freeModule Q)]
    {z : Z.points _⦋0⦌} (ε : SSet.Edge z t.1.1) (hε : Nonempty ε.InvStruct)
    (h₀ : ∀ N, IsPointSheaf Y ((Hom.points ι).app _ z) N →
      (∀ g : unitObject Y ⟶ N, e.map g = 0) →
        ∀ (n : ℤ) (x : e.obj (unitObject Y) ⟶ (e.obj N)⟦n⟧), x = 0)
    {r' : _ ⥤ _} (adjr : pointValueFunctor hr ⊣ r')
    (h : ∀ n : ℤ, ∃ θ : (e.obj (unitObject Y) ⟶ (e.obj (ι'.obj (r'.obj (freeModule Q))))⟦n⟧) ≃+
        (unitObject Z ⟶ (r'.obj (freeModule Q))⟦n⟧), ∀ x (a : freeModule Q ⟶ freeModule Q),
          θ (x ≫ (e.map (ι'.map (r'.map a)))⟦n⟧' ) = θ x ≫ (r'.map a)⟦n⟧' ) :
    pointImages Y ((Hom.points ι).app _ z) ≤ e.homBijectiveFrom (unitObject Y) := by
  have hv : (dgPoints.algebra Z).app _ v = algebraVertex C :=
    ((i.map (dgPoints.algebra Z)).tgt_eq.symm.trans (congrArg _ hi)).trans (algebraEdge φ).tgt_eq
  have hs : (dgPoints.algebra Z).app _ s = algebraVertex B :=
    ((l.map (dgPoints.algebra Z)).src_eq.symm.trans (congrArg _ hl)).trans (algebraEdge κ).src_eq
  have ht : (dgPoints.algebra Z).app _ t = algebraVertex L :=
    ((l.map (dgPoints.algebra Z)).tgt_eq.symm.trans (congrArg _ hl)).trans (algebraEdge κ).tgt_eq
  obtain ⟨i'⟩ := nonempty_pointValueFunctor_iso hr hv i hi
  obtain ⟨j'⟩ := nonempty_pointValueFunctor_iso hs hv j hj
  obtain ⟨l'⟩ := nonempty_pointValueFunctor_iso hs ht l hl
  obtain ⟨p⟩ := hψ
  have := hL.nontrivial
  obtain ⟨D', φ', χ', hφ', _, ⟨q⟩⟩ := exists_neighbour_baseChange (i' ≪≫ j'.symm) hφ p l' hκ
  have ht' : (dgPoints.algebra Y).app _ ((dgPointsMap ι).app _ t) = algebraVertex L := by
    rw [← ht, ← dgPointsMap_algebra ι]
    rfl
  have hE : hoPull ι ⋙ pointValueFunctor ht = pointValueFunctor ht' :=
    (StableHomotopy.map_comp _ _).symm.trans
      (congrArg _ (underlyingPullback_comp_pointValue _ ht rfl ht'))
  exact pointImages_le_of_flatNeighbour ht' (ε.map (Hom.points ι)) (hε.map fun I => I.map _) hY adjι
    hr adjr hD' hc adj hφ' hL hL' (Functor.isoWhiskerLeft (hoPull ι) q ≪≫
      Functor.isoWhiskerRight (eqToIso hE) (extendScalars χ')) h₀ h

end SatakeTheory.MainEquivalence

end
