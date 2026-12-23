import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.NeighbourValues
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.Values
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointSheafImages

/-!
# Points with a flat neighbour

The values of a left adjoint `e` on the quasi-coherent sheaves of a stack are the maps from the
image of the structure sheaf.  Let `R` be an affine scheme over the stack such that the values at
its direct image are the homology of the functions on `R`, as modules over these functions.  Then
the values at a point over a field are the field, if the point agrees with the map from `R` on a
flat scheme over `R`.

## Main results

* `SatakeTheory.MainEquivalence.pointImages_le_of_flatNeighbour`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat Pretriangulated

noncomputable section

/-- Maps to the shifts of an image, by adjunction. -/
theorem CategoryTheory.Adjunction.exists_addEquiv_shift {T T' : Type*} [Category* T] [Category* T']
    [Preadditive T] [Preadditive T'] [HasShift T ℤ] [HasShift T' ℤ] {L : T' ⥤ T} {F : T ⥤ T'}
    (a : L ⊣ F) [L.Additive] [F.CommShift ℤ] {P : T'} {Q : T} (j : L.obj P ≅ Q) (n : ℤ) :
    ∃ θ : (P ⟶ (F.obj Q)⟦n⟧) ≃+ (Q ⟶ Q⟦n⟧),
      ∀ x (b : Q ⟶ Q), θ (x ≫ (F.map b)⟦n⟧' ) = θ x ≫ b⟦n⟧' := by
  let i₁ : (P ⟶ (F.obj Q)⟦n⟧) ≃+ (P ⟶ F.obj (Q⟦n⟧)) :=
    .mk' ((F.commShiftIso n).symm.app Q).homToEquiv fun _ _ => Preadditive.add_comp ..
  let i₂ : (L.obj P ⟶ Q⟦n⟧) ≃+ (Q ⟶ Q⟦n⟧) :=
    .mk' j.homFromEquiv fun x y => Preadditive.comp_add _ _ _ j.inv x y
  refine ⟨i₁.trans ((a.homAddEquiv _ _).symm.trans i₂), fun x b => ?_⟩
  change j.inv ≫ (a.homEquiv _ _).symm ((x ≫ (F.map b)⟦n⟧' ) ≫ (F.commShiftIso n).inv.app Q) =
    (j.inv ≫ (a.homEquiv _ _).symm (x ≫ (F.commShiftIso n).inv.app Q)) ≫ b⟦n⟧'
  rw [Category.assoc, Category.assoc, F.commShiftIso_inv_naturality, ← Category.assoc x,
    a.homEquiv_naturality_right_symm]

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat SatakeTheory.CoarseFunctor

attribute [local instance] DivisionRing.toRatAlgebra linearModules

variable {k : Type u} [Field k] [CharZero k] {Q C B : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {φ : Q.1 ⟶ C.1} {χ : B.1 ⟶ C.1} {Y Z : Prestack k} {s : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  (hs : (dgPoints.algebra Y).app _ s = algebraVertex B) {z : Y.points _⦋0⦌}
  (ε : SSet.Edge z s.1.1) (hε : Nonempty ε.InvStruct)

include hε in
/-- The sheaf of a point is the direct image of its algebra. -/
theorem isPointSheaf_of_pointValueFunctor {G : _ ⥤ _} (adj : pointValueFunctor hs ⊣ G) :
    IsPointSheaf Y z (G.obj (freeModule B)) := by
  obtain ⟨V, _, hV, hV'⟩ := exists_pointSlice_equivalence ε hε hs
  exact ⟨_, ((adj.ofNatIsoLeft (eqToIso hV'.symm)).comp
    V.asEquivalence.symm.toAdjunction).ofNatIsoLeft (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ V.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _),
    ⟨G.mapIso (eqToIso hV.symm)⟩⟩

variable (hY : IsPerfectArtinStack Y) {ι : Z ⟶ Y}
  {ι' : _ ⥤ _} (adjι : hoPull ι ⊣ ι') {r : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
  (hr : (dgPoints.algebra Z).app _ r = algebraVertex Q) {r' : _ ⥤ _}
  (adjr : pointValueFunctor hr ⊣ r') {D : SSet.{u + 1}}
  {hD : IsStableCategory D} (hD' : SSet.IsCocomplete.{u} D) {c : D ⟶ QCoh Y}
  (hc : SSet.PreservesSmallColimits.{u} c)
  {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy hD}
  (adj : e ⊣ StableHomotopy.map hD (isStableCategory_qcoh Y) c) (hφ : IsFlatMap φ)
  [∀ n : ℤ, Module.Finite (zeroHomology Q.1) ((freeModule Q)⟦n⟧ ⟶ freeModule Q)]
  (hB : IsField (zeroHomology B.1))
  (hB' : ∀ n : ℤ, n ≠ 0 → ∀ f : (freeModule B)⟦n⟧ ⟶ freeModule B, f = 0)
  [Nontrivial (zeroHomology C.1)]

include hY adjι adjr hε hD' hc adj hφ hB hB'

/-- **Points with a flat neighbour.**  Let `r` be a point over `Q` of a stack `Z` over `Y`, and `s`
a point of `Y` over a field that agrees with `r` over an algebra that is flat over `Q`.  A left
adjoint `e` is bijective on the maps from the structure sheaf to direct images from `s`, if its
values at the direct image of `Q` are the sections on `Z` of that of `Q`, as modules over the
functions. -/
theorem pointImages_le_of_flatNeighbour
    (i : (hoPull ι ⋙ pointValueFunctor hr) ⋙ extendScalars φ ≅
      pointValueFunctor hs ⋙ extendScalars χ)
    (h₀ : ∀ N, IsPointSheaf Y z N → (∀ g : unitObject Y ⟶ N, e.map g = 0) →
      ∀ (n : ℤ) (x : e.obj (unitObject Y) ⟶ (e.obj N)⟦n⟧), x = 0)
    (h : ∀ n : ℤ, ∃ θ : (e.obj (unitObject Y) ⟶ (e.obj (ι'.obj (r'.obj (freeModule Q))))⟦n⟧) ≃+
        (unitObject Z ⟶ (r'.obj (freeModule Q))⟦n⟧), ∀ x (a : freeModule Q ⟶ freeModule Q),
          θ (x ≫ (e.map (ι'.map (r'.map a)))⟦n⟧' ) = θ x ≫ (r'.map a)⟦n⟧' ) :
    pointImages Y z ≤ e.homBijectiveFrom (unitObject Y) := by
  -- the structure of `e`
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := hD) hD'
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh Y)
    hY.2.1.2.1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := hD)
    (hD := isStableCategory_qcoh Y) hc
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := hD)
    (hD := isStableCategory_qcoh Y) hD' hc
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) e := adj.leftAdjoint_preservesColimits.1
  have := isLocalizing_unitBijective hY hD' hc adj
  have hH := Triangulated.factorsFiniteSums_obj adj (factorsFiniteSums_structureSheaf hY)
  -- the sheaf of the point
  obtain ⟨G', adj', _, _, _⟩ := exists_rightAdjoint_pointValue hY hs
  have hN := isPointSheaf_of_pointValueFunctor hs ε hε adj'
  obtain ⟨_, a, ⟨v⟩⟩ := id hN
  refine pointImages_le_of_structureSheaf hY a ((e.homBijectiveFrom _).prop_of_iso v ?_)
  -- the direct image of `Q`
  have hr' : (dgPoints.algebra Y).app _ ((dgPointsMap ι).app _ r) = algebraVertex Q := by
    rw [← hr, ← dgPointsMap_algebra ι]
    rfl
  have hE : hoPull ι ⋙ pointValueFunctor hr = pointValueFunctor hr' :=
    (StableHomotopy.map_comp _ _).symm.trans
      (congrArg _ (underlyingPullback_comp_pointValue _ hr rfl hr'))
  let adjG : pointValueFunctor hr' ⊣ r' ⋙ ι' := (adjι.comp adjr).ofNatIsoLeft (eqToIso hE)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_moduleCategory Q) (preservesSmallColimits_pointValue hr')
  let := adjG.rightAdjointCommShift ℤ
  have := adjG.commShift_of_leftAdjoint ℤ
  have := adjG.isTriangulated_rightAdjoint
  have := preservesCoproducts_of_pointValue hY hr' adjG
  have hO : (pointValueFunctor hr).obj (unitObject Z) = freeModule Q :=
    congrArg hoObj (pointValue_structureSheaf hr)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh Z)
    (hD := isStableCategory_moduleCategory Q) (preservesSmallColimits_pointValue hr)
  let := adjr.rightAdjointCommShift ℤ
  refine homBijectiveFrom_of_neighbour adjG adj' hH hφ hB hB'
    (Functor.isoWhiskerRight (eqToIso hE.symm) _ ≪≫ i) (h₀ _ hN) fun n => ?_
  obtain ⟨θ, hθ⟩ := h n
  obtain ⟨θ', hθ'⟩ := adjr.exists_addEquiv_shift (eqToIso hO) n
  exact ⟨θ.trans θ', fun x a => (congrArg θ' (hθ x a)).trans (hθ' _ a)⟩

end SatakeTheory.MainEquivalence

end
