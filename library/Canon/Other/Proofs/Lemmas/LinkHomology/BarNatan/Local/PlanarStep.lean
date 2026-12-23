import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.EventlessMotion
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MovieColumns
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Elementary
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.RestingStep
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.SingleArc
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.FlatWindowValue
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.PlanarColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Value

/-!
# An isotopy of the plane has a stable value

A column over a disc that the surface misses has an empty tangle over it at both times, and the
isomorphism of the two is a generator of degree zero. So for every fine surface near that of a
planar isotopy piece with the same slices at its two times, the column has the class of the
relabelling as its map.

## Main results

* `LinkCobordism.ColumnCut.isDegreeGenerator_of_missed`,
  `LinkCobordism.ColumnCut.signShift_eq_zero_of_missed`;
* `LinkCobordism.IsPlanarIsotopyPiece.isStableValue`.
-/

noncomputable section

open Set

namespace Canon

open CategoryTheory BarNatan LinkHomology UnorientedVirtualTangleDiagram

/-- The identity of a crossingless code without free circles is a generator of degree zero. -/
theorem VirtualTangleDiagram.isDegreeGenerator_id {n : ℕ} (P : VirtualTangleDiagram n)
    [IsEmpty (Fin P.numCrossings)] (hP : P.IsPlanar) (hfree : P.numFreeCircles = 0) :
    IsDegreeGenerator 0 (𝟙 (P.bracket ℤ hP)) := by
  have hempty : IsEmpty (stateSmoothing hP (emptyLayer P).1).Circle :=
    isEmpty_circle_of_isEmpty hP hfree _
  let : Unique (((P.bracket ℤ hP).X 0).ι) :=
    ⟨⟨emptyLayer P⟩, fun B => Subtype.ext (layer_of_isEmpty P B).1⟩
  have h := isDegreeGenerator_of_single (K := P.bracket ℤ hP) (L := P.bracket ℤ hP) 0
    (fun r hr => ⟨fun B => hr (layer_of_isEmpty P B).2⟩)
    (fun r hr => ⟨fun B => hr (layer_of_isEmpty P B).2⟩) (𝟙 _)
    (Cobordism.id (stateSmoothing hP (emptyLayer P).1))
    (Cobordism.isDiscs_id (S := stateSmoothing hP (emptyLayer P).1)) ?_
  · exact Eq.subst (motive := fun d => IsDegreeGenerator d _) (Cobordism.degree_id _) h
  · rw [HomologicalComplex.id_f]
    exact (Mat_.id_apply_self _ _).trans rfl

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}

/-- Over a missed disc a filling has no crossings and no circles. -/
theorem isEmpty_crossings_of_missed {L : Link} {t : ℝ} (hL : T.IsSliceAt t L)
    (hout : ∀ p ∈ T.carrier, p.2 = t → shadowPoint p ∉ roundDisc c r) {m : ℕ}
    {e : Fin m → PictureEnd} {U : VirtualTangleDiagram m}
    {point : Fin U.numCrossings → ℝ × ℝ} {ends : Fin U.numCrossings → Fin 4 → PictureEnd}
    {circle : Fin U.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hU : L.IsFilling (.disc c r) e U point ends circle) :
    IsEmpty (Fin U.numCrossings) ∧ U.numFreeCircles = 0 :=
  ⟨hU.isEmpty_crossings fun i s _ _ hd _ => absurd hd
      (hout (L.curve i s, t) (hL.1.symm.subset (mem_iUnion.2 ⟨i, s, rfl⟩)) rfl),
    Nat.le_zero.1
      ((isSteadilyDescendingOver_of_missed hout).isDescendingOver.numFreeCircles_le hL hU)⟩

namespace ColumnCut

variable {X Y : DrawnDiagram} (K : T.ColumnCut c r a b X.drawing Y.drawing)

/-- Over a missed disc an isomorphism that is homogeneous of degree zero both ways is a
generator. -/
theorem isDegreeGenerator_of_missed (hL : T.IsSliceAt a X.link)
    (hout : ∀ p ∈ T.carrier, p.2 = a → shadowPoint p ∉ roundDisc c r)
    (g : K.discBracket ≅ K.discBracket') (hg : IsHomogeneousMap 0 g.hom)
    (hg' : IsHomogeneousMap 0 g.inv) : IsDegreeGenerator 0 g.hom := by
  have hfill := K.isFilling K.discHole
  simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, Fin.append_left] at hfill
  obtain ⟨hX, hX'⟩ := isEmpty_crossings_of_missed hL hout hfill
  exact ((K.tangle K.discHole).isDegreeGenerator_id (K.isPlanar _) hX').homotopyEquiv
    (HomotopyEquiv.ofIso g) hg (neg_zero (G := ℤ) ▸ hg')

/-- Over a missed disc there are no crossings, so no shift of signs. -/
theorem signShift_eq_zero_of_missed (hL : T.IsSliceAt a X.link) (hL' : T.IsSliceAt b Y.link)
    (hout : ∀ p ∈ T.carrier, p.2 ∈ ({a, b} : Set ℝ) → shadowPoint p ∉ roundDisc c r) :
    K.signShift = 0 := by
  have hfill := K.isFilling K.discHole
  have hfill' := K.isFilling' K.discHole
  simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, discHole, Fin.append_left,
      PictureHole.map] at hfill hfill'
  have := (isEmpty_crossings_of_missed hL (fun p hp hpt => hout p hp (by simp [hpt])) hfill).1
  have := (isEmpty_crossings_of_missed hL' (fun p hp hpt => hout p hp (by simp [hpt])) hfill').1
  exact sub_eq_zero.2 (by simp [VirtualTangleDiagram.signSum, VirtualTangleDiagram.numPositive,
    VirtualTangleDiagram.numNegative, Finset.eq_empty_of_isEmpty])

end ColumnCut

variable {L L' : Link} {D D' : LinkDiagram}

/-- An isotopy of the plane has the class of the map of its relabelling as stable value. -/
theorem IsPlanarIsotopyPiece.isStableValue {V : D.Drawing L} {V' : D'.Drawing L'}
    {M : D.Relabelling D'} (h : T.IsPlanarIsotopyPiece a b V V' M) (hab : a < b)
    (hsub : Icc a b ⊆ Icc 0 1) (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L') {χ : _}
    (hχ : (MovieStep.relabel M).IsFormalStepMap ℤ V.isPlanar_ofLinkDiagram
      V'.isPlanar_ofLinkDiagram χ) :
    T.IsStableValue a ⟨L, D, V⟩ b ⟨L', D', V'⟩ ((toKobUpToSign ℤ).map χ) := by
  refine ColumnTheory.isStableValue_of_planar h hab hsub hL hL'
    fun G _ _ K hcol hGa hGb hgen hout hc hz => ?_
  obtain ⟨f, hf, hmap⟩ := K.exists_renumberingMap (X := ⟨L, D, V⟩) (Y := ⟨L', D', V'⟩)
    hcol hGa hGb hgen hc hz hχ
  obtain ⟨g, rfl, hg, hg'⟩ := hf.exists_iso
  refine ⟨g.hom, ?_, hmap⟩
  rw [K.signShift_eq_zero_of_missed (X := ⟨L, D, V⟩) (Y := ⟨L', D', V'⟩) hGa hGb fun p hp hpt =>
    hout p hp (by rcases hpt with h | h <;> simp [mem_singleton_iff.1 h, hab.le]), add_zero]
  exact K.isDegreeGenerator_of_missed (X := ⟨L, D, V⟩) (Y := ⟨L', D', V'⟩) hGa
    (fun p hp hpt => hout p hp (hpt.symm ▸ left_mem_Icc.2 hab.le)) g hg hg'

end LinkCobordism

end Canon
