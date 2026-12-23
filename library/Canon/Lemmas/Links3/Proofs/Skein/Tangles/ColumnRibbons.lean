import Canon.Lemmas.Links3.Proofs.Skein.Tangles.ColumnBall

/-!
# Thin ribbons along a tangle with a model in a column

A stated tangle which consists of fixed framed points and of a model in a column has thin ribbons
which are upright in the column.  Models which are the two axes outside the middle of the column
have the same ribbons there.

## Main results

* `Published3.Links.Tangles.ribbon_inter_midCube`: the ribbons in the middle of the column.
* `Published3.Links.Tangles.ribbon_sdiff_midCube`: the ribbons outside it.
* `Published3.Links.Tangles.ribbonEnds_of_agrees`: the ends of the ribbons.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon.Skein Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The closed middle of the cube of a column. -/
def midCube : Set (EuclideanSpace ℝ (Fin 3)) := {q | ∀ i, |q i| ≤ 3 / 4}

/-- The closed middle is compact. -/
theorem isCompact_midCube : IsCompact midCube := by
  have h : midCube =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm '' Icc (fun _ => -(3 / 4)) fun _ => 3 / 4 := by
    ext q
    constructor
    · intro hq
      exact ⟨EuclideanSpace.equiv (Fin 3) ℝ q, ⟨fun i => (abs_le.1 (hq i)).1,
        fun i => (abs_le.1 (hq i)).2⟩, by simp⟩
    · rintro ⟨x, hx, rfl⟩ i
      exact abs_le.2 ⟨hx.1 i, hx.2 i⟩
  rw [h]
  exact isCompact_Icc.image (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous

theorem midCube_subset_modelBox : midCube ⊆ modelBox := fun _ hq i => (hq i).trans_lt (by norm_num)

/-- Upright ribbons over a low model in the middle of the cube. -/
theorem upright_inter_midCube {M : Set (EuclideanSpace ℝ (Fin 3))} (hM : ∀ q ∈ M, |q 2| ≤ 1 / 8)
    (r : ℝ) : upright r (M ∩ modelBox) ∩ midCube = upright r M ∩ midCube := by
  refine Subset.antisymm (inter_subset_inter_left _ fun q ⟨p, hp, hq⟩ => ⟨p, hp.1, hq⟩) ?_
  rintro _ ⟨⟨p, hp, s, hs, rfl⟩, hq⟩
  refine ⟨⟨p, ⟨hp, fun i => ?_⟩, s, hs, rfl⟩, hq⟩
  have h := hq i
  fin_cases i
  · exact lt_of_le_of_lt (by simpa [vertical] using h) (show (3 : ℝ) / 4 < 1 by norm_num)
  · exact lt_of_le_of_lt (by simpa [vertical] using h) (show (3 : ℝ) / 4 < 1 by norm_num)
  · exact (hM p hp).trans_lt (by norm_num)

/-- Upright ribbons over models which are the two axes outside the middle. -/
theorem upright_sdiff_midCube {M M' : Set (EuclideanSpace ℝ (Fin 3))} (hM : IsAxialOutside M)
    (hM' : IsAxialOutside M') {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 128) :
    upright r (M ∩ modelBox) \ midCube = upright r (M' ∩ modelBox) \ midCube := by
  have key : ∀ {N N' : Set (EuclideanSpace ℝ (Fin 3))}, IsAxialOutside N → IsAxialOutside N' →
      upright r (N ∩ modelBox) \ midCube ⊆ upright r (N' ∩ modelBox) \ midCube := by
    rintro N N' hN hN' _ ⟨⟨p, ⟨hp, hpb⟩, s, hs, rfl⟩, hq⟩
    refine ⟨⟨p, ⟨?_, hpb⟩, s, hs, rfl⟩, hq⟩
    have hfar : 3 / 4 < |p 0| ∨ 3 / 4 < |p 1| := by
      by_contra! hcon
      refine hq fun i => ?_
      fin_cases i
      · simpa [vertical] using hcon.1
      · simpa [vertical] using hcon.2
      · have h2 := abs_le.1 (hN.1 p hp)
        show |(p + (r * s) • vertical) 2| ≤ 3 / 4
        have e : (p + (r * s) • vertical) 2 = p 2 + r * s := by simp [vertical]
        rw [e, abs_le]
        constructor <;> nlinarith [hs.1, hs.2]
    exact (hN'.2 p hfar).2 ((hN.2 p hfar).1 hp)
  exact Subset.antisymm (key hM hM') (key hM' hM)

variable {w : F → ℝ} {E : TangentBundle (𝓡∂ 2) F → F} {ψ : EuclideanSpace ℝ (Fin 2) → F}
  {c ρ r : ℝ} {K : Set (FramedPoint F)} {e : Set ((F × ℝ) × ℤˣ)}
  {M M' : Set (EuclideanSpace ℝ (Fin 3))} {α β : Canon.Skein.StatedTangle F}

/-- **The ribbons in the middle of the column.** -/
theorem ribbon_inter_midCube (hE : IsFlowOut w E) (hψ : IsPlaneChartMap ψ) (hρ : 0 < ρ)
    (hM : IsAxialOutside M)
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox c ρ K e M ∅ α)
    (hK : Disjoint (ribbon E r K) (column (ψ ∘ planePoint) c ρ '' midCube)) :
    ribbon E r α.support ∩ column (ψ ∘ planePoint) c ρ '' midCube =
      column (ψ ∘ planePoint) c ρ '' (upright r M ∩ midCube) := by
  rw [hα.1, ribbon_union, union_inter_distrib_right, hK.inter_eq, empty_union,
    hE.ribbon_columnPiece, ← image_inter (column_injective hψ hρ.ne'), upright_inter_midCube hM.1]

/-- **The ribbons outside the middle of the column** depend on the fixed framed points only. -/
theorem ribbon_sdiff_midCube (hE : IsFlowOut w E) (hψ : IsPlaneChartMap ψ) (hρ : 0 < ρ)
    (hM : IsAxialOutside M) (hM' : IsAxialOutside M')
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox c ρ K e M ∅ α)
    (hβ : AgreesInColumn (ψ ∘ planePoint) modelBox c ρ K e M' ∅ β) (hr : 0 < r)
    (hr' : r ≤ 1 / 128) :
    ribbon E r α.support \ column (ψ ∘ planePoint) c ρ '' midCube =
      ribbon E r β.support \ column (ψ ∘ planePoint) c ρ '' midCube := by
  rw [hα.1, hβ.1, ribbon_union, ribbon_union, union_sdiff_distrib, union_sdiff_distrib,
    hE.ribbon_columnPiece, hE.ribbon_columnPiece, ← image_sdiff (column_injective hψ hρ.ne'),
    ← image_sdiff (column_injective hψ hρ.ne'), upright_sdiff_midCube hM hM' hr hr']

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A plane chart has interior points as its values. -/
theorem isInteriorPoint_planeChart (hψ : IsPlaneChartMap ψ) (x : EuclideanSpace ℝ (Fin 2)) :
    (𝓡∂ 2).IsInteriorPoint (ψ x) :=
  (hψ.smooth.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    (hψ.bijective x).2 BoundarylessManifold.isInteriorPoint

/-- **The ends of the ribbons** are those along the fixed framed points. -/
theorem ribbonEnds_of_agrees (hψ : IsPlaneChartMap ψ)
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox c ρ K e M ∅ α) (l : ℤˣ) :
    ribbonEnds E r α.support α.statedEnds l = ribbon E r {p ∈ K | (p.proj, l) ∈ e} := by
  have he : α.statedEnds = e := by simpa [columnEnds] using hα.2
  rw [ribbonEnds, he]
  congr 1
  ext p
  constructor
  · rintro ⟨hp, hl⟩
    refine ⟨(hα.1.subset hp).resolve_right ?_, hl⟩
    rintro ⟨q, -, rfl⟩
    obtain ⟨i, hi⟩ := he.symm.subset hl
    have h1 : (α.endPoint i).proj.1 = ψ (planePoint q) := congrArg (fun z => z.1.1) hi
    have h2 := α.isTangleBand.end_boundary i.1 i.2
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (isInteriorPoint_planeChart hψ _)
      (h1 ▸ h2)
  · rintro ⟨hp, hl⟩
    exact ⟨hα.1.symm.subset (.inl hp), hl⟩

end Published3.Links.Tangles
