/-
The bands in the outer set.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.OuterCells
import Canon.Lemmas.NormalSurfaces.Crushing.SideCycles

/-!
# The bands in the outer set

For coordinates with all links and margins up to `2 ε` the bands along the circles of sides lie in
the outer set and meet its boundary in their two edges.  Taking away the open bands, of margins
between `7/8 ε` and `9/8 ε`, leaves two disjoint parts: the central regions of the larger margin
and the bundle of fibres of the smaller one.  The bands meet the first in its points on strips and
the second in whole fibres.

## Main results

* `NormalSurfaces.IsFlatCoordinates.band_mem_outerSet`,
  `NormalSurfaces.IsFlatCoordinates.band_mem_outerBoundary_iff`.
* `NormalSurfaces.openBands`, `NormalSurfaces.IsFlatCoordinates.outerSet_diff_openBands`,
  `NormalSurfaces.IsFlatCoordinates.disjoint_central_bundle`.
* `NormalSurfaces.IsFlatCoordinates.iUnion_band_one`: the places of the central regions.
* `NormalSurfaces.IsFlatCoordinates.fibrePoint_band`: the places of the bundle.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Equiv NormalSurface TetrahedralGluing

noncomputable section

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} {q : τ → Option (Fin 3)}
  {η ε ε' : ℝ} {L : RimLabel τ} {t : τ} {y y' : stdSimplex ℝ (Fin 4)}

/-- A smaller margin is a margin. -/
theorem IsMargin.mono (hm : IsMargin x η ε) (h0 : 0 < ε') (h : ε' ≤ ε) : IsMargin x η ε' :=
  ⟨hm.eta_pos, hm.eta_lt, h0, fun t a b => lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h zero_le_four) (by positivity))
    (hm.eps_lt t a b)⟩

/-- The strips grow with the margin. -/
theorem sideRegion_mono (h : ε' ≤ ε) : sideRegion x q η ε' L ⊆ sideRegion x q η ε L :=
  fun _ hy => ⟨hy.1.trans h, hy.2⟩

/-- **A point has one margin.** -/
theorem IsFlatCoordinates.sideMargin_eq_of_mem (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hm : IsMargin x η ε) {L' : RimLabel τ} (ht : L'.1 = L.1)
    (hy : y ∈ sideRegion x q η ε L) (hy' : y ∈ sideRegion x q η ε L') :
    sideMargin q L' (y : Fin 4 → ℝ) = sideMargin q L (y : Fin 4 → ℝ) := by
  rcases hx.eq_of_mem_sideRegion hc hm ht hy hy' with rfl | rfl | rfl | rfl
  · rfl
  · rw [(sideData_rimAlong x L).2.1]
  · rw [sideMargin_rimOther]
  · rw [(sideData_rimAlong x (rimOther L)).2.1, sideMargin_rimOther]

variable (hx : IsFlatCoordinates g x) (hc : IsSquareChoice (withLinks x) q)
include hx hc

/-- A point of a strip is in the bundle of a margin only up to that margin. -/
theorem IsFlatCoordinates.sideMargin_le_of_mem_bundle (hm : IsMargin (withLinks x) η ε)
    (hm' : IsMargin (withLinks x) η ε') (h : ε' ≤ ε) (hy : y ∈ sideRegion (withLinks x) q η ε L)
    (hz : (Quot.mk g.Glued ⟨L.1, y⟩ : g.space) ∈ (crushFibres hx hc hm').bundle) :
    sideMargin q L (y : Fin 4 → ℝ) ≤ ε' := by
  obtain ⟨i, w, hw, he⟩ := hz
  obtain ⟨j, hj, hyj, -⟩ := ((crushFibres hx hc hm').exists_sameFibre_of_mk_eq he).1 i rfl hw
  rcases j with P | L'
  · have hP : y ∈ parallelSet η P := hyj
    have hC : IsCentralPoint (withLinks x) η L.1 y :=
      hx.addLinks.central_of_mem_sideRegion hc hm hy
    rw [← show P.1 = L.1 from hj] at hC
    exact absurd hP (hC.notMem_parallelSet hm.eta_pos)
  · have hL : y ∈ sideRegion (withLinks x) q η ε' L' := hyj
    rw [← hx.addLinks.sideMargin_eq_of_mem hc hm hj hy (sideRegion_mono h hL)]
    exact hL.1

/-- A central point of the bundle is read in a strip with at least the margin of its cell. -/
theorem IsFlatCoordinates.exists_side_of_mem_centralCells (hm : IsMargin (withLinks x) η ε')
    (hy : y ∈ centralCells (withLinks x) η ε t q)
    (hz : (Quot.mk g.Glued ⟨t, y⟩ : g.space) ∈ (crushFibres hx hc hm).bundle) :
    ∃ L : RimLabel τ, L.1 = t ∧ y ∈ sideRegion (withLinks x) q η ε' L ∧
      ε ≤ sideMargin q L (y : Fin 4 → ℝ) := by
  obtain ⟨i, w, hw, he⟩ := hz
  obtain ⟨j, hj, hyj, -⟩ := ((crushFibres hx hc hm).exists_sameFibre_of_mk_eq he).1 i rfl hw
  rcases j with P | L'
  · have hP : y ∈ parallelSet η P := hyj
    have hC : IsCentralPoint (withLinks x) η t y :=
      hx.addLinks.isCentralPoint_of_mem_centralCells hc hy
    rw [← show P.1 = t from hj] at hC
    exact absurd hP (hC.notMem_parallelSet hm.eta_pos)
  · have hL : y ∈ sideRegion (withLinks x) q η ε' L' := hyj
    exact ⟨L', hj, hL, hc.le_sideMargin_of_mem_centralCells hm.eta_pos hL
      (by rwa [show L'.1 = t from hj])⟩

/-- **The central regions of a margin miss the bundle of a smaller one.** -/
theorem IsFlatCoordinates.disjoint_central_bundle (hm : IsMargin (withLinks x) η ε')
    (h : ε' < ε) :
    Disjoint (centralRegion (withLinks x) η ε g q) (crushFibres hx hc hm).bundle := by
  rw [Set.disjoint_left]
  intro z hz
  simp only [centralRegion, mem_iUnion, mem_image] at hz
  obtain ⟨t, y, hy, rfl⟩ := hz
  intro hb
  obtain ⟨L, -, hL, hle⟩ := hx.exists_side_of_mem_centralCells hc hm hy hb
  exact absurd (hle.trans hL.1) (not_le.2 h)

/-- A point of a strip whose margin is the largest lies in a central cell. -/
theorem IsFlatCoordinates.mem_centralRegion_of_sideMargin_eq (hm : IsMargin (withLinks x) η ε)
    (hy : y ∈ sideRegion (withLinks x) q η ε L) (he : sideMargin q L (y : Fin 4 → ℝ) = ε) :
    (Quot.mk g.Glued ⟨L.1, y⟩ : g.space) ∈ centralRegion (withLinks x) η ε g q := by
  rcases hc.mem_centralCells_or_exists_side (ε := ε)
    (hx.addLinks.central_of_mem_sideRegion hc hm hy) with h | ⟨L', ht, hL', hlt⟩
  · exact mem_iUnion.2 ⟨L.1, y, h, rfl⟩
  · exact absurd hlt (not_lt.2 (he.symm.trans
      (hx.addLinks.sideMargin_eq_of_mem hc hm ht hy hL').symm).le)

omit hx hc

variable {μ : τ → ZMod 2} {hμ : IsSigning g μ}

variable (hμ) in
/-- The open bands. -/
def openBands (x : τ × Fin 10 → ℕ) (q : τ → Option (Fin 3)) (η ε : ℝ) : Set g.space :=
  ⋃ l : SideCircle q hμ, l.band (withLinks x) η ε ''
    (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)

variable [Finite τ] (hm : IsMargin (withLinks x) η (2 * ε))

include hm in
omit [Finite τ] in
/-- The margins of the bands are margins. -/
theorem bandMargin_isMargin (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) :
    IsMargin (withLinks x) η (bandMargin ε t) :=
  hm.mono (bandMargin_mem hε ht).1 (bandMargin_mem hε ht).2

omit [Finite τ] in
/-- The margins grow across the bands. -/
theorem bandMargin_le_iff (hε : 0 < ε) {s t : ℝ} : bandMargin ε s ≤ bandMargin ε t ↔ s ≤ t := by
  simp only [bandMargin, mul_le_mul_iff_of_pos_left hε]
  constructor <;> intro h <;> linarith

include hx hc hm

variable (l : SideCircle q hμ) {p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ}
  (hp : p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2)

include hp

/-- **Bands lie in the outer set.** -/
theorem IsFlatCoordinates.band_mem_outerSet (hε : 0 < ε) :
    l.band (withLinks x) η ε p ∈ outerSet g x η := by
  obtain ⟨L, y, hy, -, he, -⟩ := l.band_spec hx.addLinks hc hm hε hp
  rw [he]
  exact hx.bundle_crushFibres_subset hc hm ⟨.inr L, y, hy, rfl⟩

/-- **A band meets the boundary of the outer set in its two edges.** -/
theorem IsFlatCoordinates.band_mem_outerBoundary_iff (hε : 0 < ε) :
    l.band (withLinks x) η ε p ∈ outerBoundary g x η ↔ |p.2.1| = 1 := by
  obtain ⟨L, y, hy, -, he, hseg⟩ := l.band_spec hx.addLinks hc hm hε hp
  have hη := hm.eta_pos
  have hη' := hm.eta_lt
  have hpart := hx.addLinks.tetrahedronPart_flatSlab (R := {r | |r| = η})
    (fun r hr => show |-r| = η by rwa [abs_neg])
    (fun r hr => (show |r| = η from hr).trans_lt hη') L.1
  have hends := (hx.outer_of_mem_crushFibres hc hm (i := .inr L) hy).2
  have hu := coe_projIcc_half hp.2.1
  have hne := hx.addLinks.sidePoint_ne hc hm hy
  rw [abs_eq zero_le_one]
  constructor
  · intro h
    rw [he] at h
    have hb : y ∈ flatBand (withLinks x) L.1 {r | |r| = η} := hpart.subset h.2
    rcases hends.1 hb with e | e
    · refine .inr ?_
      have e' := congrArg Subtype.val (segPoint_injective hne
        ((hseg.symm.trans e).trans (segPoint_zero _ _).symm))
      rw [hu, Set.Icc.coe_zero] at e'
      linarith
    · refine .inl ?_
      have e' := congrArg Subtype.val (segPoint_injective hne
        ((hseg.symm.trans e).trans (segPoint_one _ _).symm))
      rw [hu, Set.Icc.coe_one] at e'
      linarith
  · intro h
    refine ⟨hx.band_mem_outerSet hc hm l hp hε, ?_⟩
    rw [he]
    refine hpart.superset (hends.2 ?_)
    rcases h with h | h
    · refine .inr (hseg.trans ?_)
      rw [show projIcc (0 : ℝ) 1 zero_le_one ((p.2.1 + 1) / 2) = 1 from Subtype.ext (by
        rw [hu, h, Set.Icc.coe_one]; norm_num), segPoint_one]
      rfl
    · refine .inl (hseg.trans ?_)
      rw [show projIcc (0 : ℝ) 1 zero_le_one ((p.2.1 + 1) / 2) = 0 from Subtype.ext (by
        rw [hu, h, Set.Icc.coe_zero]; norm_num), segPoint_zero]
      rfl

/-- A band point lies in the bundle of its margin and of no smaller one. -/
theorem IsFlatCoordinates.band_mem_bundle_iff (hε : 0 < ε) (hm' : IsMargin (withLinks x) η ε')
    (h : ε' ≤ 2 * ε) :
    l.band (withLinks x) η ε p ∈ (crushFibres hx hc hm').bundle ↔ bandMargin ε p.2.2 ≤ ε' := by
  obtain ⟨L, y, hy, hmar, he, -⟩ := l.band_spec hx.addLinks hc hm hε hp
  rw [he, ← hmar]
  refine ⟨hx.sideMargin_le_of_mem_bundle hc hm hm' h hy, fun hle => ⟨.inr L, y, ?_, rfl⟩⟩
  exact ⟨hle, hy.2⟩

omit hp

/-- **Without the open bands the outer set falls into central regions and bundle.** -/
theorem IsFlatCoordinates.outerSet_diff_openBands (hε : 0 < ε) :
    outerSet g x η \ openBands hμ x q η ε =
      centralRegion (withLinks x) η (bandMargin ε 1) g q ∪
        (crushFibres hx hc (bandMargin_isMargin hm hε
          (show (-1 : ℝ) ∈ Icc (-2) 2 by norm_num))).bundle := by
  set hlo := bandMargin_isMargin hm hε (show (-1 : ℝ) ∈ Icc (-2) 2 by norm_num)
  have hhi := bandMargin_isMargin hm hε (show (1 : ℝ) ∈ Icc (-2) 2 by norm_num)
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨hz, hzb⟩
    rw [hx.outerSet_eq_union hc hhi] at hz
    rcases hz with hz | hz
    · exact .inl hz
    obtain ⟨i, y, hy, rfl⟩ := hz
    rcases i with P | L
    · exact .inr ⟨.inl P, y, hy, rfl⟩
    have hy' : y ∈ sideRegion (withLinks x) q η (bandMargin ε 1) L := hy
    by_cases hlow : sideMargin q L (y : Fin 4 → ℝ) ≤ bandMargin ε (-1)
    · exact .inr ⟨.inr L, y, ⟨hlow, hy'.2⟩, rfl⟩
    rcases hy'.1.lt_or_eq with hlt | heq
    · refine absurd ?_ hzb
      set t := 8 * (sideMargin q L (y : Fin 4 → ℝ) / ε - 1)
      have hmar : sideMargin q L (y : Fin 4 → ℝ) = bandMargin ε t := by
        simp only [t, bandMargin]
        field_simp
        ring
      rw [hmar, bandMargin_le_iff hε, not_le] at hlow
      rw [hmar, ← not_le, bandMargin_le_iff hε, not_le] at hlt
      obtain ⟨l, w, u, hw, hu, hb⟩ := SideCircle.exists_band_eq (hμ := hμ) hx.addLinks hc hm hε
        (sideRegion_mono (bandMargin_mem hε (by norm_num)).2 hy')
        (t := t) ⟨by linarith, by linarith⟩ hmar
      exact mem_iUnion.2 ⟨l, (w, u, t), ⟨hw, hu, hlow, hlt⟩, hb⟩
    · exact .inl (hx.mem_centralRegion_of_sideMargin_eq hc hhi hy' heq)
  · intro z hz
    refine ⟨?_, fun hzb => ?_⟩
    · rcases hz with hz | hz
      exacts [hx.centralRegion_subset_outerSet hc hm.eta_pos hm.eta_lt hz,
        hx.bundle_crushFibres_subset hc hlo hz]
    simp only [openBands, mem_iUnion, mem_image] at hzb
    obtain ⟨l, p, hp, rfl⟩ := hzb
    have hp' : p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2 :=
      ⟨hp.1, hp.2.1, by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
    rcases hz with hz | hz
    · have hmp := bandMargin_isMargin hm hε hp'.2.2
      refine (hx.disjoint_central_bundle hc hmp ?_).le_bot ⟨hz, ?_⟩
      · rw [← not_le, bandMargin_le_iff hε, not_le]
        exact hp.2.2.2
      · exact (hx.band_mem_bundle_iff hc hm l hp' hε hmp (bandMargin_mem hε hp'.2.2).2).2 le_rfl
    · rw [hx.band_mem_bundle_iff hc hm l hp' hε hlo (bandMargin_mem hε (by norm_num)).2,
        bandMargin_le_iff hε] at hz
      linarith [hp.2.2.1]

/-- **The bands reach the central regions in their points on strips.** -/
theorem IsFlatCoordinates.iUnion_band_one (hε : 0 < ε) :
    (⋃ l : SideCircle q hμ, l.band (withLinks x) η ε ''
        (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ {(1 : ℝ)})) =
      centralRegion (withLinks x) η (bandMargin ε 1) g q ∩
        (crushFibres hx hc (bandMargin_isMargin hm hε
          (show (1 : ℝ) ∈ Icc (-2) 2 by norm_num))).bundle := by
  set hhi := bandMargin_isMargin hm hε (show (1 : ℝ) ∈ Icc (-2) 2 by norm_num)
  refine Subset.antisymm ?_ ?_
  · simp only [iUnion_subset_iff, image_subset_iff]
    intro l p hp
    have hp1 : p.2.2 = 1 := hp.2.2
    have hp' : p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2 :=
      ⟨hp.1, hp.2.1, by rw [hp1]; norm_num⟩
    obtain ⟨L, y, hy, hmar, he, -⟩ := l.band_spec hx.addLinks hc hm hε hp'
    rw [hp1] at hmar
    have hy' : y ∈ sideRegion (withLinks x) q η (bandMargin ε 1) L := ⟨hmar.le, hy.2⟩
    rw [mem_preimage, he]
    exact ⟨hx.mem_centralRegion_of_sideMargin_eq hc hhi hy' hmar, .inr L, y, hy', rfl⟩
  · rintro z ⟨hz, hzb⟩
    simp only [centralRegion, mem_iUnion, mem_image] at hz
    obtain ⟨t, y, hy, rfl⟩ := hz
    obtain ⟨L, rfl, hL, hle⟩ := hx.exists_side_of_mem_centralCells hc hhi hy hzb
    obtain ⟨l, w, u, hw, hu, hb⟩ := SideCircle.exists_band_eq (hμ := hμ) hx.addLinks hc hm hε
      (sideRegion_mono (bandMargin_mem hε (by norm_num)).2 hL) (t := 1) (by norm_num)
      (le_antisymm hL.1 hle)
    exact mem_iUnion.2 ⟨l, (w, u, 1), ⟨hw, hu, rfl⟩, hb⟩

omit [Finite τ] in
/-- **A band reaches the bundle in whole fibres**: at a margin of the bundle the start of a band
segment is an end of a fibre, whose point at the time `(u + 1) / 2` is that of the band. -/
theorem IsFlatCoordinates.fibrePoint_band (hinj : g.InjectiveOnInteriors) (hε : 0 < ε)
    (hm' : IsMargin (withLinks x) η ε') {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {u t : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (-2 : ℝ) 2) (hle : bandMargin ε t ≤ ε') :
    ∃ h : l.band (withLinks x) η ε (z, -1, t) ∈ (crushFibres hx hc hm').endSet,
      (crushFibres hx hc hm').fibrePoint
          (⟨_, h⟩, projIcc 0 1 zero_le_one ((u + 1) / 2)) =
        l.band (withLinks x) η ε (z, u, t) := by
  set F := crushFibres hx hc hm'
  have hband : ∀ v, l.band (withLinks x) η ε (z, v, t) = l.bandLine (withLinks x) η ε
      (Complex.arg (planeCircle ⟨z, hz⟩ : ℂ) / (2 * Real.pi) * l.length, v, t) := fun v => by
    simp only [SideCircle.band, dif_pos hz]
  rw [hband, hband]
  set a := Complex.arg (planeCircle ⟨z, hz⟩ : ℂ) / (2 * Real.pi) * l.length
  set L := (l.label ⌊a⌋).1
  have hr : ∀ v ∈ Icc (-1 : ℝ) 1, (a - ⌊a⌋, v, bandMargin ε t) ∈ squareRange (2 * ε) := fun v hv =>
    SideCircle.squareRange_mem hε hv ht
      ⟨sub_nonneg.2 (Int.floor_le a), by linarith [Int.lt_floor_add_one a]⟩
  have h1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨a1, a2, a3, a4⟩ := hx.addLinks.sideSquare_spec hc hm L (hr _ hu)
  obtain ⟨b1, b2, b3, b4⟩ := hx.addLinks.sideSquare_spec hc hm L (hr _ h1)
  obtain ⟨e, e'⟩ := hx.addLinks.sidePoint_eq_of_data hc hm a1 b1
    (by rw [a2]; exact (bandMargin_mem hε ht).1) (b2.trans a2.symm) (b3.trans a3.symm)
  set y := sideSquare (withLinks x) q η L (a - ⌊a⌋) u (bandMargin ε t)
  have hy : y ∈ F.carrier (.inr L) := ⟨a2.trans_le hle, a1.2⟩
  have hfib : ∀ s : unitInterval, F.fibre (.inr L) y s = Quot.mk g.Glued ⟨L.1,
      segPoint (sidePoint (withLinks x) q η L y)
        (sidePoint (withLinks x) q η (rimOther L) y) s⟩ := fun s => rfl
  have h0 : F.fibre (.inr L) y 0 = l.bandLine (withLinks x) η ε (a, -1, t) := by
    rw [hfib, segPoint_zero]
    refine congrArg (fun w => (Quot.mk g.Glued ⟨L.1, w⟩ : g.space)) ?_
    show _ = sideSquare (withLinks x) q η L (a - ⌊a⌋) (-1) (bandMargin ε t)
    rw [b4, show projIcc (0 : ℝ) 1 zero_le_one ((-1 + 1) / 2) = 0 from Subtype.ext (by
      rw [coe_projIcc_half h1, Set.Icc.coe_zero]; norm_num), segPoint_zero, e]
  have hend : l.bandLine (withLinks x) η ε (a, -1, t) ∈ F.endSet := ⟨_, y, hy, .inl h0⟩
  refine ⟨hend, ?_⟩
  rw [F.fibrePoint_eq hinj hy (.inl rfl) (r := ⟨_, hend⟩) h0, hfib, ← a4]
  rfl

end NormalSurfaces
