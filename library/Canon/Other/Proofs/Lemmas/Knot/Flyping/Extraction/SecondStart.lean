import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.CornerParity
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.StripAlong

/-!
# An upright node on a level step

Where the spokes of a strip along the link of a layout point up around a node inside a level step,
as at the visits of the other drawing, the moved strip keeps off the lower half space. Where two
strips are the white and the black cells of a frame and share an upright spoke there, the first
one vertical and the second crossing it, the cells have a corner germ.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.StripAlong.eventually_upright`
* `Canon.UnorientedDiagram.Layout.IsValid.StripAlong.exists_cornerGerm`
-/

noncomputable section

namespace Canon.UnorientedDiagram.Layout.IsValid.StripAlong

open Finset Canon Canon.Flyping TriangleSurface PLDisc Filter
open scoped Topology

private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {D : UnorientedDiagram} {P : D.Layout} {hP : P.IsValid} {h : D.IsAlternating}
  {hsph : (Frame.ofDiagram h).IsSpherical} {hred : (Frame.ofDiagram h).IsReduced}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N] {Z : Finset (ι × Fin N)}
  {p : ι → ℤ → Space} {S : Bool → ι → ℤ → Space} {c : Bool} {T : Finset (Finset Space)}
  (hS : hP.StripAlong h hsph hred Z p S c T)
include hS

/-- **An upright node** inside a level step. -/
theorem eventually_upright (i : ι) (k : ℤ) (y : Fin D.numCrossings × Fin 4) {a : ℕ} (h1 : 0 < a)
    (h2 : a + 1 < P.routeLength y)
    (hy : p i k ∈ openSegment ℝ (P.spotPoint (P.routeSpot y a))
      (P.spotPoint (P.routeSpot y (a + 1))))
    (hpos : ∀ j ∈ Set.Icc (k - 1) (k + 1), 0 < S c i j 2) :
    ∀ᶠ q : Space → Space in 𝓝 id, (∀ v ∈ (hP.layoutCells h hsph hred).linkSet, q v = v) →
      Set.InjOn q (vertices T : Set Space) → IsEmbedded (T.image (Finset.image q)) id →
      MeetsOnlyIn (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space)) {X | X 2 ≤ 0}
        (hP.layoutCells h hsph hred).linkSet (p i k) := by
  have hlt : a < P.routeLength y := by omega
  obtain ⟨-, -, a2⟩ := coord_routeSpot (P := P) h1 hlt
  obtain ⟨-, -, b2⟩ := coord_routeSpot (P := P) (show 0 < a + 1 by omega) h2
  set u := P.spotPoint (P.routeSpot y a)
  set w := P.spotPoint (P.routeSpot y (a + 1))
  have hne : w ≠ u := hP.spotPoint_succ_ne hlt
  have hsub : segment ℝ u w ⊆ (hP.layoutCells h hsph hred).linkSet :=
    hP.segment_subset_linkSet h hsph hred hlt
  have hmem : p i k ∈ segment ℝ u w := openSegment_subset_segment ℝ _ _ hy
  obtain ⟨α, β, hα, hβ, hab, hpk⟩ := hy
  obtain rfl : α = 1 - β := by linarith
  have hu : u - p i k = (-β) • (w - u) := by rw [← hpk]; module
  have hw : w - p i k = (1 - β) • (w - u) := by rw [← hpk]; module
  have hwu : w - u ≠ 0 := sub_ne_zero.2 hne
  refine (hS.eventually_separated i k (u := u) (w := w)
    (((convex_segment u w).segment_subset hmem (left_mem_segment ℝ u w)).trans hsub)
    (((convex_segment u w).segment_subset hmem (right_mem_segment ℝ u w)).trans hsub)
    (fun e => ?_) (fun e => ?_) (fun r hr e => ?_) (l := heightForm 1) ?_ (by simp [a2])
    (by simp [b2]) fun j hj _ => by simpa [contLinear_heightForm] using hpos j hj).mono
      fun q hq x z v => (hq x z v).mono (.of_forall fun X hX => by simpa using hX)
  · exact smul_ne_zero (neg_ne_zero.2 hβ.ne') hwu (hu ▸ sub_eq_zero.2 e)
  · exact smul_ne_zero hα.ne' hwu (hw ▸ sub_eq_zero.2 e)
  · rw [hu, hw, smul_smul] at e
    have := smul_left_injective ℝ hwu e
    nlinarith [mul_pos hr hβ]
  · simp [← hpk, a2, b2]

omit hS

/-- The points of the complex of embedded triangles are those of the triangles. -/
private theorem mem_space_complex {T : Finset (Finset Space)}
    (hT : IsEmbedded T id) {y : Space} :
    y ∈ hT.complex.space ↔ ∃ t ∈ T, y ∈ convexHull ℝ (t : Set Space) := by
  have hKf : ∀ s, s ∈ hT.complex.faces ↔ _ := fun _ => IsEmbedded.mem_complex
  rw [Geometry.SimplicialComplex.mem_space_iff]
  exact ⟨fun ⟨f, hf, hyf⟩ => have ⟨_, t, ht, hft⟩ := (hKf f).1 hf
      ⟨t, ht, convexHull_mono (Finset.coe_subset.2 hft) hyf⟩,
    fun ⟨t, ht, hyt⟩ => ⟨t, (hKf t).2 ⟨Finset.card_pos.1 (by
      rw [hT.card_eq t ht]; norm_num), t, ht, subset_rfl⟩, hyt⟩⟩

/-- The two forms of a level step at a node inside it: one vanishes on the step and one tells
the neighbours of the node apart. -/
private theorem exists_stepForms (hS : hP.StripAlong h hsph hred Z p S c T) (i : ι) (k : ℤ)
    (y : Fin D.numCrossings × Fin 4) {a : ℕ} (h1 : 0 < a) (h2 : a + 1 < P.routeLength y)
    (hy : p i k ∈ openSegment ℝ (P.spotPoint (P.routeSpot y a))
      (P.spotPoint (P.routeSpot y (a + 1)))) :
    ∃ (L A : Space →ᴬ[ℝ] ℝ) (β s s' : ℝ), s * s' < 0 ∧
      (∀ w, L.contLinear w = latticeCoord 0 (P.routeStep y a + 1) w) ∧
      (∀ w, A.contLinear w = latticeCoord 0 (P.routeStep y a) w) ∧
      (p i k 2 = 0 ∧ L (p i k) = 0 ∧ A (p i k) = β) ∧
      (p i (k - 1) 2 = 0 ∧ L (p i (k - 1)) = 0 ∧ A (p i (k - 1)) = β + s) ∧
      p i (k + 1) 2 = 0 ∧ L (p i (k + 1)) = 0 ∧ A (p i (k + 1)) = β + s' := by
  have hlt : a < P.routeLength y := by omega
  obtain ⟨ua, ub, uc⟩ := coord_routeSpot (P := P) h1 hlt
  obtain ⟨wa, wb, wc⟩ := coord_routeSpot (P := P) (show 0 < a + 1 by omega) h2
  rw [routePoint_succ hlt] at wa wb
  obtain ⟨L, hL, hL'⟩ := exists_latticeForm (P.routePoint y a) (P.routeStep y a + 1)
  obtain ⟨A, hA, hA'⟩ := exists_latticeForm (P.routePoint y a) (P.routeStep y a)
  set u := P.spotPoint (P.routeSpot y a)
  set w := P.spotPoint (P.routeSpot y (a + 1))
  obtain ⟨hAu, hLu⟩ := latticeCoord_of_step (v := P.routePoint y a) (d := P.routeStep y a)
    (l := 0) (X := u) (by simp [ua]) (by simp [ub])
  obtain ⟨hAw, hLw⟩ := latticeCoord_of_step (v := P.routePoint y a) (d := P.routeStep y a)
    (l := 1) (X := w) (by simp [wa]) (by simp [wb])
  rw [← hA] at hAu hAw
  rw [← hL] at hLu hLw
  have hne : w ≠ u := hP.spotPoint_succ_ne hlt
  have hsub : segment ℝ u w ⊆ (hP.layoutCells h hsph hred).linkSet :=
    hP.segment_subset_linkSet h hsph hred hlt
  have hmem : p i k ∈ segment ℝ u w := openSegment_subset_segment ℝ _ _ hy
  obtain ⟨α, β, hα, hβ, hab, hpk⟩ := hy
  obtain rfl : α = 1 - β := by linarith
  have hu : u - p i k = (-β) • (w - u) := by rw [← hpk]; module
  have hw' : w - p i k = (1 - β) • (w - u) := by rw [← hpk]; module
  have hwu : w - u ≠ 0 := sub_ne_zero.2 hne
  -- the neighbours are on the line of the step, on the two sides
  obtain ⟨s, s', hss, hm, hp'⟩ : ∃ s s' : ℝ, s * s' < 0 ∧
      p i (k - 1) = p i k + s • (w - u) ∧ p i (k + 1) = p i k + s' • (w - u) := by
    obtain ⟨s, t, hs, ht, g | g⟩ := hS.exists_directions i k (u := u) (w := w)
      (((convex_segment u w).segment_subset hmem (left_mem_segment ℝ u w)).trans hsub)
      (((convex_segment u w).segment_subset hmem (right_mem_segment ℝ u w)).trans hsub)
      (fun e => smul_ne_zero (neg_ne_zero.2 hβ.ne') hwu (hu ▸ sub_eq_zero.2 e))
      (fun e => smul_ne_zero hα.ne' hwu (hw' ▸ sub_eq_zero.2 e)) (fun r hr e => by
        rw [hu, hw', smul_smul] at e
        have := smul_left_injective ℝ hwu e
        nlinarith [mul_pos hr hβ])
    · rw [hu, hw', smul_smul, smul_smul, sub_eq_iff_eq_add', sub_eq_iff_eq_add'] at g
      exact ⟨_, _, by nlinarith [mul_pos (mul_pos hs ht) (mul_pos hβ hα)], g.1, g.2⟩
    · rw [hu, hw', smul_smul, smul_smul, sub_eq_iff_eq_add', sub_eq_iff_eq_add'] at g
      exact ⟨_, _, by nlinarith [mul_pos (mul_pos hs ht) (mul_pos hβ hα)], g.1, g.2⟩
  have hx2 : p i k 2 = 0 := by simp [← hpk, uc, wc]
  have hxL : L (p i k) = 0 := by
    rw [show p i k = u + β • (w - u) by rw [← hpk]; module, affine_apply_add_smul,
      affine_contLinear_sub, hLu, hLw]
    simp
  have hxA : A (p i k) = β := by
    rw [show p i k = u + β • (w - u) by rw [← hpk]; module, affine_apply_add_smul,
      affine_contLinear_sub, hAu, hAw]
    simp
  have hcore : ∀ {j : ℤ} {r : ℝ}, p i j = p i k + r • (w - u) →
      p i j 2 = 0 ∧ L (p i j) = 0 ∧ A (p i j) = β + r := fun {j r} e => by
    refine ⟨by simp [e, hx2, uc, wc], ?_, ?_⟩
    · rw [e, affine_apply_add_smul, affine_contLinear_sub, hxL, hLu, hLw]
      simp
    · rw [e, affine_apply_add_smul, affine_contLinear_sub, hxA, hAu, hAw]
      simp
  obtain ⟨m2, mL, mA⟩ := hcore hm
  obtain ⟨q2, qL, qA⟩ := hcore hp'
  exact ⟨L, A, β, s, s', hss, hL', hA', ⟨hx2, hxL, hxA⟩, ⟨m2, mL, mA⟩, q2, qL, qA⟩

/-- The cells near a strip vertex as two pairs of triangles. -/
private theorem eventually_corner_iff {K : Geometry.SimplicialComplex ℝ Space} {Q : Set Space}
    {x e₀ e₁ f₀ m f₁ : Space} (hv : IsStripVertex K Q x e₀ e₁ f₀ m f₁) {T : Finset (Finset Space)}
    (hK : ∀ z, z ∈ K.space ↔ ∃ t ∈ T, z ∈ convexHull ℝ (t : Set Space)) :
    ∀ᶠ z in 𝓝 x, (∃ t ∈ T, z ∈ convexHull ℝ (t : Set Space)) ↔ ∃ b : Bool,
      z ∈ convexHull ℝ {x, bif b then e₁ else e₀, bif b then f₁ else f₀} ∨
      z ∈ convexHull ℝ {x, bif b then f₁ else f₀, m} := by
  refine hv.near.mono fun z hz => (hK z).symm.trans (hz.trans ?_)
  simp only [Bool.exists_bool, cond_false, cond_true, Set.pair_comm m f₁]
  tauto

/-- **A corner germ at a shared upright spoke.** -/
theorem exists_cornerGerm {C' : Type*} {F' : Frame C'}
    {B : FrameCells F' Space} (hw : hP.StripAlong h hsph hred Z p S true B.whiteTriangles)
    (hb : hP.StripAlong h hsph hred Z p S false B.mirror.whiteTriangles) (i : ι) {k : ℤ}
    (hk : Even k) (y : Fin D.numCrossings × Fin 4) {a : ℕ} (h1 : 0 < a)
    (h2 : a + 1 < P.routeLength y)
    (hy : p i k ∈ openSegment ℝ (P.spotPoint (P.routeSpot y a))
      (P.spotPoint (P.routeSpot y (a + 1))))
    (hup : ∀ c, ∀ j ∈ Set.Icc (k - 1) (k + 1), 0 < S c i j 2) (hshared : S false i k = S true i k)
    (hvert : ∀ d, ∀ j ∈ Set.Icc (k - 1) (k + 1), latticeCoord 0 d (S true i j) = 0)
    (hcross : latticeCoord 0 (P.routeStep y a + 1) (S false i (k - 1)) *
      latticeCoord 0 (P.routeStep y a + 1) (S false i (k + 1)) < 0) :
    ∃ G : B.CornerGerm (p i k), G.height = heightForm 1 := by
  classical
  obtain ⟨L, A, β, s, s', hss, hL', hA', ⟨hx2, hxL, hxA⟩, ⟨m2, mL, mA⟩, q2, qL, qA⟩ :=
    exists_stepForms hw i k y h1 h2 hy
  have add : ∀ (l : Space →ᴬ[ℝ] ℝ) (v e : Space), l (v + e) = l v + l.contLinear e := fun l v e =>
    by simpa using affine_apply_add_smul l v e 1
  have jm : k - 1 ∈ Set.Icc (k - 1) (k + 1) := ⟨le_rfl, by omega⟩
  have j0 : k ∈ Set.Icc (k - 1) (k + 1) := ⟨by omega, by omega⟩
  have jp : k + 1 ∈ Set.Icc (k - 1) (k + 1) := ⟨by omega, le_rfl⟩
  obtain ⟨j₀, j₁, hv, e₀, e₁⟩ := hw.exists_isStripVertex i k
  obtain ⟨j₀', j₁', hv', e₀', e₁'⟩ := hb.exists_isStripVertex i k
  rw [if_pos hk] at e₀ e₁ e₀' e₁'
  subst e₀ e₁ e₀' e₁'
  let lb := latticeCoord 0 (P.routeStep y a + 1) (S false i (k + 1))
  refine ⟨{
    spoke := p i k + S true i k
    core := fun b => bif b then p i (k + 1) else p i (k - 1)
    straight := fun b => bif b then p i (k + 1) + S true i (k + 1)
      else p i (k - 1) + S true i (k - 1)
    bent := fun b => bif b then p i (k + 1) + S false i (k + 1)
      else p i (k - 1) + S false i (k - 1)
    height := heightForm 1
    plane := lb • L
    along := s' • (A - ContinuousAffineMap.const ℝ Space β)
    height_self := by simp [hx2]
    height_core := fun b => by cases b <;> simp [m2, q2]
    height_spoke := by simpa [hx2] using hup true k j0
    height_straight := fun b => by
      cases b
      · simpa [m2] using hup true _ jm
      · simpa [q2] using hup true _ jp
    height_bent := fun b => by
      cases b
      · simpa [m2] using hup false _ jm
      · simpa [q2] using hup false _ jp
    plane_self := by simp [hxL]
    plane_core := fun b => by cases b <;> simp [mL, qL]
    plane_spoke := by simp [add L, hxL, hL', hvert _ k j0]
    plane_straight := fun b => by
      cases b <;> simp [add L, mL, qL, hL', hvert _ _ jm, hvert _ _ jp]
    plane_bent_false := by
      simpa [add L, mL, hL', lb, mul_comm] using hcross
    plane_bent_true := by
      simpa [add L, qL, hL', lb] using right_ne_zero_of_mul hcross.ne
    along_self := by simp [hxA]
    along_spoke := by simp [add A, hxA, hA', hvert _ k j0]
    along_core_false := by simpa [mA, mul_comm] using hss
    along_core_true := by simpa [qA] using right_ne_zero_of_mul hss.ne
    along_straight := by
      simpa [add A, qA, hA', hvert _ _ jp] using right_ne_zero_of_mul hss.ne
    white_iff := ?_
    black_iff := ?_ }, rfl⟩
  · refine (eventually_corner_iff hv fun z => mem_space_complex _).mono fun z hz => ?_
    refine Iff.trans ⟨fun ⟨l, t, ht, hzt⟩ => ⟨t, FrameCells.mem_whiteTriangles.2 ⟨l, ht⟩, hzt⟩,
      fun ⟨t, ht, hzt⟩ => have ⟨l, hl⟩ := FrameCells.mem_whiteTriangles.1 ht; ⟨l, t, hl, hzt⟩⟩ hz
  · rw [← hshared]
    refine (eventually_corner_iff hv' fun z => mem_space_complex _).mono fun z hz => ?_
    refine Iff.trans ⟨fun ⟨l, t, ht, hzt⟩ => ⟨t, FrameCells.mem_whiteTriangles.2 ⟨l, ht⟩, hzt⟩,
      fun ⟨t, ht, hzt⟩ => have ⟨l, hl⟩ := FrameCells.mem_whiteTriangles.1 ht; ⟨l, t, hl, hzt⟩⟩ hz

end Canon.UnorientedDiagram.Layout.IsValid.StripAlong
