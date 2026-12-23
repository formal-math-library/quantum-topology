/-
The ends of a tube and the boundaries of two discs.
-/
import Canon.Lemmas.NormalSurfaces.Tube.Piece
import Canon.Lemmas.Surface.PolygonSurface.Arcs

/-!
# The ends of the strip

The two ends of the strip of a tube run once round the traces of its two flat discs.  Two loops
with one image and one base point differ by a change of time, forwards or backwards.

## Main results

* `NormalSurfaces.exists_follow`: the change of time.
* `NormalSurfaces.image_tubeEnd_start`, `NormalSurfaces.image_tubeEnd_finish`: the two ends.
-/

open Set NormalSurface Surface

namespace NormalSurfaces

/-- Loops with one image and one base point differ by a change of time. -/
theorem exists_follow {Y : Type*} [TopologicalSpace Y] [T2Space Y] {a b : ℝ → Y}
    (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1))
    (hai : InjOn a (Ico 0 1)) (hbi : InjOn b (Ico 0 1)) (ha1 : a 1 = a 0) (hb1 : b 1 = b 0)
    (h0 : b 0 = a 0) (himg : a '' Icc 0 1 = b '' Icc 0 1) :
    ∃ (e : Bool) (v : ℝ → ℝ), ContinuousOn v (Icc 0 1) ∧ v 0 = 0 ∧ v 1 = 1 ∧
      StrictMonoOn v (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, a (v t) = b (turnParam e t) := by
  classical
  have hends : ∀ t, t = 0 ∨ t = 1 → a t = a 0 ∧ b t = a 0 := by
    rintro t (rfl | rfl)
    exacts [⟨rfl, h0⟩, ⟨ha1, hb1.trans h0⟩]
  have hinner : ∀ t ∈ Ioo (0 : ℝ) 1, a t ≠ a 0 ∧ b t ≠ a 0 := fun t ht =>
    ⟨fun e => ht.1.ne' (hai (Ioo_subset_Ico_self ht) (left_mem_Ico.2 one_pos) e),
      fun e => ht.1.ne' (hbi (Ioo_subset_Ico_self ht) (left_mem_Ico.2 one_pos) (e.trans h0.symm))⟩
  have hcase : ∀ t ∈ Icc (0 : ℝ) 1, (t = 0 ∨ t = 1) ∨ t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact Or.inl (Or.inl h.symm)
    · rcases eq_or_lt_of_le ht.2 with h' | h'
      exacts [Or.inl (Or.inr h'), Or.inr ⟨h, h'⟩]
  have hex : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Ioo (0 : ℝ) 1, a s = b t := fun t ht => by
    obtain ⟨s, hs, e⟩ := himg.superset (mem_image_of_mem b (Ioo_subset_Icc_self ht))
    refine ⟨s, (hcase s hs).resolve_left fun h => ?_, e⟩
    exact (hinner t ht).2 (e.symm.trans (hends s h).1)
  choose! u hum hue using hex
  have hui : InjOn u (Ioo (0 : ℝ) 1) := fun s hs t ht e =>
    hbi (Ioo_subset_Ico_self hs) (Ioo_subset_Ico_self ht) (by rw [← hue s hs, e, hue t ht])
  have hus : SurjOn u (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) := fun s hs => by
    obtain ⟨t, ht, e⟩ := himg.subset (mem_image_of_mem a (Ioo_subset_Icc_self hs))
    have ht' := (hcase t ht).resolve_left fun h => (hinner s hs).1 (e.symm.trans (hends t h).2)
    exact ⟨t, ht', hai (Ioo_subset_Ico_self (hum t ht')) (Ioo_subset_Ico_self hs)
      ((hue t ht').trans e)⟩
  have huc : ContinuousOn u (Ioo (0 : ℝ) 1) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    obtain ⟨U, hU, hU'⟩ := (continuousOn_iff_isClosed.1 hb) (a '' (C ∩ Icc 0 1))
      ((isCompact_Icc.inter_left hC).image_of_continuousOn (ha.mono inter_subset_right)).isClosed
    refine ⟨U, hU, Set.ext fun t => ⟨fun ⟨h1, ht⟩ => ⟨?_, ht⟩, fun ⟨h1, ht⟩ => ⟨?_, ht⟩⟩⟩
    · exact ((Set.ext_iff.1 hU' t).1 ⟨⟨u t, ⟨h1, Ioo_subset_Icc_self (hum t ht)⟩, hue t ht⟩,
        Ioo_subset_Icc_self ht⟩).1
    · obtain ⟨⟨s, ⟨hsC, hs⟩, e⟩, -⟩ := (Set.ext_iff.1 hU' t).2 ⟨h1, Ioo_subset_Icc_self ht⟩
      have hs' := (hcase s hs).resolve_left fun h => (hinner t ht).2 (e.symm.trans (hends s h).1)
      rw [mem_preimage, hai (Ioo_subset_Ico_self (hum t ht)) (Ioo_subset_Ico_self hs')
        ((hue t ht).trans e.symm)]
      exact hsC
  obtain ⟨e, v, hvc, hv0, hv1, hvm, -, -, hvu⟩ :=
    exists_extension_Ioo (fun t ht => hum t ht) hui hus huc
  refine ⟨e, v, hvc, hv0, hv1, hvm, fun t ht => ?_⟩
  rcases hcase t ht with h | h
  · have h1 : turnParam e t = 0 ∨ turnParam e t = 1 := by
      rcases h with rfl | rfl <;> cases e <;> simp [turnParam]
    rw [(hends _ h1).2]
    refine (hends _ ?_).1
    rcases h with rfl | rfl
    exacts [Or.inl hv0, Or.inr hv1]
  · have hh := hue _ (turnParam_mem_Ioo (b := e).2 h)
    rwa [← hvu _ (turnParam_mem_Ioo.2 h), turnParam_self] at hh

variable {π : Equiv.Perm (Fin 4)} {c d : Fin 4 → ℝ} {r : ℝ}

/-- A loop of the strip at a constant height is simple. -/
theorem injOn_tubePoint_loop {C D : Fin 4 → ℝ} (hT : IsTube C D r) {U : ℝ}
    (hU : U ∈ Icc (0 : ℝ) 3) : InjOn (fun s => tubePoint (π := π) hT ⟨s, U⟩) (Ico 0 1) := by
  intro s hs t ht e
  have he : tubeCoords C D r s U = tubeCoords C D r t U := funext fun k => by
    have := congrArg (fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) (π k)) e
    simpa only [tubePoint_apply hT (z := ⟨s, U⟩) hU, tubePoint_apply hT (z := ⟨t, U⟩) hU] using this
  obtain ⟨⟨m, hm⟩, -⟩ := hT.tubeCoords_inj hU hU he
  obtain rfl : m = 0 := by
    have hlo : (-1 : ℝ) < m := by linarith [hs.1, ht.2]
    have hhi : (m : ℝ) < 1 := by linarith [hs.2, ht.1]
    norm_cast at hlo hhi
    omega
  simpa using hm

/-- The loop is closed. -/
theorem tubePoint_one {C D : Fin 4 → ℝ} (hT : IsTube C D r) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 3) :
    tubePoint (π := π) hT ⟨1, u⟩ = tubePoint (π := π) hT ⟨0, u⟩ := by
  refine stdSimplex.ext (funext fun i => ?_)
  obtain ⟨k, rfl⟩ := π.surjective i
  rw [tubePoint_apply hT (z := ⟨1, u⟩) hu, tubePoint_apply hT (z := ⟨0, u⟩) hu,
    tubeCoords_one]

variable (h : IsTubeData π c d r)
include h

/-- The first end of the strip is on the first flat disc. -/
theorem affineValue_tubePoint_start (s : ℝ) :
    affineValue c (tubePoint (π := π) (isTube_of_isTubeData h) ⟨s, 0⟩) = 0 := by
  have hc : c (π 1) - c (π 0) ≠ 0 := by linarith [h.2.1, h.2.2.1]
  rw [affineValue_eq_mul π c hc]
  simp [tubePoint_apply (isTube_of_isTubeData h) (z := ⟨s, 0⟩) (left_mem_Icc.2 (by norm_num)),
    tubeCoords, tubeShare, flatCoords]

/-- The second end of the strip is on the second flat disc. -/
theorem affineValue_tubePoint_finish (s : ℝ) :
    affineValue d (tubePoint (π := π) (isTube_of_isTubeData h) ⟨s, 3⟩) = 0 := by
  have hd : d (π 1) - d (π 0) ≠ 0 := by linarith [h.2.2.2.1, h.2.2.2.2.1]
  rw [affineValue_eq_mul π d hd]
  simp [tubePoint_apply (isTube_of_isTubeData h) (z := ⟨s, 3⟩) (right_mem_Icc.2 (by norm_num)),
    tubeCoords, tubeShare, flatCoords]
  norm_num

/-- A boundary point on a flat disc is on the end of the strip at that disc. -/
theorem exists_end_of_zero {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ simplexBoundary)
    (h0 : affineValue c x = 0 ∨ affineValue d x = 0) :
    (affineValue c x = 0 ∧ ∃ s ∈ Icc (0 : ℝ) 1,
      tubePoint (π := π) (isTube_of_isTubeData h) ⟨s, 0⟩ = x) ∨
    (affineValue d x = 0 ∧ ∃ s ∈ Icc (0 : ℝ) 1,
      tubePoint (π := π) (isTube_of_isTubeData h) ⟨s, 3⟩ = x) := by
  have hm : x ∈ tubedModel π c d r := ((tubedModel_inter_simplexBoundary h).superset ⟨h0, hx⟩).1
  rw [← image_tubeStrip h] at hm
  obtain ⟨z, hz, rfl⟩ := hm
  rcases (tubePoint_mem_simplexBoundary_iff _ hz.2).1 hx with e | e
  · refine Or.inl ⟨?_, z.re, hz.1, congrArg _ (Complex.ext rfl e.symm)⟩
    rw [show z = ⟨z.re, 0⟩ from Complex.ext rfl e]
    exact affineValue_tubePoint_start h _
  · refine Or.inr ⟨?_, z.re, hz.1, congrArg _ (Complex.ext rfl e.symm)⟩
    rw [show z = ⟨z.re, 3⟩ from Complex.ext rfl e]
    exact affineValue_tubePoint_finish h _

/-- **The first end of the strip runs round the trace of the first disc.** -/
theorem image_tubeEnd_start :
    (fun s => tubePoint (π := π) (isTube_of_isTubeData h) ⟨s, 0⟩) '' Icc 0 1 =
      {x | affineValue c x = 0} ∩ simplexBoundary := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨s, -, rfl⟩
    exact ⟨affineValue_tubePoint_start h s,
      (tubePoint_mem_simplexBoundary_iff _ (left_mem_Icc.2 (by norm_num))).2 (Or.inl rfl)⟩
  · rcases exists_end_of_zero h hx.2 (Or.inl hx.1) with ⟨-, he⟩ | ⟨e, -⟩
    · exact he
    · exact absurd e (h.2.2.2.2.2.1 x hx.1)

/-- **The second end of the strip runs round the trace of the second disc.** -/
theorem image_tubeEnd_finish :
    (fun s => tubePoint (π := π) (isTube_of_isTubeData h) ⟨s, 3⟩) '' Icc 0 1 =
      {x | affineValue d x = 0} ∩ simplexBoundary := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨s, -, rfl⟩
    exact ⟨affineValue_tubePoint_finish h s,
      (tubePoint_mem_simplexBoundary_iff _ (right_mem_Icc.2 (by norm_num))).2 (Or.inr rfl)⟩
  · rcases exists_end_of_zero h hx.2 (Or.inr hx.1) with ⟨e, -⟩ | ⟨-, he⟩
    · exact absurd hx.1 (h.2.2.2.2.2.1 x e)
    · exact he

/-- The ends of the seam are on the edge of the tube. -/
theorem tubePoint_seam_mem_edge {U : ℝ} (hU : U = 0 ∨ U = 3) :
    tubePoint (π := π) (isTube_of_isTubeData h) ⟨0, U⟩ ∈ edgeOf (π 0) (π 1) := by
  have hT := isTube_of_isTubeData h
  intro i hi0 hi1
  obtain ⟨k, rfl⟩ := π.surjective i
  rw [tubePoint_apply hT (z := ⟨0, U⟩) (by rcases hU with rfl | rfl <;> norm_num)]
  have hk : k = 2 ∨ k = 3 := by
    have h0 : k ≠ 0 := fun e => hi0 (e ▸ rfl)
    have h1 : k ≠ 1 := fun e => hi1 (e ▸ rfl)
    omega
  rcases hU with rfl | rfl
  · rcases hk with rfl | rfl
    exacts [hT.tubeCoords_seam_start.1, hT.tubeCoords_seam_start.2]
  · have e := IsTube.tubeCoords_swap (d ∘ π) (c ∘ π) r 0 0
    rw [sub_zero] at e
    change tubeCoords (c ∘ π) (d ∘ π) r 0 3 k = 0
    rw [e]
    rcases hk with rfl | rfl
    exacts [hT.symm.tubeCoords_seam_start.1, hT.symm.tubeCoords_seam_start.2]

end NormalSurfaces
