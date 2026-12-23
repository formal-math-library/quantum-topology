import Canon.Lemmas.RefinedNotions.StringNet.FillingShift
import Canon.Lemmas.RefinedNotions.StringNet.Trim

/-!
# The vertical lines after a change of the height

A surface has discs glued to its boundary circles. The height on the collars is changed, and then
the centres of the discs are pulled up, off the marked points. The vertical lines from the centres
stay on the vertical lines, and only points of the discs come to the part of the collars where the
discs were moved.

## Main results

* `RefinedNotions.StringNet.IsFilling.exists_back_line`: the vertical lines.
* `RefinedNotions.StringNet.IsFilling.mem_disc_of_back_eq`: only points of the discs come there.
-/

namespace RefinedNotions.StringNet

open Set BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet
open scoped Manifold

universe s t

/-- The upper half of the vertical line through the centre of the square. -/
theorem exists_polar_line {s : ℝ} (hs : s ∈ Ioc (1 / 2 : ℝ) 1) :
    ∃ y ≤ 0, polar (proj ⟨1 / 2, y⟩) = ⟨1 / 2, s⟩ := by
  have h : radius 0 = 1 := by simpa using radius_intCast 0
  obtain ⟨y, hy⟩ := exists_radius_eq (r := 2 * (s - 1 / 2)) (by linarith [hs.1])
  refine ⟨y, strictMono_radius.le_iff_le.1 (by linarith [hs.2]), ?_⟩
  rw [polar_half, hy, lineMap_rim, mul_div_cancel_left₀ _ two_ne_zero, add_sub_cancel]

/-- The points of the cylinder that are on this line. -/
theorem exists_polar_half_eq {y : ℝ} (hy : y ≤ 0) :
    ∃ s ∈ Ioc (0 : ℝ) (1 / 2), polar (proj ⟨1 / 2, y⟩) = ⟨1 / 2, 1 / 2 + s⟩ := by
  have h : radius y ≤ 1 :=
    (strictMono_radius.monotone hy).trans_eq (by simpa using radius_intCast 0)
  exact ⟨radius y / 2, ⟨half_pos (radius_pos y), by linarith⟩, by rw [polar_half, lineMap_rim]⟩

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] {T : Type t} [TopologicalSpace T]
  [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type}
  [Fintype A] {c : Collars σ A} {τ : SurfaceOrientation T} {ι : S → T} {h : A → ℂ → T}

namespace IsFilling

variable (H : IsFilling c τ ι h) {f : ℝ ≃o ℝ} {a : A}

omit [Fintype A] in
include H in
/-- A point above the boundary circles is in no disc. -/
theorem map_notMem_disc {y : Cylinder} (hy : 0 < y.2) (b : A) :
    ι (c.map a y) ∉ h b '' unitSquare := by
  rintro ⟨z, hz, e⟩
  obtain rfl | ⟨x, hx, e'⟩ := H.eq_or_exists b hz
  · exact H.apply_ne _ b e.symm
  · obtain ⟨-, rfl⟩ := c.eq_of_map_eq (H.isSurfaceEmbedding.injective (e'.trans e))
    exact hx.not_gt hy

/-- A point above the boundary circles stays. -/
theorem back_pull_of_pos {y : Cylinder} (hy : 0 < y.2) :
    H.back (H.pull (ι (c.map a y))) = c.map a y := by
  rw [H.pull_eq fun b hb => H.map_notMem_disc hy b (image_mono openUnitSquare_subset hb),
    H.back_apply]

/-- The centre comes to the height `-1`. -/
theorem back_pull_centre (g : S → S) :
    H.back (H.pull (fill ι g (h a squareCentre))) = c.map a (proj ⟨1 / 2, -1⟩) := by
  have e := H.pull_ray a (s := 0) ⟨le_rfl, by norm_num⟩
  rw [add_zero, zero_div, add_zero, ← polar_half_neg_one,
    ← H.collar a (proj ⟨1 / 2, -1⟩) (show (-1 : ℝ) ≤ 0 by norm_num)] at e
  rw [fill_of_notMem g fun ⟨x, hx⟩ => H.apply_ne x a hx, squareCentre, e, H.back_apply]

/-- **The vertical lines** stay on the vertical lines. -/
theorem exists_back_line (h0 : 0 ≤ f 0) {s : ℝ} (hs : s ∈ Icc (1 / 2 : ℝ) 1) : ∃ y ≤ f 0,
    H.back (H.pull (fill ι (c.shift f) (h a ⟨1 / 2, s⟩))) = c.map a (proj ⟨1 / 2, y⟩) := by
  rcases hs.1.eq_or_lt with rfl | hs'
  · exact ⟨-1, by linarith, H.back_pull_centre _⟩
  obtain ⟨y, hy, e⟩ := exists_polar_line ⟨hs', hs.2⟩
  rw [← e, ← H.collar a _ hy, fill_apply H.isSurfaceEmbedding.injective, c.shift_map]
  rcases le_or_gt (f y) 0 with hf | hf
  · obtain ⟨r, hr, e₁⟩ := exists_polar_half_eq hf
    obtain ⟨z, hz, e₂⟩ := exists_polar_line (s := 3 / 4 + r / 2)
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    refine ⟨z, hz.trans h0, ?_⟩
    rw [show heightMap f (proj ⟨1 / 2, y⟩) = proj ⟨1 / 2, f y⟩ from rfl,
      H.collar a (proj ⟨1 / 2, f y⟩) hf, e₁, H.pull_ray a ⟨hr.1.le, hr.2⟩, ← e₂,
      ← H.collar a (proj ⟨1 / 2, z⟩) hz, H.back_apply]
  · exact ⟨f y, f.monotone hy, H.back_pull_of_pos hf⟩

/-- **Only points of the discs** come to the part of the collars where the discs were moved. -/
theorem mem_disc_of_back_eq (h0 : 0 ≤ f 0) {x : T}
    (hx : H.pull (fill ι (c.shift f) x) ∉ range fun a => h a squareCentre) {y : Cylinder}
    (e : H.back (H.pull (fill ι (c.shift f) x)) = c.map a y) (hy : y.2 ≤ f 0) :
    x ∈ h a '' unitSquare := by
  have e' : H.pull (fill ι (c.shift f) x) = ι (c.map a y) := by rw [← e, H.apply_back hx]
  have key : ∀ z : Cylinder, z.2 ≤ f 0 → fill ι (c.shift f) x = ι (c.map a z) →
      x ∈ h a '' unitSquare := fun z hz ez => by
    by_cases hx' : x ∈ range ι
    · obtain ⟨x, rfl⟩ := hx'
      rw [fill_apply H.isSurfaceEmbedding.injective] at ez
      obtain rfl := c.shift_eq_map_iff.1 (H.isSurfaceEmbedding.injective ez)
      have hz' : (heightMap f.symm z).2 ≤ 0 := f.symm_apply_le.2 hz
      exact ⟨_, polar_mem hz', (H.collar a _ hz').symm⟩
    · exact (hx' ⟨_, (ez.symm.trans (fill_of_notMem _ hx'))⟩).elim
  rcases le_or_gt y.2 0 with hy0 | hy0
  · rw [H.collar a y hy0] at e'
    obtain ⟨z, hz, ez⟩ := (H.pull_mem_iff a (fill ι (c.shift f) x)).1
      ⟨_, polar_mem hy0, e'.symm⟩
    obtain rfl | ⟨w, hw, ew⟩ := H.eq_or_exists a hz
    · by_cases hx' : x ∈ range ι
      · obtain ⟨x, rfl⟩ := hx'
        rw [fill_apply H.isSurfaceEmbedding.injective] at ez
        exact (H.apply_ne _ a ez.symm).elim
      · exact ⟨_, hz, ez.trans (fill_of_notMem _ hx')⟩
    · exact key w (hw.trans h0) (ez.symm.trans ew.symm)
  · refine key y hy (H.pull.injective (e'.trans ?_))
    rw [H.pull_eq fun b hb => H.map_notMem_disc hy0 b (image_mono openUnitSquare_subset hb)]

end IsFilling

end RefinedNotions.StringNet
