/-
A round annulus cut along one spanning arc is a square.
-/
import Canon.Lemmas.Jordan.SpanningArc
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.RectModel

/-!
# The annulus cut along a spanning arc

The annulus theorem, with a second spanning arc apart from the given one, straightens the given arc
to a fibre of `Circle × [0, 1]`, and a square wraps onto this product with the fibre under two
opposite sides and the rims under the other two.

## Main results

* `Manifold3.Hyperbolisation.exists_spanning_arc_model`: the square.

This file contains auxiliary lemmas only.
-/

open Set Metric Function Topology
open Canon (continuousOn_invFunOn)
open Jordan (IsArc)

noncomputable section

namespace Manifold3.Hyperbolisation

/-- The closed round annulus between radii one and two. -/
abbrev roundAnnulus : Set ℂ := closedBall 0 2 \ ball 0 1

/-- A point is in the round annulus if its norm is between one and two. -/
theorem mem_roundAnnulus {z : ℂ} : z ∈ roundAnnulus ↔ 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := by
  rw [mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt, and_comm]

variable {L : Set ℂ} {p q : ℂ}

/-- **The annulus cut along a spanning arc is a square.** -/
theorem exists_spanning_arc_model (hL : IsArc L p q) (hp : ‖p‖ = 1) (hq : ‖q‖ = 2)
    (hin : ∀ z ∈ L, z = p ∨ z = q ∨ 1 < ‖z‖ ∧ ‖z‖ < 2) :
    ∃ h : modelSquare → roundAnnulus, IsCutMap h (Subtype.val ⁻¹' L) ∧
      ∀ z, (‖(h z : ℂ)‖ = 1 ↔ (z.1 : ℝ) = -1) ∧ (‖(h z : ℂ)‖ = 2 ↔ (z.1 : ℝ) = 1) ∧
        ((h z : ℂ) ∈ L ↔ |(z.2 : ℝ)| = 1) := by
  classical
  obtain ⟨L', u, hL', hLL', hin'⟩ := Jordan.exists_second_arc hL hp hq hin
  let γ₀ : Circle → ℂ := fun ζ => (1 : ℝ) * (ζ : ℂ)
  have hγ₀r : range γ₀ = sphere 0 1 := Jordan.range_ofReal_mul_circle one_pos
  have hins : Jordan.inside (range γ₀) = ball 0 1 := by rw [hγ₀r, Jordan.inside_sphere one_pos]
  have hins2 : Jordan.inside (sphere (0 : ℂ) 2) = ball 0 2 := Jordan.inside_sphere two_pos
  have hout : ∀ z : ℂ, 1 < ‖z‖ → z ∈ Jordan.outside (range γ₀) := fun z hz => by
    refine (Jordan.mem_inside_or_mem_outside fun h => ?_).resolve_left fun h => ?_
    · rw [hγ₀r, mem_sphere_zero_iff_norm] at h
      linarith
    · rw [hins, mem_ball_zero_iff] at h
      linarith
  have hbetween : ∀ {A : Set ℂ} {a b : ℂ}, (∀ z ∈ A, z = a ∨ z = b ∨ 1 < ‖z‖ ∧ ‖z‖ < 2) →
      A ⊆ Jordan.inside (sphere 0 2) ∩ Jordan.outside (range γ₀) ∪ {a, b} := fun hA z hz => by
    rcases hA z hz with h | h | ⟨h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl ⟨hins2 ▸ mem_ball_zero_iff.2 h2, hout z h1⟩
  obtain ⟨ζ, rfl⟩ : ∃ ζ : Circle, γ₀ ζ = p := hγ₀r.ge (mem_sphere_zero_iff_norm.2 hp)
  have hu : γ₀ u = (u : ℂ) := by simp [γ₀]
  obtain ⟨G, hGc, hGi, hGim, hG0, hG1, hGL⟩ := Jordan.exists_annulus_map_cut (γ₀ := γ₀)
    (by fun_prop) (fun a b h => Circle.coe_injective (by simpa [γ₀] using h))
    (Jordan.isJordanCurve_sphere two_pos)
    (by rw [hγ₀r, hins2]; exact sphere_subset_ball one_lt_two)
    (mem_sphere_zero_iff_norm.2 hq) (ζ₁ := ζ) (ζ₂ := u) (q₂ := 2 * u) (by simp [Circle.norm_coe]) hL
    (hu.symm ▸ hL') hLL' (hbetween hin) (hu.symm ▸ hbetween hin')
  have hR : (Jordan.inside (sphere (0 : ℂ) 2) ∪ sphere 0 2) \ Jordan.inside (range γ₀) =
      roundAnnulus := by rw [hins, hins2, ball_union_sphere]
  rw [hR] at hGc hGi hGim
  have hAc : IsCompact roundAnnulus := (isCompact_closedBall _ _).diff isOpen_ball
  set H := invFunOn G roundAnnulus
  have hHc : ContinuousOn H (univ ×ˢ Icc 0 1) :=
    hGim ▸ continuousOn_invFunOn hAc hGc hGi
  have hHA : ∀ x ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1, H x ∈ roundAnnulus := fun x hx =>
    invFunOn_mem (hGim.ge hx)
  have hGH : ∀ x ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1, G (H x) = x := fun x hx =>
    invFunOn_eq (hGim.ge hx)
  have hLA : L ⊆ roundAnnulus := fun z hz => mem_roundAnnulus.2 <| by
    rcases hin z hz with rfl | rfl | ⟨h1, h2⟩
    · rw [hp]; norm_num
    · rw [hq]; norm_num
    · exact ⟨h1.le, h2.le⟩
  have hs : ∀ z ∈ roundAnnulus, ‖z‖ = 1 ↔ (G z).2 = 0 := fun z hz => by
    rw [← mem_sphere_zero_iff_norm, ← hγ₀r]
    refine ⟨fun ⟨η, hη⟩ => by rw [← hη, hG0], fun h => ⟨(G z).1, ?_⟩⟩
    refine hGi (mem_roundAnnulus.2 (by simp [γ₀, Circle.norm_coe])) hz ?_
    rw [hG0, ← h]
  have ht : ∀ z ∈ roundAnnulus, ‖z‖ = 2 ↔ (G z).2 = 1 := fun z hz => by
    rw [← mem_sphere_zero_iff_norm, ← hGi.mem_image_iff (fun w hw => mem_roundAnnulus.2 (by
      rw [mem_sphere_zero_iff_norm.1 hw]; norm_num)) hz, hG1]
    exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  -- the square
  let Θ : modelSquare → Circle × ℝ := fun x =>
    (Circle.exp (Real.pi * ((x.2 : ℝ) + 1)) * ζ, ((x.1 : ℝ) + 1) / 2)
  have hΘ : ∀ x, Θ x ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 := fun x =>
    ⟨trivial, by simp only [Θ]; linarith [x.1.2.1], by simp only [Θ]; linarith [x.1.2.2]⟩
  let h : modelSquare → roundAnnulus := fun z => ⟨H (Θ z), hHA _ (hΘ z)⟩
  have hG' : ∀ z, G (h z) = Θ z := fun z => hGH _ (hΘ z)
  have hπ := Real.pi_pos
  have hexp : ∀ y : Icc (-1 : ℝ) 1, Circle.exp (Real.pi * ((y : ℝ) + 1)) = 1 ↔ |(y : ℝ)| = 1 :=
    fun y => by
    rw [Circle.exp_eq_one, abs_eq zero_le_one]
    constructor
    · rintro ⟨n, hn⟩
      have hy : (y : ℝ) + 1 = 2 * n := by nlinarith [hn]
      have : 0 ≤ n ∧ n ≤ 1 :=
        ⟨by exact_mod_cast (by linarith [y.2.1] : (0 : ℝ) ≤ n),
          by exact_mod_cast (by linarith [y.2.2] : (n : ℝ) ≤ 1)⟩
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> norm_num at hy
      exacts [Or.inr (by linarith), Or.inl (by linarith)]
    · rintro (h | h) <;> rw [h]
      exacts [⟨1, by push_cast; ring⟩, ⟨0, by simp⟩]
  have hside : ∀ z, (h z : ℂ) ∈ L ↔ |(z.2 : ℝ)| = 1 := fun z => by
    rw [← hGi.mem_image_iff hLA (h z).2, hGL, hG', ← hexp]
    exact ⟨fun hm => mul_eq_right.1 hm.1, fun hm => ⟨mul_eq_right.2 hm, (hΘ z).2⟩⟩
  have hpt : ∀ w ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1, ∀ y : Icc (-1 : ℝ) 1,
      Circle.exp (Real.pi * ((y : ℝ) + 1)) * ζ = w.1 → ∃ z : modelSquare, z.2 = y ∧ G (h z) = w :=
    fun w hw y he => ⟨(⟨2 * w.2 - 1, by linarith [hw.2.1], by linarith [hw.2.2]⟩, y), rfl, by
      rw [hG']
      exact Prod.ext he (show (2 * w.2 - 1 + 1) / 2 = w.2 by ring)⟩
  have hangle : ∀ η : Circle, ∃ y : Icc (-1 : ℝ) 1,
      Circle.exp (Real.pi * ((y : ℝ) + 1)) * ζ = η := fun η => by
    refine ⟨⟨Circle.angleDiff ζ η / Real.pi - 1, ?_, ?_⟩, ?_⟩
    · linarith [div_nonneg (Circle.angleDiff_nonneg ζ η) hπ.le]
    · linarith [(div_le_iff₀ hπ).2 (Circle.angleDiff_lt_two_pi ζ η).le]
    · rw [sub_add_cancel, mul_div_cancel₀ _ hπ.ne']
      exact Circle.exp_angleDiff_mul
  refine ⟨h, ⟨?_, fun r => ?_, fun z hz w hw he => ?_, fun r hr => ?_⟩, fun z => ?_⟩
  · exact (hHc.comp_continuous (show Continuous Θ by fun_prop) hΘ).subtype_mk _
  · obtain ⟨y, hy⟩ := hangle (G r).1
    obtain ⟨z, -, hz⟩ := hpt (G r) (hGim.le (mem_image_of_mem G r.2)) y hy
    exact ⟨z, Subtype.ext (hGi (h z).2 r.2 hz)⟩
  · have hΘe : Θ z = Θ w := by rw [← hG', ← hG', he]
    have h2 : ((z.1 : ℝ) + 1) / 2 = ((w.1 : ℝ) + 1) / 2 := congrArg Prod.snd hΘe
    refine Prod.ext (Subtype.ext (by linarith)) (Subtype.ext ?_)
    have hI : ∀ x : modelSquare, (h x : ℂ) ∉ L →
        Real.pi * ((x.2 : ℝ) + 1) ∈ Ico 0 (2 * Real.pi) := fun x hx => by
      have hlt : (x.2 : ℝ) < 1 := x.2.2.2.lt_of_ne fun e => hx ((hside x).2 (by simp [e]))
      exact ⟨mul_nonneg hπ.le (by linarith [x.2.2.1]), by nlinarith⟩
    have := mul_left_cancel₀ hπ.ne' (Circle.exp_injOn_Ico (by simp) (hI z hz) (hI w hw)
      (mul_right_cancel (congrArg Prod.fst hΘe :)))
    linarith
  · have hr' : (G r).1 = ζ := (hGL.le (mem_image_of_mem G hr)).1
    have hw := hGim.le (mem_image_of_mem G r.2)
    obtain ⟨z₀, hz₀, hG₀⟩ := hpt (G r) hw ⟨-1, le_rfl, by norm_num⟩ (by simp [hr'])
    obtain ⟨z₁, hz₁, hG₁⟩ := hpt (G r) hw ⟨1, by norm_num, le_rfl⟩ (by
      rw [(hexp _).2 (by norm_num), one_mul, hr'])
    refine ⟨z₀, z₁, fun e => ?_, Subset.antisymm (fun z hz => ?_) ?_⟩
    · have : (z₀.2 : ℝ) = z₁.2 := by rw [e]
      rw [hz₀, hz₁] at this
      norm_num at this
    · have hzr : Θ z = G r := (hG' z).symm.trans (congrArg (fun x : roundAnnulus => G x) hz)
      have hx : ∀ z' : modelSquare, G (h z') = G r → z.1 = z'.1 := fun z' hz' => by
        have h2 : ((z.1 : ℝ) + 1) / 2 = ((z'.1 : ℝ) + 1) / 2 :=
          congrArg Prod.snd (hzr.trans (hz'.symm.trans (hG' z')))
        exact Subtype.ext (by linarith)
      rcases (abs_eq zero_le_one).1
        ((hside z).1 (show (h z : ℂ) ∈ L from hz.symm ▸ hr)) with h' | h'
      · exact Or.inr (Prod.ext (hx z₁ hG₁) (hz₁.symm ▸ Subtype.ext h'))
      · exact Or.inl (Prod.ext (hx z₀ hG₀) (hz₀.symm ▸ Subtype.ext h'))
    · rintro z (rfl | rfl)
      exacts [Subtype.ext (hGi (h _).2 r.2 hG₀), Subtype.ext (hGi (h _).2 r.2 hG₁)]
  · rw [hs _ (h z).2, ht _ (h z).2, hG']
    refine ⟨?_, ?_, hside z⟩ <;> simp only [Θ] <;> constructor <;> intro <;> linarith

end Manifold3.Hyperbolisation
