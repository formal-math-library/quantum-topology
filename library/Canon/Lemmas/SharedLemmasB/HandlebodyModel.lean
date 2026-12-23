import Canon.Lemmas.Checks.Handlebody
import Canon.Lemmas.Topology.InteriorInvariance
import Canon.Topology.Knot.Clasper.Move

/-!
# The standard handlebody in the calculus of claspers

The standard handlebody of genus `g` in the calculus of claspers, `handlebodyModel`, and
`Manifold3.handlebody` are products of discs with `g` holes and intervals. The holes lie at other
places, but both discs are surfaces of genus zero with `g + 1` boundary circles, and so they are
homeomorphic.

## Main results

* `SharedLemmasB.HandlebodyModel.mem_frontier_iff`: homeomorphisms between compact regions of space
  carry the frontier to the frontier.
* `SharedLemmasB.HandlebodyModel.exists_homeomorph`: the two handlebodies are homeomorphic.
-/

open Set Metric Topology Module

namespace SharedLemmasB.HandlebodyModel

/-- A homeomorphism from a compact set to another subset of a space of the same dimension carries
the frontier to the frontier. -/
theorem mem_frontier_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : finrank ℝ E = finrank ℝ F) {A : Set E} {B : Set F} (hA : IsCompact A) (e : A ≃ₜ B)
    (a : A) : (a : E) ∈ frontier A ↔ (e a : F) ∈ frontier B := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have hB : IsCompact B := isCompact_iff_compactSpace.2 e.compactSpace
  have h := Brouwer.mem_interior_iff_of_homeomorph hdim
    (fun x => ⟨OpenPartialHomeomorph.refl E, mem_univ x⟩)
    (fun y => ⟨OpenPartialHomeomorph.refl F, mem_univ y⟩) e a
  rw [hA.isClosed.frontier_eq, hB.isClosed.frontier_eq, mem_sdiff, mem_sdiff, h]
  exact and_congr_left fun _ => iff_of_true a.2 (e a).2

/-- The disc with holes in the calculus of claspers is a surface of genus zero. -/
theorem isOfType_disc (g : ℕ) : Surface.IsOfType
    {z : ℂ | ‖z‖ ≤ g + 1 ∧ ∀ k : Fin g, 1 / 4 ≤ ‖z - ((2 * k + 1 - g : ℝ) : ℂ)‖} 0 (g + 1) 0 := by
  have hg : (0 : ℝ) < g + 1 := by positivity
  let c (k : Fin g) : ℂ := ((2 * k + 1 - g : ℝ) : ℂ)
  have hn (w : ℂ) : ‖w / ((g + 1 : ℝ) : ℂ)‖ = ‖w‖ / (g + 1) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hg.le]
  have hc : Skein.IsHoleConfiguration (fun k => c k / ((g + 1 : ℝ) : ℂ))
      fun _ => 1 / 4 / ((g : ℝ) + 1) := by
    refine ⟨fun k => ⟨by positivity, fun z hz => ?_⟩, fun j k hjk => ?_⟩
    · rw [mem_closedBall, dist_eq_norm] at hz
      have hk : ((k : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast k.2
      have h1 : ‖c k‖ ≤ g - 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(k : ℕ).cast_nonneg (α := ℝ)]
      rw [mem_ball_zero_iff]
      calc ‖z‖ ≤ ‖c k / ((g + 1 : ℝ) : ℂ)‖ + ‖z - c k / ((g + 1 : ℝ) : ℂ)‖ :=
            norm_le_norm_add_norm_sub' _ _
        _ ≤ (g - 1) / (g + 1) + 1 / 4 / (g + 1) := by rw [hn]; gcongr
        _ < 1 := by rw [← add_div, div_lt_one hg]; linarith
    · refine closedBall_disjoint_closedBall ?_
      have h1 : (1 : ℝ) ≤ |((j : ℕ) : ℝ) - (k : ℕ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 fun e => hjk (Fin.ext (by exact_mod_cast e)) :
          ((j : ℕ) : ℤ) - (k : ℕ) ≠ 0)
      have h2 : ‖c j - c k‖ = 2 * |((j : ℕ) : ℝ) - (k : ℕ)| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← abs_two, ← abs_mul]
        congr 1
        rw [abs_two]
        ring
      rw [dist_eq_norm, ← sub_div, hn, ← add_div, div_lt_div_iff_of_pos_right hg]
      linarith
  refine (Skein.isOfType_discWithHoles hc).of_homeomorph ((Homeomorph.mulRight₀
    ((g + 1 : ℝ) : ℂ)⁻¹ (inv_ne_zero (by exact_mod_cast hg.ne'))).subtype fun z => ?_).symm
  show _ ↔ z / ((g + 1 : ℝ) : ℂ) ∈ _
  simp only [Skein.discWithHoles, mem_sdiff, mem_closedBall_zero_iff, mem_iUnion, mem_ball,
    not_exists, not_lt, dist_eq_norm, ← sub_div, hn, div_le_one hg, div_le_div_iff_of_pos_right hg,
    mem_ofPred_eq, c]

/-- The standard handlebody in the calculus of claspers is the same as the product of a disc with
holes and the unit interval, up to a homeomorphism that carries the frontier to the frontier. -/
theorem exists_homeomorph (g : ℕ) :
    ∃ e : Manifold3.handlebody g ≃ₜ handlebodyModel g, ∀ x : Manifold3.handlebody g,
      (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g) ↔
        (e x : ℂ × ℝ) ∈ frontier (handlebodyModel g) := by
  have h : {z : ℂ | ‖z‖ ≤ g + 1 ∧ ∀ k : Fin g, 1 / 4 ≤ ‖z - ((2 * k + 1 - g : ℝ) : ℂ)‖} ×ˢ
      Icc (-1) 1 = handlebodyModel g := by
    ext p
    simp only [handlebodyModel, mem_ofPred_eq, mem_prod, mem_Icc, abs_le, and_assoc]
  obtain ⟨e⟩ := Surface.nonempty_homeomorph_of_isOfType
    (Checks.Handlebody.isOfType_discWithHoles g) (isOfType_disc g)
  let i := (iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm
  exact ⟨((Homeomorph.Set.prod _ _).trans (e.prodCongr i)).trans
    ((Homeomorph.Set.prod _ _).symm.trans (Homeomorph.setCongr h)),
    mem_frontier_iff rfl (Manifold3.isCompact_handlebody g) _⟩

end SharedLemmasB.HandlebodyModel
