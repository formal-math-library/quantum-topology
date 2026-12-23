import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Window
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Slab

/-!
# Windows of a knot and levels of a piece in a window

A window is a run of a knot with a tube, straight over its middle levels, and a set of tips in
the normal disc towards which the tube goes down where it is level near the top of the run and up
near the bottom, so that the segments to tips carry a high disc at the top and a low one at the
bottom. A piece has levels in a window when its filled sutures are lines at tips, about which it
is a product, with the segments outside it, and finitely many regular middle levels of small
index cut the run into monotone slabs, rising at the bottom and falling at the top.

Original definitions: the data carried along the stages of a genus bound argument.

## Main definitions

* `Canon.Sutured.Window`, `Canon.Sutured.IsInWindow`,
  `Canon.Sutured.IsLevelChain`, `Canon.Sutured.HasLevels`

## Main results

* `Canon.Sutured.HasLevels.mem_tube_range_of_filled`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

open ThinPosition

/-- The height of the sphere. -/
abbrev levelHeight (x : SphereThree) : ℝ := x.1 3

/-- The height is smooth. -/
theorem contMDiff_levelHeight : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ levelHeight :=
  PropertyR.SurgerySphere.contMDiff_sphereHeight

/-- The height is regular off the poles. -/
theorem levelHeight_regular {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) {x : SphereThree}
    (hx : levelHeight x = r) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) levelHeight x ≠ 0 :=
  PropertyR.SurgerySphere.mfderiv_sphereHeight_ne_zero (by
    rw [show x.1 3 = r from hx]; nlinarith [hr.1, hr.2])

/-- A window of a knot: levels `low < bottom < top < high` on a run, a tube straight over the
middle ones, and tips whose segments fall at the top and rise at the bottom, carrying a high disc
at `high` and a low one at `low`. -/
structure Window (K : Knot) where
  /-- The tube. -/
  tube : Circle × ℂ → SphereThree
  /-- The lowest level. -/
  low : ℝ
  /-- Below all middle levels. -/
  bottom : ℝ
  /-- Above all middle levels. -/
  top : ℝ
  /-- The highest level. -/
  high : ℝ
  /-- Where filled sutures may run. -/
  tips : Set ℂ
  seifert : IsSeifertFramedTube (ManifoldOrientation.sphere 3) K.1.sphereImage tube
  neg_one_lt_low : -1 < low
  low_lt_bottom : low < bottom
  top_lt_high : top < high
  high_lt_one : high < 1
  straight : GordonLuecke.IsLevelInterval tube bottom top
  noCritical : ∀ t ∈ Icc low high, t ∉ ThinPosition.height K '' critical K
  isOpen_tips : IsOpen tips
  norm_tips : ∀ w ∈ tips, w ≠ 0 ∧ ‖w‖ < 1
  falling : ∀ u : ℝ, ∀ w ∈ tips, ∀ s ∈ Ioc (0 : ℝ) 1,
    tubeHeight tube (u, s • w) ∈ Icc top high →
      deriv (fun v => tubeHeight tube (v, s • w)) u = 0 →
        fderiv ℝ (tubeHeight tube) (u, s • w) (0, w) < 0
  rising : ∀ u : ℝ, ∀ w ∈ tips, ∀ s ∈ Ioc (0 : ℝ) 1,
    tubeHeight tube (u, s • w) ∈ Icc low bottom →
      deriv (fun v => tubeHeight tube (v, s • w)) u = 0 →
        0 < fderiv ℝ (tubeHeight tube) (u, s • w) (0, w)
  high_disc : ∀ w ∈ tips, ∃ D : LevelDisc K high,
    D.IsHigh ∧ D.disc ⊆ tube '' (univ ×ˢ segment ℝ 0 w)
  low_disc : ∀ w ∈ tips, ∃ D : LevelDisc K low,
    D.IsLow ∧ D.disc ⊆ tube '' (univ ×ˢ segment ℝ 0 w)

/-- The filled sutures are lines at tips of the window, near which the piece is a product with
height increasing radially and the sign of the suture turning one way about the knot; their
segments from the knot run outside the piece. -/
def IsInWindow {K : Knot} (W : Window K) (P : Piece SphereThree) : Prop :=
  ∃ (points : Finset ℂ) (V : Set ℂ) (H S : ℂ → ℝ), IsOpen V ∧ (points : Set ℂ) ⊆ V ∩ W.tips ∧
    P.filled = W.tube '' (univ ×ˢ (points : Set ℂ)) ∧
    (∀ θ, ∀ w ∈ V, P.height (W.tube (θ, w)) = H w ∧ P.sign (W.tube (θ, w)) = S w) ∧
    (∀ w ∈ points, 0 < fderiv ℝ H w w) ∧
    (∀ θ, ∀ w ∈ points, ∀ s ∈ Ico (0 : ℝ) 1, W.tube (θ, s • w) ∉ P.side) ∧
    ∃ e : ℝ, ∀ w ∈ points, 0 < e *
      (fderiv ℝ H w w * fderiv ℝ S w (Complex.I * w) -
        fderiv ℝ H w (Complex.I * w) * fderiv ℝ S w w)

/-- Middle levels `t 0 < … < t n` of a piece in a window, of index at most `2 m - 4`, `m` the
points of the knot on one, that cut the run into monotone slabs, the lowest of sign `1` and the
highest of sign `-1`. -/
structure IsLevelChain {K : Knot} (W : Window K) (P : Piece SphereThree) (n : ℕ) (t : ℕ → ℝ) :
    Prop where
  bottom_lt : W.bottom < t 0
  lt_top : t n < W.top
  lt_succ : ∀ i < n, t i < t (i + 1)
  regular : ∀ i ≤ n, P.IsRegularLevel levelHeight (t i)
  sutures_transverse : ∀ i ≤ n, ∀ x, P.height x = 0 → P.sign x = 0 → levelHeight x = t i →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, P.sign y, levelHeight y)) x)
  index_le : ∀ i ≤ n, P.levelIndex levelHeight (t i) ≤
    2 * ((K.1.sphereImage ∩ levelHeight ⁻¹' {t i}).ncard : ℤ) - 4
  slab : ∀ i < n, ∃ σ : ℝ, σ ^ 2 = 1 ∧ IsMonotoneSlab levelHeight P.height σ (t i) (t (i + 1))
  slab_low : IsMonotoneSlab levelHeight P.height 1 W.low (t 0)
  slab_high : IsMonotoneSlab levelHeight P.height (-1) (t n) W.high

/-- A piece has levels in a window: it lies in it and has a chain of middle levels. -/
structure HasLevels {K : Knot} (W : Window K) (P : Piece SphereThree) : Prop where
  inWindow : IsInWindow W P
  levels : ∃ (n : ℕ) (t : ℕ → ℝ), IsLevelChain W P n t

variable {K : Knot} {W : Window K} {P : Piece SphereThree}

namespace Window

variable (W)

theorem contMDiff_tube : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ W.tube :=
  W.seifert.1.isLocalDiffeomorph.contMDiff

/-- The window lies strictly between the poles. -/
theorem Icc_subset : Icc W.low W.high ⊆ Ioo (-1 : ℝ) 1 := fun _ h =>
  ⟨W.neg_one_lt_low.trans_le h.1, h.2.trans_lt W.high_lt_one⟩

theorem differentiable_tubeHeight : Differentiable ℝ (tubeHeight W.tube) :=
  (contDiff_tubeHeight W.contMDiff_tube).differentiable (by simp)

/-- A vector that raises the height of the tube at unit speed, in the direction `d` in the disc, and
moves `H` with the sign of `σ`: along the core where the height varies there, along `d` else. -/
theorem exists_radial {H : ℂ → ℝ} {w d : ℂ} {u σ : ℝ} (hr : 0 < fderiv ℝ H w d)
    (hσ : σ ≠ 0) (h : deriv (fun v => tubeHeight W.tube (v, w)) u = 0 →
      0 < σ * fderiv ℝ (tubeHeight W.tube) (u, w) (0, d)) :
    ∃ v : ℝ × ℂ, fderiv ℝ (tubeHeight W.tube) (u, w) v = 1 ∧ 0 < σ * fderiv ℝ H w v.2 ∧
      ∃ a : ℝ, v.2 = a • d := by
  set L := fderiv ℝ (tubeHeight W.tube) (u, w)
  have hL : deriv (fun v => tubeHeight W.tube (v, w)) u = L (1, 0) :=
    HasDerivAt.deriv (((W.differentiable_tubeHeight (u, w)).hasFDerivAt).comp_hasDerivAt
      (f := fun v : ℝ => (v, w)) u ((hasDerivAt_id' u).prodMk (hasDerivAt_const u w)))
  by_cases hu : L (1, 0) = 0
  · have h' := h (hL.trans hu)
    have hc : L (0, d) ≠ 0 := fun h0 => by rw [h0, mul_zero] at h'; exact lt_irrefl _ h'
    refine ⟨(L (0, d))⁻¹ • ((0 : ℝ), d), by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hc], ?_,
      _, rfl⟩
    rw [Prod.smul_snd, map_smul, smul_eq_mul, ← mul_assoc]
    refine mul_pos ?_ hr
    have hσc : σ * (L (0, d))⁻¹ = σ * L (0, d) * ((L (0, d))⁻¹ ^ 2) := by field_simp
    rw [hσc]
    exact mul_pos h' (pow_two_pos_of_ne_zero (inv_ne_zero hc))
  · refine ⟨σ • ((0 : ℝ), d) + ((1 - σ * L (0, d)) / L (1, 0)) • ((1 : ℝ), (0 : ℂ)), ?_, ?_,
      σ, by simp⟩
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hu]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, map_smul, smul_eq_mul]
      rw [← mul_assoc]
      exact mul_pos (mul_self_pos.2 hσ) hr

end Window

/-- A piece in a window with a filled suture is off the knot. -/
theorem IsInWindow.disjoint_side (hw : IsInWindow W P) (hf : P.filled.Nonempty) :
    Disjoint P.side K.1.sphereImage := by
  obtain ⟨points, V, H, S, -, -, hfil, -, -, hout, -⟩ := hw
  obtain ⟨x, hx⟩ := hf
  rw [hfil] at hx
  obtain ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩ := hx
  refine disjoint_right.2 fun y hy => ?_
  rw [← W.seifert.1.range_core] at hy
  obtain ⟨θ', rfl⟩ := hy
  simpa using hout θ' w hw 0 ⟨le_rfl, zero_lt_one⟩

/-- The filled sutures of a piece in a window lie in the tube of radius one, off the knot. -/
theorem HasLevels.mem_tube_range_of_filled (h : HasLevels W P) :
    ∀ x ∈ P.filled, ∃ θ, ∃ w ∈ W.tips, x = W.tube (θ, w) ∧ x ∉ K.1.sphereImage := by
  obtain ⟨points, V, H, S, -, hsub, hfilled, -⟩ := h.inWindow
  intro x hx
  rw [hfilled] at hx
  obtain ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩ := hx
  refine ⟨θ, w, (hsub hw).2, rfl, fun hK => ?_⟩
  rw [← W.seifert.1.range_core] at hK
  obtain ⟨z, hz⟩ := hK
  exact (W.norm_tips w (hsub hw).2).1
    (congrArg Prod.snd (W.seifert.1.isOpenEmbedding.injective hz)).symm

end Canon.Sutured

end
