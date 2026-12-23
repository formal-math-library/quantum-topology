/-
Sliding the fibres of a tube along a straight arc of its core.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The slide

On the product of the line and a vector space a shift along the line, cut off in both variables,
is a diffeomorphism with compact support which moves every point parallel to the line.  Implanted
along a strip around an arc in the core of a tube it carries the fibres near one end of the arc to
the fibres at the other end and keeps the core.

* `TopologicalFour.exists_shift`: the shift of the product.
* `TopologicalFour.exists_slide`: the slide of a manifold along a parametrised strip.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace TopologicalFour

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The shift.** For `0 < r < R` and a length `d` a diffeomorphism of `ℝ × E` which keeps the
second coordinate, is the identity outside a compact set of points with second coordinate in the
ball of radius `R`, and adds `d` to the first coordinate where both are at most `r`. -/
theorem exists_shift (d : ℝ) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ (h : ℝ × E → ℝ × E) (C : Set (ℝ × E)), IsCompact C ∧ C ⊆ univ ×ˢ Metric.closedBall 0 R ∧
      Bijective h ∧ (∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) ∞ h p) ∧
      (∀ p ∉ C, h p = p) ∧ (∀ p, (h p).2 = p.2) ∧
      ∀ p : ℝ × E, |p.1| ≤ r → ‖p.2‖ ≤ r → h p = (p.1 + d, p.2) := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let b : ContDiffBump (0 : E) := ⟨r, R, hr, hR⟩
  obtain ⟨B, hB⟩ := (f.hasCompactSupport.deriv).exists_bound_of_continuous
    (f.contDiff.continuous_deriv (n := ∞) (by simp))
  set L : ℝ := max r (2 * |d| * |B| + 1) with hLdef
  have hrL : r ≤ L := le_max_left _ _
  have hL : 0 < L := hr.trans_le hrL
  set g : ℝ × E → ℝ := fun p => p.1 + d * b p.2 * f (p.1 / L) with hgdef
  have hd : ∀ x z, HasDerivAt (fun x => g (x, z)) (1 + d * b z * (deriv f (x / L) * L⁻¹)) x :=
    fun x z => by
    have h1 : HasDerivAt (fun x => f (x / L)) (deriv f (x / L) * L⁻¹) x := by
      have h := ((f.contDiff (n := 1)).differentiable (by simp) (x / L)).hasDerivAt.comp x
        ((hasDerivAt_id x).div_const L)
      simpa [one_div, comp_def] using h
    exact (hasDerivAt_id x).add (HasDerivAt.const_mul (d * b z) h1)
  have hpos : ∀ x z, 0 < 1 + d * b z * (deriv f (x / L) * L⁻¹) := fun x z => by
    have h1 : |d * b z * (deriv f (x / L) * L⁻¹)| ≤ |d| * |B| / L := by
      rw [abs_mul, abs_mul, abs_mul, abs_inv, abs_of_pos hL, abs_of_nonneg b.nonneg,
        div_eq_mul_inv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_of_le_one_right (abs_nonneg d)
        b.le_one) (((Real.norm_eq_abs _).symm.trans_le (hB _)).trans (le_abs_self B))
        (abs_nonneg _) (abs_nonneg d)) (inv_nonneg.2 hL.le)
    have h2 : |d| * |B| / L < 1 := by
      rw [div_lt_one hL]
      nlinarith [le_max_right r (2 * |d| * |B| + 1), abs_nonneg d, abs_nonneg B]
    linarith [neg_abs_le (d * b z * (deriv f (x / L) * L⁻¹))]
  have hmono : ∀ z, StrictMono fun x => g (x, z) := fun z =>
    strictMono_of_deriv_pos fun x => by rw [(hd x z).deriv]; exact hpos x z
  have hout : ∀ p : ℝ × E, ¬(|p.1| ≤ 2 * L ∧ ‖p.2‖ ≤ R) → g p = p.1 := fun p hp => by
    rcases not_and_or.1 hp with h | h
    · have : f (p.1 / L) = 0 := f.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hL, le_div_iff₀ hL]
        show 2 * L ≤ _
        linarith)
      simp [g, this]
    · have : b p.2 = 0 := b.zero_of_le_dist (by
        rw [dist_zero_right]
        exact (not_le.1 h).le)
      simp [g, this]
  have hbij : Bijective fun p : ℝ × E => (g p, p.2) := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      dsimp only at h1 h2
      refine Prod.ext ((hmono p.2).injective ?_) h2
      show g (p.1, p.2) = g (q.1, p.2)
      rw [h1, h2]
    · have hc : Continuous fun x => g (x, q.2) := continuous_iff_continuousAt.2 fun x =>
        (hd x q.2).continuousAt
      set a := max |q.1| (2 * L) + 1
      have ha : ∀ x : ℝ, |x| = a → g (x, q.2) = x := fun x hx => hout _ fun h => by
        linarith [h.1, le_max_right |q.1| (2 * L)]
      have ha0 : 0 ≤ a := by positivity
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -a ≤ a by linarith) hc.continuousOn
        (show q.1 ∈ Icc (g (-a, q.2)) (g (a, q.2)) by
          rw [ha (-a) (by rw [abs_neg, abs_of_nonneg ha0]), ha a (abs_of_nonneg ha0)]
          exact ⟨by linarith [neg_abs_le q.1, le_max_left |q.1| (2 * L)],
            by linarith [le_abs_self q.1, le_max_left |q.1| (2 * L)]⟩)
      exact ⟨(x, q.2), Prod.ext hx rfl⟩
  refine ⟨fun p => (g p, p.2), Icc (-(2 * L)) (2 * L) ×ˢ Metric.closedBall 0 R,
    isCompact_Icc.prod (isCompact_closedBall _ _), prod_mono (subset_univ _) Subset.rfl, hbij,
    fun p => ?_, fun p hp => Prod.ext (hout p fun h => hp ⟨abs_le.1 h.1, by simpa using h.2⟩) rfl,
    fun p => rfl, fun p hp hp' => ?_⟩
  · have hsm : ContDiff ℝ ∞ fun p : ℝ × E => (g p, p.2) :=
      (contDiff_fst.add (((contDiff_const.mul (b.contDiff.comp contDiff_snd))).mul
        (f.contDiff.comp (contDiff_fst.div_const L)))).prodMk contDiff_snd
    refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (.of_forall fun _ => hsm.contDiffAt) (hsm.differentiable (by simp) p).hasFDerivAt ?_
    have hinj : Injective (fderiv ℝ (fun p : ℝ × E => (g p, p.2)) p) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h2 : v.2 = 0 := by
        have hsnd := ((ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp p
          (hsm.differentiable (by simp) p).hasFDerivAt).unique hasFDerivAt_snd
        have := DFunLike.congr_fun hsnd v
        simp [hv] at this
        exact this.symm
      have hline : HasDerivAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : E)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hfst := HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, p.2)) p.1
        ((hsm.differentiable (by simp) p).hasFDerivAt.fst) hline
      have h1 := hfst.unique (hd p.1 p.2)
      have hv' : v = v.1 • ((1 : ℝ), (0 : E)) := Prod.ext (by simp) (by simpa using h2)
      rw [hv', map_smul] at hv
      have h3 := congrArg Prod.fst hv
      rw [Prod.smul_fst, show (fderiv ℝ (fun p : ℝ × E => (g p, p.2)) p ((1 : ℝ), (0 : E))).1 =
        1 + d * b p.2 * (deriv f (p.1 / L) * L⁻¹) from h1] at h3
      rcases mul_eq_zero.1 (show v.1 * (1 + d * b p.2 * (deriv f (p.1 / L) * L⁻¹)) = 0 from h3)
        with h | h
      · exact hv'.trans (by simp [h])
      · exact absurd h (hpos _ _).ne'
    exact ⟨hinj, LinearMap.surjective_of_injective
      (f := (fderiv ℝ (fun p : ℝ × E => (g p, p.2)) p).toLinearMap) hinj⟩
  · have hb : b p.2 = 1 := b.one_of_mem_closedBall (by simpa using hp')
    have hf : f (p.1 / L) = 1 := f.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hL, div_le_one hL]
      linarith)
    simp [g, hb, hf]

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ EM H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

/-- **The slide.** A parametrised strip `q` around the arc from `q (0, 0)` to `q (d, 0)` gives a
diffeomorphism of the manifold, the identity outside the image of a compact set of thickness `R`,
which moves the points of the strip parallel to the line only and shifts by `d` those which are
within `r` of the start.  So it keeps every set `q '' (univ ×ˢ A)`, the core among them, and
carries the fibres near the start to those near the end. -/
theorem exists_slide {q : ℝ × E → M}
    (hq : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × E) I ∞ q z) (hinj : Injective q) (d : ℝ) {r R : ℝ}
    (hr : 0 < r) (hR : r < R) :
    ∃ (h : Diffeomorph I I M M ∞) (C : Set (ℝ × E)), IsCompact C ∧
      C ⊆ univ ×ˢ Metric.closedBall 0 R ∧ (∀ x ∉ q '' C, h x = x) ∧
      (∀ p, ∃ t, h (q p) = q (t, p.2)) ∧
      ∀ p : ℝ × E, |p.1| ≤ r → ‖p.2‖ ≤ r → h (q p) = q (p.1 + d, p.2) := by
  obtain ⟨k, C, hC, hCR, hk, hkd, hkid, hk2, hkr⟩ := exists_shift (E := E) d hr hR
  have hloc : IsLocalDiffeomorph I I ∞ (Manifold.implantOn q univ k) := fun x =>
    Manifold.isLocalDiffeomorphAt_implantOn isOpen_univ (fun z _ => hq z) hinj.injOn hC
      (subset_univ _) hkd hkid (mapsTo_univ _ _) x
  have happ : ∀ p, Manifold.implantOn q univ k (q p) = q (k p) := fun p =>
    Manifold.implantOn_apply hinj.injOn k (mem_univ p)
  have hbij : Bijective (Manifold.implantOn q univ k) := by
    refine ⟨Manifold.injective_implantOn hinj.injOn hk.1 (mapsTo_univ _ _), fun y => ?_⟩
    by_cases hy : y ∈ q '' univ
    · obtain ⟨p, -, rfl⟩ := hy
      obtain ⟨p', rfl⟩ := hk.2 p
      exact ⟨q p', happ p'⟩
    · exact ⟨y, Manifold.implantOn_of_notMem k hy⟩
  refine ⟨hloc.diffeomorphOfBijective hbij, C, hC, hCR,
    fun x hx => Manifold.implantOn_of_notMem_image hinj.injOn hkid hx, fun p => ⟨(k p).1, ?_⟩,
    fun p hp hp' => (happ p).trans (congrArg q (hkr p hp hp'))⟩
  exact (happ p).trans (congrArg q (Prod.ext rfl (hk2 p)))

end TopologicalFour
