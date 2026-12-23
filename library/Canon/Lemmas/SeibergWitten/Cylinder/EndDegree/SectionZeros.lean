/-
The degree of a field from a vector field with simple zeros.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.ZeroLocus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The degree from the zeros of a transverse vector field

Let the direction `n` of a field be horizontal outside a compact set, and let `W` be vertical and
constant there, vanish on the cores of finitely many disjoint positive tubes and be nowhere else
parallel to `n`.  If the projection of `W` orthogonal to `n` has index one across each core, then
twice the degree of the field against a map to the circle is the sum of the values of the class
of the map on the cores.

Near a core the projection, read in a normal frame, divided by the coordinate across the tube
avoids the negative reals, as its linear part is triangular with positive diagonal; so its
argument gives a normal of a smaller tube which the normalised projection turns round once.

## Main results

* `SeibergWitten.Cylinder.exists_turn_of_zero`: the smaller tube and its normal.
* `SeibergWitten.Cylinder.two_mul_degree_eq_sum_of_zeros`: twice the degree.
-/

universe u

open scoped Manifold ContDiff Topology Matrix Real
open Set Filter Function Manifold Matrix MeasureTheory Module AlgebraicTopology ComplexConjugate

noncomputable section

namespace SeibergWitten.Cylinder

/-- A vector orthogonal to a unit vector in coordinates of the unit normals. -/
theorem eq_normal_coordinates {n B v : Fin 3 → ℝ} (hnn : n ⬝ᵥ n = 1) (hBB : B ⬝ᵥ B = 1)
    (hnB : n ⬝ᵥ B = 0) (hvn : v ⬝ᵥ n = 0) :
    v = (v ⬝ᵥ B) • B + (v ⬝ᵥ (n ⨯₃ B)) • (n ⨯₃ B) := by
  simp only [dotProduct, Fin.sum_univ_three] at hnn hBB hnB hvn
  funext i
  fin_cases i <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three,
      cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (-v 0 * (B 0 * B 0 + B 1 * B 1 + B 2 * B 2) +
      (v 0 * B 0 + v 1 * B 1 + v 2 * B 2) * B 0) * hnn - v 0 * hBB +
      (v 0 * (n 0 * B 0 + n 1 * B 1 + n 2 * B 2) - (v 0 * B 0 + v 1 * B 1 + v 2 * B 2) * n 0 -
        (v 0 * n 0 + v 1 * n 1 + v 2 * n 2) * B 0) * hnB +
      (B 0 * B 0 + B 1 * B 1 + B 2 * B 2) * n 0 * hvn
  · linear_combination (-v 1 * (B 0 * B 0 + B 1 * B 1 + B 2 * B 2) +
      (v 0 * B 0 + v 1 * B 1 + v 2 * B 2) * B 1) * hnn - v 1 * hBB +
      (v 1 * (n 0 * B 0 + n 1 * B 1 + n 2 * B 2) - (v 0 * B 0 + v 1 * B 1 + v 2 * B 2) * n 1 -
        (v 0 * n 0 + v 1 * n 1 + v 2 * n 2) * B 1) * hnB +
      (B 0 * B 0 + B 1 * B 1 + B 2 * B 2) * n 1 * hvn
  · linear_combination (-v 2 * (B 0 * B 0 + B 1 * B 1 + B 2 * B 2) +
      (v 0 * B 0 + v 1 * B 1 + v 2 * B 2) * B 2) * hnn - v 2 * hBB +
      (v 2 * (n 0 * B 0 + n 1 * B 1 + n 2 * B 2) - (v 0 * B 0 + v 1 * B 1 + v 2 * B 2) * n 2 -
        (v 0 * n 0 + v 1 * n 1 + v 2 * n 2) * B 2) * hnB +
      (B 0 * B 0 + B 1 * B 1 + B 2 * B 2) * n 2 * hvn

/-- A triangular linear map with positive diagonal turns less than half a turn. -/
theorem triangular_mul_conj_mem_slitPlane {a b d x y : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hu : x ≠ 0 ∨ y ≠ 0) :
    ((⟨a * x + b * y, d * y⟩ : ℂ)) * conj (⟨x, y⟩ : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : d * y * x - (a * x + b * y) * y = 0
  · left
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
    rcases eq_or_ne y 0 with rfl | hy
    · have : 0 < a * (x * x) := mul_pos ha (mul_self_pos.2 (by simpa using hu))
      linarith
    · have hby : b * y = (d - a) * x :=
        mul_left_cancel₀ hy (by linear_combination -him)
      have he : (a * x + b * y) * x = d * (x * x) := by linear_combination x * hby
      have : 0 < d * (y * y) := mul_pos hd (mul_self_pos.2 hy)
      nlinarith [mul_nonneg hd.le (mul_self_nonneg x)]
  · right
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    contrapose! him
    linarith

/-- The direction of `a + bi` is that of `x + yi` turned by the angle of their quotient. -/
theorem turn_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {L N N' x y : ℝ} (hL : L ≠ 0)
    (hN : N ≠ 0) (hN' : N' ≠ 0) (hxy : x ^ 2 + y ^ 2 = N' ^ 2) (a b : ℝ) (B m : V) :
    (L * N)⁻¹ • ((L * a) • B + (L * b) • m) =
      (x / N') • (((a * x - b * -y) / (N * N')) • B + ((a * -y + b * x) / (N * N')) • m) +
        (y / N') • (((a * x - b * -y) / (N * N')) • m - ((a * -y + b * x) / (N * N')) • B) := by
  match_scalars
  · field_simp
    linear_combination -a * hxy
  · field_simp
    linear_combination -b * hxy

/-- The part of `W` orthogonal to `n`, in a normal frame along a vector `P`. -/
def planeReading (n W P : Fin 3 → ℝ) : ℂ :=
  ((W ⬝ᵥ P : ℝ) : ℂ) + ((W ⬝ᵥ (n ⨯₃ P) : ℝ) : ℂ) * Complex.I

/-- The squeeze of the plane into the disc of radius `r`. -/
def discSqueeze (r : ℝ) (z : ℂ) : ℂ :=
  (r * (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹) • z

theorem contDiff_discSqueeze (r : ℝ) : ContDiff ℝ ∞ (discSqueeze r) :=
  (contDiff_const.mul (((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt
    fun z => by positivity).inv fun z => (Real.sqrt_pos.2 (by positivity)).ne')).smul contDiff_id

theorem discSqueeze_eq_univBall {r : ℝ} (hr : 0 < r) (z : ℂ) :
    discSqueeze r z = OpenPartialHomeomorph.univBall (0 : ℂ) r z := by
  rw [OpenPartialHomeomorph.univBall, dif_pos hr]
  show _ = r • ((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ • z) + 0
  rw [add_zero, smul_smul, discSqueeze]

theorem norm_discSqueeze_lt {r : ℝ} (hr : 0 < r) (z : ℂ) : ‖discSqueeze r z‖ < r := by
  have h := (OpenPartialHomeomorph.univBall (0 : ℂ) r).map_source
    (x := z) (by simp [OpenPartialHomeomorph.univBall_source])
  rw [OpenPartialHomeomorph.univBall_target _ hr, mem_ball_zero_iff] at h
  rwa [discSqueeze_eq_univBall hr]

theorem injective_discSqueeze {r : ℝ} (hr : 0 < r) : Injective (discSqueeze r) := by
  intro a b hab
  rw [discSqueeze_eq_univBall hr, discSqueeze_eq_univBall hr] at hab
  exact (OpenPartialHomeomorph.univBall (0 : ℂ) r).injOn
    (by simp [OpenPartialHomeomorph.univBall_source])
    (by simp [OpenPartialHomeomorph.univBall_source]) hab

theorem hasFDerivAt_discSqueeze_zero (r : ℝ) :
    HasFDerivAt (discSqueeze r) (r • ContinuousLinearMap.id ℝ ℂ) 0 := by
  set g : ℂ → ℝ := fun z => r * (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_const.mul (((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt
    fun z => by positivity).inv fun z => (Real.sqrt_pos.2 (by positivity)).ne')
  have h := ((hgs.differentiable (by simp)) 0).hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))
  refine h.congr_fderiv ?_
  ext v
  simp [hg]

theorem injective_fderiv_discSqueeze {r : ℝ} (hr : 0 < r) (z : ℂ) :
    Injective (fderiv ℝ (discSqueeze r) z) := by
  set e := OpenPartialHomeomorph.univBall (0 : ℂ) r
  have hsymm : DifferentiableAt ℝ e.symm (discSqueeze r z) :=
    ((OpenPartialHomeomorph.contDiffOn_univBall_symm (c := (0 : ℂ)) (r := r) (n := ⊤)).contDiffAt
      (Metric.isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 (norm_discSqueeze_lt hr z)))).differentiableAt (by simp)
  have hcomp : (fun w => e.symm (discSqueeze r w)) = id := by
    funext w
    rw [discSqueeze_eq_univBall hr]
    exact e.left_inv (by simp [e, OpenPartialHomeomorph.univBall_source])
  have h := fderiv_comp z hsymm ((contDiff_discSqueeze r).differentiable (by simp) z)
  rw [show e.symm ∘ discSqueeze r = id from hcomp, fderiv_id] at h
  intro a b hab
  have := congrArg (fderiv ℝ e.symm (discSqueeze r z)) hab
  rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← h] at this

theorem discSqueeze_zero (r : ℝ) : discSqueeze r 0 = 0 := by
  simp [discSqueeze]

theorem discSqueeze_ne_zero {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) : discSqueeze r z ≠ 0 :=
  fun h => hz (injective_discSqueeze hr (h.trans (discSqueeze_zero r).symm))

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}

section Turn

variable {n W : ℝ × ℂ → Fin 3 → ℝ}

/-- A periodic function has a periodic differential. -/
theorem fderiv_add_two_pi {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℂ → V}
    (hf : ∀ t w, f (t + 2 * π, w) = f (t, w)) (t : ℝ) (w : ℂ) :
    fderiv ℝ f (t + 2 * π, w) = fderiv ℝ f (t, w) := by
  have h : (fun p : ℝ × ℂ => f (p + (2 * π, 0))) = f := funext fun p => by
    rw [show p + (2 * π, (0 : ℂ)) = (p.1 + 2 * π, p.2) by ext1 <;> simp]
    exact hf p.1 p.2
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := (t, w)) (2 * π, (0 : ℂ))
  rw [h] at h2
  simpa using h2.symm

/-- **The normal of a small tube round a zero of index one.**  There is a radius `r` and a
periodic unit normal on the squeezed tube round which the projection turns once. -/
theorem exists_turn_of_zero (hn : ContDiff ℝ ∞ n) (hW : ContDiff ℝ ∞ W)
    (hnp : ∀ t w, n (t + 2 * π, w) = n (t, w)) (hWp : ∀ t w, W (t + 2 * π, w) = W (t, w))
    (hn1 : ∀ p, n p ⬝ᵥ n p = 1) (hW0 : ∀ t, W (t, 0) = 0)
    (hindex : ∀ t, 0 < n (t, 0) ⬝ᵥ
      (fderiv ℝ W (t, 0) (0, 1) ⨯₃ fderiv ℝ W (t, 0) (0, Complex.I))) :
    ∃ r : ℝ, 0 < r ∧ ∃ B : ℝ × ℂ → Fin 3 → ℝ, ContDiff ℝ ∞ B ∧
      (∀ t w, B (t + 2 * π, w) = B (t, w)) ∧ (∀ p, B p ⬝ᵥ B p = 1) ∧
      (∀ p, n (p.1, discSqueeze r p.2) ⬝ᵥ B p = 0) ∧
      ∀ p : ℝ × ℂ, p.2 ∈ locusBand →
        let q := (p.1, discSqueeze r p.2)
        let v := W q - (n q ⬝ᵥ W q) • n q
        (Real.sqrt (v ⬝ᵥ v))⁻¹ • v =
          (p.2.re / ‖p.2‖) • B p + (p.2.im / ‖p.2‖) • (n q ⨯₃ B p) := by
  set a : ℝ → Fin 3 → ℝ := fun t => fderiv ℝ W (t, 0) (0, 1) with ha
  set c : ℝ → Fin 3 → ℝ := fun t => fderiv ℝ W (t, 0) (0, Complex.I) with hc
  set P : ℝ × ℂ → Fin 3 → ℝ := fun p => a p.1 - (n p ⬝ᵥ a p.1) • n p with hP
  have has : ContDiff ℝ ∞ a := ((hW.fderiv_right (m := ∞) (by simp)).comp
    (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
  have hna : ContDiff ℝ ∞ fun p : ℝ × ℂ => n p ⬝ᵥ a p.1 := by
    simp only [dotProduct]
    exact ContDiff.sum fun j _ => (contDiff_pi.1 hn j).mul
      ((contDiff_pi.1 has j).comp contDiff_fst)
  have hPs : ContDiff ℝ ∞ P := (has.comp contDiff_fst).sub (hna.smul hn)
  have hnP : ∀ p, n p ⬝ᵥ P p = 0 := fun p => by
    simp [hP, dotProduct_sub, dotProduct_smul, hn1]
  have hPp : ∀ t w, P (t + 2 * π, w) = P (t, w) := fun t w => by
    simp [hP, ha, hnp, fderiv_add_two_pi hWp]
  -- the reading in the frame along `P`
  set h : ℝ × ℂ → ℂ := fun p => planeReading (n p) (W p) (P p) with hh
  have hd1 : ContDiff ℝ ∞ fun p => W p ⬝ᵥ P p := by
    simp only [dotProduct]
    exact ContDiff.sum fun j _ => (contDiff_pi.1 hW j).mul (contDiff_pi.1 hPs j)
  have hcr : ContDiff ℝ ∞ fun p => n p ⨯₃ P p := contDiff_pi.2 fun j => by
    have hn' := contDiff_pi.1 hn
    have hP' := contDiff_pi.1 hPs
    fin_cases j <;> simp only [cross_apply] <;>
      exact ((hn' _).mul (hP' _)).sub ((hn' _).mul (hP' _))
  have hd2 : ContDiff ℝ ∞ fun p => W p ⬝ᵥ (n p ⨯₃ P p) := by
    simp only [dotProduct]
    exact ContDiff.sum fun j _ => (contDiff_pi.1 hW j).mul (contDiff_pi.1 hcr j)
  have hhs : ContDiff ℝ ∞ h := (Complex.ofRealCLM.contDiff.comp hd1).add
    ((Complex.ofRealCLM.contDiff.comp hd2).mul contDiff_const)
  have hhp : ∀ t w, h (t + 2 * π, w) = h (t, w) := fun t w => by
    simp [hh, hWp, hPp, hnp]
  -- its differential on the axis
  have hzero : ∀ {g : ℝ × ℂ → Fin 3 → ℝ}, ContDiff ℝ ∞ g → ∀ t v,
      fderiv ℝ (fun p => W p ⬝ᵥ g p) (t, 0) v = fderiv ℝ W (t, 0) v ⬝ᵥ g (t, 0) := by
    intro g hg t v
    simp only [dotProduct]
    have hWj := fun j => (hasFDerivAt_pi'.1
      ((hW.differentiable (by simp)) (t, 0)).hasFDerivAt j)
    have hgj := fun j => (((contDiff_pi.1 hg j).differentiable (by simp)) (t, 0)).hasFDerivAt
    rw [(HasFDerivAt.fun_sum fun j _ => (hWj j).fun_mul (hgj j)).fderiv]
    simp [hW0, Fin.sum_univ_three, mul_comm]
  have hDh : ∀ t v, fderiv ℝ h (t, 0) v =
      ((fderiv ℝ W (t, 0) v ⬝ᵥ P (t, 0) : ℝ) : ℂ) +
        ((fderiv ℝ W (t, 0) v ⬝ᵥ (n (t, 0) ⨯₃ P (t, 0)) : ℝ) : ℂ) * Complex.I := by
    intro t v
    have e1 := Complex.ofRealCLM.hasFDerivAt.comp (t, (0 : ℂ))
      ((hd1.differentiable (by simp)) (t, 0)).hasFDerivAt
    have e2 := (Complex.ofRealCLM.hasFDerivAt.comp (t, (0 : ℂ))
      ((hd2.differentiable (by simp)) (t, 0)).hasFDerivAt).mul_const Complex.I
    have e : HasFDerivAt h _ (t, 0) := e1.add e2
    rw [e.fderiv]
    simp [hzero hPs, hzero hcr, mul_comm]
  have hPne : ∀ t, P (t, 0) ≠ 0 := by
    intro t h0
    have ha0 : a t = (n (t, 0) ⬝ᵥ a t) • n (t, 0) := by
      have := congrArg (fun w => w + (n (t, 0) ⬝ᵥ a t) • n (t, 0)) h0
      simpa [hP] using this
    have h1 : 0 < n (t, 0) ⬝ᵥ (a t ⨯₃ c t) := hindex t
    rw [ha0, map_smul, LinearMap.smul_apply, dotProduct_smul, dot_self_cross] at h1
    simp at h1
  have hapos : ∀ t, 0 < a t ⬝ᵥ P (t, 0) := fun t => by
    have h1 : a t ⬝ᵥ P (t, 0) = P (t, 0) ⬝ᵥ P (t, 0) := by
      have h2 := hnP (t, 0)
      have h3 : a t = P (t, 0) + (n (t, 0) ⬝ᵥ a t) • n (t, 0) := by simp [hP]
      conv_lhs => rw [h3]
      rw [add_dotProduct, smul_dotProduct, h2, smul_zero, add_zero]
    rw [h1]
    exact lt_of_le_of_ne (dotProduct_self_star_nonneg (P (t, 0)) |> fun h => by simpa using h)
      fun h => hPne t (dotProduct_self_eq_zero.1 h.symm)
  have haperp : ∀ t, a t ⬝ᵥ (n (t, 0) ⨯₃ P (t, 0)) = 0 := fun t => by
    simp [hP, dotProduct, Fin.sum_univ_three, cross_apply]
    ring
  have hdpos : ∀ t, 0 < c t ⬝ᵥ (n (t, 0) ⨯₃ P (t, 0)) := fun t => by
    have h1 : c t ⬝ᵥ (n (t, 0) ⨯₃ P (t, 0)) = n (t, 0) ⬝ᵥ (a t ⨯₃ c t) := by
      simp [hP, dotProduct, Fin.sum_univ_three, cross_apply]
      ring
    rw [h1]
    exact hindex t
  -- near the axis the reading turns less than half a turn more than the coordinate
  set G : (ℝ × ℂ) × ℂ → ℂ := fun x =>
    (∫ s in (0 : ℝ)..1, fderiv ℝ h (x.1.1, s • x.1.2) (0, x.2)) * conj x.2 with hG
  have hGc : Continuous G := by
    refine Continuous.mul ?_ (Complex.continuous_conj.comp continuous_snd)
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact ((hhs.continuous_fderiv (by simp)).comp
      ((continuous_fst.fst.fst).prodMk (continuous_snd.smul continuous_fst.fst.snd))).clm_apply
      (continuous_const.prodMk continuous_fst.snd)
  set N : Set ((ℝ × ℂ) × ℂ) := (G ⁻¹' Complex.slitPlane) ∩ {x | P x.1 ≠ 0} with hNdef
  have hN : IsOpen N := (Complex.isOpen_slitPlane.preimage hGc).inter
    (isOpen_ne.preimage (hPs.continuous.comp continuous_fst))
  have hsub : (Icc (0 : ℝ) (2 * π) ×ˢ ({0} : Set ℂ)) ×ˢ Metric.sphere (0 : ℂ) 1 ⊆ N := by
    rintro ⟨⟨t, z⟩, u⟩ ⟨⟨-, rfl : z = 0⟩, hu⟩
    refine ⟨?_, hPne t⟩
    have hu' : u.re ≠ 0 ∨ u.im ≠ 0 := by
      by_contra! h0
      exact ne_zero_of_mem_unit_sphere (⟨u, hu⟩ : Metric.sphere (0 : ℂ) 1)
        (Complex.ext h0.1 h0.2)
    have hlin : ((0 : ℝ), u) = u.re • ((0 : ℝ), (1 : ℂ)) + u.im • ((0 : ℝ), Complex.I) := by
      ext <;> simp
    have key := triangular_mul_conj_mem_slitPlane (b := c t ⬝ᵥ P (t, 0)) (hapos t) (hdpos t) hu'
    rw [mem_preimage, hG]
    convert key using 1
    rw [show (⟨u.re, u.im⟩ : ℂ) = u from rfl]
    simp only [smul_zero, intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hlin, map_add, map_smul, map_smul, hDh, hDh]
    apply Complex.ext <;>
      simp [show fderiv ℝ W (t, 0) (0, 1) = a t from rfl,
        show fderiv ℝ W (t, 0) (0, Complex.I) = c t from rfl, haperp t] <;> ring
  obtain ⟨U, V, hU, -, hcU, hSV, hUV⟩ :=
    generalized_tube_lemma (isCompact_Icc.prod isCompact_singleton) (isCompact_sphere 0 1) hN hsub
  obtain ⟨T, Z, -, hZ, hIT, h0Z, hTZ⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hU hcU
  obtain ⟨r, hr, hrZ⟩ := Metric.isOpen_iff.1 hZ 0 (h0Z rfl)
  have hgood : ∀ t : ℝ, ∀ z : ℂ, ‖z‖ < r → P (t, z) ≠ 0 ∧
      (z ≠ 0 → h (t, z) * conj z ∈ Complex.slitPlane) := by
    intro t z hz
    set t₀ := toIcoMod Real.two_pi_pos 0 t with ht₀
    have hshift : ∀ {V : Type} (f : ℝ × ℂ → V), (∀ t w, f (t + 2 * π, w) = f (t, w)) →
        f (t₀, z) = f (t, z) := fun f hf => by
      rw [ht₀, ← self_sub_toIcoDiv_zsmul Real.two_pi_pos]
      exact (show Periodic (fun s => f (s, z)) (2 * π) from fun s => hf s z).sub_zsmul_eq _
    have hmem : ∀ u ∈ Metric.sphere (0 : ℂ) 1, ((t₀, z), u) ∈ N := fun u hu => hUV ⟨hTZ
      ⟨hIT (Ico_subset_Icc_self (toIcoMod_mem_Ico' Real.two_pi_pos t)),
        hrZ (mem_ball_zero_iff.2 hz)⟩, hSV hu⟩
    refine ⟨hshift P hPp ▸ (hmem 1 (by simp)).2, fun hz0 => ?_⟩
    set u : ℂ := (‖z‖⁻¹ : ℝ) • z with hu
    have hgu : G ((t₀, z), u) ∈ Complex.slitPlane :=
      (hmem u (mem_sphere_zero_iff_norm.2 (by simp [hu, hz0]))).1
    have hint : h (t₀, z) = ∫ s in (0 : ℝ)..1, fderiv ℝ h (t₀, s • z) (0, z) := by
      have hder : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => h (t₀, s • z)) (fderiv ℝ h (t₀, s • z) (0, z)) s := by
        intro s _
        have := ((hhs.differentiable (by simp)) (t₀, s • z)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_const s t₀).prodMk ((hasDerivAt_id s).smul_const z))
        simpa [Function.comp_def] using this
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((((hhs.continuous_fderiv (by simp)).comp (continuous_const.prodMk
          (continuous_id.smul continuous_const))).clm_apply continuous_const
          ).intervalIntegrable 0 1)]
      simp [hh, planeReading, hW0]
    have hzu : ((0 : ℝ), z) = ‖z‖ • ((0 : ℝ), u) := by
      ext1 <;> simp [hu, hz0]
    have hconj : conj z = (‖z‖ : ℂ) * conj u := by
      simp [hu, Complex.real_smul, hz0]
    have heq : h (t, z) * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) * G ((t₀, z), u) := by
      rw [← hshift h hhp, hint, hzu]
      simp only [map_smul, intervalIntegral.integral_const_mul, hG, hconj, Complex.real_smul,
        Complex.ofReal_pow]
      ring
    rw [heq, Complex.mem_slitPlane_iff]
    have hp : (0 : ℝ) < ‖z‖ ^ 2 := by positivity
    rcases Complex.mem_slitPlane_iff.1 hgu with h1 | h1
    · exact Or.inl (by rw [Complex.re_ofReal_mul]; positivity)
    · exact Or.inr (by rw [Complex.im_ofReal_mul]; exact mul_ne_zero hp.ne' h1)
  -- the normal of the squeezed tube
  refine ⟨r, hr, ?_⟩
  set S : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, discSqueeze r p.2) with hS
  have hSs : ContDiff ℝ ∞ S := contDiff_fst.prodMk ((contDiff_discSqueeze r).comp contDiff_snd)
  have hPS : ∀ p, 0 < P (S p) ⬝ᵥ P (S p) := fun p =>
    lt_of_le_of_ne (by simpa using dotProduct_self_star_nonneg (P (S p))) fun h0 =>
      (hgood p.1 _ (norm_discSqueeze_lt hr p.2)).1 (dotProduct_self_eq_zero.1 h0.symm)
  set L : ℝ × ℂ → ℝ := fun p => Real.sqrt (P (S p) ⬝ᵥ P (S p)) with hL
  have hLs : ContDiff ℝ ∞ L := by
    refine ContDiff.sqrt ?_ fun p => (hPS p).ne'
    simp only [dotProduct]
    exact ContDiff.sum fun j _ => ((contDiff_pi.1 hPs j).comp hSs).mul
      ((contDiff_pi.1 hPs j).comp hSs)
  have hL0 : ∀ p, L p ≠ 0 := fun p => (Real.sqrt_pos.2 (hPS p)).ne'
  set B₀ : ℝ × ℂ → Fin 3 → ℝ := fun p => (L p)⁻¹ • P (S p) with hB₀
  set φ : ℝ × ℂ → ℝ := fun p =>
    (1 - locusCut (3 * p.2)) * (Complex.log (h (S p) * conj (discSqueeze r p.2))).im with hφ
  have hslit : ∀ p : ℝ × ℂ, p.2 ≠ 0 →
      h (S p) * conj (discSqueeze r p.2) ∈ Complex.slitPlane := fun p hp =>
    (hgood p.1 _ (norm_discSqueeze_lt hr p.2)).2 (discSqueeze_ne_zero hr hp)
  have hφs : ContDiff ℝ ∞ φ := by
    rw [contDiff_iff_contDiffAt]
    intro p
    rcases eq_or_ne p.2 0 with hp | hp
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hnear : ∀ᶠ q in 𝓝 p, Complex.normSq (3 * q.2) < 1 / 4 :=
        (Complex.continuous_normSq.comp (continuous_const.mul continuous_snd)).continuousAt
          |>.eventually_lt continuousAt_const (by simp [hp])
      filter_upwards [hnear] with q hq
      simp [hφ, locusCut_of_le hq.le]
    · have h1 : ContDiffAt ℝ ∞ (fun q => h (S q) * conj (discSqueeze r q.2)) p :=
        ((hhs.comp hSs).mul (Complex.conjCLE.contDiff.comp
          ((contDiff_discSqueeze r).comp contDiff_snd))).contDiffAt
      have h2 : ContDiffAt ℝ ∞ Complex.log (h (S p) * conj (discSqueeze r p.2)) :=
        (Complex.contDiffAt_log (hslit p hp)).restrict_scalars ℝ
      have h3 := h2.comp p h1
      exact ((contDiff_const.sub (contDiff_locusCut.comp
        (contDiff_const.mul contDiff_snd))).contDiffAt).mul
        (Complex.imCLM.contDiff.contDiffAt.comp p h3)
  have hB₀s : ContDiff ℝ ∞ B₀ := (hLs.inv hL0).smul (hPs.comp hSs)
  refine ⟨fun p => Real.cos (φ p) • B₀ p + Real.sin (φ p) • (n (S p) ⨯₃ B₀ p), ?_, ?_, ?_, ?_, ?_⟩
  · refine (hφs.cos.smul hB₀s).add (hφs.sin.smul ?_)
    have e : (fun p => n (S p) ⨯₃ B₀ p) = fun p => (L p)⁻¹ • (n (S p) ⨯₃ P (S p)) :=
      funext fun p => map_smul _ _ _
    rw [e]
    exact (hLs.inv hL0).smul (hcr.comp hSs)
  · intro t w
    simp [hB₀, hφ, hS, hL, hPp, hnp, hhp]
  · intro p
    have hB : B₀ p ⬝ᵥ B₀ p = 1 := by
      simp [hB₀, hL, Real.mul_self_sqrt (hPS p).le, ← mul_assoc, ← mul_inv, (hPS p).ne']
    have hnB : n (S p) ⬝ᵥ B₀ p = 0 := by simp [hB₀, hnP]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, dot_cross_self,
      dotProduct_comm (n (S p) ⨯₃ B₀ p) (B₀ p), cross_dot_cross, hn1,
      dotProduct_comm (B₀ p) (n (S p)), hB, hnB, smul_eq_mul]
    linear_combination Real.sin_sq_add_cos_sq (φ p)
  · intro p
    simp [hB₀, hnP, dot_self_cross, show (p.1, discSqueeze r p.2) = S p from rfl]
  · intro p hp
    simp only [show (p.1, discSqueeze r p.2) = S p from rfl]
    set q := S p
    set v := W q - (n q ⬝ᵥ W q) • n q with hv
    have hp0 : p.2 ≠ 0 := fun h0 => by
      have := hp.1
      simp [h0] at this
      linarith
    have hcut : locusCut (3 * p.2) = 0 := locusCut_of_ge (by
      rw [map_mul, show Complex.normSq 3 = 9 by simp; norm_num]
      linarith [hp.1])
    set ψ : ℝ := (Complex.log (h q * conj (discSqueeze r p.2))).im with hψ
    have hφp : φ p = ψ := by simp [hφ, hcut, hψ, q]
    have hL1 : L p ≠ 0 := hL0 p
    have hB : B₀ p ⬝ᵥ B₀ p = 1 := by
      simp [hB₀, hL, Real.mul_self_sqrt (hPS p).le, ← mul_assoc, ← mul_inv, (hPS p).ne']
    have hnB : n q ⬝ᵥ B₀ p = 0 := by simp [hB₀, hnP, q]
    have hvn : v ⬝ᵥ n q = 0 := by
      simp [hv, sub_dotProduct, hn1, dotProduct_comm (W q) (n q)]
    have hdec := eq_normal_coordinates (hn1 q) hB hnB hvn
    have hb1 : v ⬝ᵥ B₀ p = (L p)⁻¹ * (h q).re := by
      simp [hv, hh, planeReading, hB₀, sub_dotProduct, hnP, q]
    have hb2 : v ⬝ᵥ (n q ⨯₃ B₀ p) = (L p)⁻¹ * (h q).im := by
      simp [hv, hh, planeReading, hB₀, sub_dotProduct, dot_self_cross, q]
    set w : ℂ := discSqueeze r p.2 with hw
    clear_value B₀
    have hw0 : w ≠ 0 := discSqueeze_ne_zero hr hp0
    have hm := hslit p hp0
    have hq0 : h q ≠ 0 := fun h0 => Complex.slitPlane_ne_zero hm (by simp [q, h0])
    have hvv : v ⬝ᵥ v = ((L p)⁻¹ * ‖h q‖) ^ 2 := by
      conv_lhs => rw [hdec]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, dot_cross_self,
        dotProduct_comm (n q ⨯₃ B₀ p) (B₀ p), cross_dot_cross, hn1,
        dotProduct_comm (B₀ p) (n q), hB, hnB, hb1, hb2, smul_eq_mul, mul_pow]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hpos : 0 < (L p)⁻¹ * ‖h q‖ :=
      mul_pos (inv_pos.2 (Real.sqrt_pos.2 (hPS p))) (norm_pos_iff.2 hq0)
    rw [hvv, Real.sqrt_sq hpos.le]
    have hwe : (p.2.re / ‖p.2‖ = w.re / ‖w‖) ∧ p.2.im / ‖p.2‖ = w.im / ‖w‖ := by
      have hk : 0 < r * (Real.sqrt (1 + ‖p.2‖ ^ 2))⁻¹ := by positivity
      have hk' : r * (Real.sqrt (1 + ‖p.2‖ ^ 2))⁻¹ ≠ 0 := hk.ne'
      simp only [hw, discSqueeze, Complex.smul_re, Complex.smul_im, norm_smul,
        Real.norm_of_nonneg hk.le, smul_eq_mul]
      exact ⟨(mul_div_mul_left _ _ hk').symm, (mul_div_mul_left _ _ hk').symm⟩
    rw [hwe.1, hwe.2, hφp]
    have hc1 : Real.cos ψ = (h q * conj w).re / (‖h q‖ * ‖w‖) := by
      rw [hψ, Complex.log_im, Complex.cos_arg (Complex.slitPlane_ne_zero hm), norm_mul,
        Complex.norm_conj]
    have hs1 : Real.sin ψ = (h q * conj w).im / (‖h q‖ * ‖w‖) := by
      rw [hψ, Complex.log_im, Complex.sin_arg, norm_mul, Complex.norm_conj]
    have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
    have hnh : ‖h q‖ ≠ 0 := norm_ne_zero_iff.2 hq0
    have hww : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hmm : n q ⨯₃ (n q ⨯₃ B₀ p) = -B₀ p := by
      rw [cross_cross_eq_smul_sub_smul', hn1, hnB]
      simp
    have hcross : n q ⨯₃ (Real.cos ψ • B₀ p + Real.sin ψ • (n q ⨯₃ B₀ p)) =
        Real.cos ψ • (n q ⨯₃ B₀ p) - Real.sin ψ • B₀ p := by
      rw [map_add, map_smul, map_smul, hmm, smul_neg, sub_eq_add_neg]
    rw [hcross, hc1, hs1, hdec, hb1, hb2]
    exact turn_eq (inv_ne_zero hL1) hnh hnw hww _ _ _ _

end Turn

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {ι : Type*} [Fintype ι]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M]
  [BorelSpace M] in
/-- The squeezed tube is a tube with the same orientation. -/
theorem IsPeriodicTube.squeeze {τ : ℝ × ℂ → M} (hτ : IsPeriodicTube I τ) {r : ℝ} (hr : 0 < r)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hdet : ∀ p, 0 < (he.toBasisAt (mem_univ (τ p))).det
      (fun j => mfderiv 𝓘(ℝ, ℝ × ℂ) I τ p (Manifold3.realComplexBasis j))) :
    IsPeriodicTube I (fun p : ℝ × ℂ => τ (p.1, discSqueeze r p.2)) ∧
      ∀ p, 0 < (he.toBasisAt (mem_univ (τ (p.1, discSqueeze r p.2)))).det
        (fun j => mfderiv 𝓘(ℝ, ℝ × ℂ) I (fun p : ℝ × ℂ => τ (p.1, discSqueeze r p.2)) p
          (Manifold3.realComplexBasis j)) := by
  set S : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, discSqueeze r p.2) with hS
  have hSs : ContDiff ℝ ∞ S := contDiff_fst.prodMk ((contDiff_discSqueeze r).comp contDiff_snd)
  have hSd : ∀ p, HasFDerivAt S
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((fderiv ℝ (discSqueeze r) p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p := fun p =>
    hasFDerivAt_fst.prodMk
      (((contDiff_discSqueeze r).differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd)
  have hinj : ∀ p, Injective (fderiv ℝ S p) := fun p a b hab => by
    rw [(hSd p).fderiv] at hab
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
    exact Prod.ext h1 (injective_fderiv_discSqueeze hr _ h2)
  have hbij : ∀ p, Bijective (fderiv ℝ S p) := fun p =>
    ⟨hinj p, (LinearMap.injective_iff_surjective (f := (fderiv ℝ S p).toLinearMap)).1 (hinj p)⟩
  have hcomp : ∀ p, mfderiv 𝓘(ℝ, ℝ × ℂ) I (fun p => τ (S p)) p =
      (mfderiv 𝓘(ℝ, ℝ × ℂ) I τ (S p)).comp (fderiv ℝ S p) := fun p =>
    ((hτ.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (hSd p).differentiableAt.hasFDerivAt.hasMFDerivAt).mfderiv
  refine ⟨⟨hτ.contMDiff.comp hSs.contMDiff, fun t w => hτ.periodic t _, fun p => ?_,
    fun p q hpq => ?_⟩, fun p => ?_⟩
  · rw [hcomp]
    exact (hτ.bijective_mfderiv (S p)).comp (hbij p)
  · obtain ⟨h1, h2⟩ := hτ.eq_of_apply_eq _ _ hpq
    exact ⟨injective_discSqueeze hr h1, h2⟩
  -- the determinant of the squeeze is positive
  · have hd : ∀ q, 0 < (fderiv ℝ S q).det := by
      have hc : Continuous fun q => (fderiv ℝ S q).det :=
        ContinuousLinearMap.continuous_det.comp (hSs.continuous_fderiv (by simp))
      have hne : ∀ q, (fderiv ℝ S q).det ≠ 0 := fun q =>
        (LinearEquiv.ofBijective _ (hbij q)).isUnit_det'.ne_zero
      have h0 : 0 < (fderiv ℝ S 0).det := by
        rw [(hSd 0).fderiv, show (0 : ℝ × ℂ).2 = 0 from rfl,
          (hasFDerivAt_discSqueeze_zero r).fderiv, ContinuousLinearMap.det,
          ← LinearMap.det_toMatrix Manifold3.realComplexBasis, Matrix.det_fin_three]
        simp [LinearMap.toMatrix_apply, Manifold3.realComplexBasis_zero,
          Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two,
          Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
          Manifold3.realComplexBasis_repr_two]
        positivity
      intro q
      by_contra! hle
      obtain ⟨x, -, hx⟩ := isPreconnected_univ.intermediate_value (mem_univ q) (mem_univ 0)
        hc.continuousOn ⟨hle, h0.le⟩
      exact hne x hx
    set T : AlternatingMap ℝ (ℝ × ℂ) ℝ (Fin 3) :=
      (he.toBasisAt (mem_univ (τ (S p)))).det.compLinearMap
        (mfderiv 𝓘(ℝ, ℝ × ℂ) I τ (S p)).toLinearMap with hT
    have h := congrFun (congrArg DFunLike.coe
      (T.eq_smul_basis_det Manifold3.realComplexBasis))
      (fun j => fderiv ℝ S p (Manifold3.realComplexBasis j))
    rw [AlternatingMap.smul_apply, smul_eq_mul] at h
    have h' : Manifold3.realComplexBasis.det
        (fun j => fderiv ℝ S p (Manifold3.realComplexBasis j)) = (fderiv ℝ S p).det := by
      refine (Basis.det_comp Manifold3.realComplexBasis (fderiv ℝ S p).toLinearMap _).trans ?_
      rw [Basis.det_self, mul_one]
    rw [h'] at h
    rw [hcomp]
    refine lt_of_lt_of_eq (mul_pos (hdet (S p)) (hd p)) ?_
    exact h.symm

/-- **Twice the degree from the zeros of a transverse vector field.** -/
theorem two_mul_degree_eq_sum_of_zeros (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    {K : Set M} (hK : IsCompact K) (hhor : ∀ x ∉ K, direction he u x 2 = 0)
    {W : M → Fin 3 → ℝ} (hW : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ W) {c : ℝ} (hc : 0 < c)
    (hWK : ∀ x ∉ K, W x = c • ![0, 0, 1]) {τ : ι → ℝ × ℂ → M}
    (hτ : ∀ i, IsPeriodicTube I (τ i))
    (hdisj : Pairwise fun i j => Disjoint (range (τ i)) (range (τ j)))
    (hdet : ∀ i p, 0 < (he.toBasisAt (mem_univ (τ i p))).det
      (fun j => mfderiv 𝓘(ℝ, ℝ × ℂ) I (τ i) p (Manifold3.realComplexBasis j)))
    (hcore : ∀ i t, W (τ i (t, 0)) = 0)
    (hoff : ∀ x, (∀ i t, τ i (t, 0) ≠ x) → direction he u x ⨯₃ W x ≠ 0)
    (hindex : ∀ i t, 0 < direction he u (τ i (t, 0)) ⬝ᵥ
      (fderiv ℝ (W ∘ τ i) (t, 0) (0, 1) ⨯₃ fderiv ℝ (W ∘ τ i) (t, 0) (0, Complex.I)))
    {γ : ι → C(stdSimplex ℝ (Fin 2), M)} (hγ : ∀ i s, γ i s = τ i (2 * π * s.1 1, 0))
    {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ)
    {α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ} (hα : IsWindingHom θ α) :
    2 * IsTuraevClass.degree o he θ u = ∑ i, (α (cycleClass ℤ (singularChainComplexB ℤ M) 1
      (singularChainComplexB.ofSimplex ℤ 1 (γ i))) : ℝ) := by
  set n := direction he u with hndef
  have hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n := contMDiff_direction he u hu hu0
  have hn1 : ∀ x, n x ⬝ᵥ n x = 1 := fun x => dotProduct_direction_self he u (hu0 x)
  have hnτ : ∀ i, ContDiff ℝ ∞ (n ∘ τ i) := fun i => contMDiff_iff_contDiff.1
    (hn.comp (hτ i).contMDiff)
  have hWτ : ∀ i, ContDiff ℝ ∞ (W ∘ τ i) := fun i => contMDiff_iff_contDiff.1
    (hW.comp (hτ i).contMDiff)
  choose r hr B hBs hBp hB1 hBn hturn using fun i => exists_turn_of_zero (hnτ i) (hWτ i)
    (fun t w => congrArg n ((hτ i).periodic t w)) (fun t w => congrArg W ((hτ i).periodic t w))
    (fun p => hn1 _) (hcore i) (hindex i)
  set τ' : ι → ℝ × ℂ → M := fun i p => τ i (p.1, discSqueeze (r i) p.2) with hτ'
  have hsq := fun i => (hτ i).squeeze (hr i) he (hdet i)
  set v : M → Fin 3 → ℝ := fun x => W x - (n x ⬝ᵥ W x) • n x with hv
  set b : M → Fin 3 → ℝ := fun x => (Real.sqrt (v x ⬝ᵥ v x))⁻¹ • v x with hb
  have hvs : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ v :=
    hW.sub ((contMDiff_dotProduct hn hW).smul hn)
  have hvpos : ∀ x, (∀ i t, τ' i (t, 0) ≠ x) → 0 < v x ⬝ᵥ v x := by
    intro x hx
    refine lt_of_le_of_ne (by simpa using dotProduct_self_star_nonneg (v x)) fun h0 => ?_
    have h1 : v x = 0 := dotProduct_self_eq_zero.1 h0.symm
    refine hoff x (fun i t e' => hx i t (by simpa [hτ', discSqueeze_zero] using e')) ?_
    rw [hv, sub_eq_zero] at h1
    rw [h1, map_smul, cross_self, smul_zero]
  have hloc : IsNormalLocus I K n b τ' B :=
    { tube := fun i => (hsq i).1
      disjoint := fun i j hij => (hdisj hij).mono (range_comp_subset_range _ (τ i))
        (range_comp_subset_range _ (τ j))
      isCompact := hK
      contMDiffAt := fun x hx => by
        have h1 : ContDiffAt ℝ ∞ (fun s => (Real.sqrt s)⁻¹) (v x ⬝ᵥ v x) :=
          (Real.contDiffAt_sqrt (hvpos x hx).ne').inv (Real.sqrt_pos.2 (hvpos x hx)).ne'
        have h2 : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => (Real.sqrt (v y ⬝ᵥ v y))⁻¹) x :=
          h1.comp_contMDiffAt (f := fun y => v y ⬝ᵥ v y) (contMDiff_dotProduct hvs hvs x)
        exact h2.smul (hvs x)
      dot_self := fun x hx => by
        simp [hb, Real.mul_self_sqrt (hvpos x hx).le, ← mul_assoc, ← mul_inv,
          (hvpos x hx).ne']
      dot_eq_zero := fun x _ => by
        simp [hb, hv, dotProduct_sub, hn1]
      horizontal := hhor
      vertical := fun x hx => by
        have hn2 : n x ⬝ᵥ W x = 0 := by
          simp [hWK x hx, dotProduct, Fin.sum_univ_three, hhor x hx]
        have hvx : v x = c • ![0, 0, 1] := by
          simp only [hv]
          rw [hn2, zero_smul, sub_zero, hWK x hx]
        have hvv : v x ⬝ᵥ v x = c ^ 2 := by
          simp [hvx, dotProduct, Fin.sum_univ_three, pow_two]
        simp only [hb]
        rw [hvv, Real.sqrt_sq hc.le, hvx, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      contDiff_normal := hBs
      periodic_normal := hBp
      normal_dot_self := fun i p _ => hB1 i p
      normal_dot_eq_zero := fun i p _ => hBn i p
      turn := fun i p hp => hturn i p hp }
  exact hloc.two_mul_degree_eq_sum o he ho hu hu0 rfl (fun i p => (hsq i).2 p)
    (γ := γ) (fun i s => by simp [hγ, hτ', discSqueeze_zero]) hθ hα

end SeibergWitten.Cylinder
