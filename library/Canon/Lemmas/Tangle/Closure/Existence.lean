import Canon.Lemmas.Tangle.Closure.Finger
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.Tangle.MorseFamily
import Canon.Lemmas.Tangle.Straighten
import Canon.Lemmas.Tangle.StringProduct
import Canon.Tangle.Morse

/-!
# Every link is the closure of a Morse string link

A link is first moved so that only `n` nested planar arcs, one of each component, remain beyond a
plane `x = b`.  The height is then stretched by a factor that grows exponentially with `x`, and
is so small on the rest of the link and so large on the arcs that a box cuts every arc once on
its top face and once, vertically below, on its bottom face.  The part of the link in the box is
a string link, and it is moved into Morse position with its end points fixed.

## Main results

* `TangleB.exists_isMorse_closesTo`: every link of `ℝ³` is the closure of a Morse string link.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace TangleB

variable {n : ℕ}

/-- The function `u ↦ u exp (l (c - N u²))` decreases strictly where `2 l N u² > 1`. -/
theorem stretchProfile_strictAntiOn {l c N a : ℝ} (hl : 0 ≤ l) (hN : 0 ≤ N) (ha : 0 ≤ a)
    (h : 1 < 2 * l * N * a ^ 2) :
    StrictAntiOn (fun u => u * Real.exp (l * (c - N * u ^ 2))) (Ici a) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici a) (by fun_prop) fun u hu => ?_
  rw [interior_Ici] at hu
  have hd := (hasDerivAt_id u).fun_mul
    ((((hasDerivAt_pow 2 u).const_mul N).const_sub c).const_mul l).exp
  simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hd
  rw [hd.deriv]
  have hau : a ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ ha (le_of_lt hu) 2
  nlinarith [Real.exp_pos (l * (c - N * u ^ 2)),
    mul_le_mul_of_nonneg_left hau (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hl) hN)]

/-- Continuous periodic functions, finitely many, are bounded by a positive constant. -/
theorem exists_forall_abs_lt {X : Fin n → ℝ → ℝ} (hX : ∀ i, Continuous (X i))
    (hper : ∀ i, Function.Periodic (X i) (2 * Real.pi)) : ∃ B > 0, ∀ i t, |X i t| < B := by
  have h : ∀ i, ∃ B : ℝ, ∀ t, |X i t| ≤ B := fun i => by
    obtain ⟨B, hB⟩ := ((hper i).comp abs).compact_of_continuous Real.two_pi_pos.ne'
      (hX i).abs |>.bddAbove
    exact ⟨B, fun t => hB (mem_range_self t)⟩
  choose B hB using h
  obtain ⟨B', hB'⟩ := Finite.bddAbove_range B
  exact ⟨max B' 0 + 1, by positivity, fun i t =>
    ((hB i t).trans ((hB' (mem_range_self i)).trans (le_max_left _ _))).trans_lt (lt_add_one _)⟩

/-- A fixed-end isotopy from a tangle without circles keeps the end points of every arc, up to a
renumbering of the arcs. -/
theorem exists_perm_of_fixedEndIsotopic {T T' : TangleB n 0} (h : T.FixedEndIsotopic T') :
    T'.width = T.width ∧ T'.height = T.height ∧ ∃ e : Equiv.Perm (Fin n),
      ∀ i, T'.arc (e i) 0 = T.arc i 0 ∧ T'.arc (e i) 1 = T.arc i 1 := by
  obtain ⟨F, hF, hE, ⟨σ, τ, φ, ψ, h0⟩, ⟨σ', τ', φ', ψ', h1⟩⟩ := h
  refine ⟨(h1.1.symm.trans (hF.1 1)).trans h0.1.symm,
    (h1.2.1.symm.trans (hF.2.1 1)).trans h0.2.1.symm, σ.trans σ', fun i => ?_⟩
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨-, e0, e1, he⟩ := h0.2.2.1 i
  obtain ⟨-, e0', e1', he'⟩ := h1.2.2.1 (σ i)
  constructor
  · rw [Equiv.trans_apply, he' 0 z, e0', (hE 1 (σ i)).1, he 0 z, e0]
  · rw [Equiv.trans_apply, he' 1 o, e1', (hE 1 (σ i)).2, he 1 o, e1]

/-- A tangle without circles whose projection is in Morse position is a Morse tangle. -/
theorem isMorse_of_isMorseAt {T : TangleB n 0} (h : IsMorseAt (fun _ => T) 0) : T.IsMorse := by
  refine ⟨fun i s hs h0 => ?_, fun j => j.elim0⟩
  have hp : ContDiff ℝ ∞ (projCurve (fun _ => T) (Sum.inl i) 0) :=
    (T.arc_contDiff i).fst.prodMk (T.arc_contDiff i).snd.snd
  have hd : (fun t => (deriv (projCurve (fun _ => T) (Sum.inl i) 0) t).2) =
      deriv (T.arcHeight i) := by
    funext t
    exact ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t
      (hp.differentiable (by simp) t).hasDerivAt).deriv.symm
  have h2 := h.crit (Sum.inl i) s hs ((congrFun hd s).trans h0)
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
  have hp2 : ContDiff ℝ ∞ (deriv (projCurve (fun _ => T) (Sum.inl i) 0)) :=
    (contDiff_infty_iff_deriv.1 hp).2
  rw [← hd]
  exact ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt s
    (hp2.differentiable (by simp) s).hasDerivAt).deriv.trans_ne h2

/-- The profile `u exp (l (1 + i - (n + 1) u²))` of a stretched arc exceeds `H` at the parameter
`a` where the arc reaches the abscissa `b + 1 / 2` and takes the value `H` once between `a` and
`1`, decreasing strictly there. -/
theorem exists_profile_crossing {H : ℝ} (hH : 2 ≤ H) (i : Fin n) :
    ∃ a q : ℝ, 0 < a ∧ a < q ∧ q < 1 ∧ ((n : ℝ) + 1) * a ^ 2 = (i : ℕ) + 1 / 2 ∧
      q * Real.exp (4 * (n + 1) * H * (1 + (i : ℕ) - (n + 1) * q ^ 2)) = H ∧
      StrictAntiOn (fun u => u * Real.exp (4 * (n + 1) * H * (1 + (i : ℕ) - (n + 1) * u ^ 2)))
        (Ici a) ∧
      1 < 2 * (4 * (n + 1) * H) * ((n : ℝ) + 1) * a ^ 2 := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hin : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  set a : ℝ := Real.sqrt ((((i : ℕ) : ℝ) + 1 / 2) / (n + 1)) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hNa : ((n : ℝ) + 1) * a ^ 2 = ((i : ℕ) : ℝ) + 1 / 2 := by
    rw [ha, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by linarith : ((n : ℝ) + 1) ≠ 0)]
  have ha1 : a < 1 := by
    by_contra h
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) (not_lt.1 h))
      (by linarith : (0 : ℝ) ≤ n + 1)]
  set l : ℝ := 4 * (n + 1) * H with hl
  have hl0 : 4 ≤ l := by nlinarith
  have hrate : 1 < 2 * l * ((n : ℝ) + 1) * a ^ 2 := by
    rw [mul_assoc _ ((n : ℝ) + 1), hNa]
    nlinarith
  have hanti := stretchProfile_strictAntiOn (c := 1 + ((i : ℕ) : ℝ)) (by linarith : 0 ≤ l)
    (by linarith : (0 : ℝ) ≤ n + 1) ha0.le hrate
  set g : ℝ → ℝ := fun u => u * Real.exp (l * (1 + (i : ℕ) - (n + 1) * u ^ 2)) with hg
  have hga : H < g a := by
    have h1 : 1 / (2 * ((n : ℝ) + 1)) ≤ a := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : 2 * ((n : ℝ) + 1) * H < Real.exp (l * (1 / 2)) := by
      have := Real.add_one_le_exp (l * (1 / 2))
      rw [hl] at this ⊢
      linarith
    have h3 : g a = a * Real.exp (l * (1 / 2)) := by
      simp only [hg, hNa]
      ring_nf
    rw [h3]
    calc H = 1 / (2 * ((n : ℝ) + 1)) * (2 * ((n : ℝ) + 1) * H) := by field_simp
      _ < a * Real.exp (l * (1 / 2)) := mul_lt_mul' h1 h2 (by positivity) ha0
  have hg1 : g 1 < H := by
    have : Real.exp (l * (1 + (i : ℕ) - (n + 1) * (1 : ℝ) ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    simp only [hg, one_mul]
    linarith
  obtain ⟨q, hq, hqH⟩ :=
    intermediate_value_Ioo' ha1.le (by simp only [hg]; fun_prop : ContinuousOn g (Icc a 1))
      ⟨hg1, hga⟩
  exact ⟨a, q, ha0, hq.1, hq.2, hNa, hqH, hanti, hrate⟩

/-- The parameters strictly between `θ` and `2π - θ` with positive cosine have a sine of larger
absolute value than `θ`, for `0 < θ < π / 2`. -/
theorem sin_lt_abs_sin {θ t : ℝ} (hθ : 0 < θ) (h0 : θ < t)
    (h1 : t < 2 * Real.pi - θ) (hc : 0 < Real.cos t) : Real.sin θ < |Real.sin t| := by
  by_cases h2 : t < Real.pi / 2
  · exact (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h2.le h0).trans_le (le_abs_self _)
  · have h3 : 3 * Real.pi / 2 < t := by
      by_contra h3
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 h2) (by linarith [not_lt.1 h3])
      linarith
    calc Real.sin θ < Real.sin (2 * Real.pi - t) :=
          Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      _ ≤ |Real.sin t| := by rw [Real.sin_two_pi_sub]; exact neg_le_abs _

/-- **Stretching.**  Every link is isotopic to one of which every component runs in the box
`[0, 1] × [-1, 1] × [0, 2 H]` from a point of the top face to the point of the bottom face below
it, crossing both faces transversally, and returns in the plane `y = 0` outside the box. -/
theorem exists_coords_stretched (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (H : ℝ) (θ p : Fin n → ℝ) (X Y Z : Fin n → ℝ → ℝ), 0 < H ∧ IsCoordLink X Y Z ∧
      HasCoords L X Y Z ∧
      ∀ i, (0 < θ i ∧ θ i < Real.pi / 2) ∧ (0 < p i ∧ p i < 1) ∧
        (X i (θ i), Y i (θ i), Z i (θ i)) = (p i, 0, 2 * H) ∧
        (X i (2 * Real.pi - θ i), Y i (2 * Real.pi - θ i), Z i (2 * Real.pi - θ i)) = (p i, 0, 0) ∧
        deriv (Z i) (θ i) ≠ 0 ∧ deriv (Z i) (2 * Real.pi - θ i) ≠ 0 ∧
        (∀ t, θ i < t → t < 2 * Real.pi - θ i → (X i t, Y i t, Z i t) ∈ openBox 1 (2 * H)) ∧
        ∀ t, -θ i < t → t < θ i →
          Y i t = 0 ∧ ¬(X i t ∈ Icc 0 1 ∧ Z i t ∈ Icc 0 (2 * H)) := by
  obtain ⟨k, b, X, Y, Z, hk, hS, hL, hout, hwin⟩ := exists_coords_finger L
  obtain ⟨Bx, hBx0, hBx⟩ := exists_forall_abs_lt (fun i => (hS.contX i).continuous) hS.perX
  obtain ⟨Yb, hYb0, hYb⟩ := exists_forall_abs_lt (fun i => (hS.contY i).continuous) hS.perY
  obtain ⟨Zb, hZb0, hZb⟩ := exists_forall_abs_lt (fun i => (hS.contZ i).continuous) hS.perZ
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hi0 : ∀ i : Fin n, (0 : ℝ) ≤ ((i : ℕ) : ℝ) := fun i => Nat.cast_nonneg _
  have hin : ∀ i : Fin n, ((i : ℕ) : ℝ) + 1 ≤ n := fun i => by exact_mod_cast i.isLt
  -- the left face, the half height and the rate of the stretching
  set x₀ : ℝ := min (-Bx) b with hx₀
  set W : ℝ := b + 1 / 2 - x₀ with hW
  have hW0 : 0 < W := by simp only [hW, hx₀]; linarith [min_le_right (-Bx) b]
  have hx₀X : ∀ i t, x₀ < X i t := fun i t => by
    linarith [min_le_left (-Bx) b, (abs_lt.1 (hBx i t)).1]
  set H : ℝ := Zb + 2 with hH
  set l : ℝ := 4 * (n + 1) * H with hl
  have hl0 : 0 < l := by positivity
  -- the stretching
  set Xs : ℝ → Fin n → ℝ → ℝ := fun v i t => (1 + v * (W⁻¹ - 1)) * X i t + v * (-x₀ / W) with hXs
  set Ys : ℝ → Fin n → ℝ → ℝ := fun v i t => (1 + v * (Yb⁻¹ - 1)) * Y i t with hYs
  set Zs : ℝ → Fin n → ℝ → ℝ :=
    fun v i t => Z i t * Real.exp (v * l * (X i t - b)) + v * H with hZs
  have hXsm : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Xs q.1 i q.2 := fun i =>
    ((contDiff_const.add (contDiff_fst.mul contDiff_const)).mul
      ((hS.contX i).comp contDiff_snd)).add (contDiff_fst.mul contDiff_const)
  have hYsm : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Ys q.1 i q.2 := fun i =>
    (contDiff_const.add (contDiff_fst.mul contDiff_const)).mul ((hS.contY i).comp contDiff_snd)
  have hZsm : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Zs q.1 i q.2 := fun i =>
    (((hS.contZ i).comp contDiff_snd).mul
      (((contDiff_fst.mul contDiff_const).mul
        (((hS.contX i).comp contDiff_snd).sub contDiff_const)).exp)).add
      (contDiff_fst.mul contDiff_const)
  have hpos : ∀ {c v : ℝ}, 0 < c → v ∈ Icc (0 : ℝ) 1 → 1 + v * (c⁻¹ - 1) ≠ 0 := by
    intro c v hc hv h
    rcases eq_or_lt_of_le hv.2 with rfl | h1
    · linarith [inv_pos.2 hc]
    · nlinarith [mul_nonneg hv.1 (inv_nonneg.2 hc.le)]
  have hS4 : ∀ v ∈ Icc (0 : ℝ) 1, IsCoordLink (Xs v) (Ys v) (Zs v) := by
    intro v hv
    have hα := hpos hW0 hv
    have hβ := hpos hYb0 hv
    refine ⟨fun i => (hXsm i).comp (contDiff_const.prodMk contDiff_id),
      fun i => (hYsm i).comp (contDiff_const.prodMk contDiff_id),
      fun i => (hZsm i).comp (contDiff_const.prodMk contDiff_id),
      fun i t => by simp only [hXs, hS.perX i t], fun i t => by simp only [hYs, hS.perY i t],
      fun i t => by simp only [hZs, hS.perX i t, hS.perZ i t],
      fun i t h0 h1 h2 => ?_, fun i j s t h0 h1 h2 => ?_⟩
    · have dX := ((hS.contX i).differentiable (by simp) t).hasDerivAt
      have dY := ((hS.contY i).differentiable (by simp) t).hasDerivAt
      have dZ := ((hS.contZ i).differentiable (by simp) t).hasDerivAt
      rw [((dX.const_mul (1 + v * (W⁻¹ - 1))).add_const _).deriv, mul_eq_zero,
        or_iff_right hα] at h0
      rw [(dY.const_mul (1 + v * (Yb⁻¹ - 1))).deriv, mul_eq_zero, or_iff_right hβ] at h1
      rw [((dZ.fun_mul (((dX.sub_const b).const_mul (v * l)).exp)).add_const _).deriv, h0] at h2
      refine hS.immersed i t h0 h1 ?_
      simpa [Real.exp_ne_zero] using h2
    · have hx : X i s = X j t := by
        simp only [hXs] at h0
        exact mul_left_cancel₀ hα (by linarith)
      refine hS.inj i j s t hx (mul_left_cancel₀ hβ h1) ?_
      simp only [hZs, hx] at h2
      exact mul_right_cancel₀ (Real.exp_ne_zero _) (by linarith)
  have hL4 := exists_isotopicB_of_coordFamily Xs Ys Zs hXsm hYsm hZsm hS4
    (by simpa [hXs, hYs, hZs] using hL)
  have hF := hS4 1 (right_mem_Icc.2 zero_le_one)
  have hX1 : ∀ i t, Xs 1 i t = (X i t - x₀) / W := fun i t => by
    simp only [hXs]; field_simp; ring
  have hY1 : ∀ i t, Ys 1 i t = Y i t / Yb := fun i t => by
    simp only [hYs]; field_simp; ring
  -- the height of a point of a stretched arc
  set G : Fin n → ℝ → ℝ :=
    fun i u => u * Real.exp (4 * (n + 1) * H * (1 + (i : ℕ) - (n + 1) * u ^ 2)) with hG
  have hZ1 : ∀ i t, InCurveWindow k 1 t → Zs 1 i t = G i (k * Real.sin t) + H := fun i t h => by
    obtain ⟨hx, -, hz⟩ := hwin i t h
    simp only [hZs, hG, hl, hz, hx, one_mul]
    ring_nf
  choose a q ha0 haq hq1 hNa hqH hanti hrate using
    fun i : Fin n => exists_profile_crossing (H := H) (by linarith) i
  have hq0 : ∀ i, 0 < q i := fun i => (ha0 i).trans (haq i)
  have hk0 : 0 < k := by linarith
  set θ : Fin n → ℝ := fun i => Real.arcsin (q i / k) with hθ
  have hqk : ∀ i, 0 < q i / k ∧ q i / k < 1 := fun i =>
    ⟨div_pos (hq0 i) hk0, (div_lt_one hk0).2 (by linarith [hq1 i])⟩
  have hθ0 : ∀ i, 0 < θ i := fun i => Real.arcsin_pos.2 (hqk i).1
  have hθ1 : ∀ i, θ i < Real.pi / 2 := fun i => Real.arcsin_lt_pi_div_two.2 (hqk i).2
  have hsinθ : ∀ i, k * Real.sin (θ i) = q i := fun i => by
    rw [hθ, Real.sin_arcsin (by linarith [(hqk i).1]) (hqk i).2.le, mul_div_cancel₀ _ hk0.ne']
  have hw0 : ∀ i, InCurveWindow k 1 (θ i) := fun i =>
    ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ0 i, Real.pi_pos], hθ1 i⟩,
      by rw [hsinθ, abs_of_pos (hq0 i)]; exact hq1 i⟩
  have hw1 : ∀ i, InCurveWindow k 1 (2 * Real.pi - θ i) := fun i => by
    refine ⟨by rw [Real.cos_two_pi_sub]; exact (hw0 i).1, ?_⟩
    rw [Real.sin_two_pi_sub, mul_neg, abs_neg]
    exact (hw0 i).2
  have hGodd : ∀ i u, G i (-u) = -G i u := fun i u => by simp only [hG, neg_sq, neg_mul]
  have hGabs : ∀ i u, G i |u| = |G i u| := fun i u => by
    simp only [hG, sq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hlt : ∀ i u, q i < |u| → |G i u| < H := fun i u hu => by
    rw [← hGabs]
    exact (hanti i (haq i).le ((haq i).trans hu).le hu).trans_eq (hqH i)
  -- the height is not stationary at the ends
  have hend : ∀ i t, InCurveWindow k 1 t → |k * Real.sin t| = q i → deriv (Zs 1 i) t ≠ 0 := by
    intro i t hw hut
    have hev : Zs 1 i =ᶠ[𝓝 t] fun s => G i (k * Real.sin s) + H :=
      (eventually_inWindow hw).mono fun s hs => hZ1 i s hs
    have hu := (Real.hasDerivAt_sin t).const_mul k
    have hd : HasDerivAt (fun s => G i (k * Real.sin s) + H) _ t :=
      ((hu.fun_mul ((((hu.fun_pow 2).const_mul ((n : ℝ) + 1)).const_sub
        (1 + ((i : ℕ) : ℝ))).const_mul (4 * ((n : ℝ) + 1) * H)).exp).add_const H)
    rw [hev.deriv_eq, hd.deriv]
    have h1 : a i ^ 2 < (k * Real.sin t) ^ 2 := by
      rw [← sq_abs (k * Real.sin t), hut]
      exact pow_lt_pow_left₀ (haq i) (ha0 i).le two_ne_zero
    have h2 : 2 * (4 * (n + 1) * H) * ((n : ℝ) + 1) * a i ^ 2 <
        2 * (4 * (n + 1) * H) * ((n : ℝ) + 1) * (k * Real.sin t) ^ 2 :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    intro h
    have h4 : k * Real.cos t *
        Real.exp (4 * (n + 1) * H * (1 + (i : ℕ) - (n + 1) * (k * Real.sin t) ^ 2)) *
        (1 - 2 * (4 * (n + 1) * H) * ((n : ℝ) + 1) * (k * Real.sin t) ^ 2) = 0 := by
      rw [← h]
      norm_num
      ring
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact (mul_pos (mul_pos hk0 hw.1) (Real.exp_pos _)).ne' h5
    · linarith [hrate i]
  set P : Fin n → ℝ := fun i => (b + 1 + (i : ℕ) - (n + 1) * q i ^ 2 - x₀) / W with hP
  refine ⟨H, θ, P, Xs 1, Ys 1, Zs 1, by positivity, hF, hL4, fun i =>
    ⟨⟨hθ0 i, hθ1 i⟩, ⟨?_, ?_⟩, ?_, ?_, hend i _ (hw0 i) (by rw [hsinθ, abs_of_pos (hq0 i)]),
      hend i _ (hw1 i) (by rw [Real.sin_two_pi_sub, mul_neg, hsinθ, abs_neg, abs_of_pos (hq0 i)]),
      fun t ht0 ht1 => ?_, fun t ht0 ht1 => ?_⟩⟩
  · have h3 := hx₀X i (θ i)
    rw [(hwin i _ (hw0 i)).1, hsinθ] at h3
    exact div_pos (by linarith) hW0
  · have h1 : a i ^ 2 < q i ^ 2 := pow_lt_pow_left₀ (haq i) (ha0 i).le two_ne_zero
    rw [hP, div_lt_one hW0]
    linarith [hNa i, mul_lt_mul_of_pos_left h1 (by linarith : (0 : ℝ) < n + 1)]
  · obtain ⟨hx, hy, -⟩ := hwin i _ (hw0 i)
    simp only [hX1, hY1, hZ1 i _ (hw0 i), hx, hy, hsinθ, hP, zero_div, hG, hqH]
    ring_nf
  · obtain ⟨hx, hy, -⟩ := hwin i _ (hw1 i)
    simp only [hX1, hY1, hZ1 i _ (hw1 i), hx, hy, Real.sin_two_pi_sub, mul_neg, hsinθ, hP,
      zero_div, hGodd, neg_sq]
    simp only [hG, hqH]
    ring_nf
  · have hu : InCurveWindow k 1 t → q i < |k * Real.sin t| := fun hw => by
      rw [← hsinθ i, abs_mul, abs_of_pos hk0]
      exact mul_lt_mul_of_pos_left (sin_lt_abs_sin (hθ0 i) ht0 ht1 hw.1) hk0
    have hXlt : X i t < b + 1 / 2 := by
      by_contra hge
      have hw := hout i t (by linarith)
      have h2 := pow_lt_pow_left₀ ((haq i).trans (hu hw)) (ha0 i).le two_ne_zero
      rw [sq_abs] at h2
      linarith [(hwin i t hw).1, hNa i,
        mul_lt_mul_of_pos_left h2 (by linarith : (0 : ℝ) < n + 1)]
    have hZlt : |Zs 1 i t - H| < H := by
      by_cases hb : X i t ≤ b
      · have he : Real.exp (1 * l * (X i t - b)) ≤ 1 :=
          Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
        simp only [hZs, one_mul] at he ⊢
        rw [add_sub_cancel_right, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc |Z i t| * Real.exp (l * (X i t - b)) ≤ |Z i t| * 1 :=
              mul_le_mul_of_nonneg_left he (abs_nonneg _)
          _ < H := by linarith [hZb i t]
      · have hw := hout i t (not_le.1 hb)
        rw [hZ1 i t hw, add_sub_cancel_right]
        exact hlt i _ (hu hw)
    obtain ⟨hY1', hY2'⟩ := abs_lt.1 (hYb i t)
    obtain ⟨hZ1', hZ2'⟩ := abs_lt.1 hZlt
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hX1]
      exact div_pos (by linarith [hx₀X i t]) hW0
    · rw [hX1, div_lt_one hW0]
      linarith
    · rw [hY1, lt_div_iff₀ hYb0]
      linarith
    · rw [hY1, div_lt_one hYb0]
      linarith
    · show 0 < Zs 1 i t
      linarith
    · show Zs 1 i t < 2 * H
      linarith
  · have hu : |k * Real.sin t| < q i := by
      rw [← hsinθ i, abs_mul, abs_of_pos hk0]
      refine mul_lt_mul_of_pos_left (abs_lt.2 ⟨?_, ?_⟩) hk0
      · rw [← Real.sin_neg]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hθ1 i])
          (by linarith [hθ1 i]) ht0
      · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hθ1 i]) (hθ1 i).le ht1
    have hw : InCurveWindow k 1 t :=
      ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ1 i], by linarith [hθ1 i]⟩, hu.trans (hq1 i)⟩
    obtain ⟨hx, hy, -⟩ := hwin i t hw
    refine ⟨by rw [hY1, hy, zero_div], ?_⟩
    rintro ⟨⟨-, hX⟩, hZ⟩
    rw [hX1, div_le_one hW0, hx] at hX
    rw [hZ1 i t hw] at hZ
    by_cases hua : |k * Real.sin t| < a i
    · have h2 := pow_lt_pow_left₀ hua (abs_nonneg _) two_ne_zero
      rw [sq_abs] at h2
      linarith [hNa i, mul_lt_mul_of_pos_left h2 (by linarith : (0 : ℝ) < n + 1)]
    · have h1 : H < |G i (k * Real.sin t)| := by
        rw [← hGabs]
        exact (hqH i).symm.trans_lt (hanti i (not_lt.1 hua) (haq i).le hu)
      rcases lt_abs.1 h1 with h | h
      · linarith [hZ.2]
      · linarith [hZ.1]

/-- **Every link is the closure of a string link whose ends are transversal to the faces.** -/
theorem exists_transversal_closesTo (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (T : TangleB n 0) (p : Fin n → ℝ), T.IsStringLink p ∧
      (∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0) ∧
      ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.IsotopicB K ∧
        ∀ i, ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ StrictMonoOn f (Icc 0 1) ∧
          f 1 < f 0 + 2 * Real.pi ∧
          (∀ s ∈ Icc (0 : ℝ) 1, K i (f s) = toSpace (T.arc i s)) ∧
          ∀ t ∈ Ioo (f 1) (f 0 + 2 * Real.pi),
            K i t 1 = 0 ∧ ¬(K i t 0 ∈ Icc 0 T.width ∧ K i t 2 ∈ Icc 0 T.height) := by
  obtain ⟨H, θ, p, X, Y, Z, hH, hF, ⟨K, hLK, hK⟩, hall⟩ := exists_coords_stretched L
  choose hθ hp he0 he1 hd0 hd1 hbox hret using hall
  set f : Fin n → ℝ → ℝ := fun i s => θ i + s * (2 * Real.pi - 2 * θ i) with hf
  have hfpos : ∀ i, 0 < 2 * Real.pi - 2 * θ i := fun i => by
    linarith [(hθ i).2, Real.pi_pos]
  have hf0 : ∀ i, f i 0 = θ i := fun i => by simp [hf]
  have hf1 : ∀ i, f i 1 = 2 * Real.pi - θ i := fun i => by simp only [hf]; ring
  have hfsm : ∀ i, ContDiff ℝ ∞ (f i) := fun i =>
    contDiff_const.add (contDiff_id.mul contDiff_const)
  have hfd : ∀ i s, HasDerivAt (f i) (2 * Real.pi - 2 * θ i) s := fun i s => by
    simpa [hf] using ((hasDerivAt_id s).mul_const (2 * Real.pi - 2 * θ i)).const_add (θ i)
  have hfmono : ∀ i, StrictMono (f i) := fun i s t h => by
    simp only [hf]
    nlinarith [hfpos i]
  set arc : Fin n → ℝ → ℝ × ℝ × ℝ := fun i s => (X i (f i s), Y i (f i s), Z i (f i s)) with harc
  have hcomp : ∀ i s, HasDerivAt (arc i)
      ((2 * Real.pi - 2 * θ i) • (deriv (X i) (f i s), deriv (Y i) (f i s),
        deriv (Z i) (f i s))) s := fun i s => by
    have dX := ((hF.contX i).differentiable (by simp) (f i s)).hasDerivAt
    have dY := ((hF.contY i).differentiable (by simp) (f i s)).hasDerivAt
    have dZ := ((hF.contZ i).differentiable (by simp) (f i s)).hasDerivAt
    exact (dX.prodMk (dY.prodMk dZ)).scomp s (hfd i s)
  let T : TangleB n 0 :=
    { width := 1
      height := 2 * H
      width_pos := one_pos
      height_pos := by positivity
      arc := arc
      circle := fun j => j.elim0
      arc_contDiff := fun i => ((hF.contX i).comp (hfsm i)).prodMk
        (((hF.contY i).comp (hfsm i)).prodMk ((hF.contZ i).comp (hfsm i)))
      circle_contDiff := fun j => j.elim0
      circle_periodic := fun j => j.elim0
      arc_deriv_ne_zero := fun i s _ h => by
        rw [(hcomp i s).deriv] at h
        simp only [smul_eq_zero, (hfpos i).ne', false_or, Prod.mk_eq_zero] at h
        exact hF.immersed i _ h.1 h.2.1 h.2.2
      circle_deriv_ne_zero := fun j => j.elim0
      arc_injective := fun i i' s hs s' hs' h => by
        simp only [harc, Prod.mk.injEq] at h
        obtain ⟨rfl, m, hm⟩ := hF.inj i i' _ _ h.1 h.2.1 h.2.2
        refine ⟨rfl, ?_⟩
        have hm0 : m = 0 := by
          have h1 := (hfmono i).monotone hs.1
          have h2 := (hfmono i).monotone hs.2
          have h3 := (hfmono i).monotone hs'.1
          have h4 := (hfmono i).monotone hs'.2
          rw [hf0] at h1 h3
          rw [hf1] at h2 h4
          rcases lt_trichotomy m 0 with hn | hn | hn
          · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
            nlinarith [Real.pi_pos, (hθ i).1]
          · exact hn
          · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hn
            nlinarith [Real.pi_pos, (hθ i).1]
        exact (hfmono i).injective (by rw [hm0] at hm; push_cast at hm; linarith)
      circle_injective := fun j => j.elim0
      arc_ne_circle := fun i j => j.elim0
      arc_mem_openBox := fun i s hs =>
        hbox i (f i s) (hf0 i ▸ hfmono i hs.1) (hf1 i ▸ hfmono i hs.2)
      circle_mem_openBox := fun j => j.elim0
      arc_zero_mem := fun i => by
        simp only [harc, hf0, he0]
        exact ⟨(hp i).1, (hp i).2, rfl, Or.inr rfl⟩
      arc_one_mem := fun i => by
        simp only [harc, hf1, he1]
        exact ⟨(hp i).1, (hp i).2, rfl, Or.inl rfl⟩ }
  refine ⟨T, p, ⟨rfl, fun i => ⟨?_, ?_⟩⟩, fun i => ⟨?_, ?_⟩, K, hLK,
    fun i => ⟨f i, (hfsm i).continuous.continuousOn, (hfmono i).strictMonoOn _, ?_,
      fun s _ => hK i (f i s), fun t ht => ?_⟩⟩
  · show (X i (f i 0), Y i (f i 0), Z i (f i 0)) = _
    rw [hf0, he0]
  · show (X i (f i 1), Y i (f i 1), Z i (f i 1)) = _
    rw [hf1, he1]
  · show (deriv (arc i) 0).2.2 ≠ 0
    rw [(hcomp i 0).deriv, hf0]
    exact mul_ne_zero (hfpos i).ne' (hd0 i)
  · show (deriv (arc i) 1).2.2 ≠ 0
    rw [(hcomp i 1).deriv, hf1]
    exact mul_ne_zero (hfpos i).ne' (hd1 i)
  · rw [hf0, hf1]
    linarith [(hθ i).1]
  · rw [hf0, hf1] at ht
    obtain ⟨hy, hout⟩ := hret i (t - 2 * Real.pi) (by linarith [ht.1]) (by linarith [ht.2])
    rw [(hF.perY i).sub_eq] at hy
    rw [(hF.perX i).sub_eq, (hF.perZ i).sub_eq] at hout
    rw [hK]
    exact ⟨hy, hout⟩

/-- **Every link is the closure of a Morse string link.** -/
theorem exists_isMorse_closesTo (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ T : TangleB n 0, T.IsMorse ∧ T.ClosesTo L := by
  obtain ⟨T', p, hp, ht, K, hLK, hcl⟩ := exists_transversal_closesTo L
  obtain ⟨V, η, hη, hη4, hTV, hV0, hV1, -⟩ := exists_fixedEndIsotopic_vertical T' ht
  have hv : V.HasVerticalEnds := by
    intro i
    refine ⟨η / 2, by linarith, fun t hts => ?_⟩
    have hd : HasDerivAt (fun s => (T'.arc i s).2.2) (deriv (fun s => (T'.arc i s).2.2) t) t :=
      (((T'.arc_contDiff i).snd.snd).differentiable (by simp) t).hasDerivAt
    rcases hts with hts | hts
    · have he : V.arc i =ᶠ[𝓝 t] fun s => ((T'.arc i 0).1, 0, (T'.arc i s).2.2) :=
        (eventually_lt_nhds (show t < η by linarith [hts.2])).mono fun s hs => hV0 i s hs.le
      rw [he.deriv_eq, ((hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk hd)).deriv]
      exact ⟨rfl, rfl⟩
    · have he : V.arc i =ᶠ[𝓝 t] fun s => ((T'.arc i 1).1, 0, (T'.arc i s).2.2) :=
        (eventually_gt_nhds (show 1 - η < t by linarith [hts.1])).mono fun s hs => hV1 i s hs.le
      rw [he.deriv_eq, ((hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk hd)).deriv]
      exact ⟨rfl, rfl⟩
  obtain ⟨T, hVT, hM, -⟩ := exists_fixedEndIsotopic_isMorseAt V hv
  have hT := hTV.trans hVT
  obtain ⟨hw, hh, e, he⟩ := exists_perm_of_fixedEndIsotopic hT
  refine ⟨T.permArcs e, ⟨fun i => (isMorse_of_isMorseAt hM).1 (e i), fun j => j.elim0⟩,
    ⟨p, hw.trans hp.1, fun i => ⟨(he i).1.trans ((hp.2 i).1.trans ?_), (he i).2.trans (hp.2 i).2⟩⟩,
    T', K, (hT.trans (isReparam_permArcs T e).fixedEndIsotopic).symm, fun i => ((he i).1).symm,
    hLK, hcl⟩
  show (p i, 0, T'.height) = (p i, 0, T.height)
  rw [hh]

end TangleB
