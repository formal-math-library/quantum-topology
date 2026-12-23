/-
The direction of the bottom side of an orientation-preserving topological square.
-/
import Canon.Lemmas.Topology.PlanarLocalDegree
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# The bottom side of a positive square runs to the right

Let `g` be an injective continuous map of a closed square of the plane into the plane that sends
the bottom side into the graph of a continuous function `f` and every other point strictly above
that graph.  If `g` preserves orientation at the centre, then `g` is increasing along the bottom
side: its real part is.

For two points of the bottom side, the segment joining them is turned through a full turn inside
the square, `u ↦ P u - Q u = 2 r u`.  The loop `u ↦ g (P u) - g (Q u)` has degree one, by moving
it to a small circle about the centre.  After straightening the graph, its imaginary part has the
sign of that of `u`, so its degree is minus one if the two images lie in the opposite order.

## Main results

* `BottomDirection.re_lt_re`: the bottom side of a positive square runs to the right.
-/

noncomputable section

open Set Metric Topology ComplexConjugate

namespace BottomDirection

/-- The closed square of centre `c` and half-side `R`. -/
def box (c : ℂ) (R : ℝ) : Set ℂ :=
  Icc (c.re - R) (c.re + R) ×ℂ Icc (c.im - R) (c.im + R)

/-- The closed square is convex. -/
theorem convex_box (c : ℂ) (R : ℝ) : Convex ℝ (box c R) :=
  ((convex_Icc _ _).linear_preimage Complex.reLm).inter ((convex_Icc _ _).linear_preimage Complex.imLm)

/-- The closed disc of radius `R` lies in the square. -/
theorem add_mul_mem_box {c : ℂ} {R ρ : ℝ} (hρ : |ρ| ≤ R) (u : Circle) :
    c + (ρ : ℂ) * u ∈ box c R := by
  have h1 := (Complex.abs_re_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u)
  have h2 := (Complex.abs_im_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u)
  have a : ∀ t : ℝ, |t| ≤ 1 → |ρ * t| ≤ R := fun t ht => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg ρ) ht).trans hρ
  have b1 := abs_le.1 (a _ h1)
  have b2 := abs_le.1 (a _ h2)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;>
    linarith

/-- The degree of the direction of a loop without zeros. -/
def turning (G : C(Circle, ℂ)) (hG : ∀ u, G u ≠ 0) : ℤ :=
  Circle.degree (Circle.unitDirection G hG)

/-- Loops joined through loops without zeros have the same turning number. -/
theorem turning_eq_of_homotopy {G₀ G₁ : C(Circle, ℂ)} (h₀ : ∀ u, G₀ u ≠ 0) (h₁ : ∀ u, G₁ u ≠ 0)
    (H : C(unitInterval × Circle, ℂ)) (hne : ∀ p, H p ≠ 0) (e₀ : ∀ u, H (0, u) = G₀ u)
    (e₁ : ∀ u, H (1, u) = G₁ u) : turning G₀ h₀ = turning G₁ h₁ :=
  Circle.degree_eq_of_homotopic (Circle.unitDirection_homotopic H hne G₀ G₁ h₀ h₁ e₀ e₁)

/-- The loop `u ↦ -conj u` turns once backwards. -/
theorem turning_neg_conj (h : ∀ u : Circle, -conj (u : ℂ) ≠ 0) :
    turning ⟨fun u : Circle => -conj (u : ℂ), by fun_prop⟩ h = -1 := by
  refine Circle.degree_eq_of_lift (F := fun t => Real.pi - t) (by fun_prop) (fun t => ?_)
    (t := 0) ?_
  · apply Circle.ext
    rw [Circle.coe_unitDirection]
    simp only [ContinuousMap.coe_mk, norm_neg, Complex.norm_conj, Circle.norm_coe,
      Complex.ofReal_one, div_one]
    simp only [Circle.coe_exp]
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub,
      sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, mul_neg, Complex.exp_neg]
    ring
  · push_cast
    ring

/-- The positive end of the turning segment over `[x, x']` at height `y`. -/
def upEnd (x x' y : ℝ) (u : Circle) : ℂ :=
  ⟨(x + x') / 2 + (x' - x) / 2 * (u : ℂ).re,
    y + (x' - x) / 2 * |(u : ℂ).im| + (x' - x) / 2 * (u : ℂ).im⟩

/-- The negative end of the turning segment over `[x, x']` at height `y`. -/
def downEnd (x x' y : ℝ) (u : Circle) : ℂ :=
  ⟨(x + x') / 2 - (x' - x) / 2 * (u : ℂ).re,
    y + (x' - x) / 2 * |(u : ℂ).im| - (x' - x) / 2 * (u : ℂ).im⟩

/-- The ends of the turning segment move continuously. -/
theorem continuous_ends (x x' y : ℝ) : Continuous (upEnd x x' y) ∧ Continuous (downEnd x x' y) := by
  constructor
  · have h : upEnd x x' y = fun u : Circle =>
        (((x + x') / 2 + (x' - x) / 2 * (u : ℂ).re : ℝ) : ℂ) +
          (((y + (x' - x) / 2 * |(u : ℂ).im| + (x' - x) / 2 * (u : ℂ).im) : ℝ) : ℂ) *
            Complex.I := by
      funext u
      exact (Complex.re_add_im (upEnd x x' y u)).symm
    rw [h]
    fun_prop
  · have h : downEnd x x' y = fun u : Circle =>
        (((x + x') / 2 - (x' - x) / 2 * (u : ℂ).re : ℝ) : ℂ) +
          (((y + (x' - x) / 2 * |(u : ℂ).im| - (x' - x) / 2 * (u : ℂ).im) : ℝ) : ℂ) *
            Complex.I := by
      funext u
      exact (Complex.re_add_im (downEnd x x' y u)).symm
    rw [h]
    fun_prop

/-- Both ends lie in the square when the segment lies on its bottom side. -/
theorem ends_mem {c : ℂ} {R x x' : ℝ} (hx : c.re - R ≤ x) (hxx : x ≤ x') (hx' : x' ≤ c.re + R)
    (u : Circle) :
    upEnd x x' (c.im - R) u ∈ box c R ∧ downEnd x x' (c.im - R) u ∈ box c R := by
  have hr : 0 ≤ (x' - x) / 2 := by linarith
  have h1 := abs_le.1 ((Complex.abs_re_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u))
  have h2 := (Complex.abs_im_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u)
  have a1 := mul_le_mul_of_nonneg_left h1.1 hr
  have a2 := mul_le_mul_of_nonneg_left h1.2 hr
  have b0 := mul_nonneg hr (abs_nonneg (u : ℂ).im)
  have b1 := mul_le_mul_of_nonneg_left h2 hr
  have b2 := mul_le_mul_of_nonneg_left (le_abs_self (u : ℂ).im) hr
  have b3 := mul_le_mul_of_nonneg_left (neg_le_abs (u : ℂ).im) hr
  constructor <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [upEnd, downEnd] <;> linarith

/-- The segment from the negative to the positive end is `2 r u`. -/
theorem upEnd_sub_downEnd (x x' y : ℝ) (u : Circle) :
    upEnd x x' y u - downEnd x x' y u = ((x' - x : ℝ) : ℂ) * u := by
  apply Complex.ext <;> simp [upEnd, downEnd] <;> ring

/-- Antipodal points of a small circle give the turning number of the loop about its centre. -/
theorem exists_turning_antipodes {g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn g (box c R)) (hi : InjOn g (box c R))
    (h : IsOrientationPreservingAt g c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ ∀ (G : C(Circle, ℂ)) (hG : ∀ u, G u ≠ 0),
      (∀ u, G u = g (c + (ρ : ℂ) * u) - g (c + ((-ρ : ℝ) : ℂ) * u)) → turning G hG = 1 := by
  obtain ⟨ε, hε, hloop⟩ := h.exists_homotopic_id_circle
  obtain ⟨ρ, hρ, hρε, hρR⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < ε ∧ ρ ≤ R :=
    ⟨min (ε / 2) R, lt_min (by linarith) hR, (min_le_left _ _).trans_lt (by linarith),
      min_le_right _ _⟩
  obtain ⟨hne, f, hf, hhom⟩ := hloop ρ hρ hρε
  refine ⟨ρ, hρ, hρR, fun G hG hGv => ?_⟩
  have hρ' : |ρ| ≤ R := by rwa [abs_of_pos hρ]
  let L : C(Circle, ℂ) := ⟨fun u => g (c + (ρ : ℂ) * u) - g c,
    (hc.comp_continuous (by fun_prop) (fun u => add_mul_mem_box hρ' u)).sub continuous_const⟩
  have hLne : ∀ u, L u ≠ 0 := fun u => sub_ne_zero.2 (hne u)
  have hmem : ∀ p : unitInterval × Circle,
      c + ((-((1 - (p.1 : ℝ)) * ρ) : ℝ) : ℂ) * p.2 ∈ box c R := fun p =>
    add_mul_mem_box (by
      rw [abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.2 p.1.2.2), abs_of_pos hρ]
      exact (mul_le_of_le_one_left hρ.le (by linarith [p.1.2.1])).trans hρR) p.2
  let H : C(unitInterval × Circle, ℂ) := ⟨fun p =>
    g (c + (ρ : ℂ) * p.2) - g (c + ((-((1 - (p.1 : ℝ)) * ρ) : ℝ) : ℂ) * p.2),
    ((hc.comp_continuous (f := fun p : unitInterval × Circle => c + (ρ : ℂ) * p.2) (by fun_prop)
      fun p => add_mul_mem_box hρ' p.2)).sub (hc.comp_continuous (by fun_prop) hmem)⟩
  have hH : ∀ p, H p ≠ 0 := by
    rintro ⟨s, u⟩ e
    have e' := hi (add_mul_mem_box hρ' u) (hmem (s, u)) (sub_eq_zero.1 e)
    have h2 : ((ρ + (1 - (s : ℝ)) * ρ : ℝ) : ℂ) * u = 0 := by
      push_cast at e' ⊢
      linear_combination e'
    rw [mul_eq_zero, Complex.ofReal_eq_zero] at h2
    refine h2.elim (fun h3 => ?_) u.coe_ne_zero
    linarith [mul_nonneg (sub_nonneg.2 s.2.2) hρ.le]
  rw [turning_eq_of_homotopy hG hLne H hH (fun u => by simp [H, hGv]) (fun u => by simp [H, L])]
  have e : Circle.unitDirection L hLne = f := by
    refine ContinuousMap.ext fun u => Circle.ext ?_
    rw [Circle.coe_unitDirection, div_eq_iff
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hLne u)))]
    exact (hf u).trans (mul_comm _ _)
  rw [turning, e, Circle.degree_eq_of_homotopic hhom, Circle.degree_id]

/-- **The loop of the turning segment turns once.** For `g` injective and continuous on the
square and orientation preserving at its centre. -/
theorem turning_ends_eq_one {g : ℂ → ℂ} {c : ℂ} {R x x' : ℝ} (hR : 0 < R)
    (hc : ContinuousOn g (box c R)) (hi : InjOn g (box c R)) (h : IsOrientationPreservingAt g c)
    (hx : c.re - R ≤ x) (hxx : x < x') (hx' : x' ≤ c.re + R)
    (G : C(Circle, ℂ)) (hG : ∀ u, G u ≠ 0)
    (hGv : ∀ u, G u = g (upEnd x x' (c.im - R) u) - g (downEnd x x' (c.im - R) u)) :
    turning G hG = 1 := by
  obtain ⟨ρ, hρ, hρR, hanti⟩ := exists_turning_antipodes hR hc hi h
  have hρ' : |ρ| ≤ R := by rwa [abs_of_pos hρ]
  have hnρ : |(-ρ)| ≤ R := by rwa [abs_neg, abs_of_pos hρ]
  have hPQ := fun u => ends_mem hx hxx.le hx' u
  obtain ⟨hPc, hQc⟩ := continuous_ends x x' (c.im - R)
  have hmem₁ : ∀ p : unitInterval × Circle, (1 - (p.1 : ℝ)) • upEnd x x' (c.im - R) p.2 +
      (p.1 : ℝ) • (c + (ρ : ℂ) * p.2) ∈ box c R := fun p =>
    convex_box c R (hPQ p.2).1 (add_mul_mem_box hρ' p.2) (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)
  have hmem₂ : ∀ p : unitInterval × Circle, (1 - (p.1 : ℝ)) • downEnd x x' (c.im - R) p.2 +
      (p.1 : ℝ) • (c + ((-ρ : ℝ) : ℂ) * p.2) ∈ box c R := fun p =>
    convex_box c R (hPQ p.2).2 (add_mul_mem_box hnρ p.2) (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)
  let H : C(unitInterval × Circle, ℂ) := ⟨fun p =>
    g ((1 - (p.1 : ℝ)) • upEnd x x' (c.im - R) p.2 + (p.1 : ℝ) • (c + (ρ : ℂ) * p.2)) -
      g ((1 - (p.1 : ℝ)) • downEnd x x' (c.im - R) p.2 +
        (p.1 : ℝ) • (c + ((-ρ : ℝ) : ℂ) * p.2)),
    (hc.comp_continuous (by fun_prop) hmem₁).sub (hc.comp_continuous (by fun_prop) hmem₂)⟩
  have hH : ∀ p, H p ≠ 0 := by
    rintro ⟨s, u⟩ e
    have e' := hi (hmem₁ (s, u)) (hmem₂ (s, u)) (sub_eq_zero.1 e)
    have hd := upEnd_sub_downEnd x x' (c.im - R) u
    have h2 : (((1 - (s : ℝ)) * (x' - x) + (s : ℝ) * (2 * ρ) : ℝ) : ℂ) * u = 0 := by
      simp only [Complex.real_smul] at e'
      push_cast at e' hd ⊢
      linear_combination e' - (1 - ((s : ℝ) : ℂ)) * hd
    rw [mul_eq_zero, Complex.ofReal_eq_zero] at h2
    refine h2.elim (fun h3 => ?_) u.coe_ne_zero
    rcases eq_or_lt_of_le s.2.1 with h0 | h0
    · rw [← h0] at h3; linarith
    · linarith [mul_nonneg (sub_nonneg.2 s.2.2) (sub_nonneg.2 hxx.le), mul_pos h0 hρ]
  let M : C(Circle, ℂ) := ⟨fun u => H (1, u), by fun_prop⟩
  have hMne : ∀ u, M u ≠ 0 := fun u => hH _
  rw [turning_eq_of_homotopy hG hMne H hH (fun u => by simp [H, hGv]) fun u => rfl]
  exact hanti M hMne fun u => by simp [M, H]

/-- **The bottom side of a positive square runs to the right.** Let `g` be continuous and
injective on a square, send the bottom side into the graph of `f` and every other point strictly
above it.  If `g` preserves orientation at the centre, the real part of `g` increases along the
bottom side. -/
theorem re_lt_re {g : ℂ → ℂ} {f : ℝ → ℝ} {c : ℂ} {R x x' : ℝ} (hR : 0 < R)
    (hc : ContinuousOn g (box c R)) (hi : InjOn g (box c R)) (h : IsOrientationPreservingAt g c)
    (hf : Continuous f) (hbot : ∀ z ∈ box c R, z.im = c.im - R → (g z).im = f (g z).re)
    (habove : ∀ z ∈ box c R, c.im - R < z.im → f (g z).re < (g z).im)
    (hx : c.re - R ≤ x) (hxx : x < x') (hx' : x' ≤ c.re + R) :
    (g ⟨x, c.im - R⟩).re < (g ⟨x', c.im - R⟩).re := by
  let P := upEnd x x' (c.im - R)
  let Q := downEnd x x' (c.im - R)
  have hPQ := fun u => ends_mem hx hxx.le hx' u
  have hgP : Continuous fun u => g (P u) :=
    hc.comp_continuous (continuous_ends _ _ _).1 fun u => (hPQ u).1
  have hgQ : Continuous fun u => g (Q u) :=
    hc.comp_continuous (continuous_ends _ _ _).2 fun u => (hPQ u).2
  have hdiff : ∀ u, g (P u) ≠ g (Q u) := fun u e => by
    have e' := sub_eq_zero.2 (hi (hPQ u).1 (hPQ u).2 e)
    rw [upEnd_sub_downEnd, mul_eq_zero, Complex.ofReal_eq_zero] at e'
    exact e'.elim (sub_pos.2 hxx).ne' u.coe_ne_zero
  let G : C(Circle, ℂ) := ⟨_, hgP.sub hgQ⟩
  have hG : ∀ u, G u ≠ 0 := fun u => sub_ne_zero.2 (hdiff u)
  have hG1 := turning_ends_eq_one hR hc hi h hx hxx hx' G hG fun u => rfl
  -- straightening the graph
  let η : ℝ → ℂ → ℂ := fun t z => z - ((t * f z.re : ℝ) : ℂ) * Complex.I
  have hη : Continuous fun p : ℝ × ℂ => η p.1 p.2 := by fun_prop
  have hηre : ∀ t z, (η t z).re = z.re := fun t z => by simp [η]
  have hηim : ∀ t z, (η t z).im = z.im - t * f z.re := fun t z => by simp [η]
  let H₃ : C(unitInterval × Circle, ℂ) := ⟨fun p => η p.1 (g (P p.2)) - η p.1 (g (Q p.2)),
    (hη.comp ((continuous_subtype_val.comp continuous_fst).prodMk (hgP.comp continuous_snd))).sub
      (hη.comp ((continuous_subtype_val.comp continuous_fst).prodMk (hgQ.comp continuous_snd)))⟩
  have hH₃ : ∀ p, H₃ p ≠ 0 := fun p e => by
    have e' := sub_eq_zero.1 e
    have hre := congrArg Complex.re e'
    have him := congrArg Complex.im e'
    rw [hηre, hηre] at hre
    rw [hηim, hηim, hre] at him
    exact hdiff p.2 (Complex.ext hre (by linarith))
  let G' : C(Circle, ℂ) := ⟨fun u => H₃ (1, u), by fun_prop⟩
  have hG' : ∀ u, G' u ≠ 0 := fun u => hH₃ _
  have hG'1 : turning G' hG' = 1 :=
    (turning_eq_of_homotopy hG hG' H₃ hH₃ (fun u => by simp [H₃, G, η]) fun u => rfl).symm.trans
      hG1
  have him' : ∀ u, (G' u).im =
      ((g (P u)).im - f (g (P u)).re) - ((g (Q u)).im - f (g (Q u)).re) := fun u => by
    show (η ((1 : unitInterval) : ℝ) _ - η ((1 : unitInterval) : ℝ) _).im = _
    rw [Complex.sub_im, hηim, hηim, Set.Icc.coe_one, one_mul, one_mul]
  have hr : 0 < (x' - x) / 2 := by linarith
  -- the sign of the imaginary part
  have hsign : ∀ u : Circle, (0 < (u : ℂ).im → 0 < (G' u).im) ∧
      ((u : ℂ).im < 0 → (G' u).im < 0) ∧ ((u : ℂ).im = 0 → (G' u).im = 0) := fun u => by
    rw [him']
    refine ⟨fun hu => ?_, fun hu => ?_, fun hu => ?_⟩
    · have hP : c.im - R < (P u).im := by
        show _ < c.im - R + _ * |_| + _ * _
        rw [abs_of_pos hu]
        linarith [mul_pos hr hu]
      have hQ : (Q u).im = c.im - R := by
        show c.im - R + _ * |_| - _ * _ = _
        rw [abs_of_pos hu]
        ring
      linarith [habove _ (hPQ u).1 hP, hbot _ (hPQ u).2 hQ]
    · have hQ : c.im - R < (Q u).im := by
        show _ < c.im - R + _ * |_| - _ * _
        rw [abs_of_neg hu]
        linarith [mul_pos hr (neg_pos.2 hu)]
      have hP : (P u).im = c.im - R := by
        show c.im - R + _ * |_| + _ * _ = _
        rw [abs_of_neg hu]
        ring
      linarith [habove _ (hPQ u).2 hQ, hbot _ (hPQ u).1 hP]
    · have hP : (P u).im = c.im - R := by simp [P, upEnd, hu]
      have hQ : (Q u).im = c.im - R := by simp [Q, downEnd, hu]
      linarith [hbot _ (hPQ u).1 hP, hbot _ (hPQ u).2 hQ]
  by_contra hcon
  let d : ℝ := (g ⟨x', c.im - R⟩).re - (g ⟨x, c.im - R⟩).re
  have hd : d ≤ 0 := by simp only [d]; linarith [not_lt.1 hcon]
  -- the real part at the two real points
  have hreal : ∀ u : Circle, (u : ℂ).im = 0 → (G' u).re * (u : ℂ).re = d := by
    intro u hu
    have h2 : (u : ℂ).re * (u : ℂ).re = 1 := by
      have := Circle.normSq_coe u
      rwa [Complex.normSq_apply, hu, mul_zero, add_zero] at this
    have hre : (G' u).re = (g (P u)).re - (g (Q u)).re := by
      show (η ((1 : unitInterval) : ℝ) _ - η ((1 : unitInterval) : ℝ) _).re = _
      rw [Complex.sub_re, hηre, hηre]
    rw [hre]
    rcases mul_self_eq_one_iff.1 h2 with h1 | h1
    · have eP : P u = ⟨x', c.im - R⟩ := by
        apply Complex.ext <;> simp [P, upEnd, hu, h1]; ring
      have eQ : Q u = ⟨x, c.im - R⟩ := by
        apply Complex.ext <;> simp [Q, downEnd, hu, h1]; ring
      rw [eP, eQ, h1, mul_one]
    · have eP : P u = ⟨x, c.im - R⟩ := by
        apply Complex.ext <;> simp [P, upEnd, hu, h1]; ring
      have eQ : Q u = ⟨x', c.im - R⟩ := by
        apply Complex.ext <;> simp [Q, downEnd, hu, h1]; ring
      rw [eP, eQ, h1]
      simp [d]
  let H₄ : C(unitInterval × Circle, ℂ) := ⟨fun p =>
    ((1 - (p.1 : ℝ) : ℝ) : ℂ) * G' p.2 + ((p.1 : ℝ) : ℂ) * -conj (p.2 : ℂ), by fun_prop⟩
  have hH₄ : ∀ p, H₄ p ≠ 0 := by
    rintro ⟨s, u⟩ e
    have ere := congrArg Complex.re e
    have eim := congrArg Complex.im e
    simp only [H₄, ContinuousMap.coe_mk, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
      Complex.zero_re, Complex.zero_im, neg_neg] at ere eim
    have h0 := sub_nonneg.2 s.2.2
    rcases lt_trichotomy (u : ℂ).im 0 with hu | hu | hu
    · have hg := (hsign u).2.1 hu
      rcases eq_or_lt_of_le s.2.1 with hs | hs
      · rw [← hs] at eim; linarith
      · nlinarith [mul_neg_of_pos_of_neg hs hu, mul_nonpos_of_nonneg_of_nonpos h0 hg.le]
    · have hg : (G' u).re * (u : ℂ).re < 0 := by
        rw [hreal u hu]
        refine lt_of_le_of_ne hd fun hd0 => ?_
        have hu2 : (u : ℂ).re ≠ 0 := fun hz => u.coe_ne_zero (Complex.ext hz hu)
        have := hreal u hu
        rw [hd0] at this
        exact hG' u (Complex.ext ((mul_eq_zero.1 this).resolve_right hu2) ((hsign u).2.2 hu))
      have h2 : (u : ℂ).re * (u : ℂ).re = 1 := by
        have := Circle.normSq_coe u
        rwa [Complex.normSq_apply, hu, mul_zero, add_zero] at this
      have e3 : (1 - (s : ℝ)) * ((G' u).re * (u : ℂ).re) - (s : ℝ) = 0 := by
        linear_combination (u : ℂ).re * ere + (s : ℝ) * h2
      rcases eq_or_lt_of_le s.2.1 with hs | hs
      · rw [← hs] at e3; linarith
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos h0 hg.le]
    · have hg := (hsign u).1 hu
      rcases eq_or_lt_of_le s.2.1 with hs | hs
      · rw [← hs] at eim; linarith
      · nlinarith [mul_pos hs hu, mul_nonneg h0 hg.le]
  have hneg : ∀ u : Circle, -conj (u : ℂ) ≠ 0 := fun u => by simp
  have := turning_eq_of_homotopy hG' hneg H₄ hH₄ (fun u => by simp [H₄]) (fun u => by simp [H₄])
    (G₁ := ⟨fun u : Circle => -conj (u : ℂ), by fun_prop⟩)
  rw [hG'1, turning_neg_conj] at this
  norm_num at this

end BottomDirection
