/-
Homeomorphisms of the sphere that are isotopic to the identity turn counterclockwise.
-/
import Canon.Lemmas.Topology.CircleLog
import Canon.Lemmas.Topology.SphereFixInfty

/-!
# Polar coordinates and isotopies of the sphere

A homeomorphism of the sphere that is isotopic to the identity carries a counterclockwise turn
around a point to a counterclockwise turn around its image.

## Main results

* `Homeomorph.exists_polarLift`: the map in polar coordinates.
* `Homeomorph.exists_turn`: if it carries rays to rays, it turns all of them alike.
-/

open OnePoint Set Filter Topology
open scoped unitInterval

noncomputable section

namespace Homeomorph

/-- Two continuous logarithms are equal if they agree at one point. -/
theorem eq_of_exp_eq {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {l l' : A → ℂ}
    (hl : Continuous l) (hl' : Continuous l') (h : ∀ a, Complex.exp (l a) = Complex.exp (l' a))
    (a : A) (ha : l a = l' a) : l = l' :=
  Complex.isCoveringMap_exp.eq_of_comp_eq hl hl' (funext fun a => Subtype.ext (h a)) a ha

/-- In polar coordinates around `z₀` and its image `z₁` a homeomorphism of the sphere that is
isotopic to the identity carries full turns to full turns. -/
theorem exists_polarLift {g : OnePoint ℂ ≃ₜ OnePoint ℂ} (hg : IsotopicThrough ⊤ 1 g) {z₀ z₁ : ℂ}
    (h₀ : g z₀ = z₁) {ρ : ℝ} (hρ : ∀ w : ℂ, w.re ≤ ρ → g ((z₀ + Complex.exp w : ℂ)) ≠ ∞) :
    ∃ Λ : ℂ → ℂ, Continuous Λ ∧
      (∀ w, Λ (w + 2 * Real.pi * Complex.I) = Λ w + 2 * Real.pi * Complex.I) ∧
      ∀ w : ℂ, w.re ≤ ρ →
        g ((z₀ + Complex.exp w : ℂ)) = ((z₁ + Complex.exp (Λ w) : ℂ) : OnePoint ℂ) := by
  obtain ⟨F, hF0, hF1, hF⟩ := isotopicThrough_iff.1 hg
  choose k _ hk using hF
  obtain ⟨L, hL, hL0, hLM, hLc⟩ := exists_isMoebius_follows (fun t => F (t, ∞)) (by fun_prop)
    (hF0 ∞)
  obtain ⟨Li, hLi, hLi1, hLi2⟩ := DiscPush.exists_continuous_inverse hL fun t => (L t).bijective
  -- the isotopy that fixes infinity, in the plane
  have hG (t : I) (z : ℂ) : Li (t, F (t, z)) ≠ ∞ := fun h => by
    have h₁ := hLi2 t (F (t, z))
    rw [h, hLc, ← hk, ← hk] at h₁
    exact OnePoint.infty_ne_coe z ((k t).injective h₁)
  choose e he using fun t z => ne_infty_iff_exists.1 (hG t z)
  have hec : Continuous fun p : I × ℂ => e p.1 p.2 := by
    refine isOpenEmbedding_coe.isInducing.continuous_iff.2
      (Continuous.congr ?_ fun p => (he _ _).symm)
    exact hLi.comp (continuous_fst.prodMk (F.continuous.comp
      (continuous_fst.prodMk (continuous_coe.comp continuous_snd))))
  have hei (t : I) {z z' : ℂ} (h : e t z = e t z') : z = z' := by
    have h₁ := congrArg (fun x => L t x) ((he t z).symm.trans ((congrArg _ h).trans (he t z')))
    simp only [hLi2, ← hk] at h₁
    exact coe_injective ((k t).injective h₁)
  -- its logarithm
  have hpc : Continuous fun p : ℝ × ℂ => projIcc (0 : ℝ) 1 zero_le_one p.1 :=
    continuous_projIcc.comp continuous_fst
  obtain ⟨l, hl, hle⟩ := CircleLog.exists_continuous_log (fun p : ℝ × ℂ =>
      e (projIcc 0 1 zero_le_one p.1) (z₀ + Complex.exp p.2) - e (projIcc 0 1 zero_le_one p.1) z₀)
    ((hec.comp (hpc.prodMk (by fun_prop))).sub (hec.comp (hpc.prodMk continuous_const)))
    fun p h => by simpa [Complex.exp_ne_zero] using hei _ (sub_eq_zero.1 h)
  have he0 (z : ℂ) : e 0 z = z := by
    have h₁ := hLi2 0 (F (0, z))
    rw [hL0, hF0] at h₁
    exact coe_injective ((he 0 z).trans ((congrArg (fun x => Li (0, x)) (hF0 z)).trans h₁))
  have hl0 : (fun w => l (0, w)) = fun w => w + l (0, 0) := by
    refine eq_of_exp_eq (by fun_prop) (by fun_prop) (fun w => ?_) 0 (by simp)
    rw [Complex.exp_add, hle, hle]
    simp [he0]
  have hturn : (fun p : ℝ × ℂ => l (p.1, p.2 + 2 * Real.pi * Complex.I)) =
      fun p => l p + 2 * Real.pi * Complex.I := by
    refine eq_of_exp_eq (by fun_prop) (by fun_prop) (fun p => ?_) (0, 0) ?_
    · simp only [hle, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    · have h := congrFun hl0 (0 + 2 * Real.pi * Complex.I)
      simp only at h ⊢
      rw [h]
      ring
  -- the Möbius transformation that leads back
  obtain ⟨M, hM⟩ := hLM 1
  have hgM (z : ℂ) : g z = M • (e 1 z : OnePoint ℂ) := by
    rw [← hM, he, hLi2, hF1]
  have hne {z : ℂ} (hz : g z ≠ ∞) : M 1 0 * e 1 z + M 1 1 ≠ 0 := fun h => by
    rw [hgM, smul_some_eq_ite, if_pos h] at hz
    exact hz rfl
  have hgz {z : ℂ} (hz : g z ≠ ∞) :
      g z = ((M 0 0 * e 1 z + M 0 1) / (M 1 0 * e 1 z + M 1 1) : ℂ) := by
    rw [hgM, smul_some_eq_ite, if_neg (hne hz)]
  have hball {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) :
      g ((z₀ + Complex.exp ρ * ζ : ℂ)) ≠ ∞ := by
    rcases eq_or_ne ζ 0 with rfl | h
    · rw [mul_zero, add_zero, h₀]
      exact coe_ne_infty z₁
    · rw [← Complex.exp_log h, ← Complex.exp_add]
      refine hρ _ ?_
      rw [Complex.add_re, Complex.ofReal_re, Complex.log_re, add_le_iff_nonpos_right]
      exact Real.log_nonpos (norm_nonneg ζ) (mem_closedBall_zero_iff.1 hζ)
  obtain ⟨μ, hμ, hμe⟩ := CircleLog.exists_continuousOn_log_closedBall
    (fun ζ => M 1 0 * e 1 (z₀ + Complex.exp ρ * ζ) + M 1 1)
    ((continuous_const.mul (hec.comp (by fun_prop : Continuous fun ζ : ℂ =>
      ((1 : I), z₀ + Complex.exp ρ * ζ)))).add continuous_const).continuousOn
    fun ζ hζ => hne (hball hζ)
  have hz₀ := hne (z := z₀) (h₀ ▸ coe_ne_infty z₁)
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := Matrix.det_fin_two M.1 ▸ M.det_ne_zero
  refine ⟨fun w => l (1, w) + Complex.log ((M 0 0 * M 1 1 - M 0 1 * M 1 0) /
    (M 1 0 * e 1 z₀ + M 1 1)) - μ (Complex.exp (w - ρ)), by fun_prop, fun w => ?_, fun w hw => ?_⟩
  · have h := congrFun hturn (1, w)
    dsimp only at h ⊢
    rw [h, show w + 2 * Real.pi * Complex.I - ρ = w - ρ + 2 * Real.pi * Complex.I by ring,
      Complex.exp_add (w - ρ), Complex.exp_two_pi_mul_I, mul_one]
    ring
  · have hw' : Complex.exp (w - ρ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, Complex.norm_exp]
      simpa using hw
    have hz := hρ w hw
    have hu := hμe _ hw'
    rw [← Complex.exp_add, add_sub_cancel] at hu
    have h₁ := coe_injective ((hgz (h₀ ▸ coe_ne_infty z₁)).symm.trans h₀)
    rw [hgz hz, Complex.exp_sub, Complex.exp_add, hu, hle, ← h₁, Complex.exp_log
      (div_ne_zero hdet hz₀)]
    have hz' := hne hz
    simp only [projIcc_right]
    generalize e 1 (z₀ + Complex.exp w) = x at *
    generalize e 1 z₀ = y at *
    congr 1
    clear * - hz' hz₀
    generalize M 0 0 = a, M 0 1 = b, M 1 0 = c, M 1 1 = d at *
    rw [mul_div_assoc', div_div, div_add_div _ _ hz₀ (mul_ne_zero hz₀ hz'), div_eq_div_iff hz'
      (mul_ne_zero hz₀ (mul_ne_zero hz₀ hz'))]
    ring

/-- A connected set of values of a strictly increasing sequence has at most one element. -/
theorem eq_of_subset_range {φ : ℤ → ℝ} (hφ : StrictMono φ) {S : Set ℝ} (hS : S.OrdConnected)
    (h : S ⊆ range φ) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : x = y := by
  by_contra hne
  wlog hxy : x < y generalizing x y
  · exact this hy hx (Ne.symm hne) ((Ne.lt_or_gt hne).resolve_left hxy)
  obtain ⟨a, rfl⟩ := h hx
  obtain ⟨b, rfl⟩ := h hy
  have hab := hφ.lt_iff_lt.1 hxy
  have h₁ : φ a < φ (a + 1) := hφ (lt_add_one a)
  have h₂ : φ (a + 1) ≤ φ b := hφ.monotone hab
  obtain ⟨k, hk⟩ := h (hS.out hx hy ⟨by linarith, by linarith⟩ : (φ a + φ (a + 1)) / 2 ∈ S)
  have h₃ : a < k := hφ.lt_iff_lt.1 (by linarith)
  have h₄ : k < a + 1 := hφ.lt_iff_lt.1 (by linarith)
  omega

/-- A map in polar coordinates that carries full turns to full turns and the rays with the angles
`φ` to the rays with the angles `φ'` moves all angles by the same number of rays. -/
theorem exists_turn {Λ : ℂ → ℂ} (hΛ : Continuous Λ)
    (hturn : ∀ w, Λ (w + 2 * Real.pi * Complex.I) = Λ w + 2 * Real.pi * Complex.I) {T : ℕ}
    {φ φ' : ℤ → ℝ} (hφ : StrictMono φ) (hφ' : StrictMono φ')
    (hφT : ∀ m, φ (m + T) = φ m + 2 * Real.pi) (hφT' : ∀ m, φ' (m + T) = φ' m + 2 * Real.pi)
    {ρ : ℝ} (h : ∀ w : ℂ, w.re ≤ ρ → (w.im ∈ range φ ↔ (Λ w).im ∈ range φ')) :
    ∃ r : ℤ, ∀ (w : ℂ) (m : ℤ), w.re ≤ ρ → w.im = φ m → (Λ w).im = φ' (m + r) := by
  have hT : 0 < T := by
    by_contra hT
    have h₁ := hφT 0
    rw [Nat.eq_zero_of_not_pos hT, Nat.cast_zero, add_zero] at h₁
    linarith [Real.pi_pos]
  have hre (x θ : ℝ) : (x + θ * Complex.I : ℂ).re = x := by simp
  have him (x θ : ℝ) : (x + θ * Complex.I : ℂ).im = θ := by simp
  let F (x θ : ℝ) : ℝ := (Λ (x + θ * Complex.I)).im
  -- the image of a ray
  have hn (m : ℤ) : ∃ n, ∀ x ≤ ρ, F x (φ m) = φ' n := by
    have hsub : (F · (φ m)) '' Iic ρ ⊆ range φ' := by
      rintro _ ⟨x, hx, rfl⟩
      exact (h _ (by rwa [hre])).1 ⟨m, (him _ _).symm⟩
    obtain ⟨n, hn⟩ := hsub (mem_image_of_mem _ self_mem_Iic)
    exact ⟨n, fun x hx => (eq_of_subset_range hφ' (isPreconnected_Iic.image _
      (by fun_prop : Continuous (F · (φ m))).continuousOn).ordConnected hsub
        (mem_image_of_mem _ hx) (mem_image_of_mem _ self_mem_Iic)).trans hn.symm⟩
  choose n hn using hn
  have hF (m : ℤ) := hn m ρ le_rfl
  -- neighbouring rays
  have h₁ (m : ℤ) : n (m + 1) ≤ n m + 1 := by
    by_contra! hlt
    have h₂ : φ' (n m + 1) ∈ Icc (F ρ (φ m)) (F ρ (φ (m + 1))) := by
      rw [hF, hF]
      exact ⟨hφ'.monotone (by omega), hφ'.monotone hlt.le⟩
    obtain ⟨θ, hθ, hθ'⟩ := intermediate_value_Icc (hφ.monotone (by omega : m ≤ m + 1))
      (by fun_prop : Continuous (F ρ)).continuousOn h₂
    obtain ⟨k, hk⟩ := (h (ρ + θ * Complex.I) (hre _ _).le).2 ⟨_, hθ'.symm⟩
    rw [him] at hk
    subst hk
    rw [hF] at hθ'
    have h₂ := hφ'.injective hθ'
    have h₃ := hφ.le_iff_le.1 hθ.1
    have h₄ := hφ.le_iff_le.1 hθ.2
    obtain rfl | rfl : k = m ∨ k = m + 1 := by omega
    · omega
    · omega
  have h₂ (m : ℤ) : n (m + T) = n m + T := hφ'.injective (by
    rw [← hF, hφT, hφT', ← hF]
    have h := congrArg Complex.im (hturn (ρ + φ m * Complex.I))
    rw [Complex.add_im] at h
    convert h using 2
    · push_cast
      ring_nf
    · simp)
  have h₃ (m : ℤ) (j : ℕ) : n (m + j) ≤ n m + j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := h₁ (m + j)
      push_cast
      rw [← add_assoc]
      omega
  have h₄ (m : ℤ) : n (m + 1) = n m + 1 := by
    have h₅ := h₃ (m + 1) (T - 1)
    have h₆ := h₂ m
    have h₇ := h₁ m
    rw [show m + 1 + ((T - 1 : ℕ) : ℤ) = m + T by omega] at h₅
    omega
  have h₅ (m : ℤ) : n m = m + n 0 := by
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih => rw [h₄, ih]; ring
    | pred i ih =>
      have := h₄ (-i - 1)
      rw [sub_add_cancel] at this
      omega
  refine ⟨n 0, fun w m hw hm => ?_⟩
  rw [← h₅, ← hn m _ hw, ← hm]
  simp only [F, Complex.re_add_im]

end Homeomorph
