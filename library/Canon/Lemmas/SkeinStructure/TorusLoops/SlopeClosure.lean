/-
Links of the annulus decorating the second circle of the torus as toroidal loops.
-/
import Canon.Lemmas.SkeinStructure.Interface.TorusMaps
import Canon.Lemmas.SkeinStructure.TorusLoops.Basic
import Canon.Lemmas.SkeinStructure.TorusLoops.PolarAnnulus
import Canon.Homfly.TorusSkein

/-!
# Closed braids along the second circle

A loop of configurations of the half-plane inside radius `A`, with a point added that rests at
`(A, 0)` as an axis, gives a toroidal link.  It is the link which decorates the second circle of
the torus by the closed braid of the loop in the annulus.

## Main results

* `SkeinStructure.TorusLoops.decorate_mk_loop`: the decoration of the link of a loop is its
  toroidal link.
* `SkeinStructure.TorusLoops.decorate_closure`: the same for the closed braid of a word.
-/

noncomputable section

namespace SkeinStructure.TorusLoops

open Braid Braid.ClosedBraid Skein Homfly Set
open Homfly.LoopBands (angle)
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

/-- The direction of a point of the right half-plane is given by the arctangent of its slope. -/
theorem direction_eq_exp_arctan {X y : ℝ} (hX : 0 < X) :
    direction ((X : ℂ) + (y : ℂ) * Complex.I) = Circle.exp (Real.arctan (y / X)) := by
  set w : ℂ := (X : ℂ) + (y : ℂ) * Complex.I
  have hre : w.re = X := by simp [w]
  have hw : w ≠ 0 := fun he => hX.ne' (by rw [← hre, he, Complex.zero_re])
  have harg : Real.arctan (y / X) = w.arg := by
    have h := Complex.abs_arg_lt_pi_div_two_iff.2
      (Or.inl (by rw [hre]; exact hX) : 0 < w.re ∨ w = 0)
    rw [abs_lt] at h
    rw [← Real.arctan_tan h.1 h.2, Complex.tan_arg]
    simp [w]
  refine Subtype.ext ?_
  rw [coe_direction hw, Circle.coe_exp, harg, div_eq_iff (by simpa using hw), mul_comm,
    Complex.norm_mul_exp_arg_mul_I]

/-- The logarithm of the modulus of a complex number as half of that of a sum of squares. -/
theorem log_norm_eq (X y : ℝ) :
    Real.log ‖(X : ℂ) + (y : ℂ) * Complex.I‖ = Real.log (X ^ 2 + y ^ 2) / 2 := by
  rw [Complex.norm_add_mul_I, Real.log_sqrt (by positivity)]

variable {n : ℕ} {σ : Equiv.Perm (Fin n)}

/-- A function on the strands which follows the permutation round the circle is bounded. -/
theorem exists_abs_le_of_shift {g : Fin n → ℝ → ℝ} (hg : ∀ k, Continuous (g k))
    (hs : ∀ k θ, g k (θ + 2 * Real.pi) = g (σ k) θ) : ∃ M, ∀ k θ, |g k θ| ≤ M := by
  have hb : ∀ k, ∃ M, ∀ θ ∈ Icc 0 (2 * Real.pi), |g k θ| ≤ M := fun k => by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hg k).abs.continuousOn
    exact ⟨M, fun θ hθ => hM ⟨θ, hθ, rfl⟩⟩
  choose M hM using hb
  refine ⟨∑ k, |M k|, fun k θ => ?_⟩
  obtain ⟨q, θ₀, hθ₀, rfl⟩ := exists_int_mul_add_mem_Ico θ
  have hshift := apply_add_int_mul_two_pi σ (fun k t => (g k t, g k t))
    (fun k t => Prod.ext (hs k t) (hs k t)) q k θ₀
  rw [(Prod.mk.inj hshift).1]
  exact ((hM _ θ₀ (Ico_subset_Icc_self hθ₀)).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg _) (Finset.mem_univ _))

/-- The angle on the first circle of the point `t` of a band of half-width `ε` at the moved slope
`x`: at `v = 0` as under the embedding of the annulus, at `v = 1` affine in `t`. -/
def bandAngle (c ε v x t : ℝ) : ℝ :=
  (1 - v) * Real.arctan (x - ε * t) + v * (Real.arctan (x - c) - ε * t)

/-- The angle of a band is smooth in all its arguments. -/
theorem contDiff_bandAngle (c ε : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => bandAngle c ε p.1 p.2.1 p.2.2 := by
  have hv : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 := contDiff_fst
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ε * p.2.2 :=
    contDiff_const.mul (contDiff_snd.comp contDiff_snd)
  exact ((contDiff_const.sub hv).mul (Real.contDiff_arctan.comp (hx.sub ht))).add
    (hv.mul ((Real.contDiff_arctan.comp (hx.sub contDiff_const)).sub ht))

/-- The band of the moved slope `R k` at the height `Z k` along the second circle. -/
def slopeBand (σ : Equiv.Perm (Fin n)) (R Z : Fin n → ℝ → ℝ) (c ε v : ℝ) (k : Fin n)
    (p : ℝ × ℝ) : (Circle × Circle) × ℝ :=
  ((Circle.exp (bandAngle c ε v (R k (angle σ k p.1)) p.2), Circle.exp (angle σ k p.1)),
    Z k (angle σ k p.1))

/-- A convex combination of two positive numbers is positive. -/
theorem combination_pos {v a b : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - v) * a + v * b := by
  rcases hv.1.eq_or_lt with h | h
  · rw [← h]; linarith
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hv.2) ha.le) (mul_pos h hb)

variable {R Z : Fin n → ℝ → ℝ} {c ε v : ℝ}

/-- The bands of the moved slopes form a family of bands. -/
theorem isBandFamily_slopeBand (hP : IsConfLoop σ R Z) (hv : v ∈ Icc (0 : ℝ) 1)
    (hε1 : ε ≤ 1) (hR : LoopBands.IsWidth R Z ε)
    (hL : LoopBands.IsWidth (fun k θ => Real.arctan (R k θ - c) + Real.pi / 2) Z ε) {m : ℕ}
    {f : Fin m → Fin n} (hf : LoopBands.IsBase σ f) :
    IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) fun i => slopeBand σ R Z c ε v (f i) := by
  have hε0 := hR.1
  have hθ : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => angle σ k p.1 := fun k =>
    ContDiff.mul (𝕜 := ℝ) (contDiff_const (c := 2 * Real.pi * Function.minimalPeriod σ k))
      contDiff_fst
  have hG : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      bandAngle c ε v (R k (angle σ k p.1)) p.2 := fun k =>
    (contDiff_bandAngle c ε).comp
      (contDiff_const.prodMk (((hP.contDiff_r k).comp (hθ k)).prodMk contDiff_snd))
  have hb : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (slopeBand σ R Z c ε v k) := fun k =>
    ((contMDiff_circleExp.comp (hG k).contMDiff).prodMk
      (contMDiff_circleExp.comp (hθ k).contMDiff)).prodMk
      ((hP.contDiff_z k).comp (hθ k)).contMDiff
  refine ⟨fun i => hb _, fun i s t => ?_, fun i s t _ => ?_, fun i j s t s' t' ht ht' he => ?_,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · have hs : angle σ (f i) (s + 1) = angle σ (f i) s +
        ((Function.minimalPeriod σ (f i) : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [angle]; push_cast; ring
    obtain ⟨hr, hz⟩ := LoopBands.add_turns hP (f i) (angle σ (f i) s)
      (Function.minimalPeriod σ (f i))
    rw [LoopBands.pow_period] at hr hz
    simp only [slopeBand, hs, hr, hz]
    exact Prod.ext (Prod.ext rfl (Circle.exp_eq_exp.2 ⟨_, rfl⟩)) rfl
  · set k := f i
    let flat : (Circle × Circle) × ℝ → ℂ × ℂ := fun x => ((x.1.2 : ℂ), (x.1.1 : ℂ))
    have hflat : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℂ) ∞ flat :=
      ContMDiff.prodMk_space
        (ClosedBraidBand.contMDiff_circleCoe.comp (contMDiff_snd.comp contMDiff_fst))
        (ClosedBraidBand.contMDiff_circleCoe.comp (contMDiff_fst.comp contMDiff_fst))
    have hc : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ × ℂ) (flat ∘ slopeBand σ R Z c ε v k) (s, t) =
        (mfderiv _ 𝓘(ℝ, ℂ × ℂ) flat (slopeBand σ R Z c ε v k (s, t))).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) _ (slopeBand σ R Z c ε v k) (s, t)) :=
      mfderiv_comp (s, t) (hflat.mdifferentiableAt (by simp)) ((hb k).mdifferentiableAt (by simp))
    refine Function.Injective.of_comp
      (f := mfderiv _ 𝓘(ℝ, ℂ × ℂ) flat (slopeBand σ R Z c ε v k (s, t))) ?_
    rw [← ContinuousLinearMap.coe_comp, ← hc, mfderiv_eq_fderiv]
    have hang : HasDerivAt (angle σ k) (2 * Real.pi * Function.minimalPeriod σ k) s :=
      ((hasDerivAt_id s).const_mul _).congr_deriv (mul_one _)
    have he := (hang.ofReal_comp.mul_const Complex.I).cexp.hasFDerivAt.comp
      ((s, t) : ℝ × ℝ) (hasFDerivAt_fst (𝕜 := ℝ))
    set g : ℝ × ℝ → ℝ := fun p => bandAngle c ε v (R k (angle σ k p.1)) p.2 with hgdef
    have hg : HasFDerivAt g (fderiv ℝ g (s, t)) (s, t) :=
      ((hG k).contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have hy := ((Complex.ofRealCLM.hasFDerivAt.comp ((s, t) : ℝ × ℝ) hg).mul_const Complex.I).cexp
    have heq : flat ∘ slopeBand σ R Z c ε v k = fun p : ℝ × ℝ =>
        (Complex.exp ((angle σ k p.1 : ℂ) * Complex.I),
          Complex.exp ((g p : ℂ) * Complex.I)) := by
      funext p
      simp [flat, slopeBand, Circle.coe_exp, g]
    rw [heq]
    erw [(he.prodMk hy).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj hw
    simp [Function.comp_def, LinearMap.toSpanSingleton_apply,
      Complex.exp_ne_zero, Real.pi_ne_zero, Complex.I_ne_zero] at h1
    replace h1 : w.1 = 0 := h1.resolve_right (LoopBands.period_pos σ k).ne'
    replace h2 : fderiv ℝ g (s, t) w = 0 := by
      change Complex.exp _ * (Complex.I * ((fderiv ℝ g (s, t) w : ℝ) : ℂ)) = 0 at h2
      simpa [Complex.exp_ne_zero, Complex.I_ne_zero] using h2
    set x := R k (angle σ k s) with hx
    have hd : HasDerivAt (fun τ => g (s, τ))
        ((1 - v) * (1 / (1 + (x - ε * t) ^ 2) * -ε) + v * -ε) t := by
      have hlin : HasDerivAt (fun τ : ℝ => x - ε * τ) (-ε) t :=
        (((hasDerivAt_id t).const_mul ε).const_sub x).congr_deriv (by ring)
      have hlin' : HasDerivAt (fun τ : ℝ => Real.arctan (x - c) - ε * τ) (-ε) t :=
        (((hasDerivAt_id t).const_mul ε).const_sub _).congr_deriv (by ring)
      exact (hlin.arctan.const_mul _).add (hlin'.const_mul _)
    have hd' : HasDerivAt (fun τ => g (s, τ)) (fderiv ℝ g (s, t) (0, 1)) t :=
      hg.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    have hpos : 0 < (1 - v) * (1 / (1 + (x - ε * t) ^ 2) * ε) + v * ε :=
      combination_pos hv (by positivity) hε0
    obtain ⟨w₁, w₂⟩ := w
    dsimp only at h1
    subst h1
    rw [show ((0, w₂) : ℝ × ℝ) = w₂ • (0, 1) by simp, map_smul, smul_eq_mul, mul_eq_zero] at h2
    rcases h2 with h2 | h2
    · rw [h2]; rfl
    · exact absurd (hd.unique hd') fun h' => by rw [h2] at h'; linarith
  · simp only [slopeBand, Prod.mk.injEq] at he
    obtain ⟨⟨ha, hs⟩, hz⟩ := he
    obtain ⟨q, hq⟩ := Circle.exp_eq_exp.1 hs
    obtain ⟨hr', hz'⟩ := LoopBands.add_turns hP (f i) (angle σ (f j) s') q
    rw [hq, hr'] at ha
    rw [hq, hz'] at hz
    set θ := angle σ (f j) s'
    set k := (σ ^ q) (f i)
    obtain ⟨e, hee⟩ := Circle.exp_eq_exp.1 ha
    have hεt : ∀ {τ : ℝ}, |τ| ≤ 1 → |ε * τ| ≤ 1 := fun {τ} h => by
      rw [abs_mul, abs_of_pos hε0]
      nlinarith [abs_nonneg τ]
    have hbd : ∀ x τ : ℝ, |τ| ≤ 1 → |bandAngle c ε v x τ| < Real.pi := fun x τ hτ => by
      have := Real.pi_gt_three
      have ha1 := Real.arctan_lt_pi_div_two (x - ε * τ)
      have ha2 := Real.neg_pi_div_two_lt_arctan (x - ε * τ)
      have hb1 := Real.arctan_lt_pi_div_two (x - c)
      have hb2 := Real.neg_pi_div_two_lt_arctan (x - c)
      have hτ' := abs_le.1 (hεt hτ)
      rw [abs_lt]
      unfold bandAngle
      have u1 := combination_pos hv (a := Real.arctan (x - ε * τ) + Real.pi)
        (b := Real.arctan (x - c) - ε * τ + Real.pi) (by linarith) (by linarith)
      have u2 := combination_pos hv (a := Real.pi - Real.arctan (x - ε * τ))
        (b := Real.pi - (Real.arctan (x - c) - ε * τ)) (by linarith) (by linarith)
      constructor <;> linarith
    have he0 : e = 0 := by
      have h1 := abs_lt.1 (hbd (R k θ) t ht)
      have h2 := abs_lt.1 (hbd (R (f j) θ) t' ht')
      have hpi := Real.pi_pos
      have hlo : (-1 : ℝ) < e := by nlinarith
      have hhi : (e : ℝ) < 1 := by nlinarith
      have : -1 < e ∧ e < 1 := ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
      omega
    rw [he0, Int.cast_zero, zero_mul, add_zero] at hee
    have key : ∀ a b τ τ', |τ| ≤ 1 → |τ'| ≤ 1 → Z a θ = Z b θ → a ≠ b → R b θ < R a θ →
        bandAngle c ε v (R b θ) τ' < bandAngle c ε v (R a θ) τ := by
      intro a b τ τ' hτ hτ' hzz hab hlt
      have d1 : 2 * ε < R a θ - R b θ := by
        by_contra hh
        exact hab (hR.2 θ a b hzz (by rw [abs_of_pos (sub_pos.2 hlt)]; linarith))
      have hmono := Real.arctan_strictMono (sub_lt_sub_right hlt c)
      have d2 : 2 * ε < Real.arctan (R a θ - c) - Real.arctan (R b θ - c) := by
        by_contra hh
        refine hab (hL.2 θ a b hzz ?_)
        rw [add_sub_add_right_eq_sub, abs_of_pos (sub_pos.2 hmono)]
        linarith
      rw [abs_le] at hτ hτ'
      have a1 : Real.arctan (R b θ - ε * τ') < Real.arctan (R a θ - ε * τ) :=
        Real.arctan_strictMono (by nlinarith)
      have := combination_pos hv (sub_pos.2 a1)
        (b := Real.arctan (R a θ - c) - ε * τ - (Real.arctan (R b θ - c) - ε * τ'))
        (by nlinarith)
      unfold bandAngle
      linarith
    have hk : k = f j := by
      by_contra hne
      rcases lt_trichotomy (R k θ) (R (f j) θ) with hlt | heq | hlt
      · exact (key _ _ t' t ht' ht hz.symm (Ne.symm hne) hlt).ne hee
      · exact hne (hP.inj θ _ _ heq hz)
      · exact (key _ _ t t' ht ht' hz hne hlt).ne' hee
    have hij : i = j := (hf (f j)).unique ⟨q, hk⟩ (Equiv.Perm.SameCycle.refl _ _)
    subst hij
    refine ⟨rfl, ?_, ?_⟩
    · rw [hk] at hee
      by_contra htt
      have mono : ∀ {τ τ'}, τ' < τ → bandAngle c ε v (R (f i) θ) τ <
          bandAngle c ε v (R (f i) θ) τ' := fun {τ τ'} hlt => by
        have := combination_pos hv (a := Real.arctan (R (f i) θ - ε * τ') -
            Real.arctan (R (f i) θ - ε * τ))
          (b := Real.arctan (R (f i) θ - c) - ε * τ' - (Real.arctan (R (f i) θ - c) - ε * τ))
          (sub_pos.2 (Real.arctan_strictMono (by nlinarith))) (by nlinarith)
        unfold bandAngle
        linarith
      rcases lt_or_gt_of_ne htt with hlt | hlt
      · exact (mono hlt).ne' hee
      · exact (mono hlt).ne hee
    · obtain ⟨l, hl⟩ : (Function.minimalPeriod σ (f i) : ℤ) ∣ q := by
        exact (MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := f i)).1 hk
      refine ⟨-l, ?_⟩
      simp only [θ, angle, hl] at hq
      push_cast at hq ⊢
      have : (0 : ℝ) < Function.minimalPeriod σ (f i) := by
        exact_mod_cast LoopBands.period_pos σ (f i)
      refine mul_left_cancel₀ (show 2 * Real.pi * (Function.minimalPeriod σ (f i) : ℝ) ≠ 0 by
        positivity) ?_
      linarith

/-- Powers commute with an injection that intertwines two permutations. -/
theorem zpow_apply_of_semiconj {N : ℕ} {ρ : Equiv.Perm (Fin N)} {ι : Fin n → Fin N}
    (hρ : ∀ k, ρ (ι k) = ι (σ k)) (q : ℤ) : ∀ k, (ρ ^ q) (ι k) = ι ((σ ^ q) k) := by
  induction q using Int.induction_on with
  | zero => intro k; rfl
  | succ i ih => intro k; rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, hρ, ih]
  | pred i ih => intro k; rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, show ρ⁻¹ (ι k) = ι (σ⁻¹ k) from
        Equiv.Perm.inv_eq_iff_eq.2 (by rw [hρ]; simp), ih]

variable {r z : Fin n → ℝ → ℝ} {n' : ℕ} {o : Fin n'} {π' : Equiv.Perm (Fin n')}
  {r' z' : Fin n' → ℝ → ℝ} {ι : Fin n → Fin n'} {A : ℝ}
  {K : Type*} [CommRing K] (a₀ ζ δ : K)

/-- **A link of the annulus along the second circle is a toroidal link.**  The loop of the
toroidal link is that of the link of the annulus with an axis resting at `(A, 0)`, beyond all
the strands. -/
theorem decorate_mk_loop (h : IsConfLoop σ r z) (h' : IsConfLoop π' r' z') (h0 : π' o = o)
    (hι : Function.Injective ι) (hιo : ∀ k, ι k ≠ o) (hrange : ∀ b, b ≠ o → ∃ k, ι k = b)
    (hπ : ∀ k, π' (ι k) = ι (σ k)) (hr : ∀ k θ, r' (ι k) θ = r k θ)
    (hz : ∀ k θ, z' (ι k) θ = z k θ) (hro : ∀ θ, r' o θ = A) (hzo : ∀ θ, z' o θ = 0)
    (hA : ∀ k θ, r k θ < A) {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0]) {m : ℕ}
    {b : Fin m → ℝ × ℝ → (Circle × ℝ) × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b)
    (hbc : OrientedLinkClass.mk b hb = LoopBands.loopClass h) {m' : ℕ}
    {b' : Fin m' → ℝ × ℝ → (Circle × Circle) × ℝ}
    (hb' : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b')
    (hbc' : OrientedLinkClass.mk b' hb' = torusClass h' h0) :
    TorusAlgebra.decorate a₀ ζ δ γ (FramedSkein.mk _ a₀ ζ δ b hb) =
      FramedSkein.mk _ a₀ ζ δ b' hb' := by
  have hX : ∀ k θ, 0 < A - r k θ := fun k θ => sub_pos.2 (hA k θ)
  obtain ⟨M, hM⟩ := exists_abs_le_of_shift (g := z) (fun k => (h.contDiff_z k).continuous) h.shift_z
  obtain ⟨U, hU⟩ := exists_abs_le_of_shift (σ := σ) (g := fun k θ => z k θ / (A - r k θ))
    (fun k => ((h.contDiff_z k).continuous).div
      (continuous_const.sub (h.contDiff_r k).continuous) fun θ => (hX k θ).ne')
    fun k θ => by rw [h.shift_z, h.shift_r]
  set c₀ := max (M + 1) (U + 1)
  set R := polarRadius r z A c₀ with hRdef
  set Z := polarHeight r z A with hZdef
  have hh := confHomotopic_polar h hA hM (le_max_left _ (U + 1)) fun k θ => by
    have : U + 1 ≤ c₀ := le_max_right _ _
    have := (abs_le.1 (hU k θ)).1
    unfold polarRadius
    linarith
  have hP : IsConfLoop σ R Z := hh.isConfLoop_right
  have hQ : IsConfLoop σ (fun k θ => Real.arctan (R k θ - c₀) + Real.pi / 2) Z :=
    ⟨fun k => (Real.contDiff_arctan.comp ((hP.contDiff_r k).sub contDiff_const)).add contDiff_const,
      hP.contDiff_z, fun k θ => by linarith [Real.neg_pi_div_two_lt_arctan (R k θ - c₀)],
      fun θ k l hrr hzz => hP.inj θ k l
        (by linarith [Real.arctan_injective (add_right_cancel hrr)]) hzz,
      fun k θ => by rw [hP.shift_r], hP.shift_z⟩
  obtain ⟨ε₁, hε₁⟩ := LoopBands.exists_width hP
  obtain ⟨ε₂, hε₂⟩ := LoopBands.exists_width hQ
  obtain ⟨ε₃, hε₃⟩ := exists_torusWidth h' h0
  set ε := min (min ε₁ ε₂) ε₃
  have hε0 : 0 < ε := lt_min (lt_min hε₁.1 hε₂.1) hε₃.1
  have hεR := hε₁.mono hε0 ((min_le_left _ _).trans (min_le_left _ _))
  have hεL := hε₂.mono hε0 ((min_le_left _ _).trans (min_le_right _ _))
  have hεT := hε₃.mono hε0 (min_le_right _ _)
  have hzpow := zpow_apply_of_semiconj hπ
  have hper : ∀ k, Function.minimalPeriod π' (ι k) = Function.minimalPeriod σ k := fun k => by
    refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun i => ?_
    show (⇑π')^[i] (ι k) = ι k ↔ (⇑σ)^[i] k = k
    rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, ← zpow_natCast, ← zpow_natCast, hzpow,
      hι.eq_iff]
  choose f hf using fun i => hrange _ ((isAxisBase_axisCycleMin h0).1 i)
  have hbase : LoopBands.IsBase σ f := fun k => by
    have hsc : ∀ l, π'.SameCycle (ι l) (ι k) ↔ σ.SameCycle l k := fun l =>
      exists_congr fun q => by rw [hzpow, hι.eq_iff]
    simpa [← hf, hsc] using (isAxisBase_axisCycleMin h0).2 (ι k) (hιo k)
  have hB := LoopBands.isBandFamily hP hεR hbase
  have h1 : FramedSkein.mk (Skein.thickenedOrientation Skein.annulusOrientation) a₀ ζ δ b hb =
      FramedSkein.mk _ a₀ ζ δ _ hB :=
    FramedSkein.mk_congr _ _ _ _ ((hbc.trans
      (LoopBands.loopClass_eq_of_confHomotopic hh h hP)).trans
      (LoopBands.mk_eq_loopClass hP hεR hbase).symm)
  rw [h1, decorate_mk]
  refine FramedSkein.mk_congr _ _ _ _ (Eq.trans ?_ ((mk_eq_torusClass h' h0 hεT).trans hbc'.symm))
  have hG : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      bandAngle c₀ ε p.1 (R k (angle σ k p.2.1)) p.2.2 := fun k => by
    exact (contDiff_bandAngle c₀ ε).comp (contDiff_fst.prodMk (((hP.contDiff_r k).comp
      (ContDiff.mul (𝕜 := ℝ) contDiff_const (contDiff_fst.comp contDiff_snd))).prodMk
        (contDiff_snd.comp contDiff_snd)))
  refine Quotient.sound (Relation.EqvGen.rel _ _ ⟨fun v i => slopeBand σ R Z c₀ ε v (f i),
    Equiv.refl _, fun _ => -1, fun i => ?_, fun v hv =>
      isBandFamily_slopeBand hP hv hεT.2.1 hεR hεL hbase, fun _ => by simp, ?_, fun i s t => ?_⟩)
  · have hang : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => angle σ (f i) p.2.1 :=
      contDiff_const.mul (contDiff_fst.comp contDiff_snd)
    exact ((contMDiff_circleExp.comp (hG (f i)).contMDiff).prodMk
      (contMDiff_circleExp.comp hang.contMDiff)).prodMk
      ((hP.contDiff_z (f i)).comp hang).contMDiff
  · funext i p
    simp [slopeBand, bandAngle, LoopBands.band, TorusPlacement.slopeEmbedding,
      TorusPlacement.thickMatrix, TorusPlacement.axisAnnulus, hγ, ← Circle.exp_neg,
      ← Real.arctan_neg, sub_eq_add_neg, add_comm]
  · show slopeBand σ R Z c₀ ε 1 (f i) (s, t) =
      band o π' r' z' ε (axisCycleMin o π' i) (s, -1 * t)
    have hang : angle π' (ι (f i)) s = angle σ (f i) s := by simp [angle, hper]
    rw [← hf i]
    simp only [band, slopeBand, hang]
    set θ := angle σ (f i) s
    have hrel : rel o r' z' (ι (f i)) θ =
        ((A - r (f i) θ : ℝ) : ℂ) + (z (f i) θ : ℂ) * Complex.I := by
      simp [rel, hr, hz, hro, hzo]
    rw [hrel, direction_eq_exp_arctan (hX _ _), log_norm_eq, ← Circle.exp_add]
    simp [hRdef, hZdef, bandAngle, polarRadius, polarHeight, sub_eq_add_neg]

/-- **The closed braid of a word along the second circle is a toroidal link.** -/
theorem decorate_closure {w : List (Fin (n - 1) × Bool)} (h' : IsConfLoop π' r' z')
    (h0 : π' o = o) (hι : Function.Injective ι) (hιo : ∀ k, ι k ≠ o)
    (hrange : ∀ b, b ≠ o → ∃ k, ι k = b) (hπ : ∀ k, π' (ι k) = ι (strandPerm w k))
    (hr : ∀ k θ, r' (ι k) θ = (strandPos w k θ).1) (hz : ∀ k θ, z' (ι k) θ = (strandPos w k θ).2)
    (hro : ∀ θ, r' o θ = A) (hzo : ∀ θ, z' o θ = 0) (hA : ∀ k θ, (strandPos w k θ).1 < A)
    {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0]) {m' : ℕ}
    {b' : Fin m' → ℝ × ℝ → (Circle × Circle) × ℝ}
    (hb' : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b')
    (hbc' : OrientedLinkClass.mk b' hb' = torusClass h' h0) :
    TorusAlgebra.decorate a₀ ζ δ γ (FramedAnnulus.closure a₀ ζ δ w) =
      FramedSkein.mk _ a₀ ζ δ b' hb' :=
  decorate_mk_loop a₀ ζ δ (isConfLoop_strandPos w) h' h0 hι hιo hrange hπ hr hz hro hzo hA hγ
    (FramedAnnulus.isBandFamily_braidBands w) (LoopBands.mk_band_eq_wordClass w) hb' hbc'

end SkeinStructure.TorusLoops
