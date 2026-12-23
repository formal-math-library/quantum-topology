/-
Loops of configurations around an axis as families of bands in the thickened torus.
-/
import Canon.Homfly.TorusSkein
import Canon.Lemmas.Homfly.FramedSkein.LoopBands
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Toroidal closed braids

A loop of configurations whose monodromy fixes a point `o` gives a link in
the thickened torus: the point `o` is the axis, and every other point is recorded by the
direction of its difference from the axis, the angle of the loop, and the logarithm of its
distance from the axis.  The bands extend along the first circle, so that they are framed by the
torus.

## Main definitions

* `SkeinStructure.TorusLoops.rel o r z a θ`: the point `a` seen from the axis.
* `SkeinStructure.TorusLoops.band o π r z ε a`: the band through the slot `a`.
* `SkeinStructure.TorusLoops.torusClass`: the isotopy class of a loop.

## Main results

* `SkeinStructure.TorusLoops.torusClass_eq_of_confHomotopic`: homotopic loops have isotopic links.
-/

noncomputable section

namespace SkeinStructure.TorusLoops

open Braid Braid.ClosedBraid Skein Set
open Homfly.LoopBands (angle IsWidth IsBase period_pos pow_period period_zpow)
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

variable {n : ℕ} {o : Fin n} {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- The point `a` of a configuration seen from the axis `o`, as a complex number: minus the
radius in the real part and the height in the imaginary part. -/
def rel (o : Fin n) (r z : Fin n → ℝ → ℝ) (a : Fin n) (θ : ℝ) : ℂ :=
  ((-(r a θ - r o θ) : ℝ) : ℂ) + ((z a θ - z o θ : ℝ) : ℂ) * Complex.I

/-- Points other than the axis are off the axis. -/
theorem rel_ne_zero (h : IsConfLoop π r z) {a : Fin n} (ha : a ≠ o) (θ : ℝ) :
    rel o r z a θ ≠ 0 := fun he => by
  have h1 := congrArg Complex.re he
  have h2 := congrArg Complex.im he
  simp [rel] at h1 h2
  exact ha (h.inj θ _ _ (by linarith) (by linarith))

/-- Distinct points are seen at distinct places. -/
theorem eq_of_rel_eq (h : IsConfLoop π r z) {a b : Fin n} {θ : ℝ}
    (he : rel o r z a θ = rel o r z b θ) : a = b := by
  have h1 := congrArg Complex.re he
  have h2 := congrArg Complex.im he
  simp [rel] at h1 h2
  exact h.inj θ _ _ (by linarith) (by linarith)

/-- A point seen from the axis moves smoothly with the time of a family and the angle. -/
theorem contDiff_rel {R Z : ℝ → Fin n → ℝ → ℝ}
    (hR : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => R p.1 a p.2)
    (hZ : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 a p.2) (a : Fin n) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => rel o (R p.1) (Z p.1) a p.2 :=
  (Complex.ofRealCLM.contDiff.comp ((hR a).sub (hR o)).neg).add
    ((Complex.ofRealCLM.contDiff.comp ((hZ a).sub (hZ o))).mul contDiff_const)

/-- After `q` turns a point is seen as the point `π ^ q a`. -/
theorem rel_add_turns (h : IsConfLoop π r z) (h0 : π o = o) (a : Fin n) (θ : ℝ) (q : ℤ) :
    rel o r z a (θ + q * (2 * Real.pi)) = rel o r z ((π ^ q) a) θ := by
  have hz0 : (π ^ q) o = o := Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h0 q
  simp only [rel, h.shift_r_int q, h.shift_z_int q, hz0]

/-- The direction of a non-zero complex number, and `1` at `0`: the number `Circle.exp w.arg`. -/
def direction (w : ℂ) : Circle :=
  if hw : w = 0 then 1 else ⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.2 hw)])⟩

/-- The direction of a non-zero complex number is the number over its modulus. -/
theorem coe_direction {w : ℂ} (hw : w ≠ 0) : (direction w : ℂ) = w / (‖w‖ : ℂ) := by
  exact congrArg (Subtype.val (p := fun x : ℂ => x ∈ Metric.sphere (0 : ℂ) 1)) (dif_neg hw)

/-- The direction of a non-zero number times its modulus is the number. -/
theorem norm_mul_direction {w : ℂ} (hw : w ≠ 0) : (‖w‖ : ℂ) * (direction w : ℂ) = w := by
  rw [coe_direction hw]
  exact mul_div_cancel₀ w (by simpa using hw)

/-- The direction of a smooth function without zeros is smooth. -/
theorem contMDiff_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℂ}
    (hF : ContDiff ℝ ∞ F) (h0 : ∀ x, F x ≠ 0) :
    ContMDiff 𝓘(ℝ, E) (𝓡 1) ∞ fun x => direction (F x) := by
  have hd : ContDiff ℝ ∞ fun x => F x / (‖F x‖ : ℂ) := by
    simp_rw [div_eq_mul_inv]
    exact hF.mul ((Complex.ofRealCLM.contDiff.comp (hF.norm ℝ h0)).inv fun x => by
      simpa using h0 x)
  refine (ContMDiff.codRestrict_sphere (m := ∞) (n := 1) hd.contMDiff fun x => ?_).congr
    fun x => ?_
  · simp [norm_ne_zero_iff.2 (h0 x)]
  · exact Subtype.ext (coe_direction (h0 x))

/-- The band of half-width `ε` through the slot `a`: at the parameters `(s, t)` it lies in the
direction of the point seen from the axis, turned by `ε t`, at the angle of `s` on the second
circle and at the height of the logarithm of the distance from the axis. -/
def band (o : Fin n) (π : Equiv.Perm (Fin n)) (r z : Fin n → ℝ → ℝ) (ε : ℝ) (a : Fin n)
    (p : ℝ × ℝ) : (Circle × Circle) × ℝ :=
  ((direction (rel o r z a (angle π a p.1)) * Circle.exp (ε * p.2), Circle.exp (angle π a p.1)),
    Real.log ‖rel o r z a (angle π a p.1)‖)

/-- A width is good if no point other than the axis reaches another one by a turn about the
axis of less than twice the width. -/
def IsTorusWidth (o : Fin n) (r z : Fin n → ℝ → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ ε ≤ 1 ∧ ∀ θ a b x, a ≠ o → b ≠ o → |x| ≤ 2 * ε →
    rel o r z b θ = rel o r z a θ * (Circle.exp x : ℂ) → a = b

/-- A smaller width is good. -/
theorem IsTorusWidth.mono {ε ε' : ℝ} (h : IsTorusWidth o r z ε) (h0 : 0 < ε') (hle : ε' ≤ ε) :
    IsTorusWidth o r z ε' :=
  ⟨h0, hle.trans h.2.1, fun θ a b x ha hb hx he => h.2.2 θ a b x ha hb (hx.trans (by linarith)) he⟩

/-- The slots through which the cycles other than the axis are met once each. -/
def IsAxisBase (o : Fin n) (π : Equiv.Perm (Fin n)) {m : ℕ} (f : Fin m → Fin n) : Prop :=
  (∀ c, f c ≠ o) ∧ ∀ k, k ≠ o → ∃! c : Fin m, π.SameCycle (f c) k

/-- The number of cycles other than that of the axis. -/
def numAxisCycles (o : Fin n) (π : Equiv.Perm (Fin n)) : ℕ := ((cycleMins π).erase o).card

/-- The least slots of the cycles other than that of the axis. -/
def axisCycleMin (o : Fin n) (π : Equiv.Perm (Fin n)) (c : Fin (numAxisCycles o π)) : Fin n :=
  ((cycleMins π).erase o).orderEmbOfFin rfl c

/-- The least slots meet every cycle other than that of the axis once. -/
theorem isAxisBase_axisCycleMin (h0 : π o = o) : IsAxisBase o π (axisCycleMin o π) := by
  have hmem : ∀ c, axisCycleMin o π c ∈ (cycleMins π).erase o := fun c =>
    Finset.orderEmbOfFin_mem _ _ _
  refine ⟨fun c => (Finset.mem_erase.1 (hmem c)).1, fun k hk => ?_⟩
  obtain ⟨c, hc, huniq⟩ := existsUnique_sameCycle_cycleMin π k
  have hne : cycleMin π c ≠ o := fun he => by
    rw [he] at hc
    obtain ⟨q, hq⟩ := hc
    exact hk (hq.symm.trans (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h0 q))
  have hin : cycleMin π c ∈ (cycleMins π).erase o :=
    Finset.mem_erase.2 ⟨hne, Finset.orderEmbOfFin_mem _ _ _⟩
  obtain ⟨c', hc'⟩ : cycleMin π c ∈ Set.range (axisCycleMin o π) := by
    change cycleMin π c ∈ Set.range (((cycleMins π).erase o).orderEmbOfFin rfl)
    rw [Finset.range_orderEmbOfFin]
    exact hin
  refine ⟨c', show π.SameCycle (axisCycleMin o π c') k by rw [hc']; exact hc, fun d hd => ?_⟩
  obtain ⟨d', hd'⟩ : axisCycleMin o π d ∈ Set.range (cycleMin π) := by
    change axisCycleMin o π d ∈ Set.range ((cycleMins π).orderEmbOfFin rfl)
    rw [Finset.range_orderEmbOfFin]
    exact (Finset.mem_erase.1 (hmem d)).2
  have hdc : d' = c := huniq d' (show π.SameCycle (cycleMin π d') k by rw [hd']; exact hd)
  exact ((cycleMins π).erase o).orderEmbOfFin rfl |>.injective
    (hd'.symm.trans ((congrArg (cycleMin π) hdc).trans hc'.symm))

/-- The bands of a loop through base slots form a family of bands in the thickened torus. -/
theorem isBandFamily (h : IsConfLoop π r z) (h0 : π o = o) {ε : ℝ} (hε : IsTorusWidth o r z ε)
    {m : ℕ} {f : Fin m → Fin n} (hf : IsAxisBase o π f) :
    IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) fun c => band o π r z ε (f c) := by
  have hθ : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => angle π k p.1 := fun k =>
    ContDiff.mul (𝕜 := ℝ) (contDiff_const (c := 2 * Real.pi * Function.minimalPeriod π k))
      contDiff_fst
  have hrel : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => rel o r z k (angle π k p.1) := fun k =>
    (contDiff_rel (R := fun _ => r) (Z := fun _ => z) (fun a => (h.contDiff_r a).comp contDiff_snd)
      (fun a => (h.contDiff_z a).comp contDiff_snd) k).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk (hθ k))
  have hne : ∀ (c : Fin m) θ, rel o r z (f c) θ ≠ 0 := fun c θ => rel_ne_zero h (hf.1 c) θ
  have hb : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (band o π r z ε (f c)) := fun c =>
    (((contMDiff_direction (hrel (f c)) fun p => hne c _).mul
      (contMDiff_circleExp.comp (contDiff_const.mul contDiff_snd).contMDiff)).prodMk
      (contMDiff_circleExp.comp (hθ (f c)).contMDiff)).prodMk
      (((hrel (f c)).norm ℝ fun p => hne c _).log fun p => norm_ne_zero_iff.2 (hne c _)).contMDiff
  refine ⟨hb, fun c s t => ?_, fun c s t _ => ?_, fun c c' s t s' t' ht ht' he => ?_,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · have hs : angle π (f c) (s + 1) = angle π (f c) s +
        ((Function.minimalPeriod π (f c) : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [angle]; push_cast; ring
    simp only [band, hs, rel_add_turns h h0, pow_period]
    exact Prod.ext (Prod.ext rfl (Circle.exp_eq_exp.2 ⟨_, rfl⟩)) rfl
  · set k := f c
    let flat : (Circle × Circle) × ℝ → ℂ × ℂ := fun x => ((x.1.1 : ℂ), (x.1.2 : ℂ))
    have hflat : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℂ) ∞ flat :=
      ContMDiff.prodMk_space
        (Homfly.ClosedBraidBand.contMDiff_circleCoe.comp (contMDiff_fst.comp contMDiff_fst))
        (Homfly.ClosedBraidBand.contMDiff_circleCoe.comp (contMDiff_snd.comp contMDiff_fst))
    have hc : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ × ℂ) (flat ∘ band o π r z ε k) (s, t) =
        (mfderiv _ 𝓘(ℝ, ℂ × ℂ) flat (band o π r z ε k (s, t))).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) _ (band o π r z ε k) (s, t)) :=
      mfderiv_comp (s, t) (hflat.mdifferentiableAt (by simp)) ((hb c).mdifferentiableAt (by simp))
    refine Function.Injective.of_comp
      (f := mfderiv _ 𝓘(ℝ, ℂ × ℂ) flat (band o π r z ε k (s, t))) ?_
    rw [← ContinuousLinearMap.coe_comp, ← hc, mfderiv_eq_fderiv]
    set F : ℝ → ℂ := fun x => (direction (rel o r z k (angle π k x)) : ℂ) with hF
    have hFd : DifferentiableAt ℝ F s :=
      ((contMDiff_iff_contDiff.1 (Homfly.ClosedBraidBand.contMDiff_circleCoe.comp
        (contMDiff_direction ((hrel k).comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ)))))
          fun x => hne c _))).contDiffAt.differentiableAt (by simp))
    have hang : HasDerivAt (angle π k) (2 * Real.pi * Function.minimalPeriod π k) s :=
      ((hasDerivAt_id s).const_mul _).congr_deriv (mul_one _)
    have hh := (hang.ofReal_comp.mul_const Complex.I).cexp.hasFDerivAt.comp
      ((s, t) : ℝ × ℝ) (hasFDerivAt_fst (𝕜 := ℝ))
    have ht' : HasDerivAt (fun x : ℝ => ε * x) ε t :=
      ((hasDerivAt_id t).const_mul ε).congr_deriv (mul_one _)
    have hv := (hFd.hasFDerivAt.comp ((s, t) : ℝ × ℝ) (hasFDerivAt_fst (𝕜 := ℝ))).mul
      ((ht'.ofReal_comp.mul_const Complex.I).cexp.hasFDerivAt.comp ((s, t) : ℝ × ℝ)
        (hasFDerivAt_snd (𝕜 := ℝ)))
    have heq : flat ∘ band o π r z ε k = fun p : ℝ × ℝ =>
        (F p.1 * Complex.exp (((ε * p.2 : ℝ) : ℂ) * Complex.I),
          Complex.exp ((angle π k p.1 : ℂ) * Complex.I)) := by
      funext p
      simp [flat, band, Circle.coe_exp, F]
    rw [heq]
    erw [(hv.prodMk hh).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv0 => ?_
    obtain ⟨h2, h1⟩ := Prod.mk.inj hv0
    simp [Function.comp_def, LinearMap.toSpanSingleton_apply,
      Complex.exp_ne_zero, Real.pi_ne_zero, Complex.I_ne_zero] at h1
    replace h1 : v.1 = 0 := h1.resolve_right (period_pos π k).ne'
    have hF0 : F s ≠ 0 := Circle.coe_ne_zero _
    obtain ⟨v₁, v₂⟩ := v
    dsimp only at h1
    subst h1
    simp [LinearMap.toSpanSingleton_apply, hF0, Complex.exp_ne_zero,
      Complex.I_ne_zero, hε.1.ne'] at h2
    rw [h2]
    rfl
  · simp only [band, Prod.mk.injEq, Circle.exp_eq_exp] at he
    obtain ⟨⟨hd, q, hq⟩, hl⟩ := he
    rw [hq, rel_add_turns h h0] at hd hl
    have ha : (π ^ q) (f c) ≠ o := fun h' => hf.1 c ((π ^ q).injective
      (h'.trans (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h0 q).symm))
    set θ := angle π (f c') s'
    have hA : rel o r z ((π ^ q) (f c)) θ ≠ 0 := rel_ne_zero h ha θ
    have hB : rel o r z (f c') θ ≠ 0 := hne c' θ
    have hn : ‖rel o r z (f c') θ‖ = ‖rel o r z ((π ^ q) (f c)) θ‖ := by
      rw [← Real.exp_log (norm_pos_iff.2 hB), ← hl, Real.exp_log (norm_pos_iff.2 hA)]
    have hrel' : rel o r z (f c') θ =
        rel o r z ((π ^ q) (f c)) θ * (Circle.exp (ε * t - ε * t') : ℂ) := by
      conv_lhs => rw [← norm_mul_direction hB, eq_mul_inv_of_mul_eq hd.symm]
      conv_rhs => rw [← norm_mul_direction hA]
      rw [hn, Circle.exp_sub, div_eq_mul_inv]
      push_cast
      ring
    have hx : |ε * t - ε * t'| ≤ 2 * ε := by
      rw [← mul_sub, abs_mul, abs_of_pos hε.1, mul_comm 2 ε]
      refine mul_le_mul_of_nonneg_left ?_ hε.1.le
      rw [abs_le] at ht ht' ⊢
      constructor <;> linarith
    have hk := hε.2.2 θ _ _ _ ha (hf.1 c') hx hrel'
    have hcc : c = c' := (hf.2 (f c') (hf.1 c')).unique ⟨q, hk⟩ (Equiv.Perm.SameCycle.refl _ _)
    subst hcc
    rw [hk] at hrel'
    obtain ⟨e, he⟩ := Circle.exp_eq_one.1 (Subtype.ext
      (mul_left_cancel₀ hB (hrel'.symm.trans (mul_one _).symm)))
    have he0 : e = 0 := by
      have hlt : |(e : ℝ)| < 1 := by
        have hpi := Real.pi_gt_three
        rw [he, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hx
        nlinarith [hε.2.1, abs_nonneg (e : ℝ)]
      rwa [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hlt
    rw [he0, Int.cast_zero, zero_mul, sub_eq_zero] at he
    refine ⟨rfl, mul_left_cancel₀ hε.1.ne' he, ?_⟩
    obtain ⟨l, hl'⟩ : (Function.minimalPeriod π (f c) : ℤ) ∣ q := by
      exact (MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := π) (b := f c)).1 hk
    refine ⟨-l, ?_⟩
    simp only [θ, angle, hl'] at hq
    push_cast at hq ⊢
    have hne' : 2 * Real.pi * (Function.minimalPeriod π (f c) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < Function.minimalPeriod π (f c) := by exact_mod_cast period_pos π (f c)
      positivity
    refine mul_left_cancel₀ hne' ?_
    linarith

/-- A homotopy of loops has one width that is good at all its times. -/
theorem exists_isTorusWidth {R Z : ℝ → Fin n → ℝ → ℝ}
    (hR : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => R p.1 a p.2)
    (hZ : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 a p.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsConfLoop π (R u) (Z u)) (h0 : π o = o) :
    ∃ ε, ∀ u ∈ Icc (0 : ℝ) 1, IsTorusWidth o (R u) (Z u) ε := by
  have hpi := Real.two_pi_pos
  set D : Fin n → ℝ × ℝ → ℂ := fun a p => rel o (R p.1) (Z p.1) a p.2
  have hD : ∀ a, Continuous (D a) := fun a => (contDiff_rel hR hZ a).continuous
  set C := Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi)
  have hC : IsCompact C := isCompact_Icc.prod isCompact_Icc
  have hne : C.Nonempty := (nonempty_Icc.2 zero_le_one).prod (nonempty_Icc.2 hpi.le)
  have key : ∀ c : Fin n × Fin n, ∃ δ > 0, c.1 ≠ c.2 → ∀ p ∈ C, ∀ x : ℝ,
      |x| ≤ δ → D c.2 p ≠ D c.1 p * (Circle.exp x : ℂ) := by
    intro c
    by_cases hc : c.1 = c.2
    · exact ⟨1, one_pos, fun h' => absurd hc h'⟩
    obtain ⟨p₁, hp₁, hmin⟩ := hC.exists_isMinOn hne
      (((hD c.2).sub (hD c.1)).norm).continuousOn
    obtain ⟨p₂, -, hmax⟩ := hC.exists_isMaxOn hne (hD c.1).norm.continuousOn
    have hpos : 0 < ‖D c.2 p₁ - D c.1 p₁‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun he => hc (eq_of_rel_eq (h p₁.1 hp₁.1) he.symm))
    refine ⟨‖D c.2 p₁ - D c.1 p₁‖ / (‖D c.1 p₂‖ + 1), by positivity, fun _ p hp x hx he => ?_⟩
    have h1 : ‖D c.2 p₁ - D c.1 p₁‖ ≤ ‖D c.2 p - D c.1 p‖ := hmin hp
    rw [he, show D c.1 p * (Circle.exp x : ℂ) - D c.1 p =
        D c.1 p * (Complex.exp (x * Complex.I) - 1) by
      rw [Circle.coe_exp]; ring, norm_mul, mul_comm (x : ℂ)] at h1
    have h2 : ‖D c.1 p‖ ≤ ‖D c.1 p₂‖ := hmax hp
    have h3 : ‖Complex.exp (Complex.I * x) - 1‖ ≤ |x| :=
      (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq (Real.norm_eq_abs x)
    have hb : 0 < ‖D c.1 p₂‖ + 1 := by positivity
    rw [le_div_iff₀ hb] at hx
    nlinarith [norm_nonneg (D c.1 p), mul_le_mul h2 h3 (norm_nonneg _) (norm_nonneg _),
      abs_nonneg x]
  choose δ hδ0 hδ using key
  obtain ⟨ε, hε0, hε1, hε⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ c, 2 * ε ≤ δ c := by
    obtain ⟨c₀, -, hmin⟩ := Finset.univ.exists_min_image δ ⟨(o, o), Finset.mem_univ _⟩
    exact ⟨min 1 (δ c₀ / 2), lt_min one_pos (by linarith [hδ0 c₀]), min_le_left _ _, fun c => by
      linarith [min_le_right (1 : ℝ) (δ c₀ / 2), hmin c (Finset.mem_univ c)]⟩
  refine ⟨ε, fun u hu => ⟨hε0, hε1, fun θ a b x _ _ hx he => ?_⟩⟩
  obtain ⟨q, θ₀, hθ₀, rfl⟩ := exists_int_mul_add_mem_Ico θ
  rw [rel_add_turns (h u hu) h0, rel_add_turns (h u hu) h0] at he
  by_contra hab
  exact hδ ((π ^ q) a, (π ^ q) b) ((π ^ q).injective.ne hab) (u, θ₀) ⟨hu, hθ₀.1, hθ₀.2.le⟩ x
    (hx.trans (hε _)) he

/-- A loop has a good width. -/
theorem exists_torusWidth (h : IsConfLoop π r z) (h0 : π o = o) :
    ∃ ε, IsTorusWidth o r z ε := by
  obtain ⟨ε, hε⟩ := exists_isTorusWidth (R := fun _ => r) (Z := fun _ => z)
    (fun a => (h.contDiff_r a).comp contDiff_snd) (fun a => (h.contDiff_z a).comp contDiff_snd)
    (fun _ _ => h) h0
  exact ⟨ε, hε 0 (left_mem_Icc.2 zero_le_one)⟩

/-- The joint smoothness of the bands of a homotopy of loops. -/
theorem contMDiff_band {R Z : ℝ → Fin n → ℝ → ℝ}
    (hR : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => R p.1 a p.2)
    (hZ : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 a p.2) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    {a : Fin n} (hne' : ∀ u θ, rel o (R u) (Z u) a θ ≠ 0) {g : ℝ × ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × ℝ × ℝ => band o π (R p.1) (Z p.1) (w p.1) a (g p, p.2.2) := by
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => angle π a (g p) := contDiff_const.mul hg
  have hd := (contDiff_rel (o := o) hR hZ a).comp (contDiff_fst.prodMk hθ)
  have hne : ∀ p : ℝ × ℝ × ℝ, rel o (R p.1) (Z p.1) a (angle π a (g p)) ≠ 0 := fun p =>
    hne' p.1 _
  exact (((contMDiff_direction hd hne).mul
    (contMDiff_circleExp.comp ((hw.comp contDiff_fst).mul ht).contMDiff)).prodMk
    (contMDiff_circleExp.comp hθ.contMDiff)).prodMk
    ((hd.norm ℝ hne).log fun p => norm_ne_zero_iff.2 (hne p)).contMDiff

/-- The class of a loop does not depend on the width. -/
theorem mk_band_width (h : IsConfLoop π r z) (h0 : π o = o) {ε ε' : ℝ}
    (hε : IsTorusWidth o r z ε) (hε' : IsTorusWidth o r z ε') {m : ℕ} {f : Fin m → Fin n}
    (hf : IsAxisBase o π f) :
    OrientedLinkClass.mk _ (isBandFamily h h0 hε hf) =
      OrientedLinkClass.mk _ (isBandFamily h h0 hε' hf) := by
  refine Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u c p => band o π r z ((1 - u) * ε + u * ε') (f c) p, Equiv.refl _, fun _ => 1,
        fun c => ?_,
      fun u hu => ?_, fun _ => abs_one, by funext c p; simp, fun c s t => by simp⟩)
  · exact contMDiff_band (R := fun _ => r) (Z := fun _ => z)
      (fun a => (h.contDiff_r a).comp contDiff_snd) (fun a => (h.contDiff_z a).comp contDiff_snd)
      (((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const))
      (fun _ θ => rel_ne_zero h (hf.1 c) θ) (contDiff_fst.comp contDiff_snd)
  · refine isBandFamily h h0 ?_ hf
    rcases le_total ε ε' with hle | hle
    · exact hε'.mono (by nlinarith [hε.1, hε'.1, hu.1, hu.2]) (by nlinarith [hu.1, hu.2])
    · exact hε.mono (by nlinarith [hε.1, hε'.1, hu.1, hu.2]) (by nlinarith [hu.1, hu.2])

/-- The isotopy class of the link of a loop. -/
def torusClass (h : IsConfLoop π r z) (h0 : π o = o) :
    OrientedLinkClass (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ) :=
  OrientedLinkClass.mk _
    (isBandFamily h h0 (exists_torusWidth h h0).choose_spec (isAxisBase_axisCycleMin h0))

/-- Every good width gives the class of the loop. -/
theorem mk_eq_torusClass (h : IsConfLoop π r z) (h0 : π o = o) {ε : ℝ}
    (hε : IsTorusWidth o r z ε) :
    OrientedLinkClass.mk _ (isBandFamily h h0 hε (isAxisBase_axisCycleMin h0)) = torusClass h h0 :=
  mk_band_width h h0 hε (exists_torusWidth h h0).choose_spec (isAxisBase_axisCycleMin h0)

/-- Homotopic loops have the same class. -/
theorem torusClass_eq_of_confHomotopic {r' z' : Fin n → ℝ → ℝ}
    (hh : ConfHomotopic π r z r' z') (h : IsConfLoop π r z) (h' : IsConfLoop π r' z')
    (h0 : π o = o) : torusClass h h0 = torusClass h' h0 := by
  obtain ⟨R, Z, hR, hZ, hRZ, rfl, rfl, rfl, rfl⟩ := hh
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hmem : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hR' : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => R (σ p.1) a p.2 := fun a =>
    (hR a).comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)
  have hZ' : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => Z (σ p.1) a p.2 := fun a =>
    (hZ a).comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)
  obtain ⟨ε, hε⟩ := exists_isTorusWidth hR' hZ' (fun u _ => hRZ _ (hmem u)) h0
  have h0' : σ 0 = 0 := Real.smoothTransition.zero
  have h1' : σ 1 = 1 := Real.smoothTransition.one
  have e0 := hε 0 (left_mem_Icc.2 zero_le_one)
  have e1 := hε 1 (right_mem_Icc.2 zero_le_one)
  rw [h0'] at e0
  rw [h1'] at e1
  rw [← mk_eq_torusClass h h0 e0, ← mk_eq_torusClass h' h0 e1]
  exact Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u c p => band o π (R (σ u)) (Z (σ u)) ε (axisCycleMin o π c) p, Equiv.refl _, fun _ => 1,
      fun c => contMDiff_band hR' hZ' contDiff_const
        (fun u θ => rel_ne_zero (hRZ _ (hmem u)) ((isAxisBase_axisCycleMin h0).1 c) θ)
        (contDiff_fst.comp contDiff_snd),
      fun u hu => isBandFamily (hRZ _ (hmem u)) h0 (hε u hu) (isAxisBase_axisCycleMin h0),
      fun _ => abs_one, by funext c p; simp [h0'], fun c s t => by simp [h1']⟩)

/-- The class of a loop does not depend on the base slots. -/
theorem mk_band_base (h : IsConfLoop π r z) (h0 : π o = o) {ε : ℝ} (hε : IsTorusWidth o r z ε)
    {m m' : ℕ} {f : Fin m → Fin n} {f' : Fin m' → Fin n} (hf : IsAxisBase o π f)
    (hf' : IsAxisBase o π f') :
    OrientedLinkClass.mk _ (isBandFamily h h0 hε hf) =
      OrientedLinkClass.mk _ (isBandFamily h h0 hε hf') := by
  choose σ hσ using fun c => (hf'.2 (f c) (hf.1 c)).exists
  choose τ hτ using fun c => (hf.2 (f' c) (hf'.1 c)).exists
  let e : Fin m ≃ Fin m' :=
    { toFun := σ
      invFun := τ
      left_inv := fun c => (hf.2 (f c) (hf.1 c)).unique ((hτ (σ c)).trans (hσ c))
        (Equiv.Perm.SameCycle.refl _ _)
      right_inv := fun c => (hf'.2 (f' c) (hf'.1 c)).unique ((hσ (τ c)).trans (hτ c))
        (Equiv.Perm.SameCycle.refl _ _) }
  choose q hq using fun c => (hσ c).symm
  set g : Fin m → ℝ := fun c => (q c : ℝ) / Function.minimalPeriod π (f c) with hgdef
  have hang : ∀ c s, angle π (f c) (s + g c) = angle π (f c) s + (q c : ℝ) * (2 * Real.pi) := by
    intro c s
    have : (Function.minimalPeriod π (f c) : ℝ) ≠ 0 := by
      exact_mod_cast (period_pos π (f c)).ne'
    simp only [angle, hgdef]
    field_simp
  refine Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u c p => band o π r z ε (f c) (p.1 + u * g c, p.2), e, fun _ => 1, fun c => ?_,
      fun u _ => ?_, fun _ => abs_one, by funext c p; simp, fun c s t => ?_⟩)
  · exact contMDiff_band (R := fun _ => r) (Z := fun _ => z)
      (fun a => (h.contDiff_r a).comp contDiff_snd)
      (fun a => (h.contDiff_z a).comp contDiff_snd) contDiff_const
      (fun _ θ => rel_ne_zero h (hf.1 c) θ)
      ((contDiff_fst.comp contDiff_snd).add (contDiff_fst.mul contDiff_const))
  · obtain ⟨h1, h2, h3, h4, h5⟩ := isBandFamily h h0 hε hf
    have hshift : ∀ v : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 + v, p.2) := fun v =>
      (contDiff_fst.add contDiff_const).prodMk contDiff_snd
    refine ⟨fun c => (h1 c).comp (hshift _).contMDiff, fun c s t => ?_, fun c s t ht => ?_,
      fun c c' s t s' t' ht ht' he => ?_, fun c s t ht => h5 c _ t ht⟩
    · show band o π r z ε (f c) (s + 1 + u * g c, t) = band o π r z ε (f c) (s + u * g c, t)
      rw [add_right_comm]
      exact h2 c _ t
    · have hd : HasFDerivAt (fun p : ℝ × ℝ => (p.1 + u * g c, p.2))
          (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (s, t) := by
        have := (hasFDerivAt_id (𝕜 := ℝ) ((s, t) : ℝ × ℝ)).add_const (u * g c, (0 : ℝ))
        exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => by ext <;> simp)
      have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
          (band o π r z ε (f c)) := h1 c
      have hcomp := (hc.mdifferentiableAt (by simp) (x := (s + u * g c, t))).hasMFDerivAt.comp
          (s, t)
        hd.hasMFDerivAt
      show Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (band o π r z ε (f c) ∘ fun p : ℝ × ℝ => (p.1 + u * g c, p.2)) (s, t))
      rw [hcomp.mfderiv]
      intro x y hxy
      exact h3 c (s + u * g c) t ht hxy
    · obtain ⟨rfl, rfl, k, hk⟩ := h4 c c' _ t _ t' ht ht' he
      exact ⟨rfl, rfl, k, by linarith⟩
  · show band o π r z ε (f c) (s + 1 * g c, t) = band o π r z ε (f' (σ c)) (s, 1 * t)
    have hper : angle π (f' (σ c)) s = angle π (f c) s := by
      simp only [angle, ← hq c, period_zpow]
    have hr := rel_add_turns h h0 (f c) (angle π (f c) s) (q c)
    rw [hq c] at hr
    simp only [band, one_mul, hper, hang, hr]
    exact Prod.ext (Prod.ext rfl (Circle.exp_eq_exp.2 ⟨_, rfl⟩)) rfl

/-- Relabelling the points, the axis with them, does not change the class of a loop. -/
theorem torusClass_relabel (h : IsConfLoop π r z) (h0 : π o = o) (e : Fin n ≃ Fin n)
    {π' : Equiv.Perm (Fin n)}
    (h' : IsConfLoop π' (fun b => r (e.symm b)) (fun b => z (e.symm b)))
    (h0' : π' (e o) = e o) : torusClass h' h0' = torusClass h h0 := by
  obtain ⟨ε, hε⟩ := exists_torusWidth h h0
  have hrel : ∀ b θ, rel (e o) (fun b => r (e.symm b)) (fun b => z (e.symm b)) b θ =
      rel o r z (e.symm b) θ := fun b θ => by
    simp [rel]
  have hε' : IsTorusWidth (e o) (fun b => r (e.symm b)) (fun b => z (e.symm b)) ε :=
    ⟨hε.1, hε.2.1, fun θ a b x ha hb hx he => e.symm.injective (hε.2.2 θ _ _ x
      (fun h => ha (by rw [← h, Equiv.apply_symm_apply]))
      (fun h => hb (by rw [← h, Equiv.apply_symm_apply])) hx (by rwa [hrel, hrel] at he))⟩
  have hconj : ∀ b, e.symm (π' b) = π (e.symm b) := fun b => h.inj 0 _ _
    ((h'.shift_r b 0).symm.trans (h.shift_r (e.symm b) 0))
    ((h'.shift_z b 0).symm.trans (h.shift_z (e.symm b) 0))
  have hp : π' = e * π * e⁻¹ := Equiv.ext fun b => by
    show π' b = e (π (e.symm b))
    rw [← hconj, Equiv.apply_symm_apply]
  have hsc : ∀ a b, π'.SameCycle a b ↔ π.SameCycle (e.symm a) (e.symm b) := fun a b => by
    rw [hp, Equiv.Perm.sameCycle_conj]
    rfl
  have hper : ∀ b, Function.minimalPeriod π' b = Function.minimalPeriod π (e.symm b) := fun b => by
    refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun k => ?_
    show (⇑π')^[k] b = b ↔ (⇑π)^[k] (e.symm b) = e.symm b
    have hiter : ∀ k : ℕ, e.symm ((⇑π')^[k] b) = (⇑π)^[k] (e.symm b) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hconj, ih]
    rw [← hiter, e.symm.injective.eq_iff]
  set f' := axisCycleMin (e o) π'
  have hf' := isAxisBase_axisCycleMin (o := e o) h0'
  have hf : IsAxisBase o π fun c => e.symm (f' c) := by
    refine ⟨fun c hc => hf'.1 c ((e.apply_symm_apply _).symm.trans (congrArg e hc)), fun k hk => ?_⟩
    obtain ⟨c, hc, huniq⟩ := hf'.2 (e k) (e.injective.ne hk)
    refine ⟨c, ?_, fun c' hc' => huniq c' ?_⟩
    · have := (hsc _ _).1 hc
      rwa [Equiv.symm_apply_apply] at this
    · show π'.SameCycle (f' c') (e k)
      rw [hsc, Equiv.symm_apply_apply]
      exact hc'
  rw [← mk_eq_torusClass h' h0' hε', torusClass,
    mk_band_width h h0 (exists_torusWidth h h0).choose_spec hε (isAxisBase_axisCycleMin h0),
    mk_band_base h h0 hε (isAxisBase_axisCycleMin h0) hf]
  exact OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun c => by
    funext p
    simp [band, angle, hper, hrel, f']

end SkeinStructure.TorusLoops
