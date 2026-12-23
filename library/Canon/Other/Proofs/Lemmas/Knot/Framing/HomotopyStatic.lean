import Canon.Other.Proofs.Lemmas.Knot.Framing
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.LinearFrame
import Canon.Other.Proofs.Lemmas.Knot.Framing.Shadow
import Canon.Other.Proofs.Lemmas.Topology.LoopWinding

/-!
# Deformations of framings that stand still on an arc

Two homotopic framings that agree on an arc are joined by a deformation that does not move on
the arc: in a moving frame the second one is the exponential of a periodic logarithm times the
first, and the logarithm can be taken to vanish on the arc.

## Main results

* `Canon.AreFramingsHomotopic.exists_static`
-/

noncomputable section

open scoped ContDiff Topology
open Filter Set Function Complex
open Canon.GaussIntegral

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A triple product of smooth vectors is smooth. -/
private lemma contDiff_triple {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g h : X → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun x => triple (f x) (g x) (h x) := by
  have f' := contDiff_euclidean.1 hf
  have g' := contDiff_euclidean.1 hg
  have h' := contDiff_euclidean.1 hh
  simp only [triple_def]
  exact (((f' 0).mul (((g' 1).mul (h' 2)).sub ((g' 2).mul (h' 1)))).sub
    ((f' 1).mul (((g' 0).mul (h' 2)).sub ((g' 2).mul (h' 0))))).add
      ((f' 2).mul (((g' 0).mul (h' 1)).sub ((g' 1).mul (h' 0))))

/-- Cramer's rule in a frame. -/
private lemma triple_smul_eq (a b c v : E) :
    triple a b c • v = triple v b c • a + triple a v c • b + triple a b v • c := by
  ext l
  fin_cases l <;> simp [triple_def] <;> ring

/-- **Homotopic framings that agree on an arc are joined relative to it.** -/
theorem AreFramingsHomotopic.exists_static {γ a b : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : AreFramingsHomotopic γ a b) (hγ : ContDiff ℝ ∞ γ) (hγp : Periodic γ 1)
    (hreg : ∀ t, deriv γ t ≠ 0) {c r : ℝ} (hab : ∀ s, |s| < r → b (c + s) = a (c + s)) :
    ∃ W : ℝ → ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ (uncurry W) ∧
      (∀ u, IsFraming γ (W u)) ∧ W 0 = a ∧ W 1 = b ∧
      ∀ u s, |s| < r → W u (c + s) = a (c + s) := by
  obtain ⟨H, hH, hHf, h0, h1⟩ := h
  subst h0 h1
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have hdp : ∀ t, deriv γ (t + 1) = deriv γ t := fun t => by
    rw [← deriv_comp_add_const]; exact congrArg (deriv · t) (funext hγp)
  set n : ℝ → E := fun t => frameCompletion (deriv γ t) (H 0 t) with hn
  have hns : ContDiff ℝ ∞ n := contDiff_frameCompletion hd (hHf 0).smooth
  have hnp : ∀ t, n (t + 1) = n t := fun t => by simp [hn, hdp t, (hHf 0).periodic t]
  set D : ℝ → ℝ := fun t => triple (deriv γ t) (H 0 t) (n t) with hD
  have hDpos : ∀ t, 0 < D t := fun t =>
    triple_frameCompletion_pos (hreg t) ((hHf 0).ne_smul_deriv t)
  set X : ℝ → ℝ → ℝ := fun u t => triple (H u t) (H 0 t) (n t) / D t with hX
  set Z : ℝ → ℝ → ℂ := fun u t => ((triple (deriv γ t) (H u t) (n t) / D t : ℝ) : ℂ) +
    ((triple (deriv γ t) (H 0 t) (H u t) / D t : ℝ) : ℂ) * I with hZ
  -- the decomposition of every member in the moving frame
  have hsplit : ∀ u t, H u t = X u t • deriv γ t + (Z u t).re • H 0 t + (Z u t).im • n t := by
    intro u t
    have key := triple_smul_eq (deriv γ t) (H 0 t) (n t) (H u t)
    change D t • H u t = _ at key
    calc H u t = (D t)⁻¹ • D t • H u t := (inv_smul_smul₀ (hDpos t).ne' _).symm
      _ = _ := by
        rw [key]
        simp only [smul_add, smul_smul, hX, hZ, add_re, ofReal_re, mul_re, I_re, mul_zero,
          ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add, div_eq_inv_mul]
  have hne : ∀ u t, Z u t ≠ 0 := fun u t e => (hHf u).ne_smul_deriv t (X u t) <| by
    rw [hsplit u t, e]; simp
  have hDs : ContDiff ℝ ∞ D := contDiff_triple hd (hHf 0).smooth hns
  have hden : ContDiff ℝ ∞ fun q : ℝ × ℝ => D q.2 := hDs.comp contDiff_snd
  have hd0 : ∀ q : ℝ × ℝ, D q.2 ≠ 0 := fun q => (hDpos _).ne'
  have d' := hd.comp (contDiff_snd (E := ℝ) (F := ℝ))
  have a' := (hHf 0).smooth.comp (contDiff_snd (E := ℝ) (F := ℝ))
  have n' := hns.comp (contDiff_snd (E := ℝ) (F := ℝ))
  have hXs : ContDiff ℝ ∞ (uncurry X) := (contDiff_triple hH a' n').div hden hd0
  have hZs : ContDiff ℝ ∞ (uncurry Z) :=
    (ofRealCLM.contDiff.comp ((contDiff_triple d' hH n').div hden hd0)).add
      ((ofRealCLM.contDiff.comp ((contDiff_triple d' a' hH).div hden hd0)).mul contDiff_const)
  have hXp : ∀ u t, X u (t + 1) = X u t ∧ Z u (t + 1) = Z u t := fun u t => by
    simp [hX, hZ, hD, hdp t, hnp t, (hHf u).periodic t, (hHf 0).periodic t]
  have hZ0 : ∀ t, Z 0 t = 1 := fun t => by
    have e : triple (deriv γ t) (H 0 t) (H 0 t) = 0 := by simp [triple_def]; ring
    simp only [hZ, e, zero_div, ofReal_zero, zero_mul, add_zero, hD]
    rw [div_self (hDpos t).ne', ofReal_one]
  clear_value Z X
  -- the logarithm of the last member
  have hslice : ContDiff ℝ ∞ (Z 1) := hZs.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨l, k, hl, hexp, hlk⟩ := IsShadowImmersed.exists_log hslice (fun t => (hXp 1 t).2) (hne 1)
  have hk : k = 0 := by
    refine HasLogShift.unique ⟨l, hl.continuous, hexp, hlk⟩
      (hasLogShift_of_homotopy hZs.continuous (fun u t => (hXp u t).2) hne (a := 0) ?_ 1)
    exact ⟨fun _ => 0, continuous_const, fun t => by simp [hZ0 t], fun t => by simp⟩
  subst hk
  have hlc : ∀ s, |s| < r → l (c + s) = l c := by
    intro s hs
    have hr : 0 < r := (abs_nonneg s).trans_lt hs
    have hone : ∀ t ∈ Ioo (c - r) (c + r), Z 1 t = 1 := fun t ht => by
      have := hab (t - c) (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rw [add_sub_cancel] at this
      rw [← hZ0 t]
      simp [hZ, this]
    have hs' : c + s ∈ Ioo (c - r) (c + r) :=
      ⟨by linarith [(abs_lt.1 hs).1], by linarith [(abs_lt.1 hs).2]⟩
    have hc' : c ∈ Ioo (c - r) (c + r) := ⟨by linarith, by linarith⟩
    refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (hl.differentiable (by simp)).differentiableOn (fun t ht => ?_) hs' hc'
    have hev : (fun x => exp (l x)) =ᶠ[𝓝 t] fun _ => (1 : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      rw [hexp, hone x hx]
    have h2 : HasDerivAt (fun _ : ℝ => (1 : ℂ)) (exp (l t) * deriv l t) t :=
      ((hl.differentiable (by simp) t).hasDerivAt.cexp).congr_of_eventuallyEq hev.symm
    exact (mul_eq_zero.1 (h2.unique (hasDerivAt_const t 1))).resolve_left (exp_ne_zero _)
  rcases le_or_gt r 0 with hr | hr
  · -- nothing is asked on an empty arc
    refine ⟨H, hH, hHf, rfl, rfl, fun u s hs => ?_⟩
    linarith [abs_nonneg s]
  have hlc0 : exp (l c) = 1 := by
    have := hab 0 (by simpa using hr)
    rw [add_zero] at this
    rw [hexp, ← hZ0 c]
    simp [hZ, this]
  set σ := Real.smoothTransition
  set ex : ℝ → ℝ → ℂ := fun u t => exp ((σ u : ℂ) * (l t - l c)) with hex
  refine ⟨fun u t => (σ u * X 1 t) • deriv γ t + (ex u t).re • H 0 t + (ex u t).im • n t,
    ?_, fun u => ?_, ?_, ?_, fun u s hs => ?_⟩
  · have hσ : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ q.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hes : ContDiff ℝ ∞ fun q : ℝ × ℝ => ex q.1 q.2 :=
      ((ofRealCLM.contDiff.comp hσ).mul ((hl.comp contDiff_snd).sub contDiff_const)).cexp
    exact (((hσ.mul (hXs.comp ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_snd))).smul
      (hd.comp contDiff_snd)).add ((reCLM.contDiff.comp hes).smul
        ((hHf 0).smooth.comp contDiff_snd))).add
      ((imCLM.contDiff.comp hes).smul (hns.comp contDiff_snd))
  · have hes : ContDiff ℝ ∞ (ex u) := (contDiff_const.mul (hl.sub contDiff_const)).cexp
    refine ⟨(((contDiff_const.mul (hXs.comp (contDiff_const.prodMk contDiff_id))).smul hd).add
      ((reCLM.contDiff.comp hes).smul (hHf 0).smooth)).add
        ((imCLM.contDiff.comp hes).smul hns), fun t => ?_, fun t q e => ?_⟩
    · simp [hex, hdp t, hnp t, (hXp 1 t).1, (hHf 0).periodic t, hlk t]
    · have e1 := congrArg (fun v => triple (deriv γ t) v (n t)) e
      have e2 := congrArg (fun v => triple (deriv γ t) (H 0 t) v) e
      simp [triple_def] at e1 e2
      have hre : (ex u t).re * D t = 0 := by
        simp only [hD, triple_def]; linear_combination e1
      have him : (ex u t).im * D t = 0 := by
        simp only [hD, triple_def]; linear_combination e2
      exact exp_ne_zero ((σ u : ℂ) * (l t - l c)) (Complex.ext
        ((mul_eq_zero.1 hre).resolve_right (hDpos t).ne')
        ((mul_eq_zero.1 him).resolve_right (hDpos t).ne'))
  · funext t
    simp [hex, σ, Real.smoothTransition.zero]
  · funext t
    have : ex 1 t = Z 1 t := by
      simp [hex, σ, Real.smoothTransition.one, exp_sub, hlc0, hexp]
    simp only [σ, Real.smoothTransition.one, one_mul, this]
    exact (hsplit 1 t).symm
  · have hx : X 1 (c + s) = 0 := by
      have e : triple (H 0 (c + s)) (H 0 (c + s)) (n (c + s)) = 0 := by simp [triple_def]; ring
      simp [hX, hab s hs, e]
    simp [hex, hx, hlc s hs]

end Canon

end
