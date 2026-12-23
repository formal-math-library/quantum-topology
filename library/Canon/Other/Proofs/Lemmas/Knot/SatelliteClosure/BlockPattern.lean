import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Basic
import Canon.Other.Proofs.Lemmas.Knot.Satellite.PatternLink
import Mathlib.Analysis.Complex.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# A strand system in blocks is a pattern in a thin tube

When the points of a strand system form one cycle, turning the plane and moving it along with one
of them gives a frame map. A strand system of `n q` points in `n` blocks, each block near `q`
times a point of a strand system of one cycle, sweeps out a pattern in the frame map of the latter.

## Main definitions

* `Canon.StrandSystem.frameAlong`: the frame map along a point.
* `Canon.StrandSystem.blockPattern`: the pattern of a strand system in blocks.

## Main results

* `Canon.StrandSystem.isIsotopic_toLink_of_minimalPeriod`: the link of a single cycle.
* `Canon.StrandSystem.isPatternModel_blockPattern`: blocks give a pattern.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Real Topology
open Canon.GaussIntegral

namespace Canon.StrandSystem

variable {n q : ℕ}

/-- The plane turned about the axis `n` times and moved along with one point. -/
def frameAlong (P : StrandSystem n) (i : Fin n) (x : ℝ) (ζ : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  sweep (n * x) (P.point i (n * x) + Complex.equivRealProdCLM ζ)

/-- The frame map along a point is smooth. -/
lemma contDiff_frameAlong (P : StrandSystem n) (i : Fin n) :
    ContDiff ℝ ∞ (uncurry (P.frameAlong i)) :=
  contDiff_sweep (g := fun y : ℝ × ℂ => P.point i (n * y.1) + Complex.equivRealProdCLM y.2)
    (by fun_prop)
    (((P.contDiff i).comp (by fun_prop)).add
      (Complex.equivRealProdCLM.contDiff.comp contDiff_snd))

/-- The imaginary unit of the moved plane points upwards. -/
lemma fderiv_frameAlong_imaginary (P : StrandSystem n) (i : Fin n) (x : ℝ) :
    fderiv ℝ (uncurry (P.frameAlong i)) (x, 0) (0, Complex.I) =
      (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) := by
  have hpl : ∀ z : ℂ, Complex.equivRealProdCLM z = (z.re, z.im) := fun _ => rfl
  set γ : ℝ → ℝ × ℂ := fun r => (x, (r : ℂ) * Complex.I)
  have hγ : HasDerivAt γ ((0 : ℝ), Complex.I) 0 := (hasDerivAt_const 0 x).prodMk (by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I)
  have hC : ∀ k, HasDerivAt (fun r => uncurry (P.frameAlong i) (γ r) k)
      (fderiv ℝ (uncurry (P.frameAlong i)) (x, 0) (0, Complex.I) k) 0 := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt 0
      (((P.contDiff_frameAlong i).differentiable (by simp) (x, 0)).hasFDerivAt.comp_hasDerivAt_of_eq
        0 hγ (by simp [γ]))
  ext k
  refine (hC k).unique ?_
  fin_cases k
  · simpa [γ, frameAlong, sweep, hpl] using hasDerivAt_const (0 : ℝ)
      (Real.exp (-(P.point i (n * x)).1) * Real.cos (2 * π * (n * x)))
  · simpa [γ, frameAlong, sweep, hpl] using hasDerivAt_const (0 : ℝ)
      (Real.exp (-(P.point i (n * x)).1) * Real.sin (2 * π * (n * x)))
  · simpa [γ, frameAlong, sweep, hpl] using (hasDerivAt_id (0 : ℝ)).const_add (P.point i (n * x)).2

section cycle

variable (P : StrandSystem n) {i : Fin n} (hi : minimalPeriod P.perm i = n)

include hi

lemma perm_pow_of_minimalPeriod : (P.perm ^ n) i = i := by
  rw [← Equiv.Perm.iterate_eq_pow]
  exact (congrArg (fun k => P.perm^[k] i) hi).symm.trans iterate_minimalPeriod

lemma dvd_of_zpow_apply_eq {k : ℤ} (h : (P.perm ^ k) i = i) : (n : ℤ) ∣ k := by
  have hp : IsPeriodicPt P.perm k.natAbs i := by
    rw [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow]
    rcases k.natAbs_eq with e | e <;> rw [e] at h
    · rwa [zpow_natCast] at h
    · rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq] at h
      exact h.symm
  refine Int.natCast_dvd.2 ?_
  rw [← hi]
  exact hp.minimalPeriod_dvd

lemma exists_pow_apply_eq (j : Fin n) : ∃ k : ℕ, (P.perm ^ k) i = j := by
  have hinj : Injective fun k : Fin n => (P.perm ^ (k : ℕ)) i := fun a b e => by
    simp only [← Equiv.Perm.iterate_eq_pow] at e
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega) (by omega)).1 e)
  obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.1 hinj) j
  exact ⟨k, hk⟩

/-- A link that follows one point of a single cycle is the link of the strand system. -/
theorem isIsotopic_toLink_of_minimalPeriod {L : Link} (e : Fin 1 ≃ Fin L.numComponents)
    (hL : ∀ t, L.curve (e 0) t = sweep (n * t) (P.point i (n * t))) :
    L.IsIsotopic P.toLink := by
  have hone : ∀ c : P.Component, c = Quotient.mk _ i := fun c => by
    obtain ⟨k, hk⟩ := P.exists_pow_apply_eq hi c.out
    rw [← Quotient.out_eq c]
    exact Quotient.sound (Equiv.Perm.SameCycle.symm ⟨k, by rw [zpow_natCast, hk]⟩)
  have : Unique P.Component := ⟨⟨Quotient.mk _ i⟩, hone⟩
  have hturn : ∀ c : P.Component, P.turnCount c = n := fun c => by
    obtain ⟨k, hk⟩ := P.exists_pow_apply_eq hi c.out
    rw [turnCount, ← hk, ← Equiv.Perm.iterate_eq_pow,
      minimalPeriod_apply_iterate (P.perm.injective.mem_periodicPts i), hi]
  refine P.isIsotopic_toLink ((Equiv.ofUnique P.Component (Fin 1)).trans e) (fun _ => i) (fun c => ?_) fun c t => ?_
  · obtain ⟨k, hk⟩ := P.exists_pow_apply_eq hi c.out
    exact Equiv.Perm.SameCycle.symm ⟨k, by rw [zpow_natCast, hk]⟩
  · rw [hturn, Equiv.trans_apply,
      Subsingleton.elim (Equiv.ofUnique P.Component (Fin 1) c) (0 : Fin 1), hL]

/-- The plane moved along with a point of a single cycle is a frame map. -/
theorem isFrameMap_frameAlong : IsFrameMap (P.frameAlong i) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hc := P.contDiff_frameAlong i
  refine ⟨hc, fun x ζ => ?_, fun x x' e => ?_, fun x => ?_⟩
  · simp only [frameAlong, mul_add, mul_one, P.point_add_natCast, P.perm_pow_of_minimalPeriod hi]
    exact_mod_cast sweep_add_int ((n : ℝ) * x) (n : ℤ) _
  · simp only [frameAlong, map_zero, add_zero] at e
    obtain ⟨hv, k, hk⟩ := sweep_eq_sweep e
    rw [hk, P.point_add_intCast] at hv
    obtain ⟨c, rfl⟩ := P.dvd_of_zpow_apply_eq hi (P.injective _ hv).symm
    refine ⟨c, mul_left_cancel₀ hn.ne' ?_⟩
    push_cast at hk
    linear_combination hk
  · set D := fderiv ℝ (uncurry (P.frameAlong i)) (x, 0)
    have hD := ((hc.differentiable (by simp)) (x, 0)).hasFDerivAt
    have hat : ∀ (γ : ℝ → ℝ × ℂ) (v : ℝ × ℂ) (s : ℝ), HasDerivAt γ v s → γ s = (x, 0) →
        ∀ k, HasDerivAt (fun r => uncurry (P.frameAlong i) (γ r) k) (D v k) s :=
      fun γ v s h e k => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt s
        (hD.comp_hasDerivAt_of_eq s h e.symm)
    set v : ℝ → ℝ × ℝ := fun r => P.point i (n * r)
    have hpl : ∀ z : ℂ, Complex.equivRealProdCLM z = (z.re, z.im) := fun _ => rfl
    have hA := hat (fun r => (r, 0)) (1, 0) x ((hasDerivAt_id x).prodMk (hasDerivAt_const x 0)) rfl
    have hB := hat (fun r => (x, (r : ℂ))) (0, 1) 0
      ((hasDerivAt_const 0 x).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp) (by simp)
    set R := Real.exp (-(v x).1) with hR
    set φ := 2 * π * (n * x) with hφ
    have hd : Differentiable ℝ v := ((P.contDiff i).differentiable (by simp)).comp
      (differentiable_id.const_mul _)
    have hcross := planeCross_deriv_sweep hd n x
    have hA' : ∀ k, HasDerivAt (fun r => sweep (n * r) (v r) k) (D (1, 0) k) x := fun k => by
      simpa [frameAlong, v, hpl, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl] using hA k
    have e01 := ((hA' 0).prodMk (hA' 1)).deriv
    rw [e01] at hcross
    simp only [Link.planeCross] at hcross
    have hexp : HasDerivAt (fun r : ℝ => Real.exp (-((v x).1 + r))) (-R) 0 := by
      simpa [hR] using ((hasDerivAt_id (0 : ℝ)).const_add (v x).1).fun_neg.exp
    have hB0 : D (0, 1) 0 = -R * Real.cos φ := (hB 0).unique (by
      simpa [frameAlong, sweep, v, hφ, hpl] using hexp.mul_const (Real.cos φ))
    have hB1 : D (0, 1) 1 = -R * Real.sin φ := (hB 1).unique (by
      simpa [frameAlong, sweep, v, hφ, hpl] using hexp.mul_const (Real.sin φ))
    have hB2 : D (0, 1) 2 = 0 := (hB 2).unique (by
      simpa [frameAlong, sweep, hpl] using
        hasDerivAt_const (0 : ℝ) (v x).2)
    rw [triple_def, hB0, hB1, hB2, P.fderiv_frameAlong_imaginary i x]
    simp only [Matrix.cons_val]
    simp [sweep, v] at hcross
    simp only [hR, hφ, v] at hcross ⊢
    have : 0 < Real.exp (-(P.point i (n * x)).1) ^ 2 * (2 * π * n) := by positivity
    linarith

end cycle

/-- The block of a point. -/
def block (p : Fin (n * q)) : Fin n := (finProdFinEquiv.symm p).1

/-- How far a point of a strand system in blocks is from `q` times the point of its block. -/
def offset (P : StrandSystem n) (Q : StrandSystem (n * q)) (p : Fin (n * q)) (t : ℝ) : ℝ × ℝ :=
  Q.point p t - (q : ℝ) • P.point (block p) t

/-- The offset of one point, as a pattern. -/
def blockPattern (P : StrandSystem n) (Q : StrandSystem (n * q)) (p : Fin (n * q)) (t : ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm (offset P Q p (n * q * t))

variable {P : StrandSystem n} {Q : StrandSystem (n * q)} {p₀ : Fin (n * q)}

variable (hQ : minimalPeriod Q.perm p₀ = n * q)

include hQ in
/-- A strand system in blocks sweeps out its pattern in the frame map of the blocks. -/
theorem isPatternModel_blockPattern (hblock : ∀ p, block (Q.perm p) = P.perm (block p))
    (hsep : ∀ t p p', block p ≠ block p' → ∀ r ∈ Icc (0 : ℝ) (1 / q),
      P.point (block p) t - P.point (block p') t ≠ r • (offset P Q p' t - offset P Q p t)) :
    IsPatternModel (P.frameAlong (block p₀)) q (blockPattern P Q p₀) Q.toLink := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_mul_pos_left p₀.pos
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_le_nhds (div_pos one_pos hq))] with ε (h0 : 0 < ε) hε L ⟨e, he⟩
  set H : ℝ → Fin (n * q) → ℝ → ℝ × ℝ := fun u p t =>
    ((1 - u) + u * ε) • Q.point p t + (u * (1 - ε * q)) • P.point (block p) t with hH
  have hsm : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 p x.2 := fun p => by
    have h1 := (Q.contDiff p).comp (contDiff_snd : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.2)
    have h2 := (P.contDiff (block p)).comp (contDiff_snd : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.2)
    simp only [hH, comp_def] at h1 h2 ⊢
    fun_prop
  have hnext : ∀ u p t, H u p (t + 1) = H u (Q.perm p) t := fun u p t => by
    simp only [hH, Q.point_add_one, P.point_add_one, hblock]
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Injective fun p => H u p t := by
    intro u hu t p p' h
    set b := (1 - u) + u * ε with hb
    have hb0 : 0 < b := by
      rcases hu.2.eq_or_lt with r | r
      · rw [hb, r]; linarith
      · nlinarith [mul_nonneg hu.1 h0.le]
    have hεq : ε * q ≤ 1 := by rwa [le_div_iff₀ hq] at hε
    set A := (1 - u) * q + u with hA
    have hA0 : 0 < A := by
      rcases hu.2.eq_or_lt with r | r
      · rw [hA, r]; linarith
      · nlinarith [mul_pos (sub_pos.2 r) hq, hu.1]
    have hHo : ∀ p, H u p t = A • P.point (block p) t + b • offset P Q p t := fun p => by
      simp only [hH, offset, smul_sub, smul_smul]
      rw [add_sub, add_comm (A • _), add_sub_assoc, ← sub_smul]
      congr 2
      rw [hA, hb]; ring
    simp only [hHo] at h
    by_cases hj : block p = block p'
    · rw [hj] at h
      refine Q.injective t (show Q.point p t = Q.point p' t from ?_)
      have := smul_right_injective (ℝ × ℝ) hb0.ne' (add_left_cancel h)
      simp only [offset, hj] at this
      exact sub_left_injective this
    · exfalso
      refine hsep t p p' hj (b / A) ⟨by positivity, (div_le_div_iff₀ hA0 hq).2 ?_⟩ ?_
      · rw [hA, hb]; nlinarith [mul_nonneg hu.1 (sub_nonneg.2 hεq)]
      · refine smul_right_injective (ℝ × ℝ) hA0.ne' ?_
        simp only [smul_sub, smul_smul, mul_div_cancel₀ _ hA0.ne']
        rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
  let R : StrandSystem (n * q) := ⟨Q.perm, H 1, fun p => (hsm p).comp (contDiff_const.prodMk
    contDiff_id), hnext 1, hinj 1 (by simp)⟩
  have hR : L.IsIsotopic R.toLink := by
    refine R.isIsotopic_toLink_of_minimalPeriod hQ e fun t => ?_
    rw [he]
    show sweep _ _ = sweep _ _
    simp only [blockPattern, map_smul, ContinuousLinearEquiv.apply_symm_apply, offset, hH, R,
      Nat.cast_mul]
    rw [← mul_assoc]
    congr 1
    simp only [sub_self, one_mul, zero_add, smul_sub, smul_smul, sub_smul, one_smul]
    abel
  refine hR.trans (isIsotopic_of_family (P := Q) (Q := R) hsm (fun u _ => hnext u) hinj
    (fun p t => ?_) (fun p t => rfl) rfl).symm
  simp [hH]

end Canon.StrandSystem
