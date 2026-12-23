import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabField
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabSegment
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabVerticalisation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Slab bands over vertically framed arcs

A slab band of one arc is considered whose projection to the last two coordinates is injective and
whose field points along the first coordinate. If the velocity of the projection turns as little
as that of a standard arc, the band is homotopic to a straight band framed by the line of sight:
first the first coordinate is made the parameter, then the field is turned into the line of sight,
then the arc is moved along segments.

## Main results

* `Canon.isStraightBand_sightVector`
* `Canon.slabHomotopic_sightVector`
-/

noncomputable section

open Set Function
open scoped ContDiff Real

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m : ℕ} {e : Fin 1 × Fin 2 ≃ Fin n ⊕ Fin m}

/-- A curve with embedded front that runs straight out of the standard points, framed by the line
of sight, is a straight band. -/
theorem isStraightBand_sightVector {g : ℝ → E} (hg : ContDiff ℝ ∞ g)
    (hinj : Injective fun t => (g t 0, g t 2))
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, (deriv g t 0, deriv g t 2) ≠ 0)
    (hslab : ∀ t ∈ Ioo (0 : ℝ) 1, g t 2 ∈ Ioo (0 : ℝ) 1) {η : ℝ} (hη : 0 < η)
    (hend : ∀ (b : Fin 2) t, |t - ((b : ℕ) : ℝ)| < η →
      g t = endLine (e (0, b)) (slabEndParam b t)) :
    IsStraightBand e (fun _ => g : Fin 1 ⊕ Fin 0 → ℝ → E) fun _ _ => sightVector := by
  have hb : ∀ b : Fin 2, g ((b : ℕ) : ℝ) = tangleBoundaryPoint (e (0, b)) := fun b => by
    rw [hend b _ (by simpa using hη)]
    simp [endLine]
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin g (Icc 0 1) t = deriv g t := fun t ht =>
    ((hg.differentiable (by simp)) t).derivWithin (uniqueDiffOn_Icc_zero_one t ht)
  have hzero : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim i 0
  exact
  { smooth := fun _ => hg.contDiffOn
    smooth_field := fun _ => contDiffOn_const
    periodic := fun i => i.elim0
    periodic_field := fun i => i.elim0
    independent := fun c t ht => by
      rcases c with i | i
      swap
      · exact i.elim0
      simp only [slabTimes, Sum.elim_inl] at ht ⊢
      rw [hd t ht]
      refine LinearIndependent.pair_iff.2 fun r s he => ?_
      have e0 := congrArg (fun x : E => x 0) he
      have e1 := congrArg (fun x : E => x 1) he
      have e2 := congrArg (fun x : E => x 2) he
      simp [sightVector] at e0 e1 e2
      obtain rfl : r = 0 := by
        by_contra hr
        exact himm t ht (Prod.ext (e0.resolve_left hr) (e2.resolve_left hr))
      simp at e1
      exact ⟨rfl, e1⟩
    eq_imp := fun c d s _ t _ he => by
      rcases c with i | i
      swap
      · exact i.elim0
      rcases d with j | j
      swap
      · exact j.elim0
      exact ⟨congrArg _ (Subsingleton.elim i j),
        .inl (hinj (congrArg (fun x : E => (x 0, x 2)) he))⟩
    arc_mem_slab := fun _ => hslab
    circle_mem_slab := fun i => i.elim0
    end_height := fun i b => by
      obtain rfl := hzero i
      rw [hb b]
    bottom_strictMono := fun j k hjk => by
      have h : ∀ j : Fin n, g (((e.symm (.inl j)).2 : ℕ) : ℝ) 0 = (j : ℝ) + 1 := fun j => by
        rw [hb, ← hzero (e.symm (.inl j)).1, Prod.mk.eta, e.apply_symm_apply]
        simp [tangleBoundaryPoint]
      simpa [h] using hjk
    top_strictMono := fun j k hjk => by
      have h : ∀ j : Fin m, g (((e.symm (.inr j)).2 : ℕ) : ℝ) 0 = (j : ℝ) + 1 := fun j => by
        rw [hb, ← hzero (e.symm (.inr j)).1, Prod.mk.eta, e.apply_symm_apply]
        simp [tangleBoundaryPoint]
      simpa [h] using hjk
    transverse := fun i b => by
      obtain rfl := hzero i
      have hline : HasDerivAt g
          (EuclideanSpace.single 2 (faceSign (e (0, b)) * endDir b)) ((b : ℕ) : ℝ) := by
        have h : HasDerivAt (fun t => endLine (e (0, b)) (slabEndParam b t))
            (EuclideanSpace.single 2 (faceSign (e (0, b)) * endDir b)) ((b : ℕ) : ℝ) := by
          have h2 := (((hasDerivAt_slabEndParam b ((b : ℕ) : ℝ)).const_mul
            (faceSign (e (0, b)))).smul_const
              (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add
                (tangleBoundaryPoint (e (0, b)))
          have hfun : (fun t => endLine (e (0, b)) (slabEndParam b t)) = fun t =>
              tangleBoundaryPoint (e (0, b)) + (faceSign (e (0, b)) * slabEndParam b t) •
                EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
            funext t
            ext k
            fin_cases k <;> simp [endLine]
          rw [hfun]
          refine h2.congr_deriv ?_
          ext k
          fin_cases k <;> simp
        refine h.congr_of_eventuallyEq ?_
        filter_upwards [Metric.ball_mem_nhds _ hη] with t ht
        exact hend b t (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
      rw [hd _ (by fin_cases b <;> simp), hline.deriv]
      simp only [PiLp.single_apply, if_pos]
      nlinarith [faceSign_mul_self (e (0, b)), endDir_mul_self b]
    end_field := fun i b => by simp [sightVector]
    contDiff := fun _ => hg
    contDiff_field := fun _ => contDiff_const
    straight := ⟨η, hη, fun i b t ht => by
      obtain rfl := hzero i
      exact ⟨hend b t ht, rfl⟩⟩ }

variable {γ W : Fin 1 ⊕ Fin 0 → ℝ → E} {g : ℝ → E}

/-- A band of one arc with injective projection to the last two coordinates, framed along the
first, whose projection turns as little as a straight arc is homotopic to every straight band of
an arc with monotone first coordinate framed by the line of sight. -/
theorem slabHomotopic_sightVector (h : IsSlabBand e γ W)
    (hW : ∀ t ∈ Icc (0 : ℝ) 1, ∃ k > (0 : ℝ), W (.inl 0) t = !₂[k, 0, 0])
    (hinj : InjOn (fun t => (γ (.inl 0) t 1, γ (.inl 0) t 2)) (Icc 0 1))
    (hbot : StrictMono fun j : Fin n => (((e.symm (.inl j)).2 : ℕ) : ℝ))
    (htop : StrictMono fun j : Fin m => (((e.symm (.inr j)).2 : ℕ) : ℝ))
    {L : ℝ → ℂ} (hL : ContDiffOn ℝ ∞ L (Icc 0 1))
    (hLe : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) =
      derivWithin (fun t => (γ (.inl 0) t 1 : ℂ) + (γ (.inl 0) t 2 : ℂ) * Complex.I) (Icc 0 1) t)
    (hL0 : (L 0).im ∈ Ioo (-π) π) (hL1 : (L 1).im ∈ Ioo (-π) π)
    (hg : IsStraightBand e (fun _ => g : Fin 1 ⊕ Fin 0 → ℝ → E) fun _ _ => sightVector)
    (hmono : Monotone fun t => g t 0) :
    SlabHomotopic e (γ, W) (fun _ => g, fun _ _ => sightVector) := by
  have hI := uniqueDiffOn_Icc_zero_one
  have hsingle : ∀ {C : Fin 1 ⊕ Fin 0 → Prop}, C (.inl 0) → ∀ c, C c := fun {C} hC c => by
    rcases c with i | i
    · obtain rfl := Subsingleton.elim i 0
      exact hC
    · exact i.elim0
  set d : ℝ → E := fun t => derivWithin (γ (.inl 0)) (Icc 0 1) t with hddef
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (γ (.inl 0)) (d t) (Icc 0 1) t := fun t ht =>
    ((h.smooth (.inl 0)).differentiableOn (by simp) t ht).hasDerivWithinAt
  have hco : ∀ (j : Fin 3), ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => γ (.inl 0) t j) (d t j) (Icc 0 1) t := fun j t ht =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)
  -- the velocity of the projection
  have hexp : ∀ t ∈ Icc (0 : ℝ) 1, d t 1 = Real.exp (L t).re * Real.cos (L t).im ∧
      d t 2 = Real.exp (L t).re * Real.sin (L t).im := by
    intro t ht
    have he := hLe t ht
    rw [show derivWithin
        (fun t => (γ (.inl 0) t 1 : ℂ) + (γ (.inl 0) t 2 : ℂ) * Complex.I) (Icc 0 1) t = _ from
      ((hco 1 t ht).ofReal_comp.add ((hco 2 t ht).ofReal_comp.mul_const
        Complex.I)).derivWithin (hI t ht)] at he
    have h1 := congrArg Complex.re he
    have h2 := congrArg Complex.im he
    simp [Complex.exp_re, Complex.exp_im] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  have hplanar : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, s * d t 1 = 0 → s * d t 2 = 0 → s = 0 := by
    intro t ht s h1 h2
    obtain ⟨e1, e2⟩ := hexp t ht
    rw [e1] at h1
    rw [e2] at h2
    have := Real.sin_sq_add_cos_sq (L t).im
    have : s * Real.exp (L t).re = 0 := by
      linear_combination Real.cos (L t).im * h1 + Real.sin (L t).im * h2 -
        s * Real.exp (L t).re * this
    exact (mul_eq_zero.1 this).resolve_right (Real.exp_ne_zero _)
  -- the first coordinate becomes the parameter
  set γ₁ : Fin 1 ⊕ Fin 0 → ℝ → E :=
    fun c t => γ c t + (t - γ c t 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with hγ₁
  have hγ₁0 : ∀ c t, γ₁ c t 0 = t := fun c t => by simp [hγ₁]
  have hγ₁1 : ∀ c t, γ₁ c t 1 = γ c t 1 := fun c t => by simp [hγ₁]
  have hγ₁2 : ∀ c t, γ₁ c t 2 = γ c t 2 := fun c t => by simp [hγ₁]
  have hd₁ : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (γ₁ (.inl 0)) (Icc 0 1) t =
      d t + (1 - d t 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := fun t ht =>
    ((hd t ht).add (((hasDerivWithinAt_id t _).sub (hco 0 t ht)).smul_const _)).derivWithin
      (hI t ht)
  have hband : ∀ U : Fin 1 ⊕ Fin 0 → ℝ → E, ContDiffOn ℝ ∞ (U (.inl 0)) (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
        ![d t + (1 - d t 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ), U (.inl 0) t]) →
      (∀ b : Fin 2, U (.inl 0) ((b : ℕ) : ℝ) 2 = 0 ∧
        U (.inl 0) ((b : ℕ) : ℝ) 1 < U (.inl 0) ((b : ℕ) : ℝ) 0) → IsSlabBand e γ₁ U :=
    fun U hU hne hends =>
    { smooth := hsingle ((h.smooth (.inl 0)).add ((contDiffOn_id.sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn
          (h.smooth (.inl 0)))).smul contDiffOn_const))
      smooth_field := hsingle hU
      periodic := fun i => i.elim0
      periodic_field := fun i => i.elim0
      independent := hsingle fun t ht => by
        show LinearIndependent ℝ ![derivWithin _ (Icc 0 1) t, _]
        rw [hd₁ t ht]
        exact hne t ht
      eq_imp := fun c d s hs t ht he => by
        rcases c with i | i
        swap
        · exact i.elim0
        rcases d with j | j
        swap
        · exact j.elim0
        refine ⟨congrArg _ (Subsingleton.elim i j), .inl ?_⟩
        simpa [hγ₁0] using congrArg (fun x : E => x 0) he
      arc_mem_slab := fun i t ht => by rw [hγ₁2]; exact h.arc_mem_slab i t ht
      circle_mem_slab := fun i => i.elim0
      end_height := fun i b => by rw [hγ₁2]; exact h.end_height i b
      bottom_strictMono := fun j k hjk => by simp only [hγ₁0]; exact hbot hjk
      top_strictMono := fun j k hjk => by simp only [hγ₁0]; exact htop hjk
      transverse := fun i b => by
        obtain rfl := Subsingleton.elim i 0
        have := h.transverse 0 b
        rw [hd₁ _ (by fin_cases b <;> simp)]
        simpa [hddef] using this
      end_field := fun i b => by
        obtain rfl := Subsingleton.elim i 0
        exact hends b }
  set ex : E := !₂[1, 0, 0] with hex
  have hB₁ : IsSlabBand e γ₁ fun _ _ => ex := hband _ contDiffOn_const (fun t ht => by
    refine LinearIndependent.pair_iff.2 fun s q he => ?_
    have e0 := congrArg (fun x : E => x 0) he
    have e1 := congrArg (fun x : E => x 1) he
    have e2 := congrArg (fun x : E => x 2) he
    simp [hex] at e0 e1 e2
    have hs : s = 0 := hplanar t ht s (by simpa using e1) (by simpa using e2)
    subst hs
    simp at e0
    exact ⟨rfl, e0⟩) fun b => by simp [hex]
  have h₁ : SlabHomotopic e (γ, W) (γ₁, fun _ _ => ex) := by
    refine SlabHomotopic.of_segment h hB₁ (fun r hr c d s hs t ht he => ?_)
      (hsingle fun t ht r hr => ?_)
    · rcases c with i | i
      swap
      · exact i.elim0
      rcases d with j | j
      swap
      · exact j.elim0
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      have e1 := congrArg (fun x : E => x 1) he
      have e2 := congrArg (fun x : E => x 2) he
      simp [hγ₁] at e1 e2
      exact ⟨rfl, .inl (hinj hs ht (Prod.ext (by linarith) (by linarith)))⟩
    · obtain ⟨k, hk, hWk⟩ := hW t ht
      show LinearIndependent ℝ ![(1 - r) • derivWithin _ (Icc 0 1) t +
        r • derivWithin _ (Icc 0 1) t, _]
      rw [hd₁ t ht, hWk]
      refine LinearIndependent.pair_iff.2 fun s q he => ?_
      have e0 := congrArg (fun x : E => x 0) he
      have e1 := congrArg (fun x : E => x 1) he
      have e2 := congrArg (fun x : E => x 2) he
      simp [hex, hddef] at e0 e1 e2
      have hs : s = 0 := hplanar t ht s (by simp only [hddef]; linarith)
        (by simp only [hddef]; linarith)
      subst hs
      have hpos : 0 < (1 - r) * k + r := by nlinarith [hr.1, mul_pos (sub_pos.2 hr.2) hk]
      exact ⟨rfl, (mul_eq_zero.1 (show q * ((1 - r) * k + r) = 0 by linarith)).resolve_right
        hpos.ne'⟩
  -- the field turns into the line of sight
  set θ : ℝ → ℝ := fun t => (1 - t) * (π - (L 0).im) + t * (π - (L 1).im) with hθ
  set Φ : ℝ → ℝ := fun t => (L t).im + θ t with hΦ
  have hθmem : ∀ t ∈ Icc (0 : ℝ) 1, θ t ∈ Ioo 0 (2 * π) := fun t ht => by
    obtain ⟨a0, a1⟩ := hL0
    obtain ⟨b0, b1⟩ := hL1
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp only [hθ, mem_Ioo]; constructor <;> linarith
    · simp only [hθ, mem_Ioo]
      constructor <;> nlinarith [mul_lt_mul_of_pos_left b0 ht0, mul_lt_mul_of_pos_left b1 ht0,
        mul_le_mul_of_nonneg_left a0.le (sub_nonneg.2 ht.2),
        mul_le_mul_of_nonneg_left a1.le (sub_nonneg.2 ht.2)]
  have hΦend : ∀ b : Fin 2, Φ ((b : ℕ) : ℝ) = π := fun b => by
    fin_cases b <;> simp [hΦ, hθ]
  set U : Fin 1 ⊕ Fin 0 → ℝ → E := fun _ t => !₂[0, Real.cos (Φ t), Real.sin (Φ t)] with hU
  have hΦs : ContDiffOn ℝ ∞ Φ (Icc 0 1) :=
    (Complex.imCLM.contDiff.comp_contDiffOn hL).add (by fun_prop)
  have hUband : IsSlabBand e γ₁ U := hband U
    ((contDiffOn_piLp 2).2 fun j => by
      fin_cases j
      exacts [contDiffOn_const, Real.contDiff_cos.comp_contDiffOn hΦs,
        Real.contDiff_sin.comp_contDiffOn hΦs])
    (fun t _ => by
      refine LinearIndependent.pair_iff.2 fun s q he => ?_
      have e0 := congrArg (fun x : E => x 0) he
      have e1 := congrArg (fun x : E => x 1) he
      have e2 := congrArg (fun x : E => x 2) he
      simp [hU] at e0 e1 e2
      obtain rfl : s = 0 := by linarith
      simp only [zero_mul, zero_add] at e1 e2
      refine ⟨rfl, ?_⟩
      have := Real.sin_sq_add_cos_sq (Φ t)
      linear_combination Real.cos (Φ t) * e1 + Real.sin (Φ t) * e2 - q * this)
    fun b => by simp [hU, hΦend b]
  have h₂ : SlabHomotopic e (γ₁, fun _ _ => ex) (γ₁, U) := by
    refine SlabHomotopic.of_fields hB₁ hUband (hsingle fun t ht r hr => ?_)
    show LinearIndependent ℝ ![derivWithin _ (Icc 0 1) t, _]
    rw [hd₁ t ht]
    refine LinearIndependent.pair_iff.2 fun s q he => ?_
    have e0 := congrArg (fun x : E => x 0) he
    have e1 := congrArg (fun x : E => x 1) he
    have e2 := congrArg (fun x : E => x 2) he
    simp [hex, hU] at e0 e1 e2
    obtain ⟨c1, c2⟩ := hexp t ht
    rw [c1] at e1
    rw [c2] at e2
    rcases eq_or_ne q 0 with rfl | hq
    · exact ⟨by linarith, rfl⟩
    exfalso
    set K := (1 - r) * Real.exp (L t).re with hK
    have hKpos : 0 < K := mul_pos (sub_pos.2 hr.2) (Real.exp_pos _)
    have hs : s = -(q * (1 - r)) := by linarith
    subst hs
    have f1 : r * Real.cos (Φ t) = K * Real.cos (L t).im :=
      mul_left_cancel₀ hq (by simp only [hK]; linear_combination e1)
    have f2 : r * Real.sin (Φ t) = K * Real.sin (L t).im :=
      mul_left_cancel₀ hq (by simp only [hK]; linear_combination e2)
    have hθt : θ t = Φ t - (L t).im := by simp [hΦ]
    have hsin : Real.sin (θ t) = 0 := (mul_eq_zero.1 (show r * Real.sin (θ t) = 0 by
      rw [hθt, Real.sin_sub]
      linear_combination Real.cos (L t).im * f2 - Real.sin (L t).im * f1)).resolve_left hr.1.ne'
    have hcos : 0 < r * Real.cos (θ t) := by
      have := Real.sin_sq_add_cos_sq (L t).im
      rw [show r * Real.cos (θ t) = K by
        rw [hθt, Real.cos_sub]
        linear_combination Real.cos (L t).im * f1 + Real.sin (L t).im * f2 + K * this]
      exact hKpos
    have hc1 : Real.cos (θ t) = 1 := by
      rcases Real.sin_eq_zero_iff_cos_eq.1 hsin with h' | h'
      · exact h'
      · rw [h'] at hcos; linarith [hr.1]
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [(hθmem t ht).1, Real.pi_pos])
      (hθmem t ht).2).1 hc1
    linarith [(hθmem t ht).1]
  have h₃ : SlabHomotopic e (γ₁, U) (γ₁, fun _ _ => sightVector) := by
    refine SlabHomotopic.of_angles hUband (fun _ => Φ) (hsingle hΦs) (fun i => i.elim0)
      (fun _ b => hΦend b) (fun c t _ => rfl) (hsingle fun t ht => ?_)
    show (derivWithin (γ₁ (.inl 0)) (Icc 0 1) t) 0 ≠ 0
    rw [hd₁ t ht]
    simp
  have hB₃ : IsSlabBand e γ₁ fun _ _ => sightVector := hband _ contDiffOn_const (fun t _ => by
    refine LinearIndependent.pair_iff.2 fun s q he => ?_
    have e0 := congrArg (fun x : E => x 0) he
    have e1 := congrArg (fun x : E => x 1) he
    simp [sightVector] at e0 e1
    obtain rfl : s = 0 := by linarith
    simp at e1
    exact ⟨rfl, e1⟩) fun b => by simp [sightVector]
  -- the arc moves along segments
  have h₄ : SlabHomotopic e (γ₁, fun _ _ => sightVector)
      (fun _ => g, fun _ _ => sightVector) := by
    refine SlabHomotopic.of_segment hB₃ hg.toIsSlabBand (fun r hr c d s hs t ht he => ?_)
      (hsingle fun t ht r hr => ?_)
    · rcases c with i | i
      swap
      · exact i.elim0
      rcases d with j | j
      swap
      · exact j.elim0
      refine ⟨congrArg _ (Subsingleton.elim i j), .inl ?_⟩
      have e0 := congrArg (fun x : E => x 0) he
      simp [hγ₁] at e0
      rcases lt_trichotomy s t with hst | hst | hst
      · nlinarith [mul_le_mul_of_nonneg_left (hmono hst.le) hr.1.le,
          mul_lt_mul_of_pos_left hst (sub_pos.2 hr.2)]
      · exact hst
      · nlinarith [mul_le_mul_of_nonneg_left (hmono hst.le) hr.1.le,
          mul_lt_mul_of_pos_left hst (sub_pos.2 hr.2)]
    · show LinearIndependent ℝ ![(1 - r) • derivWithin _ (Icc 0 1) t +
        r • derivWithin _ (Icc 0 1) t, _]
      rw [hd₁ t ht, ((hg.contDiff (.inl 0)).differentiable (by simp) t).derivWithin (hI t ht)]
      refine LinearIndependent.pair_iff.2 fun s q he => ?_
      have e0 := congrArg (fun x : E => x 0) he
      have e1 := congrArg (fun x : E => x 1) he
      simp [sightVector] at e0 e1
      have hpos : 0 ≤ deriv g t 0 := by
        have hcomp : HasDerivAt (fun u => g u 0) (deriv g t 0) t :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
            ((hg.contDiff (.inl 0)).differentiable (by simp) t).hasDerivAt
        exact hcomp.deriv ▸ hmono.deriv_nonneg
      have hs : s * ((1 - r) + r * deriv g t 0) = 0 := by linear_combination e0
      obtain rfl : s = 0 := (mul_eq_zero.1 hs).resolve_right (by nlinarith [hr.1, hr.2])
      simp at e1
      exact ⟨rfl, by linarith⟩
  exact h₁.trans (h₂.trans (h₃.trans h₄))

end Canon
