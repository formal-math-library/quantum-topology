/-
The formal solution of the Seiberg-Witten equations near a vortex along a closed orbit.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Inverse
import Canon.Lemmas.SeibergWitten.VortexLine.IsDecaying

/-!
# The formal solution along a line

Near a closed orbit of a linear flow the equations for a field which is nearly a vortex in each
plane have a solution as a formal power series in `ρ⁻¹`. Its coefficients decay off the orbit. The
variations `x` are odd and the variations `y` are even, so there is no obstruction: the kernel of
the linearised vortex equation consists of even fields.

## Main definition

* `SeibergWitten.VortexLine.IsFormalSolution`: the equations of all orders.

## Main result

* `SeibergWitten.VortexLine.IsProfile.exists_isFormalSolution`: **the formal solution**.
-/

open Complex MeasureTheory SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

/-- The fields `∑ ρ⁻¹ ^ n (x n, y n)` solve the equations near a vortex along a closed orbit of
length `l` as a formal power series. -/
structure IsFormalSolution (κ : ℝ) (q α : ℂ → ℂ) (l : ℝ) (ν : ℝ → ℝ) (μ : ℝ → ℂ)
    (x y : ℕ → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) : Prop where
  first_zero : x 0 = 0
  first_one : x 1 = 0
  second_zero : y 0 = 0
  isDecaying (n : ℕ) : IsDecaying (x n) ∧ IsDecaying (y n)
  periodic (n : ℕ) (t : ℝ) : x n (t + l) = x n t ∧ y n (t + l) = y n t
  first_eq (n : ℕ) (t : ℝ) (z : ℂ) : I • (deriv (fun s => x n s z) t +
      transport q (ν t) (μ t) (x n t) z +
        if n = 0 then flow (ν t) (μ t) z • translationMode κ q α z else 0) +
    (adjointLinearised κ q α (y (n + 1) t) z +
      ∑ p ∈ Finset.antidiagonal (n + 1), bracketFirst κ (x p.1 t z) (y p.2 t z)) = 0
  second_eq (n : ℕ) (t : ℝ) (z : ℂ) : linearised κ q α (x (n + 1) t) z +
      ∑ p ∈ Finset.antidiagonal (n + 1),
        bracketSecond κ (x p.1 t z) (y p.1 t z) (x p.2 t z) (y p.2 t z) -
    I • (deriv (fun s => y n s z) t + cotransport q (ν t) (μ t) (y n t) z) = 0

variable {κ l : ℝ} {q η : ℂ → ℂ} {g : ℂ → ℝ} {ν : ℝ → ℝ} {μ : ℝ → ℂ}

/-! ### Odd and even functions -/

section Parity

/-- The derivative of an even function is odd. -/
private theorem fderiv_neg_of_even (h : ∀ z, η (-z) = η z) (z v : ℂ) :
    fderiv ℝ η (-z) v = -fderiv ℝ η z v := by
  have h1 := (ContinuousLinearEquiv.neg ℝ (M := ℂ)).comp_right_fderiv (f := η) (x := z)
  rw [show η ∘ ContinuousLinearEquiv.neg ℝ = η from funext h] at h1
  rw [h1]
  simp

/-- The derivative of an odd function is even. -/
private theorem fderiv_neg_of_odd (h : ∀ z, η (-z) = -η z) (z v : ℂ) :
    fderiv ℝ η (-z) v = fderiv ℝ η z v := by
  have h1 := (ContinuousLinearEquiv.neg ℝ (M := ℂ)).comp_right_fderiv (f := η) (x := z)
  rw [show η ∘ ContinuousLinearEquiv.neg ℝ = -η from funext h, fderiv_neg] at h1
  have h2 := DFunLike.congr_fun h1 v
  simpa using h2.symm

private theorem flow_neg (ν : ℝ) (μ z : ℂ) : flow ν μ (-z) = -flow ν μ z := by
  simp only [flow, map_neg]
  ring

private theorem del_neg_of_odd (hq : ∀ z, q (-z) = -q z) (h : ∀ z, η (-z) = -η z) (z : ℂ) :
    del q η (-z) = del q η z ∧ dbar q η (-z) = dbar q η z := by
  simp only [del, dbar, wirtinger, wirtingerBar, fderiv_neg_of_odd h, hq, h, map_neg]
  constructor <;> ring

private theorem del_neg_of_even (hq : ∀ z, q (-z) = -q z) (h : ∀ z, η (-z) = η z) (z : ℂ) :
    del q η (-z) = -del q η z ∧ dbar q η (-z) = -dbar q η z := by
  simp only [del, dbar, wirtinger, wirtingerBar, fderiv_neg_of_even h, hq, h, map_neg]
  constructor <;> ring

variable {x : ℂ → EuclideanSpace ℂ (Fin 2)}

private theorem transport_neg (hq : ∀ z, q (-z) = -q z) (h : ∀ z, x (-z) = -x z) (ν : ℝ) (μ z : ℂ) :
    transport q ν μ x (-z) = -transport q ν μ x z := by
  have h1 (i : Fin 2) (z : ℂ) : x (-z) i = -x z i := by rw [h]; rfl
  ext i
  fin_cases i
  · simp [transport, fderiv_neg_of_odd (η := fun w => x w 0) (h1 0), flow_neg, h1]
    ring
  · simp [transport, along, del_neg_of_odd (η := fun w => x w 1) hq (h1 1), flow_neg]
    ring

private theorem cotransport_neg (hq : ∀ z, q (-z) = -q z) (h : ∀ z, x (-z) = x z) (ν : ℝ)
    (μ z : ℂ) : cotransport q ν μ x (-z) = cotransport q ν μ x z := by
  have h1 (i : Fin 2) (z : ℂ) : x (-z) i = x z i := by rw [h]
  ext i
  fin_cases i
  · simp [cotransport, fderiv_neg_of_even (η := fun w => x w 0) (h1 0), flow_neg]
  · simp [cotransport, along, del_neg_of_even (η := fun w => x w 1) hq (h1 1), flow_neg, h1]

end Parity

private theorem bracketFirst_neg (x y : EuclideanSpace ℂ (Fin 2)) :
    bracketFirst κ (-x) y = -bracketFirst κ x y := by
  ext i
  fin_cases i
  · simp [bracketFirst]
  · simp [bracketFirst]
    ring

private theorem bracketSecond_neg (x y x' y' : EuclideanSpace ℂ (Fin 2)) :
    bracketSecond κ (-x) y (-x') y' = bracketSecond κ x y x' y' := by
  simp [bracketSecond]

/-! ### The right sides decay -/

section Decay

variable {x y x' y' : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}

theorem hasSlowGrowth_flow (hν : ContDiff ℝ ∞ ν) (hμ : ContDiff ℝ ∞ μ)
    (hνl : ∀ t, ν (t + l) = ν t) (hμl : ∀ t, μ (t + l) = μ t) (hl : 0 < l) :
    HasSlowGrowth (fun p : ℝ × ℂ => (ν p.1 : ℂ)) ∧ HasSlowGrowth (fun p : ℝ × ℂ => μ p.1) ∧
      HasSlowGrowth fun p => flow (ν p.1) (μ p.1) p.2 := by
  have h1 := (HasExpBound.of_periodic hν hl hνl).hasSlowGrowth.clm ofRealCLM
  have h2 := (HasExpBound.of_periodic hμ hl hμl).hasSlowGrowth
  exact ⟨h1, h2, (((HasExpBound.const I).hasSlowGrowth.mul h1).mul .snd).add
    (h2.mul HasSlowGrowth.snd.conj)⟩

private theorem isDecaying_transport (hq : HasSlowGrowth fun p => q p.2)
    (h1 : HasSlowGrowth fun p : ℝ × ℂ => (ν p.1 : ℂ)) (h2 : HasSlowGrowth fun p : ℝ × ℂ => μ p.1)
    (h3 : HasSlowGrowth fun p => flow (ν p.1) (μ p.1) p.2) (hx : IsDecaying x) :
    IsDecaying fun t => transport q (ν t) (μ t) (x t) :=
  have h4 := (((hx.apply 0).fderiv_snd h3).sub (.mul ((HasExpBound.const I).hasSlowGrowth.mul h1)
    (hx.apply 0))).add (.mul h2 (hx.apply 0).conj)
  h4.isDecaying (b := fun p => along q (fun w => x p.1 w 1) (flow (ν p.1) (μ p.1) p.2) p.2) <| by
    simpa only [along, div_eq_inv_mul] using ((HasDecay.mul h3 ((hx.apply 1).del hq)).add
      (.mul h3.conj ((hx.apply 1).dbar hq))).const_mul 2⁻¹

private theorem isDecaying_cotransport (hq : HasSlowGrowth fun p => q p.2)
    (h1 : HasSlowGrowth fun p : ℝ × ℂ => (ν p.1 : ℂ))
    (h3 : HasSlowGrowth fun p => flow (ν p.1) (μ p.1) p.2) (hy : IsDecaying y) :
    IsDecaying fun t => cotransport q (ν t) (μ t) (y t) :=
  ((hy.apply 0).fderiv_snd h3).isDecaying (b := fun p =>
      along q (fun w => y p.1 w 1) (flow (ν p.1) (μ p.1) p.2) p.2 - I * ν p.1 * y p.1 p.2 1) <| by
    simpa only [along, div_eq_inv_mul] using (((HasDecay.mul h3 ((hy.apply 1).del hq)).add
      (.mul h3.conj ((hy.apply 1).dbar hq))).const_mul 2⁻¹).sub
        (.mul ((HasExpBound.const I).hasSlowGrowth.mul h1) (hy.apply 1))

/-- The bilinear terms of decaying fields decay. -/
theorem hasDecay_bracketFirst (hx : IsDecaying x) (hy : IsDecaying y) :
    HasDecay fun p => bracketFirst κ (x p.1 p.2) (y p.1 p.2) := by
  have hI := (HasExpBound.const I).hasSlowGrowth
  have h (i j : Fin 2) := HasDecay.mul (hI.mul (hx.apply i).conj.hasSlowGrowth) (hy.apply j)
  exact (isDecaying_iff.1 ((h 1 1).isDecaying ((h 0 1).sub
    (.mul (hI.mul (hy.apply 0).hasSlowGrowth) (hx.apply 1))))).clm (.lsmul ℝ ℂ (√(2 * κ) : ℂ))

/-- The bilinear terms of the vortex equations decay for decaying fields. -/
theorem hasDecay_bracketSecond (hx : IsDecaying x) (hy : IsDecaying y)
    (hx' : IsDecaying x') (hy' : IsDecaying y') :
    HasDecay fun p => bracketSecond κ (x p.1 p.2) (y p.1 p.2) (x' p.1 p.2) (y' p.1 p.2) := by
  have hI := (HasExpBound.const I).hasSlowGrowth
  exact (isDecaying_iff.1 ((((HasDecay.mul (hx.apply 1).hasSlowGrowth (hx'.apply 1).conj).sub
    (.mul (hy.apply 1).hasSlowGrowth (hy'.apply 1).conj)).const_mul (I / 2)).isDecaying
      ((HasDecay.mul (hI.mul (hx.apply 0).hasSlowGrowth) (hx'.apply 1)).neg.sub
        (.mul (hI.mul (hy.apply 0).conj.hasSlowGrowth) (hy'.apply 1))))).clm
          (.lsmul ℝ ℂ (√(2 * κ) : ℂ))

end Decay

/-! ### The recursion -/

/-- Sequences can be defined by a recursion over all former values. -/
private theorem exists_seq {α : Type*} (a : α) {P : ℕ → (ℕ → α) → α → Prop}
    (h : ∀ n s, s 0 = a → ∃ b, P n s b) (hP : ∀ n s s' b, s 0 = a → s' 0 = a →
      (∀ k ≤ n, s k = s' k) → P n s b → P n s' b) :
    ∃ s : ℕ → α, s 0 = a ∧ ∀ n, P n s (s (n + 1)) := by
  have : Nonempty α := ⟨a⟩
  choose! f hf using h
  let S : ℕ → ℕ → α := Nat.rec (fun _ => a) fun n s => Function.update s (n + 1) (f n s)
  have h0 (n : ℕ) : S n 0 = a := by
    induction n with
    | zero => rfl
    | succ n ih => exact (Function.update_of_ne (Nat.succ_ne_zero n).symm _ _).trans ih
  have h1 (k n : ℕ) : S (k + n) k = S k k := by
    induction n with
    | zero => rfl
    | succ n ih => exact (Function.update_of_ne (by simp; omega) _ _).trans ih
  refine ⟨fun n => S n n, rfl, fun n => hP n (S n) _ _ (h0 n) rfl (fun k hk => ?_) ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact h1 k m
  · have h2 : S (n + 1) (n + 1) = f n (S n) := Function.update_self ..
    show P n (S n) (S (n + 1) (n + 1))
    exact h2 ▸ hf n (S n) (h0 n)

/-- The properties of a coefficient `(x, y)` of the formal solution. -/
private structure IsCoefficient (l : ℝ)
    (u : (ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) × (ℝ → ℂ → EuclideanSpace ℂ (Fin 2))) : Prop where
  isDecaying_fst : IsDecaying u.1
  isDecaying_snd : IsDecaying u.2
  fst_neg : ∀ t z, u.1 t (-z) = -u.1 t z
  snd_neg : ∀ t z, u.2 t (-z) = u.2 t z
  fst_add : ∀ t, u.1 (t + l) = u.1 t
  snd_add : ∀ t, u.2 (t + l) = u.2 t

/-- Decaying functions are square integrable. -/
private theorem memLp_of_isDecaying {x : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (h : IsDecaying x)
    (t : ℝ) : ContDiff ℝ ∞ (x t) ∧ MemLp (x t) 2 := by
  obtain ⟨hx, c, hc, h⟩ := h
  have h1 : ContDiff ℝ ∞ (x t) := hx.comp (contDiff_prodMk_right t)
  obtain ⟨C, hC⟩ := h 0
  refine ⟨h1, (memLp_two_iff_integrable_sq_norm h1.continuous.aestronglyMeasurable).2
    (((AndersenKashaev.integrable_exp_neg_mul_norm (volume : Measure ℂ)
      (mul_pos two_pos hc)).const_mul (C ^ 2)).mono'
        (h1.continuous.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun z => ?_))⟩
  have h2 := hC (t, z)
  rw [norm_iteratedFDeriv_zero] at h2
  rw [Real.norm_of_nonneg (by positivity)]
  refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  ring_nf

/-- **The formal solution** of the equations near a vortex along a closed orbit. -/
theorem IsProfile.exists_isFormalSolution (hg : IsProfile κ g) (hκ : 0 < κ) (hν : ContDiff ℝ ∞ ν)
    (hμ : ContDiff ℝ ∞ μ) (hνl : ∀ t, ν (t + l) = ν t) (hμl : ∀ t, μ (t + l) = μ t) (hl : 0 < l) :
    ∃ x y, IsFormalSolution κ (realConnection g) (profileSection g) l ν μ x y := by
  obtain ⟨h1, h2, h3⟩ := hasSlowGrowth_flow hν hμ hνl hμl hl
  have hq : HasSlowGrowth fun p : ℝ × ℂ => realConnection g p.2 :=
    (HasExpBound.of_bound hg.isVortex.contDiff_connection fun n =>
      (hg.exists_bound hκ n).imp fun C hC z => (hC z).1).hasSlowGrowth
  have hz : IsDecaying 0 := isDecaying_iff.2 .zero
  let P (n : ℕ) (s : ℕ → {u // IsCoefficient l u}) (b : {u // IsCoefficient l u}) : Prop :=
    (∀ t z, I • (deriv (fun r => (s n).1.1 r z) t +
          transport (realConnection g) (ν t) (μ t) ((s n).1.1 t) z +
        if n = 0 then flow (ν t) (μ t) z •
          translationMode κ (realConnection g) (profileSection g) z else 0) +
      (adjointLinearised κ (realConnection g) (profileSection g) (b.1.2 t) z +
        ∑ p ∈ Finset.antidiagonal (n + 1),
          bracketFirst κ ((s p.1).1.1 t z) ((s p.2).1.2 t z)) = 0) ∧
    ∀ t z, linearised κ (realConnection g) (profileSection g) (b.1.1 t) z +
        ∑ p ∈ Finset.antidiagonal (n + 1), bracketSecond κ ((s p.1).1.1 t z) ((s p.1).1.2 t z)
          ((s p.2).1.1 t z) ((s p.2).1.2 t z) -
      I • (deriv (fun r => (s n).1.2 r z) t +
        cotransport (realConnection g) (ν t) (μ t) ((s n).1.2 t) z) = 0
  have h4 (s : ℕ → {u // IsCoefficient l u}) (n : ℕ) (t : ℝ) (z : ℂ) :
      deriv (fun r => (s n).1.1 r z) (t + l) = deriv (fun r => (s n).1.1 r z) t ∧
        deriv (fun r => (s n).1.2 r z) (t + l) = deriv (fun r => (s n).1.2 r z) t := by
    rw [← deriv_comp_add_const, ← deriv_comp_add_const]
    simp only [(s n).2.fst_add, (s n).2.snd_add, and_self]
  have h5 (n : ℕ) (s : ℕ → {u // IsCoefficient l u}) : ∃ b, P n s b := by
    let f (t : ℝ) (z : ℂ) := -(I • (deriv (fun r => (s n).1.1 r z) t +
          transport (realConnection g) (ν t) (μ t) ((s n).1.1 t) z +
        if n = 0 then flow (ν t) (μ t) z •
          translationMode κ (realConnection g) (profileSection g) z else 0) +
      ∑ p ∈ Finset.antidiagonal (n + 1), bracketFirst κ ((s p.1).1.1 t z) ((s p.2).1.2 t z))
    let f' (t : ℝ) (z : ℂ) := I • (deriv (fun r => (s n).1.2 r z) t +
        cotransport (realConnection g) (ν t) (μ t) ((s n).1.2 t) z) -
      ∑ p ∈ Finset.antidiagonal (n + 1), bracketSecond κ ((s p.1).1.1 t z) ((s p.1).1.2 t z)
        ((s p.2).1.1 t z) ((s p.2).1.2 t z)
    have hf : IsDecaying f := by
      refine isDecaying_iff.2 (.neg (.add (.clm (.lsmul ℝ ℂ I) (.add (.add
        (isDecaying_iff.1 (s n).2.1).deriv_fst (isDecaying_iff.1
          (isDecaying_transport hq h1 h2 h3 (s n).2.1))) ?_)) (.sum _ fun p _ =>
            hasDecay_bracketFirst (s p.1).2.1 (s p.2).2.2)))
      split_ifs
      · exact .bilin (.lsmul ℝ ℂ) h3 (isDecaying_iff.1 (hg.isDecaying_translationMode hκ))
      · exact .zero
    have hf' : IsDecaying f' := isDecaying_iff.2 (.sub (.clm (.lsmul ℝ ℂ I) (.add
      (isDecaying_iff.1 (s n).2.2).deriv_fst (isDecaying_iff.1
        (isDecaying_cotransport hq h1 h3 (s n).2.2)))) (.sum _ fun p _ =>
          hasDecay_bracketSecond (s p.1).2.1 (s p.1).2.2 (s p.2).2.1 (s p.2).2.2))
    have hfz (t z) : f t (-z) = -f t z := by
      simp only [f, (s _).2.fst_neg, (s _).2.snd_neg, deriv.fun_neg, flow_neg, neg_smul,
        transport_neg (fun z => (hg.neg z).1) ((s n).2.fst_neg t), hg.translationMode_neg,
        bracketFirst_neg, Finset.sum_neg_distrib]
      split_ifs <;> module
    have hfz' (t z) : f' t (-z) = f' t z := by
      simp only [f', (s _).2.fst_neg, (s _).2.snd_neg, bracketSecond_neg,
        cotransport_neg (fun z => (hg.neg z).1) ((s n).2.snd_neg t)]
    have hfl (t) : f (t + l) = f t := funext fun z => by
      simp only [f, (h4 s n t z).1, hνl, hμl, (s _).2.fst_add, (s _).2.snd_add]
    have hfl' (t) : f' (t + l) = f' t := funext fun z => by
      simp only [f', (h4 s n t z).2, hνl, hμl, (s _).2.fst_add, (s _).2.snd_add]
    obtain ⟨y, hy, hyz, hyl, hy'⟩ := hg.exists_adjointLinearised_eq hκ hf hfz hfl
    obtain ⟨x, hx, hxz, hxl, hx'⟩ := hg.exists_linearised_eq hκ hf' hfz' hfl'
    refine ⟨⟨(x, y), hx, hy, hxz, hyz, hxl, hyl⟩, fun t z => ?_, fun t z => ?_⟩
    · simp only [hy', f]
      abel
    · simp only [hx', f', sub_add_cancel, sub_self]
  obtain ⟨s, hs0, hs⟩ := exists_seq (P := P) ⟨0, hz, hz, fun _ _ => neg_zero.symm, fun _ _ => rfl,
    fun _ => rfl, fun _ => rfl⟩ (fun n s _ => h5 n s) fun n s s' b h0 h0' h hb => by
      have h6 (p : ℕ × ℕ) (hp : p ∈ Finset.antidiagonal (n + 1)) :
          p.1 = 0 ∨ p.2 = 0 ∨ s p.1 = s' p.1 ∧ s p.2 = s' p.2 := by
        rw [Finset.mem_antidiagonal] at hp
        by_cases hp1 : p.1 = 0
        · exact .inl hp1
        by_cases hp2 : p.2 = 0
        · exact .inr (.inl hp2)
        · exact .inr (.inr ⟨h _ (by omega), h _ (by omega)⟩)
      have h7 (t z) (p : ℕ × ℕ) (hp : p ∈ Finset.antidiagonal (n + 1)) :
          bracketFirst κ ((s p.1).1.1 t z) ((s p.2).1.2 t z) =
            bracketFirst κ ((s' p.1).1.1 t z) ((s' p.2).1.2 t z) := by
        obtain hp | hp | hp := h6 p hp
        · simp [hp, h0, h0', bracketFirst]
        · simp [hp, h0, h0', bracketFirst]
        · rw [hp.1, hp.2]
      have h8 (t z) (p : ℕ × ℕ) (hp : p ∈ Finset.antidiagonal (n + 1)) :
          bracketSecond κ ((s p.1).1.1 t z) ((s p.1).1.2 t z) ((s p.2).1.1 t z)
              ((s p.2).1.2 t z) =
            bracketSecond κ ((s' p.1).1.1 t z) ((s' p.1).1.2 t z) ((s' p.2).1.1 t z)
              ((s' p.2).1.2 t z) := by
        obtain hp | hp | hp := h6 p hp
        · simp [hp, h0, h0', bracketSecond]
        · simp [hp, h0, h0', bracketSecond]
        · rw [hp.1, hp.2]
      simpa only [P, h n le_rfl, Finset.sum_congr rfl (h7 _ _), Finset.sum_congr rfl (h8 _ _)]
        using hb
  refine ⟨fun n => (s n).1.1, fun n => (s n).1.2, congrArg (fun u => u.1.1) hs0, ?_,
    congrArg (fun u => u.1.2) hs0, fun n => ⟨(s n).2.isDecaying_fst, (s n).2.isDecaying_snd⟩,
      fun n t => ⟨(s n).2.fst_add t, (s n).2.snd_add t⟩, fun n => (hs n).1, fun n => (hs n).2⟩
  obtain ⟨C, hC, hle⟩ := hg.exists_integral_le_of_odd hκ
  funext t
  obtain ⟨h6, h7⟩ := memLp_of_isDecaying (s 1).2.isDecaying_fst t
  refine funext (eq_zero_of_linearised_eq_zero_of_parity (s := -1) hC (by simpa using hle) h6 h7
    (by simpa using (s 1).2.fst_neg t) fun z => ?_)
  have h8 : !₂[(0 : ℂ), 0] = 0 := by
    ext i
    fin_cases i <;> rfl
  simpa [hs0, bracketSecond, cotransport, along, del, dbar, wirtinger, wirtingerBar,
    Finset.Nat.antidiagonal_succ, h8] using (hs 0).2 t z

end SeibergWitten.VortexLine
