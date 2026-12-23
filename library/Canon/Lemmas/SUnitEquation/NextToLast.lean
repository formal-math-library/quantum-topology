import Canon.Lemmas.SUnitEquation.Gauge
import Canon.Lemmas.SUnitEquation.Index

/-!
# The theorem of the next-to-last minimum: assembly

The hyperplanes spanned by `S`-integral points of a parametric box `Q ^ c` shrunk by `Q ^ (-δ)`
belong to a finite set when `Q` is large and the exponents have sum at most `δ / 4`. This file
has the last step of the proof: the choice of the parameters and of the degrees, and the
contradiction between the vanishing lemma and Roth's lemma.

* `SUnitEquation.exists_ne_zero_forall_sum_mul_eq_zero`: a normal vector of a hyperplane.
* `SUnitEquation.exists_seq_of_forall_exists_ge`: a fast increasing sequence of numbers with a
  property that holds for arbitrarily large numbers.
* `SUnitEquation.exists_degrees`: the degrees `d h = ⌈D / lg h⌉`.
* `SUnitEquation.exists_finset_span_mem_of_lemmas`: the theorem, from Roth's lemma for
  hyperplanes, the index theorem, the low-height lemma and the vanishing lemma as hypotheses.
-/

open NumberField

namespace SUnitEquation

/-- Fewer vectors than coordinates have a common non-zero orthogonal vector. -/
theorem exists_ne_zero_forall_sum_mul_eq_zero {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    {r : ℕ} (hr : r < Fintype.card ι) (y : Fin r → ι → K) :
    ∃ b : ι → K, b ≠ 0 ∧ ∀ a, ∑ j, b j * y a j = 0 := by
  classical
  let f : (ι → K) →ₗ[K] (Fin r → K) :=
    { toFun := fun b a => ∑ j, b j * y a j
      map_add' := fun b b' => by
        funext a
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun t b => by
        funext a
        simp [Finset.mul_sum, mul_assoc] }
  have hf : LinearMap.ker f ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa using hr
  obtain ⟨b, hb, hb0⟩ := (Submodule.ne_bot_iff _).1 hf
  exact ⟨b, hb0, fun a => congrFun (LinearMap.mem_ker.1 hb) a⟩

/-- If a property of real numbers holds for arbitrarily large numbers, there is a sequence of
numbers with the property, each above a given bound and above a given function of the
previous one. -/
theorem exists_seq_of_forall_exists_ge {p : ℝ → Prop} (hp : ∀ x : ℝ, ∃ Q : ℝ, x ≤ Q ∧ p Q)
    (g : ℝ → ℝ) (x₀ : ℝ) :
    ∃ s : ℕ → ℝ, (∀ n, x₀ ≤ s n ∧ p (s n)) ∧ ∀ n, g (s n) ≤ s (n + 1) := by
  choose f hf hpf using hp
  let s : ℕ → ℝ := fun n => Nat.rec (f x₀) (fun _ q => f (max x₀ (g q))) n
  refine ⟨s, fun n => ?_, fun n => ?_⟩
  · cases n with
    | zero => exact ⟨hf x₀, hpf x₀⟩
    | succ n => exact ⟨(le_max_left _ _).trans (hf _), hpf _⟩
  · exact (le_max_right _ _).trans (hf _)

/-- The choice of the degrees: for positive reals `lg 0, lg 1, …` with `lg (n + 1)` at least
`2 / σ` times `lg n`, the numbers `d h = ⌈D / lg h⌉`, `h < m`, with `D = lg (m - 1) / ε`,
make the products `d h * lg h` equal to `D` up to the factor `1 + ε` and decrease at least by
the factor `σ`. -/
theorem exists_degrees {σ ε : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {m : ℕ} (lg : ℕ → ℝ) (h0 : 0 < lg 0) (hlg : ∀ n, 2 / σ * lg n ≤ lg (n + 1)) :
    ∃ D : ℝ, 0 < D ∧ ∃ d : Fin m → ℕ, (∀ h, 0 < d h) ∧ (∀ h : Fin m, D ≤ d h * lg h) ∧
      (∀ h : Fin m, d h * lg h ≤ (1 + ε) * D) ∧
      (∀ h h' : Fin m, (h : ℕ) + 1 = h' → (d h' : ℝ) ≤ σ * d h) ∧
      ∀ h : Fin m, (d h : ℝ) * lg 0 ≤ 2 * D := by
  have hstep : ∀ n, 2 * lg n ≤ σ * lg (n + 1) := fun n => by
    have h := mul_le_mul_of_nonneg_left (hlg n) hσ0.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hσ0.ne'] at h
  have hpos : ∀ n, 0 < lg n := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih => nlinarith [hstep n]
  have hmono : Monotone lg := monotone_nat_of_le_succ fun n => by nlinarith [hstep n, hpos n]
  set D : ℝ := lg (m - 1) / ε with hD
  have hDpos : 0 < D := div_pos (hpos _) hε0
  have hlast : ∀ h : Fin m, lg h ≤ ε * D := fun h => by
    rw [hD, mul_div_cancel₀ _ hε0.ne']
    exact hmono (by have := h.2; omega)
  have hlastD : ∀ h : Fin m, lg h ≤ D := fun h =>
    (hlast h).trans (by nlinarith)
  have hge : ∀ h : Fin m, D ≤ (⌈D / lg h⌉₊ : ℝ) * lg h := fun h =>
    (div_le_iff₀ (hpos h)).1 (Nat.le_ceil _)
  have hlt : ∀ h : Fin m, (⌈D / lg h⌉₊ : ℝ) * lg h ≤ D + lg h := fun h => by
    have h1 := Nat.ceil_lt_add_one (div_nonneg hDpos.le (hpos h).le)
    have h2 := mul_le_mul_of_nonneg_right h1.le (hpos h).le
    rwa [add_mul, div_mul_cancel₀ _ (hpos h).ne', one_mul] at h2
  have hle : ∀ h : Fin m, (⌈D / lg h⌉₊ : ℝ) * lg h ≤ (1 + ε) * D := fun h =>
    (hlt h).trans (by nlinarith [hlast h])
  refine ⟨D, hDpos, fun h => ⌈D / lg h⌉₊, fun h => Nat.ceil_pos.2 (div_pos hDpos (hpos h)),
    hge, hle, fun h h' hh' => ?_, fun h => ?_⟩
  · have hA := hpos h
    have hA' := hpos h'
    have h1 : 2 * lg h ≤ σ * lg h' := by
      have := hstep h
      rwa [hh'] at this
    have h2 := hlastD h'
    have h3 := hlt h'
    have h4 := hge h
    -- `d' * A' ≤ D + A'` and `D ≤ d * A`, `2 * A ≤ σ * A'`, `A' ≤ D`
    have h5 : (⌈D / lg h'⌉₊ : ℝ) * (lg h' * lg h) ≤ σ * ⌈D / lg h⌉₊ * (lg h' * lg h) := by
      have e1 : (⌈D / lg h'⌉₊ : ℝ) * (lg h' * lg h) ≤ (D + lg h') * lg h := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h3 hA.le
      have e2 : (D + lg h') * lg h ≤ σ * lg h' * D := by nlinarith
      have e3 : σ * lg h' * D ≤ σ * ⌈D / lg h⌉₊ * (lg h' * lg h) := by
        have := mul_le_mul_of_nonneg_left h4 (mul_pos hσ0 hA').le
        nlinarith
      exact e1.trans (e2.trans e3)
    exact le_of_mul_le_mul_right h5 (mul_pos hA' hA)
  · have h1 : (⌈D / lg h⌉₊ : ℝ) * lg 0 ≤ ⌈D / lg h⌉₊ * lg h :=
      mul_le_mul_of_nonneg_left (hmono (Nat.zero_le _)) (Nat.cast_nonneg _)
    exact h1.trans ((hle h).trans (by nlinarith))

variable {K : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The theorem of the next-to-last minimum, from its four lemmas.** Let Roth's lemma for
hyperplanes, the index theorem, the low-height lemma and the vanishing lemma hold for the forms
`L` and the exponents `c`. Then for `Q` large the hyperplanes spanned by `S`-integral points of
the box `Q ^ c` shrunk by `Q ^ (-δ)` belong to a finite set: otherwise there are such
hyperplanes of large height for a sequence `Q 0 < Q 1 < …` increasing as fast as Roth's lemma
asks, and the auxiliary polynomial of the index theorem for the degrees
`d h = ⌈D / log (Q h)⌉` has index at least `ε * m` along them by the vanishing lemma and less
than `ε * m` by Roth's lemma. -/
theorem exists_finset_span_mem_of_lemmas (L : Place K S → Matrix ι ι ℤ)
    (c : Place K S → ι → ℝ) {δ : ℝ} (hι : 2 ≤ Fintype.card ι)
    (hRL : ∀ (m : ℕ) {ε' : ℝ}, 0 < ε' →
      ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (d : Fin m → ℕ), (∀ h, 0 < d h) →
        (∀ h h' : Fin m, (h : ℕ) + 1 = h' → (d h' : ℝ) ≤ σ * d h) →
        ∀ (P : MvPolynomial (Fin m × ι) ℤ), P ≠ 0 → IsMultiHomogeneous P d →
        ∀ B : ℝ, 1 ≤ B → (∀ γ, |((P.coeff γ : ℤ) : ℝ)| ≤ B) →
        ∀ b : Fin m → ι → K, (∀ h, b h ≠ 0) →
        (∀ h h₀ : Fin m, (h₀ : ℕ) = 0 →
          C * (Real.log B + d h₀) ≤ d h * Real.log (Height.mulHeight (b h))) →
        ¬ IndexGE P d b ε')
    (hIX : ∀ {ε : ℝ}, 0 < ε →
      ∃ m₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, m₀ ≤ m → ∀ d : Fin m → ℕ, (∀ h, 0 < d h) →
      ∃ P : MvPolynomial (Fin m × ι) ℤ, P ≠ 0 ∧ IsMultiHomogeneous P d ∧
        (∀ γ, |((P.coeff γ : ℤ) : ℝ)| ≤ C ^ ∑ h, d h) ∧
        ∀ v, ∀ γ ∈ (inForms (L v) P).support, IsBalanced ε d γ)
    (hL2 : ∃ Q₀ : ℝ, 1 < Q₀ ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ 𝒯 : Finset (Submodule K (ι → K)),
      ∀ Q : ℝ, Q₀ ≤ Q → ∀ (r : ℕ) (_ : r + 1 = Fintype.card ι) (y : Fin r → ι → K),
        LinearIndependent K y → (∀ a, InBox L (fun v i => Q ^ c v i) (Q ^ (-δ)) (y a)) →
        ∀ b : ι → K, b ≠ 0 → (∀ a, ∑ j, b j * y a j = 0) →
        Submodule.span K (Set.range y) ∈ 𝒯 ∨ Q ^ κ ≤ Height.mulHeight b)
    (hL4 : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ (m : ℕ) (C : ℝ), 1 ≤ C →
      ∃ Q₀ : ℝ, 1 < Q₀ ∧ ∀ (d : Fin m → ℕ) (P : MvPolynomial (Fin m × ι) ℤ), (∀ h, 0 < d h) →
        IsMultiHomogeneous P d → (∀ γ, |((P.coeff γ : ℤ) : ℝ)| ≤ C ^ ∑ h, d h) →
        (∀ v, ∀ γ ∈ (inForms (L v) P).support, IsBalanced ε d γ) →
        ∀ (Q : Fin m → ℝ) (D : ℝ), (∀ h, Q₀ ≤ Q h) → (∀ h, D ≤ d h * Real.log (Q h)) →
        (∀ h, d h * Real.log (Q h) ≤ (1 + ε) * D) →
        ∀ (r : ℕ) (_ : r + 1 = Fintype.card ι) (y : Fin m → Fin r → ι → K),
        (∀ h, LinearIndependent K (y h)) →
        (∀ h a, InBox L (fun v i => Q h ^ c v i) (Q h ^ (-δ)) (y h a)) →
        ∀ b : Fin m → ι → K, (∀ h, b h ≠ 0) → (∀ h a, ∑ j, b h j * y h a j = 0) →
        IndexGE P d b (ε * m)) :
    ∃ Q₀ : ℝ, ∃ 𝒯 : Finset (Submodule K (ι → K)),
      ∀ Q : ℝ, Q₀ ≤ Q → ∀ (r : ℕ) (_ : r + 1 = Fintype.card ι) (y : Fin r → ι → K),
        LinearIndependent K y → (∀ a, InBox L (fun v i => Q ^ c v i) (Q ^ (-δ)) (y a)) →
        Submodule.span K (Set.range y) ∈ 𝒯 := by
  obtain ⟨Q₂, hQ₂, κ, hκ, 𝒯, h2⟩ := hL2
  obtain ⟨ε₀, hε₀, h4⟩ := hL4
  -- the parameters
  set ε : ℝ := min ε₀ 1 with hε
  have hε0 : 0 < ε := lt_min hε₀ one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  obtain ⟨m₀, C, hC, hix⟩ := hIX hε0
  set m : ℕ := max m₀ 1 with hm
  have hm0 : 0 < m := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  obtain ⟨σ, hσ0, hσ1, CR, hCR, hrl⟩ := hRL m (mul_pos hε0 hmR)
  obtain ⟨Q₄, hQ₄, h4'⟩ := h4 ε hε0 (min_le_left _ _) m C hC
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  -- the number of points spanning a hyperplane
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℕ, r₀ + 1 = Fintype.card ι := ⟨Fintype.card ι - 1, by omega⟩
  by_contra hcon
  -- hyperplanes outside `𝒯` occur for arbitrarily large `Q`
  have hbad : ∀ x : ℝ, ∃ Q : ℝ, x ≤ Q ∧ ∃ y : Fin r₀ → ι → K, LinearIndependent K y ∧
      (∀ a, InBox L (fun v i => Q ^ c v i) (Q ^ (-δ)) (y a)) ∧
      Submodule.span K (Set.range y) ∉ 𝒯 := by
    intro x
    by_contra hx
    refine hcon ⟨x, 𝒯, fun Q hQ r hr y hy hbox => ?_⟩
    obtain rfl : r = r₀ := by omega
    by_contra hspan
    exact hx ⟨Q, hQ, y, hy, hbox, hspan⟩
  set x₀ : ℝ := max (max Q₂ Q₄) (Real.exp (2 * CR * (m * Real.log C + 1) / κ)) with hx₀
  obtain ⟨s, hs, hg⟩ := exists_seq_of_forall_exists_ge hbad (fun q => q ^ (2 / σ)) x₀
  have hsQ₂ : ∀ n, Q₂ ≤ s n := fun n =>
    ((le_max_left _ _).trans (le_max_left _ _)).trans (hs n).1
  have hsQ₄ : ∀ n, Q₄ ≤ s n := fun n =>
    ((le_max_right _ _).trans (le_max_left _ _)).trans (hs n).1
  have hs1 : ∀ n, 1 < s n := fun n => hQ₂.trans_le (hsQ₂ n)
  have hs0 : ∀ n, 0 < s n := fun n => one_pos.trans (hs1 n)
  have hlg0 : 0 < Real.log (s 0) := Real.log_pos (hs1 0)
  have hlg : ∀ n, 2 / σ * Real.log (s n) ≤ Real.log (s (n + 1)) := fun n => by
    have h := Real.log_le_log (Real.rpow_pos_of_pos (hs0 n) _) (hg n)
    rwa [Real.log_rpow (hs0 n)] at h
  obtain ⟨D, hD, d, hd0, hdge, hdle, hdσ, hd2⟩ :=
    exists_degrees hσ0 hσ1 hε0 hε1 (fun n => Real.log (s n)) hlg0 hlg
  -- the hyperplanes and their normal vectors
  choose y hy hbox hspan using fun n => (hs n).2
  choose b hb0 hb using fun n =>
    exists_ne_zero_forall_sum_mul_eq_zero (by omega : r₀ < Fintype.card ι) (y n)
  have hheight : ∀ n, κ * Real.log (s n) ≤ Real.log (Height.mulHeight (b n)) := fun n => by
    have h := (h2 (s n) (hsQ₂ n) r₀ hr₀ (y n) (hy n) (hbox n) (b n) (hb0 n) (hb n)).resolve_left
      (hspan n)
    have h' := Real.log_le_log (Real.rpow_pos_of_pos (hs0 n) _) h
    rwa [Real.log_rpow (hs0 n)] at h'
  -- the auxiliary polynomial
  obtain ⟨P, hP, hPd, hPC, hPbal⟩ := hix m (le_max_left _ _) d hd0
  have hindex : IndexGE P d (fun h : Fin m => b h) (ε * m) :=
    h4' d P hd0 hPd hPC hPbal (fun h => s h) D (fun h => hsQ₄ h) hdge hdle r₀ hr₀
      (fun h => y h) (fun h => hy h) (fun h a => hbox h a) (fun h => b h) (fun h => hb0 h)
      (fun h a => hb h a)
  refine hrl d hd0 hdσ P hP hPd (C ^ ∑ h, d h) (one_le_pow₀ hC) hPC (fun h : Fin m => b h)
    (fun h => hb0 h) (fun h h₀ _ => ?_) hindex
  -- the heights are large enough for Roth's lemma
  have hE : ∀ h' : Fin m, (d h' : ℝ) ≤ 2 * D / Real.log (s 0) := fun h' =>
    (le_div_iff₀ hlg0).2 (hd2 h')
  have hsum : ((∑ h, d h : ℕ) : ℝ) ≤ m * (2 * D / Real.log (s 0)) := by
    rw [Nat.cast_sum]
    calc ∑ h, (d h : ℝ) ≤ ∑ _h : Fin m, 2 * D / Real.log (s 0) :=
          Finset.sum_le_sum fun h _ => hE h
      _ = m * (2 * D / Real.log (s 0)) := by simp
  have hlogB : Real.log (C ^ ∑ h, d h) ≤ m * (2 * D / Real.log (s 0)) * Real.log C := by
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right hsum hlogC
  have hx₀' : 2 * CR * (m * Real.log C + 1) / κ ≤ Real.log (s 0) := by
    rw [Real.le_log_iff_exp_le (hs0 0)]
    exact (le_max_right _ _).trans (hs 0).1
  have hkey : CR * (m * Real.log C + 1) * (2 * D / Real.log (s 0)) ≤ κ * D := by
    rw [div_le_iff₀ hκ] at hx₀'
    rw [← mul_div_assoc, div_le_iff₀ hlg0]
    nlinarith
  calc CR * (Real.log (C ^ ∑ h, d h) + d h₀)
      ≤ CR * (m * (2 * D / Real.log (s 0)) * Real.log C + 2 * D / Real.log (s 0)) :=
        mul_le_mul_of_nonneg_left (add_le_add hlogB (hE h₀)) hCR.le
    _ = CR * (m * Real.log C + 1) * (2 * D / Real.log (s 0)) := by ring
    _ ≤ κ * D := hkey
    _ ≤ κ * (d h * Real.log (s h)) := mul_le_mul_of_nonneg_left (hdge h) hκ.le
    _ = d h * (κ * Real.log (s h)) := by ring
    _ ≤ d h * Real.log (Height.mulHeight (b h)) :=
        mul_le_mul_of_nonneg_left (hheight h) (Nat.cast_nonneg _)

end SUnitEquation
