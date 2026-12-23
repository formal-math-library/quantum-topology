/-
Transparency along the chain of crossings of two simple closed curves of a surface.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Loop
import Canon.Lemmas.Skein.ChebyshevFrobenius.ThreadSpectators
import Canon.Lemmas.Skein.Fibred.PeriodicPartition
import Canon.Lemmas.Skein.ThickenedImages
import Canon.Lemmas.Skein.TwicePuncturedDiscAlgebra

/-!
# Transparency along a chain of crossings

Let `γ` and `c` be simple closed curves of a surface which meet in finitely many points, each the
centre of a crossing chart (`Skein.KCF.IsCrossingSystem`).  In the thickened surface, the vertical
band over `γ` at height `1` lies above the vertical band over `c` at height `0`; lowering the
height of `γ` to `-1` near one crossing after the other moves it below the band over `c`.  If
threading a polynomial `p` along the band over `γ` does not notice any of these crossing changes,
then `p`, evaluated at the class of `γ` in the skein algebra, commutes with the class of `c`; if
each crossing change divides the threading by a scalar `s`, it commutes with the class of `c` up
to a power of `s`.

## Main results

* `Skein.KCF.IsCrossingSystem.eq_of_abs_sub_le`: a crossing parameter of the first curve lies on
  the arc of one chart only.
* `Skein.KCF.IsCrossingSystem.exists_heights`: the heights of the first curve along the chain.
* `Skein.KCF.thread_verticalBand_pair_of_lt`: threading along two vertical bands of constant
  heights over simple closed curves, one above the other, is a product in the skein algebra.
* `Skein.KCF.thread_verticalBand_pair_of_eq_neg_one`: threading along two vertical bands over
  simple closed curves, the first below the second wherever they meet, is a product in the skein
  algebra.
* `Skein.KCF.aeval_curveClass_mul_eq_smul_of_isCrossingSystem`: a polynomial which is transparent
  up to a scalar `s` at each of the `n` crossings of the system gives an element which commutes
  with the class of the second curve up to `s ^ n`.
* `Skein.KCF.commute_aeval_curveClass_of_isCrossingSystem`: a polynomial which is transparent at
  each crossing of the system gives an element commuting with the class of the second curve.
-/

open scoped Manifold ContDiff
open Polynomial Set

noncomputable section

namespace Skein.KCF

/-! ### Crossing parameters in a crossing system -/

section Crossings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The centre of a crossing chart is a common point of the two curves. -/
theorem IsCrossingChart.left_eq_right {γ c : ℝ → S} {ψ : ℝ × ℝ → S} {t₀ t₁ a : ℝ}
    (hψ : IsCrossingChart I γ c ψ t₀ t₁ a) : γ t₀ = c t₁ := by
  have h0 : |(0 : ℝ)| ≤ a := by
    rw [abs_zero]
    exact hψ.pos.le
  have h1 := hψ.map_left 0 h0
  have h2 := hψ.map_right 0 h0
  rw [add_zero] at h1 h2
  exact h1.symm.trans h2

/-- On the arc of the first curve in a crossing chart, the centre is the only parameter at which
the first curve meets the second. -/
theorem IsCrossingChart.eq_of_abs_sub_le {γ c : ℝ → S} {ψ : ℝ × ℝ → S} {t₀ t₁ a : ℝ}
    (hψ : IsCrossingChart I γ c ψ t₀ t₁ a) (hc : Function.Periodic c 1) {t t' : ℝ}
    (h : γ t = c t') (ht : |t - t₀| ≤ a) : t = t₀ := by
  have h0 : (0 : ℝ) ∈ Icc (-a) a := ⟨by linarith [hψ.pos], hψ.pos.le⟩
  have e1 : ψ (t - t₀, 0) = c t' := by
    rw [hψ.map_left _ ht, ← h]
    congr 1
    ring
  obtain ⟨k, hk⟩ := hψ.right_mem t' ⟨(t - t₀, 0), ⟨abs_le.1 ht, h0⟩, e1⟩
  have e2 : ψ (0, t' - t₁ - k) = c t' := by
    rw [hψ.map_right _ hk, show t₁ + (t' - t₁ - k) = t' - k by ring]
    simpa using hc.sub_int_mul_eq k (x := t')
  have e3 : t - t₀ = 0 := congrArg Prod.fst (hψ.injective (e1.trans e2.symm))
  linarith

/-- In a crossing system, a parameter at which the first curve meets the second lies on the arc
of one chart only: if the `j`-th crossing parameter, moved by an integer, is within `a i` of the
`i`-th one, then `i = j`. -/
theorem IsCrossingSystem.eq_of_abs_sub_le {γ c : ℝ → S} {n : ℕ} {ψ : Fin n → ℝ × ℝ → S}
    {t₀ t₁ a : Fin n → ℝ} (hψ : IsCrossingSystem I γ c ψ t₀ t₁ a) (hγ : Function.Periodic γ 1)
    (hc : Function.Periodic c 1) {i j : Fin n} {m : ℤ} (h : |t₀ j + m - t₀ i| ≤ a i) : i = j := by
  have e : γ (t₀ j + m) = c (t₁ j) := by
    rw [← (hψ.chart j).left_eq_right]
    simpa using hγ.int_mul m (t₀ j)
  exact hψ.injective i j m ((hψ.chart i).eq_of_abs_sub_le hc e h).symm

/-! ### The heights of the chain -/

/-- A smooth bump of period `1` which is `1` at the translates of `t₀` by integers and vanishes
at every point whose distance to all these translates is at least `a`. -/
theorem exists_periodic_bump_arc (t₀ : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ Function.Periodic β 1 ∧ (∀ m : ℤ, β (t₀ + m) = 1) ∧
      ∀ t, (∀ k : ℤ, a ≤ |t - t₀ - k|) → β t = 0 := by
  let G : Set ℝ := {s | ∃ k : ℤ, |s - t₀ - k| < a}
  have hG : IsOpen G := by
    have e : G = ⋃ k : ℤ, {s | |s - t₀ - k| < a} := by
      ext s
      simp [G]
    rw [e]
    exact isOpen_iUnion fun k => isOpen_lt (by fun_prop) continuous_const
  have h0 : t₀ ∈ G := ⟨0, by simpa using ha⟩
  have hper : ∀ s, s + 1 ∈ G ↔ s ∈ G := by
    intro s
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      push_cast
      rw [show s - t₀ - (k - 1) = s + 1 - t₀ - k by ring]
      exact hk
    · rintro ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      push_cast
      rw [show s + 1 - t₀ - (k + 1) = s - t₀ - k by ring]
      exact hk
  obtain ⟨μ, T, hμ, hμp, -, hμ1, -, -, hTG, hμ0⟩ := Skein.Fibred.exists_periodic_bump hG h0 hper
  refine ⟨μ, hμ, hμp, fun m => ?_, fun t ht => hμ0 t fun htT => ?_⟩
  · have e : μ (t₀ + m) = μ t₀ := by simpa using (Function.Periodic.int_mul hμp m) t₀
    rw [e]
    exact hμ1.self_of_nhds
  · obtain ⟨k, hk⟩ := hTG htT
    exact absurd hk (not_lt.2 (ht k))

/-- **The heights of the chain.**  For a crossing system of two closed curves `γ` and `c` with
`n` crossings there are smooth height functions `h 0, …, h n` of period `1` for `γ` such that
`h 0 = 1`, every `h k` is `1` or `-1` at each parameter where `γ` meets `c`, the last one is `-1`
at all of them, and `h (j + 1)` differs from `h j` only on the middle half of the arc of `γ` in
the `j`-th chart, where it passes from `1` to `-1` at the crossing. -/
theorem IsCrossingSystem.exists_heights {γ c : ℝ → S} {n : ℕ} {ψ : Fin n → ℝ × ℝ → S}
    {t₀ t₁ a : Fin n → ℝ} (hψ : IsCrossingSystem I γ c ψ t₀ t₁ a) (hγ : Function.Periodic γ 1)
    (hc : Function.Periodic c 1) :
    ∃ h : ℕ → ℝ → ℝ, (∀ k, ContDiff ℝ ∞ (h k)) ∧ (∀ k, Function.Periodic (h k) 1) ∧
      (∀ t, h 0 t = 1) ∧ (∀ k t t', γ t = c t' → |h k t| = 1) ∧
      (∀ t t', γ t = c t' → h n t = -1) ∧
      ∀ j : Fin n, h j (t₀ j) = 1 ∧ h ((j : ℕ) + 1) (t₀ j) = -1 ∧
        ∀ t, (∀ m : ℤ, a j / 2 ≤ |t - t₀ j - m|) → h ((j : ℕ) + 1) t = h j t := by
  have hbump := fun j : Fin n => exists_periodic_bump_arc (t₀ j) (half_pos (hψ.chart j).pos)
  choose β hβ hβp hβ1 hβ0 using hbump
  -- the values of the bumps at the crossing parameters
  have hval : ∀ (i j : Fin n) (m : ℤ), β i (t₀ j + m) = if i = j then 1 else 0 := by
    intro i j m
    split_ifs with hij
    · rw [hij]
      exact hβ1 j m
    · refine hβ0 i _ fun k => ?_
      by_contra hlt
      rw [not_le] at hlt
      refine hij (hψ.eq_of_abs_sub_le hγ hc (m := m - k) ?_)
      push_cast
      rw [show t₀ j + ((m : ℝ) - k) - t₀ i = t₀ j + m - t₀ i - k by ring]
      linarith [(hψ.chart i).pos]
  let h : ℕ → ℝ → ℝ := fun k t => 1 - 2 * ∑ j : Fin n, if (j : ℕ) < k then β j t else 0
  have hcross : ∀ (k : ℕ) (j : Fin n) (m : ℤ),
      h k (t₀ j + m) = if (j : ℕ) < k then -1 else 1 := by
    intro k j m
    have e : ∀ i : Fin n, (if (i : ℕ) < k then β i (t₀ j + m) else 0) =
        if i = j then (if (j : ℕ) < k then (1 : ℝ) else 0) else 0 := by
      intro i
      rw [hval]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    simp only [h, e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split_ifs <;> norm_num
  refine ⟨h, fun k => ?_, fun k t => ?_, fun t => ?_, fun k t t' e => ?_, fun t t' e => ?_,
    fun j => ⟨?_, ?_, fun t ht => ?_⟩⟩
  · refine contDiff_const.sub (contDiff_const.mul (ContDiff.sum fun j _ => ?_))
    split_ifs
    · exact hβ j
    · exact contDiff_const
  · simp only [h]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hβp j t]
  · simp [h]
  · obtain ⟨j, m, rfl⟩ := hψ.exists_eq t t' e
    rw [hcross]
    split_ifs <;> simp
  · obtain ⟨j, m, rfl⟩ := hψ.exists_eq t t' e
    rw [hcross, if_pos j.isLt]
  · have e := hcross j j 0
    simpa using e
  · have e := hcross ((j : ℕ) + 1) j 0
    simpa using e
  · simp only [h]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : (i : ℕ) < j
    · rw [if_pos h1, if_pos (Nat.lt_succ_of_lt h1)]
    · by_cases h2 : i = j
      · subst h2
        rw [if_neg h1, hβ0 i t ht, ite_self]
      · rw [if_neg h1, if_neg]
        intro h3
        exact h2 (Fin.ext (by omega))

end Crossings

/-! ### The chain -/

section Chain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) {R : Type*} [CommRing R] (A : Rˣ)

/-- Threading two polynomials along vertical bands of constant heights over two simple closed
curves, the first band above the second, gives the product of the two polynomials evaluated at
the classes of the curves. -/
theorem thread_verticalBand_pair_of_lt [T2Space S] {γ c : ℝ → S} (hγ : IsLoop I γ) (hc : IsLoop I c)
    {m m' r : ℝ} (hr : 0 < r) (hm : m' + 2 * r < m) (p q : R[X]) :
    threadFamily (thickenedOrientation o) A ![p, q]
        ![verticalBand γ (fun _ => m) r, verticalBand c (fun _ => m') r] =
      aeval (curveClass o R A (range γ)) p * aeval (curveClass o R A (range c)) q := by
  have hb : ∀ {δ : ℝ → S}, IsLoop I δ → ∀ m₀ : ℝ,
      IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => verticalBand δ (fun _ => m₀) r :=
    fun {δ} hδ m₀ =>
      isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => δ) (m := fun _ => m₀)
        (r := fun _ => r) (fun _ => hr) (fun _ => hδ.contMDiff) (fun _ => hδ.periodic)
        (fun _ => hδ.mfderiv_ne_zero) (fun _ => hδ.eq_add_int)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) fun _ => hδ.isInteriorPoint
  have key := thread_append_of_above o A (hb hγ m) (hb hc m')
    (fun _ _ s t s' t' ht ht' _ => by
      show m' + r * t' < m + r * t
      have h1 := mul_le_mul_of_nonneg_left (abs_le.1 ht').2 hr.le
      have h2 := mul_le_mul_of_nonneg_left (abs_le.1 ht).1 hr.le
      linarith) (fun _ => p) (fun _ => q)
  rw [thread_verticalBand_const o A hγ.contMDiff hγ.periodic hγ.mfderiv_ne_zero hγ.eq_add_int
      hγ.isInteriorPoint m hr,
    thread_verticalBand_const o A hc.contMDiff hc.periodic hc.mfderiv_ne_zero hc.eq_add_int
      hc.isInteriorPoint m' hr] at key
  rw [← key]
  congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- Threading two polynomials along the vertical bands of half-height `1 / 4` over two simple
closed curves `γ` and `c`, the band over `c` at height `0` and the band over `γ` with a height
function which is `-1` wherever `γ` meets `c`, gives the product of the second polynomial at the
class of `c` and the first polynomial at the class of `γ`: the band over `γ` can be moved below
the band over `c`. -/
theorem thread_verticalBand_pair_of_eq_neg_one [T2Space S] {γ c : ℝ → S} (hγ : IsLoop I γ)
    (hc : IsLoop I c)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hhp : Function.Periodic h 1)
    (hn : ∀ t t', γ t = c t' → h t = -1) (p q : R[X]) :
    threadFamily (thickenedOrientation o) A ![p, q]
        ![verticalBand γ h (1 / 4), verticalBand c (fun _ => 0) (1 / 4)] =
      aeval (curveClass o R A (range c)) q * aeval (curveClass o R A (range γ)) p := by
  have key := thread_verticalBand_eq_of_family (thickenedOrientation o) A
    (γ := fun _ => ![γ, c]) (h := fun u => ![fun t => (1 - u) * h t - u, fun _ => 0])
    (r := fun _ _ => 1 / 4) (Fin.forall_fin_two.2 ⟨?_, ?_⟩) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    (fun _ => contDiff_const) (fun _ _ _ => by norm_num)
    (fun _ => Fin.forall_fin_two.2 ⟨hγ.periodic, hc.periodic⟩)
    (fun u => Fin.forall_fin_two.2 ⟨?_, fun _ => rfl⟩)
    (fun _ _ => Fin.forall_fin_two.2 ⟨hγ.mfderiv_ne_zero, hc.mfderiv_ne_zero⟩)
    (fun u hu => Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
      Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩)
    (fun _ _ => Fin.forall_fin_two.2 ⟨hγ.isInteriorPoint, hc.isInteriorPoint⟩) ![p, q]
  · have e0 : (fun i : Fin 2 => verticalBand (![γ, c] i)
        ((![fun t => (1 - (0 : ℝ)) * h t - 0, fun _ => 0] : Fin 2 → ℝ → ℝ) i) (1 / 4)) =
        ![verticalBand γ h (1 / 4), verticalBand c (fun _ => 0) (1 / 4)] := by
      funext i
      fin_cases i
      · show verticalBand γ (fun t => (1 - (0 : ℝ)) * h t - 0) (1 / 4) = _
        rw [show (fun t => (1 - (0 : ℝ)) * h t - 0) = h from funext fun t => by ring]
        rfl
      · rfl
    have e1 : (fun i : Fin 2 => verticalBand (![γ, c] i)
        ((![fun t => (1 - (1 : ℝ)) * h t - 1, fun _ => 0] : Fin 2 → ℝ → ℝ) i) (1 / 4)) =
        ![verticalBand γ (fun _ => -1) (1 / 4), verticalBand c (fun _ => 0) (1 / 4)] := by
      funext i
      fin_cases i
      · show verticalBand γ (fun t => (1 - (1 : ℝ)) * h t - 1) (1 / 4) = _
        rw [show (fun t => (1 - (1 : ℝ)) * h t - 1) = fun _ => -1 from
          funext fun t => by ring]
        rfl
      · rfl
    have e2 : threadFamily (thickenedOrientation o) A ![p, q]
        ![verticalBand γ (fun _ => -1) (1 / 4), verticalBand c (fun _ => 0) (1 / 4)] =
        threadFamily (thickenedOrientation o) A ![q, p]
          ![verticalBand c (fun _ => 0) (1 / 4), verticalBand γ (fun _ => -1) (1 / 4)] := by
      rw [← thread_comp_equiv (Equiv.swap (0 : Fin 2) 1) ![q, p]]
      congr 1 <;> funext i <;> fin_cases i <;> rfl
    rw [← e0, key, e1, e2, thread_verticalBand_pair_of_lt o A hc hγ (by norm_num) (by norm_num)]
  · exact hγ.contMDiff.comp (contMDiff_iff_contDiff.2 contDiff_snd)
  · exact hc.contMDiff.comp (contMDiff_iff_contDiff.2 contDiff_snd)
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * h q.2 - q.1
    exact ((contDiff_const.sub contDiff_fst).mul (hh.comp contDiff_snd)).sub contDiff_fst
  · exact contDiff_const
  · intro t
    show (1 - u) * h (t + 1) - u = (1 - u) * h t - u
    rw [hhp t]
  · intro t t' e
    exact Or.inl ⟨rfl, hγ.eq_add_int t t' e⟩
  · intro t t' e
    refine Or.inr ?_
    show (1 / 4 : ℝ) + 1 / 4 < |(1 - u) * h t - u - 0|
    rw [hn t t' e, show (1 - u) * (-1 : ℝ) - u - 0 = -1 by ring]
    norm_num
  · intro t t' e
    refine Or.inr ?_
    show (1 / 4 : ℝ) + 1 / 4 < |0 - ((1 - u) * h t' - u)|
    rw [hn t' t e.symm, show 0 - ((1 - u) * (-1 : ℝ) - u) = 1 by ring]
    norm_num
  · intro t t' e
    exact Or.inl ⟨rfl, hc.eq_add_int t t' e⟩

/-- **The scalar along a chain of crossings.**  Let `γ` and `c` be simple closed curves of a
surface with a crossing system of `n` crossings, and let `p` be a polynomial which is transparent
up to the scalar `s` at each crossing of the system, in the following sense.  Thread `p` along the
vertical band over `γ` with a height function which is `1` or `-1` wherever `γ` meets `c`, and `X`
along the vertical band over `c` at height `0`, both of half-height `1 / 4`; then the element is
divided by `s` when the height of `γ` is changed, on the middle half of the arc of `γ` in one
chart, from `1` to `-1` at the crossing.  Then `p(γ) c = s ^ n c p(γ)` in the skein algebra. -/
theorem aeval_curveClass_mul_eq_smul_of_isCrossingSystem [T2Space S] {γ c : ℝ → S} (hγ : IsLoop I γ)
    (hc : IsLoop I c) {n : ℕ} {ψ : Fin n → ℝ × ℝ → S} {t₀ t₁ a : Fin n → ℝ}
    (hψ : IsCrossingSystem I γ c ψ t₀ t₁ a) (p : R[X]) (s : R)
    (htr : ∀ (j : Fin n) (h h' : ℝ → ℝ), ContDiff ℝ ∞ h → ContDiff ℝ ∞ h' →
      Function.Periodic h 1 → Function.Periodic h' 1 →
      (∀ t t', γ t = c t' → |h t| = 1) → (∀ t t', γ t = c t' → |h' t| = 1) →
      (∀ t, (∀ k : ℤ, a j / 2 ≤ |t - t₀ j - k|) → h' t = h t) →
      h (t₀ j) = 1 → h' (t₀ j) = -1 →
      threadFamily (thickenedOrientation o) A ![p, X]
          ![verticalBand γ h (1 / 4), verticalBand c (fun _ => 0) (1 / 4)] =
        s • threadFamily (thickenedOrientation o) A ![p, X]
          ![verticalBand γ h' (1 / 4), verticalBand c (fun _ => 0) (1 / 4)]) :
    aeval (curveClass o R A (range γ)) p * curveClass o R A (range c) =
      s ^ n • (curveClass o R A (range c) * aeval (curveClass o R A (range γ)) p) := by
  obtain ⟨h, hh, hhp, h0, habs, hn, hstep⟩ := hψ.exists_heights hγ.periodic hc.periodic
  -- the chain of crossing changes
  have hchain : ∀ k ≤ n, threadFamily (thickenedOrientation o) A ![p, X]
      ![verticalBand γ (h 0) (1 / 4), verticalBand c (fun _ => 0) (1 / 4)] =
      s ^ k • threadFamily (thickenedOrientation o) A ![p, X]
        ![verticalBand γ (h k) (1 / 4), verticalBand c (fun _ => 0) (1 / 4)] := by
    intro k
    induction k with
    | zero => exact fun _ => by rw [pow_zero, one_smul]
    | succ k ih =>
      intro hk
      obtain ⟨e1, e2, e3⟩ := hstep ⟨k, hk⟩
      rw [ih (Nat.le_of_succ_le hk), htr ⟨k, hk⟩ (h k) (h (k + 1)) (hh k) (hh (k + 1)) (hhp k)
        (hhp (k + 1)) (habs k) (habs (k + 1)) e3 e1 e2, smul_smul, ← pow_succ]
  -- the first end: the band over `γ` above the band over `c`
  have hfirst : threadFamily (thickenedOrientation o) A ![p, X]
      ![verticalBand γ (h 0) (1 / 4), verticalBand c (fun _ => 0) (1 / 4)] =
      aeval (curveClass o R A (range γ)) p * curveClass o R A (range c) := by
    rw [show h 0 = fun _ => 1 from funext h0,
      thread_verticalBand_pair_of_lt o A hγ hc (by norm_num) (by norm_num), aeval_X]
  -- the last end: the band over `γ` is below the band over `c` at every crossing
  rw [← hfirst, hchain n le_rfl,
    thread_verticalBand_pair_of_eq_neg_one o A hγ hc (hh n) (hhp n) hn, aeval_X]

/-- **Transparency along a chain of crossings.**  Let `γ` and `c` be simple closed curves of a
surface with a crossing system, and let `p` be a polynomial which is transparent at each crossing
of the system, in the following sense.  Thread `p` along the vertical band over `γ` with a height
function which is `1` or `-1` wherever `γ` meets `c`, and `X` along the vertical band over `c` at
height `0`, both of half-height `1 / 4`; then the element does not change when the height of `γ`
is changed, on the middle half of the arc of `γ` in one chart, from `1` to `-1` at the crossing.
Then `p`, evaluated at the class of `γ` in the skein algebra, commutes with the class of `c`. -/
theorem commute_aeval_curveClass_of_isCrossingSystem [T2Space S] {γ c : ℝ → S} (hγ : IsLoop I γ)
    (hc : IsLoop I c) {n : ℕ} {ψ : Fin n → ℝ × ℝ → S} {t₀ t₁ a : Fin n → ℝ}
    (hψ : IsCrossingSystem I γ c ψ t₀ t₁ a) (p : R[X])
    (htr : ∀ (j : Fin n) (h h' : ℝ → ℝ), ContDiff ℝ ∞ h → ContDiff ℝ ∞ h' →
      Function.Periodic h 1 → Function.Periodic h' 1 →
      (∀ t t', γ t = c t' → |h t| = 1) → (∀ t t', γ t = c t' → |h' t| = 1) →
      (∀ t, (∀ k : ℤ, a j / 2 ≤ |t - t₀ j - k|) → h' t = h t) →
      h (t₀ j) = 1 → h' (t₀ j) = -1 →
      threadFamily (thickenedOrientation o) A ![p, X]
          ![verticalBand γ h (1 / 4), verticalBand c (fun _ => 0) (1 / 4)] =
        threadFamily (thickenedOrientation o) A ![p, X]
          ![verticalBand γ h' (1 / 4), verticalBand c (fun _ => 0) (1 / 4)]) :
    Commute (aeval (curveClass o R A (range γ)) p) (curveClass o R A (range c)) := by
  have key := aeval_curveClass_mul_eq_smul_of_isCrossingSystem o A hγ hc hψ p 1
    fun j h h' hh hh' hhp hhp' habs habs' hoff h1 h1' => by
      rw [one_smul]
      exact htr j h h' hh hh' hhp hhp' habs habs' hoff h1 h1'
  rwa [one_pow, one_smul] at key

end Chain

end Skein.KCF
