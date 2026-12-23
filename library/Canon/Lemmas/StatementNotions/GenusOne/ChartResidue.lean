/-
The transcendence degree of the points of a chart.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ChartRing
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Linear forms without a common zero

If `e + 1` linear forms in the coordinates have no common zero on a fibre, the functions on the
fibre are integral over the quotients of these forms: its points have a transcendence degree of
at most `e`.

## Main result

* `StatementNotions.GenusOne.trdeg_le_of_linear_forms`: the bound for the charts.
-/

universe u

open Submodule Set

namespace StatementNotions.GenusOne

private theorem exists_forall_isAlgebraic {κ L ι : Type*} [CommRing κ] [Field L] [Algebra κ L]
    {N : Submodule κ L} (hN : N.FG) (h1 : 1 ∈ N) {y : ι → L} {a : κ}
    (ha : algebraMap κ L a ≠ 0) {m : ℕ}
    (h : ∀ w ∈ N ^ (m + 1), a • w ∈ span κ (range y) * N ^ m) :
    ∃ j₀, ∀ u ∈ N,
      IsAlgebraic (Algebra.adjoin κ (range fun j : {j // j ≠ j₀} => y j / y j₀)) u := by
  obtain ⟨j₀, hj⟩ : ∃ j₀, y j₀ ≠ 0 := by
    by_contra! h0
    have h2 := h 1 (one_pow (M := L) (m + 1) ▸ Submodule.pow_mem_pow _ h1 _)
    have h3 : span κ (range y) = ⊥ := span_eq_bot.2 fun _ ⟨j, hj⟩ => hj ▸ h0 j
    rw [h3, bot_mul, mem_bot, Algebra.smul_def, mul_one] at h2
    exact ha h2
  set A := Algebra.adjoin κ (range fun j : {j // j ≠ j₀} => y j / y j₀)
  let M : Submodule A L := span A (N ^ m : Submodule κ L)
  have hy {p : L} (hp : p ∈ span κ (range y)) : p / y j₀ ∈ A := by
    induction hp using span_induction with
    | mem p hp =>
      obtain ⟨j, rfl⟩ := hp
      by_cases hjj : j = j₀
      · rw [hjj, div_self hj]
        exact A.one_mem
      · exact Algebra.subset_adjoin ⟨⟨j, hjj⟩, rfl⟩
    | zero => rw [zero_div]; exact A.zero_mem
    | add p q _ _ hp hq => rw [add_div]; exact A.add_mem hp hq
    | smul c p _ hp => rw [smul_div_assoc]; exact A.smul_mem hp c
  have hint {u : L} (hu : u ∈ N) : IsIntegral A (a • u / y j₀) := by
    refine isIntegral_of_smul_mem_submodule M ?_ ?_ _ fun n hn => ?_
    · refine ne_of_mem_of_not_mem' (a := 1) (subset_span ?_) (by simp)
      exact one_pow (M := L) m ▸ Submodule.pow_mem_pow _ h1 _
    · obtain ⟨S, hS⟩ := hN.pow m
      exact ⟨S, by rw [← span_span_of_tower κ A, hS]⟩
    · have h2 {v : L} (hv : v ∈ span κ (range y) * N ^ m) : v / y j₀ ∈ M := by
        induction hv using Submodule.mul_induction_on' with
        | mem_mul_mem p hp q hq =>
          rw [mul_div_right_comm]
          exact M.smul_mem ⟨_, hy hp⟩ (subset_span hq)
        | add p _ q _ hp hq => rw [add_div]; exact M.add_mem hp hq
      induction hn using span_induction with
      | mem n hn =>
        rw [smul_eq_mul, ← mul_div_right_comm, smul_mul_assoc]
        exact h2 (h _ (by rw [pow_succ']; exact mul_mem_mul hu hn))
      | zero => rw [smul_zero]; exact M.zero_mem
      | add p q _ _ hp hq => rw [smul_add]; exact M.add_mem hp hq
      | smul c p _ hp => rw [smul_comm]; exact M.smul_mem c hp
  refine ⟨j₀, fun u hu => ?_⟩
  refine IsAlgebraic.of_mul (y := a • 1 / y j₀) (mem_nonZeroDivisors_of_ne_zero ?_)
    (hint h1).isAlgebraic ?_
  · rw [Algebra.smul_def, mul_one]
    exact div_ne_zero ha hj
  · rw [← mul_div_right_comm, smul_mul_assoc, one_mul]
    exact (hint hu).isAlgebraic

section

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K] {ι : Type} {x : ι → K} {i : ι}
  {e m : ℕ} {z : Fin (e + 1) → K} {a : R}

/-- Linear forms without a common zero, in the coordinates of a chart. -/
private theorem exists_chartForms (hz : ∀ j, z j ∈ span R (range x))
    (h : ∀ w ∈ span R (range x) ^ (m + 1), a • w ∈ span R (range z) * span R (range x) ^ m) :
    ∃ v : Fin (e + 1) → chartRing R x i, ∀ b ∈ span R (range fun j =>
        (⟨x j / x i, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : chartRing R x i)) ^ (m + 1),
      a • b ∈ span R (range v) * span R (range fun j =>
        (⟨x j / x i, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : chartRing R x i)) ^ m := by
  set u : ι → chartRing R x i := fun j => ⟨x j / x i, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have hC (s : Set K) : span R ((· / x i) '' s) = span R {(x i)⁻¹} * span R s := by
    rw [span_mul_span, singleton_mul]
    simp only [div_eq_inv_mul]
  have hu : (span R (range u)).map (chartRing R x i).val.toLinearMap =
      span R {(x i)⁻¹} * span R (range x) := by
    rw [map_span, ← hC, ← range_comp, ← range_comp]
    rfl
  have hv (j) : ∃ b ∈ span R (range u), (b : K) = z j / x i := by
    have h1 : z j / x i ∈ span R {(x i)⁻¹} * span R (range x) := by
      rw [div_eq_inv_mul]
      exact mul_mem_mul (mem_span_singleton_self _) (hz j)
    rwa [← hu] at h1
  choose v hv hvz using hv
  have hv' : (span R (range v)).map (chartRing R x i).val.toLinearMap =
      span R {(x i)⁻¹} * span R (range z) := by
    rw [map_span, ← hC, ← range_comp, ← range_comp]
    exact congrArg _ (congrArg _ (funext hvz))
  refine ⟨v, fun b hb => ?_⟩
  have h2 : (b : K) ∈ (span R {(x i)⁻¹} * span R (range x)) ^ (m + 1) := by
    rw [← hu, ← Submodule.map_pow]
    exact ⟨b, hb, rfl⟩
  rw [mul_pow, span_pow, singleton_pow, mem_span_singleton_mul] at h2
  obtain ⟨w, hw, hwb⟩ := h2
  have h3 : a • (b : K) ∈
      ((span R (range v)) * span R (range u) ^ m).map (chartRing R x i).val.toLinearMap := by
    rw [Submodule.map_mul, Submodule.map_pow, hu, hv', mul_pow, mul_mul_mul_comm, ← pow_succ',
      span_pow, singleton_pow, mem_span_singleton_mul]
    exact ⟨_, h w hw, by rw [← hwb, mul_smul_comm]⟩
  obtain ⟨c, hc, hcb⟩ := h3
  rwa [← show c = a • b from Subtype.ext hcb]

/-- The values of the functions on a chart in a field are algebraic over few of them. -/
private theorem exists_mk_le_forall_isAlgebraic [Finite ι] (hx : x i ≠ 0)
    (hz : ∀ j, z j ∈ span R (range x))
    (h : ∀ w ∈ span R (range x) ^ (m + 1), a • w ∈ span R (range z) * span R (range x) ^ m)
    {κ L : Type u} [CommRing κ] [Algebra R κ] [Field L] [Algebra R L] [Algebra κ L]
    [IsScalarTower R κ L] (φ : chartRing R x i →ₐ[R] L) (ha : algebraMap R L a ≠ 0) :
    ∃ s : Set L, Cardinal.mk s ≤ e ∧ ∀ b, IsAlgebraic (Algebra.adjoin κ s) (φ b) := by
  obtain ⟨v, hv⟩ := exists_chartForms (i := i) hz h
  set u : ι → chartRing R x i := fun j => ⟨x j / x i, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have hN {η : Type} (s : η → chartRing R x i) : span R (range (φ ∘ s)) =
      (span R (range s)).map φ.toLinearMap := by
    rw [map_span, ← range_comp]
    rfl
  have hφu : φ (u i) = 1 := by
    rw [show u i = 1 from Subtype.ext (div_self hx), map_one]
  obtain ⟨j₀, hj⟩ := exists_forall_isAlgebraic (N := span R (range (φ ∘ u)))
    (fg_span (finite_range _)) (subset_span ⟨i, hφu⟩) (y := φ ∘ v) ha (m := m) (by
      rintro w hw
      rw [hN, ← Submodule.map_pow] at hw
      obtain ⟨b, hb, rfl⟩ := hw
      rw [hN, hN, ← Submodule.map_pow, ← Submodule.map_mul]
      exact ⟨a • b, hv b hb, map_smul φ a b⟩)
  set s : Set L := range fun j : {j // j ≠ j₀} => (φ ∘ v) j / (φ ∘ v) j₀
  refine ⟨s, ?_, fun b => ?_⟩
  · have h1 := Cardinal.mk_range_le_lift (f := fun j : {j // j ≠ j₀} => (φ ∘ v) j / (φ ∘ v) j₀)
    rw [Cardinal.mk_fintype {j // j ≠ j₀}, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_subtype_eq, Nat.add_sub_cancel, Cardinal.lift_natCast] at h1
    exact Cardinal.lift_le_nat_iff.1 h1
  · have h2 : b ∈ Algebra.adjoin R (Subtype.val ⁻¹' range fun j => x j / x i) := by
      have h3 := Algebra.adjoin_adjoin_coe_preimage (R := R) (s := range fun j => x j / x i)
      exact h3 ▸ trivial
    have hle : Algebra.adjoin R s ≤ (Algebra.adjoin κ s).restrictScalars R :=
      Algebra.adjoin_le Algebra.subset_adjoin
    induction h2 using Algebra.adjoin_induction with
    | mem c hc =>
      obtain ⟨j, hc⟩ := hc
      obtain rfl : u j = c := Subtype.ext hc
      exact IsAlgebraic.tower_top_of_subalgebra_le hle (hj _ (subset_span ⟨j, rfl⟩))
    | algebraMap r =>
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R (Algebra.adjoin κ s) L]
      exact isAlgebraic_algebraMap _
    | add p q _ _ hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul p q _ _ hp hq =>
      rw [map_mul]
      exact hp.mul hq

end

/-- If `e + 1` linear forms have no common zero on the fibre, the points of the fibre have a
transcendence degree of at most `e`. -/
theorem trdeg_le_of_linear_forms {R K : Type u} [CommRing R] [Field K] [Algebra R K] {ι : Type}
    [Finite ι] {x : ι → K} {i : ι} (hx : x i ≠ 0) {ξ : Ideal R} [ξ.IsPrime] {e m : ℕ}
    {z : Fin (e + 1) → K} (hz : ∀ j, z j ∈ Submodule.span R (Set.range x)) {a : R} (ha : a ∉ ξ)
    (h : ∀ w ∈ Submodule.span R (Set.range x) ^ (m + 1),
      a • w ∈ Submodule.span R (Set.range z) * Submodule.span R (Set.range x) ^ m)
    (P : Ideal (chartRing R x i)) [P.IsPrime] [P.LiesOver ξ] :
    Algebra.trdeg (R ⧸ ξ) (chartRing R x i ⧸ P) ≤ e := by
  let L := FractionRing (chartRing R x i ⧸ P)
  let φ : chartRing R x i →ₐ[R] L :=
    (IsScalarTower.toAlgHom R (chartRing R x i ⧸ P) L).comp (Ideal.Quotient.mkₐ R P)
  have ha' : algebraMap R L a ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R (R ⧸ ξ) L]
    intro h0
    rw [← map_zero (algebraMap (R ⧸ ξ) L)] at h0
    exact ha (Ideal.Quotient.eq_zero_iff_mem.1 (FaithfulSMul.algebraMap_injective (R ⧸ ξ) L h0))
  obtain ⟨s, hs, hφ⟩ := exists_mk_le_forall_isAlgebraic hx hz h (κ := R ⧸ ξ) φ ha'
  have hL : Algebra.IsAlgebraic (Algebra.adjoin (R ⧸ ξ) s) L := ⟨fun y => by
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := chartRing R x i ⧸ P) y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [div_eq_mul_inv]
    exact (hφ p).mul (hφ q).inv⟩
  exact (trdeg_le_of_injective (IsScalarTower.toAlgHom (R ⧸ ξ) (chartRing R x i ⧸ P) L)
    (IsFractionRing.injective _ L)).trans
    ((Algebra.IsAlgebraic.trdeg_le_cardinalMk (R ⧸ ξ) s).trans hs)

end StatementNotions.GenusOne
