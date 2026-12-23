/-
Values of the minimal index, and normality of expectations with a finite quasi-basis.
-/
import Canon.VonNeumann.MinimalIndex
import Canon.Lemmas.Subfactor.PimsnerPopaSum
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Expectation
import Canon.Lemmas.VonNeumann.NormalMap
import Canon.Lemmas.VonNeumann.TypeI
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Lemmas on the minimal index

An expectation of all operators of an `n`-dimensional space onto the scalars comes from a state
whose values `p k` on the diagonal projections of an orthonormal basis add up to `1`; a
quasi-basis `b` with `∑ b b⋆ = r` has, in the `(j, k)` entries, square sum at least `1 / p k`, so
`r ≥ ∑ 1 / p k ≥ n²`, with equality for the normalised trace.

A conditional expectation with a finite quasi-basis is normal: if `e` decreases to zero, a weak
limit `L l` of `E (e b l)` has `∑ L l b l⋆ = 0`, hence `L m = E ((∑ L l b l⋆) b m) = 0`.

## Main results

* `Subfactor.IsQuasiBasis.isNormalOn`: expectations with a finite quasi-basis are normal.
* `VonNeumannAlgebra.minimalIndex_self`, `VonNeumannAlgebra.one_le_minimalIndex`.
* `VonNeumannAlgebra.minimalIndex_scalarOperators_allOperators`: the value `n²`.
* `VonNeumannAlgebra.minimalIndex_scalarOperators_allOperators_eq_top`: the value `∞` in infinite
  dimension.
-/

universe u

open Filter Topology
open scoped InnerProductSpace ENNReal NNReal ComplexOrder

noncomputable section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Subfactor

variable {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}

/-- A conditional expectation with a finite quasi-basis is normal. -/
theorem IsQuasiBasis.isNormalOn {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}
    (hb : IsQuasiBasis M E b) (hE : IsExpectation N M E) : IsNormalOn M E := by
  intro s hs hne hdir x hx
  have hxM : x ∈ M := M.mem_of_isLUB hs hne hdir hx
  refine ⟨?_, fun y hy => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    have h := hE.map_nonneg (sub_mem hxM (hs ha)) (sub_nonneg.2 (hx.1 ha))
    rw [hE.map_sub hxM (hs ha)] at h
    exact sub_nonneg.1 h
  have : Nonempty s := hne.to_subtype
  have : IsDirected s (· ≤ ·) := ⟨fun a b => by
    obtain ⟨c, hc, hac, hbc⟩ := hdir a a.2 b b.2
    exact ⟨⟨c, hc⟩, hac, hbc⟩⟩
  set U := Ultrafilter.of (atTop : Filter s) with hU
  obtain ⟨a₀, ha₀⟩ := hne
  have hev : ∀ᶠ a : s in (U : Filter s), a₀ ≤ (a : H →L[ℂ] H) :=
    Ultrafilter.of_le _ (eventually_ge_atTop (⟨a₀, ha₀⟩ : s))
  have hd : ∀ η : H, Tendsto (fun a : s => (x - (a : H →L[ℂ] H)) η) U (𝓝 0) := fun η => by
    have h := (VonNeumannAlgebra.tendsto_apply_of_isLUB ⟨a₀, ha₀⟩ hdir hx η).mono_left
      (Ultrafilter.of_le (atTop : Filter s))
    simpa using (tendsto_const_nhds (x := x η)).sub h
  have hdM : ∀ (a : s) (l : ι), (x - (a : H →L[ℂ] H)) * b l ∈ M :=
    fun a l => mul_mem (sub_mem hxM (hs a.2)) (hb.mem l)
  have hlim : ∀ l, ∃ L ∈ N, ∀ v w : H, Tendsto
      (fun a : s => ⟪v, E ((x - (a : H →L[ℂ] H)) * b l) w⟫_ℂ) U (𝓝 ⟪v, L w⟫_ℂ) := fun l => by
    set C : ℝ := ‖x - a₀‖ * ‖b l‖ + 1 with hC
    have hC0 : 0 < C := by positivity
    let g : s → N.toStarSubalgebra := fun a =>
      ⟨((C⁻¹ : ℝ) : ℂ) • E ((x - (a : H →L[ℂ] H)) * b l),
        smul_mem_vonNeumann N _ (hE.map_mem (hdM a l))⟩
    have hg : ∀ᶠ a in (U : Filter s), ‖(g a : H →L[ℂ] H)‖ ≤ 1 := by
      filter_upwards [hev] with a ha
      show ‖((C⁻¹ : ℝ) : ℂ) • E ((x - (a : H →L[ℂ] H)) * b l)‖ ≤ 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hC0.le),
        inv_mul_le_one₀ hC0]
      refine (hE.norm_map_le (hdM a l)).trans ((norm_mul_le _ _).trans ?_)
      have h := CStarAlgebra.norm_le_norm_of_nonneg_of_le (sub_nonneg.2 (hx.1 a.2))
        (sub_le_sub_left ha x)
      nlinarith [norm_nonneg (b l), mul_le_mul_of_nonneg_right h (norm_nonneg (b l))]
    obtain ⟨z, -, hz⟩ := VonNeumannAlgebra.exists_tendsto_ultrafilter U g hg
    refine ⟨(C : ℂ) • (z : H →L[ℂ] H), smul_mem_vonNeumann N _ z.2, fun v w => ?_⟩
    have h := (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 hz w v).const_mul
      (C : ℂ)
    have hCC : (C : ℂ) * ((C⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hC0.ne', Complex.ofReal_one]
    convert h using 2 with a
    · show _ = (C : ℂ) * ⟪v, (((C⁻¹ : ℝ) : ℂ) • E ((x - (a : H →L[ℂ] H)) * b l)) w⟫_ℂ
      rw [smul_apply, inner_smul_right, ← mul_assoc, hCC, one_mul]
    · show ⟪v, ((C : ℂ) • (z : H →L[ℂ] H)) w⟫_ℂ = (C : ℂ) * ⟪v, (z : H →L[ℂ] H) w⟫_ℂ
      rw [smul_apply, inner_smul_right]
  choose L hLN hL using hlim
  have hL0 : ∑ l, L l * star (b l) = 0 := by
    refine ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun v => ?_
    have h : Tendsto (fun a : s => ⟪v, (x - (a : H →L[ℂ] H)) w⟫_ℂ) U
        (𝓝 ⟪v, (∑ l, L l * star (b l)) w⟫_ℂ) := by
      simp only [sum_apply, mul_apply_eq_comp, inner_sum]
      refine (tendsto_finsetSum _ fun l _ => hL l v (star (b l) w)).congr fun a => ?_
      have hexp := hb.expansion_right hE (sub_mem hxM (hs a.2))
      conv_rhs => rw [← hexp, sum_apply, inner_sum]
      rfl
    rw [zero_apply, inner_zero_right]
    exact tendsto_nhds_unique h (by simpa using (tendsto_const_nhds (x := v)).inner (hd w))
  have hLm : ∀ m, L m = 0 := fun m => by
    have hbb : ∀ l, star (b l) * b m ∈ M := fun l => mul_mem (star_mem (hb.mem l)) (hb.mem m)
    have h1 : L m = ∑ l, L l * E (star (b l) * b m) := by
      refine ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun v => ?_
      simp only [sum_apply, mul_apply_eq_comp, inner_sum]
      refine tendsto_nhds_unique (hL m v w) ?_
      refine (tendsto_finsetSum _ fun l _ => hL l v (E (star (b l) * b m) w)).congr fun a => ?_
      have hexp : (∑ l, E ((x - (a : H →L[ℂ] H)) * b l) * E (star (b l) * b m)) =
          E ((x - (a : H →L[ℂ] H)) * b m) := by
        conv_rhs => rw [← hb.expansion_right hE (sub_mem hxM (hs a.2)), Finset.sum_mul]
        rw [hE.map_sum _ fun l _ => mul_mem (mul_mem (hE.le (hE.map_mem (hdM a l)))
          (star_mem (hb.mem l))) (hb.mem m)]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_assoc, hE.map_mul_left (hE.map_mem (hdM a l)) (hbb l)]
      conv_rhs => rw [← hexp, sum_apply, inner_sum]
      rfl
    rw [h1, show ∑ l, L l * E (star (b l) * b m) = E ((∑ l, L l * star (b l)) * b m) from ?_,
      hL0, zero_mul, hE.map_zero]
    rw [Finset.sum_mul, hE.map_sum _ fun l _ =>
      mul_mem (mul_mem (hE.le (hLN l)) (star_mem (hb.mem l))) (hb.mem m)]
    exact Finset.sum_congr rfl fun l _ => by
      rw [mul_assoc (L l), hE.map_mul_left (hLN l) (hbb l)]
  have hconv : ∀ v : H, Tendsto (fun a : s => ⟪v, E (x - (a : H →L[ℂ] H)) v⟫_ℂ) U (𝓝 0) := by
    intro v
    have h : Tendsto (fun a : s =>
        ∑ l, ⟪v, E ((x - (a : H →L[ℂ] H)) * b l) (E (star (b l)) v)⟫_ℂ) U (𝓝 0) := by
      simpa [hLm] using tendsto_finsetSum (Finset.univ : Finset ι)
        (fun l _ => hL l v (E (star (b l)) v))
    refine h.congr fun a => ?_
    conv_rhs => rw [← hb.expansion_right hE (sub_mem hxM (hs a.2))]
    rw [hE.map_sum _ fun l _ => mul_mem (hE.le (hE.map_mem (hdM a l))) (star_mem (hb.mem l)),
      sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hE.map_mul_left (hE.map_mem (hdM a l)) (star_mem (hb.mem l))]
    rfl
  rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_iff_complex]
  intro v
  have h0 : 0 ≤ ⟪(y - E x) v, v⟫_ℂ := by
    have hlim' : Tendsto (fun a : s => ⟪(y - E (a : H →L[ℂ] H)) v, v⟫_ℂ) U
        (𝓝 ⟪(y - E x) v, v⟫_ℂ) := by
      have h := ((Complex.continuous_conj.tendsto _).comp (hconv v)).const_add
        ⟪(y - E x) v, v⟫_ℂ
      simp only [map_zero, add_zero, Function.comp_def, inner_conj_symm] at h
      refine h.congr fun a => ?_
      rw [hE.map_sub hxM (hs a.2), ← inner_add_left, ← add_apply]
      congr 2
      abel
    refine ge_of_tendsto hlim' (Eventually.of_forall fun a => ?_)
    exact ((ContinuousLinearMap.nonneg_iff_isPositive _).1
      (sub_nonneg.2 (hy ⟨a, a.2, rfl⟩))).inner_nonneg_left v
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp h0
  exact ⟨Complex.ext (by simp) (by simpa using him), hre⟩

/-- A finite Kosaki index makes an expectation normal. -/
theorem isNormalOn_of_kosakiIndex_ne_top (hE : IsExpectation N M E)
    (h : kosakiIndex N M E ≠ ⊤) : IsNormalOn M E := by
  have hd : Nontrivial H ∧ N.IsFactorB ∧ M.IsFactorB ∧ IsExpectation N M E := by
    by_contra hd
    exact h (iInf_neg hd)
  have := hd.1
  rw [kosakiIndex_eq_quasiBasisIndex hd.2.1 hd.2.2.1 hE] at h
  obtain ⟨n, b, r, hb, -⟩ := exists_basis_of_quasiBasisIndex_ne_top h
  exact hb.isNormalOn hE

end Subfactor

namespace VonNeumannAlgebra

open Subfactor

/-- The scalars form a factor. -/
theorem isFactorB_scalarOperators : (scalarOperators H).IsFactorB :=
  fun _ hz _ => mem_scalarOperators.1 hz

/-- The minimal index is at least one. -/
theorem one_le_minimalIndex [Nontrivial H] (N M : VonNeumannAlgebra H) :
    1 ≤ minimalIndex N M := by
  refine le_iInf₂ fun E hE => ?_
  refine le_iInf fun h => ?_
  exact one_le_quasiBasisIndex h.2.2.2

/-- A factor has index one in itself. -/
theorem minimalIndex_self [Nontrivial H] {M : VonNeumannAlgebra H} (hM : M.IsFactorB) :
    minimalIndex M M = 1 := by
  refine le_antisymm ?_ (one_le_minimalIndex M M)
  have hE : IsExpectation M M id := ⟨le_rfl, fun _ hx => hx, fun _ _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ h => h, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  refine (iInf₂_le id ⟨hE, fun s _ _ _ x hx => by rwa [Set.image_id]⟩).trans ?_
  rw [kosakiIndex_eq_quasiBasisIndex hM hM hE, (quasiBasisIndex_eq_one_iff hE).2 rfl]

/-- Off the inclusions there is no expectation. -/
theorem minimalIndex_eq_top_of_not_le {N M : VonNeumannAlgebra H} (h : ¬ N ≤ M) :
    minimalIndex N M = ⊤ :=
  iInf₂_eq_top.2 fun _ hE => absurd hE.1.1 h

/-- Outside the factors the value is infinite. -/
theorem minimalIndex_eq_top_of_not_isFactor {N M : VonNeumannAlgebra H}
    (h : ¬ (N.IsFactorB ∧ M.IsFactorB)) : minimalIndex N M = ⊤ :=
  iInf₂_eq_top.2 fun _ _ => kosakiIndex_eq_top_of_not_isFactor h

/-- A quasi-basis of an expectation of all operators of an `n`-dimensional space onto the scalars
has `∑ b b⋆` at least `n²`. -/
theorem sq_card_le_of_isQuasiBasis {κ : Type*} [Fintype κ] [Nonempty κ]
    (e : OrthonormalBasis κ ℂ H) {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hE : IsExpectation (scalarOperators H) (allOperators H) E) {ι : Type*} [Fintype ι]
    {b : ι → H →L[ℂ] H} (hb : IsQuasiBasis (allOperators H) E b) {r : ℝ}
    (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H)) :
    (Fintype.card κ : ℝ) ^ 2 ≤ r := by
  classical
  have hphi : ∀ x, ∃ c : ℂ, E x = c • 1 := fun x =>
    mem_scalarOperators.1 (hE.map_mem (mem_allOperators x))
  choose φ hφ using hphi
  obtain ⟨j⟩ := (inferInstance : Nonempty κ)
  have hinj : ∀ {c d : ℂ}, c • (1 : H →L[ℂ] H) = d • 1 → c = d := fun {c d} h => by
    have h1 := congrArg (fun A : H →L[ℂ] H => ⟪e j, A (e j)⟫_ℂ) h
    simpa [inner_smul_right] using h1
  have hsum : ∀ x, ∑ i, φ (star (b i) * x) • b i = x := fun x => by
    conv_rhs => rw [← hb.expansion (mem_allOperators x)]
    exact Finset.sum_congr rfl fun i _ => by rw [hφ, mul_smul_comm, mul_one]
  have hparseval : ∀ x, φ (star x * x) = ∑ i, φ (star (b i) * x) * star (φ (star (b i) * x)) := by
    intro x
    refine hinj ?_
    rw [← hφ]
    conv_lhs => arg 1; arg 2; rw [← hsum x]
    rw [Finset.mul_sum, hE.map_sum _ fun i _ => mem_allOperators _, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, hE.map_smul _ (mem_allOperators _),
      show star x * b i = star (star (b i) * x) by rw [star_mul, star_star],
      hE.map_star (mem_allOperators _), hφ, star_smul, star_one, smul_smul]
  let U : κ → κ → (H →L[ℂ] H) := fun j k => InnerProductSpace.rankOne ℂ (e j) (e k)
  let p : κ → ℝ := fun k => ∑ i, ‖φ (star (b i) * U j k)‖ ^ 2
  have hp' : ∀ j k, star (U j k) * U j k = U k k := fun j k => by
    rw [ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne,
      ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne,
      inner_self_eq_norm_sq_to_K, e.orthonormal.1 j]
    simp [U]
  have hp : ∀ k, (p k : ℂ) = φ (U k k) := fun k => by
    rw [← hp' j k, hparseval, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hpeq : ∀ j' k, ∑ i, ‖φ (star (b i) * U j' k)‖ ^ 2 = p k := fun j' k => by
    have h1 : ((∑ i, ‖φ (star (b i) * U j' k)‖ ^ 2 : ℝ) : ℂ) = (p k : ℂ) := by
      rw [hp, ← hp' j' k, hparseval, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    exact_mod_cast h1
  have hp1 : ∑ k, p k = 1 := by
    have h1 : ((∑ k, p k : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum]
      refine hinj ?_
      rw [Finset.sum_smul, one_smul]
      simp_rw [hp, ← hφ]
      rw [← hE.map_sum _ fun k _ => mem_allOperators _, e.sum_rankOne_eq_id, ← hE.map_one]
      rfl
    exact_mod_cast h1
  let A : κ → ℝ := fun k => ∑ i, ‖⟪e j, b i (e k)⟫_ℂ‖ ^ 2
  have hA : ∀ k, 1 ≤ p k * A k := fun k => by
    have h1 : (∑ i, φ (star (b i) * U j k) * ⟪e j, b i (e k)⟫_ℂ) = 1 := by
      have h := congrArg (fun T : H →L[ℂ] H => ⟪e j, T (e k)⟫_ℂ) (hsum (U j k))
      simp only [sum_apply, smul_apply, inner_sum, inner_smul_right] at h
      rw [h]
      simp [U]
    calc (1 : ℝ) = ‖∑ i, φ (star (b i) * U j k) * ⟪e j, b i (e k)⟫_ℂ‖ ^ 2 := by simp [h1]
      _ ≤ (∑ i, ‖φ (star (b i) * U j k)‖ * ‖⟪e j, b i (e k)⟫_ℂ‖) ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq ?_)) 2
          simp
      _ ≤ _ := by
          refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
          rw [hpeq]
  have hp0 : ∀ k, 0 < p k := fun k => by
    have h0 : 0 ≤ p k := Finset.sum_nonneg fun i _ => by positivity
    rcases h0.lt_or_eq with h | h
    · exact h
    · have := hA k
      rw [← h, zero_mul] at this
      linarith
  have hAr : ∑ k, A k = r := by
    have h := congrArg (fun T : H →L[ℂ] H => ⟪e j, T (e j)⟫_ℂ) hr
    simp only [sum_apply, mul_apply_eq_comp, inner_sum, smul_apply, one_apply_eq_self,
      inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 j] at h
    have h2 : ∀ i, ⟪e j, b i (star (b i) (e j))⟫_ℂ =
        ((∑ k, ‖⟪e j, b i (e k)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun i => by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        inner_self_eq_norm_sq_to_K]
      refine (Complex.ofReal_pow _ _).symm.trans (congrArg _ ?_)
      show ‖star (b i) (e j)‖ ^ 2 = _
      rw [← e.sum_sq_norm_inner_right (star (b i) (e j))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        norm_inner_symm]
    simp only [h2] at h
    have h3 : ∑ k, ((A k : ℝ) : ℂ) = r := by
      simp only [A]
      push_cast
      rw [Finset.sum_comm]
      simpa using h
    exact_mod_cast h3
  have hdiv : (Fintype.card κ : ℝ) ^ 2 ≤ ∑ k, 1 / p k := by
    have h := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun _ : κ => (1 : ℝ)) (g := p)
      fun k _ => hp0 k
    simpa [hp1] using h
  refine hdiv.trans (hAr ▸ Finset.sum_le_sum fun k _ => ?_)
  rw [div_le_iff₀' (hp0 k)]
  exact hA k

/-- All operators of an `n`-dimensional space have minimal index `n²` over the scalars. -/
theorem minimalIndex_scalarOperators_allOperators {κ : Type*} [Fintype κ] [Nonempty κ]
    (e : OrthonormalBasis κ ℂ H) :
    minimalIndex (scalarOperators H) (allOperators H) = (Fintype.card κ : ℝ≥0∞) ^ 2 := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty κ)
  have : Nontrivial H := ⟨⟨e i₀, 0, e.orthonormal.ne_zero i₀⟩⟩
  set n : ℝ := (Fintype.card κ : ℝ) with hn
  have hn0 : 0 < n := by
    rw [hn]
    exact_mod_cast Fintype.card_pos
  refine le_antisymm ?_ (le_iInf₂ fun E hE => ?_)
  · set w : κ → ℝ := fun _ => n⁻¹ with hw
    have hw0 : ∀ k, 0 < w k := fun _ => inv_pos.2 hn0
    have hw1 : ∑ k, w k = 1 := by
      simp [hw, hn]
    set φ := weightedFunctional w e with hφ
    have hE : IsExpectation (scalarOperators H) (allOperators H) (scalarExpectation φ) :=
      isExpectation_scalarExpectation_weightedFunctional (fun k => (hw0 k).le) hw1 e
    have hnormal : IsNormalOn (allOperators H) (scalarExpectation φ) := fun s _ hne hdir x hx =>
      isLUB_scalarExpectation_weightedFunctional (fun k => (hw0 k).le) e hne hdir hx
    refine (iInf₂_le _ ⟨hE, hnormal⟩).trans ?_
    rw [kosakiIndex_eq_quasiBasisIndex isFactorB_scalarOperators isFactor_allOperators hE]
    have hb := isQuasiBasis_scaledUnit hw0 e
    have hr := sum_scaledUnit_mul_star hw0 e
    rw [show (∑ k, (w k)⁻¹ : ℝ) = (((Fintype.card κ : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) by
      simp [hw, hn, sq]] at hr
    rw [quasiBasisIndex_eq hE hb hr]
    simp
  · refine le_iInf fun h => ?_
    by_cases htop : quasiBasisIndex (allOperators H) E = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨m, b, r, hb, hr⟩ := exists_basis_of_quasiBasisIndex_ne_top htop
      rw [quasiBasisIndex_eq hE.1 hb hr,
        show (Fintype.card κ : ℝ≥0∞) ^ 2 = (((Fintype.card κ : ℝ≥0) ^ 2 : ℝ≥0) : ℝ≥0∞) by simp,
        ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
      push_cast
      exact sq_card_le_of_isQuasiBasis e hE.1 hb hr

/-- In infinite dimension the scalars have infinite index in all operators. -/
theorem minimalIndex_scalarOperators_allOperators_eq_top (hH : ¬ FiniteDimensional ℂ H) :
    minimalIndex (scalarOperators H) (allOperators H) = ⊤ := by
  refine iInf₂_eq_top.2 fun E hE => ?_
  refine iInf_eq_top.2 fun h => ?_
  by_contra htop
  obtain ⟨m, b, r, hb, -⟩ := exists_basis_of_quasiBasisIndex_ne_top htop
  choose c hc using fun x => mem_scalarOperators.1 (hE.1.map_mem (mem_allOperators x))
  refine hH (finiteDimensional_of_forall_eq_sum b (fun i x => c (star (b i) * x)) fun x => ?_)
  conv_rhs => rw [← hb.expansion (mem_allOperators x)]
  exact Finset.sum_congr rfl fun i _ => by rw [hc, mul_smul_comm, mul_one]

end VonNeumannAlgebra

end
