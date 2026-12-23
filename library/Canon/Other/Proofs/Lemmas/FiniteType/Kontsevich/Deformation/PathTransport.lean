import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.Slab
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.Configuration
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Transport along paths of configurations

A path of configurations of distinct points of the plane carries the value at its start of a
solution of the KZ equation along it to the value at its end by one factor, its transport.
Transports compose, do not depend on the parameter, and commute round a square of configurations;
along a path of real configurations they are given by a joint solution.

## Main definitions

* `Canon.Kontsevich.pathForm`: the KZ form pulled back to the parameter of a path.
* `Canon.Kontsevich.IsPathTransport`: the transport along a path.
* `Canon.Kontsevich.IsDistinctPath`: the points move twice differentiably and stay distinct.

## Main results

* `exists_isPathTransport`, `IsPathTransport.unique`: transports exist and are unique.
* `IsPathTransport.trans`, `IsPathTransport.comp`: composition and change of parameter.
* `IsPathTransport.square`: transports round a square of configurations commute.
* `IsPathTransport.homotopic`: homotopic paths with the same ends have the same transport.
* `IsPathTransport.straight`: paths joined by segments, with ends moved inside sets of real
  configurations.
* `relabel_jointSolution`: joint solutions of renamed families.
* `IsPathTransport.apply_jointSolution`: transport between real configurations.
-/

noncomputable section

open Set Filter Topology

namespace Canon.Kontsevich

open NilpotentODE

variable {N : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {T : Fin N → Fin N → 𝔸} {S : Finset (Fin N)} {z : Fin N → ℝ → ℂ} {p q r : ℝ} {W W' : 𝔸}

/-- The KZ form on the velocity of a path of configurations. -/
def pathForm (T : Fin N → Fin N → 𝔸) (S : Finset (Fin N)) (z : Fin N → ℝ → ℂ) (t : ℝ) : 𝔸 :=
  kzForm T S (fun a => z a t) fun a => deriv (z a) t

/-- `W` is the transport of the KZ equation along the path from `p` to `q`: the value at `q` of
the solution that is one at `p`. -/
def IsPathTransport (T : Fin N → Fin N → 𝔸) (S : Finset (Fin N)) (z : Fin N → ℝ → ℂ) (p q : ℝ)
    (W : 𝔸) : Prop :=
  ∃ Y, IsSolutionOn (pathForm T S z) Y (Icc p q) ∧ Y p = 1 ∧ Y q = W

/-- The points indexed by `S` move twice differentiably near `[p, q]` and stay distinct on it. -/
def IsDistinctPath (S : Finset (Fin N)) (z : Fin N → ℝ → ℂ) (p q : ℝ) : Prop :=
  ∀ t ∈ Icc p q, (∀ a ∈ S, ContDiffAt ℝ 2 (z a) t) ∧ InjOn (fun a => z a t) S

/-- A distinct path is distinct on a smaller interval. -/
theorem IsDistinctPath.mono (h : IsDistinctPath S z p q) {p' q' : ℝ}
    (hs : Icc p' q' ⊆ Icc p q) : IsDistinctPath S z p' q' :=
  fun t ht => h t (hs ht)

/-- Where the points are twice differentiable and distinct, they are so nearby. -/
theorem eventually_distinct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : Fin N → E → ℂ} {x : E} (h : ∀ a ∈ S, ContDiffAt ℝ 2 (w a) x)
    (hi : InjOn (fun a => w a x) S) :
    ∀ᶠ y in 𝓝 x, (∀ a ∈ S, ContDiffAt ℝ 2 (w a) y) ∧ InjOn (fun a => w a y) S := by
  have h₁ : ∀ᶠ y in 𝓝 x, ∀ a ∈ S, ContDiffAt ℝ 2 (w a) y :=
    (Filter.eventually_all_finset S).2 fun a ha => (h a ha).eventually (by simp)
  have h₂ : ∀ᶠ y in 𝓝 x, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → w a y ≠ w b y :=
    (Filter.eventually_all_finset S).2 fun a ha => (Filter.eventually_all_finset S).2 fun b hb => by
      rcases eq_or_ne a b with hab | hab
      · exact Eventually.of_forall fun y hne => absurd hab hne
      · exact (((h a ha).continuousAt.sub (h b hb).continuousAt).eventually_ne
          (sub_ne_zero.2 fun e => hab (hi ha hb e))).mono fun y hy _ => sub_ne_zero.1 hy
  exact (h₁.and h₂).mono fun y hy =>
    ⟨hy.1, fun a ha b hb e => by_contra fun hab => hy.2 a ha b hb hab e⟩

/-- The form at a distinct configuration is continuous along the path. -/
theorem continuousAt_pathForm (hT : IsInfinitesimalBraidFamily T) {t : ℝ}
    (h : ∀ a ∈ S, ContDiffAt ℝ 2 (z a) t) (hi : InjOn (fun a => z a t) S) :
    ContinuousAt (pathForm T S z) t := by
  have e : pathForm T S z = fun u => (1 / 2 : ℂ) • ∑ a ∈ S, ∑ b ∈ S,
      ((deriv (z a) u - deriv (z b) u) / (z a u - z b u)) • T a b :=
    funext fun u => kzForm_eq_half hT _ _
  have hd : ∀ a ∈ S, ContinuousAt (deriv (z a)) t := fun a ha =>
    ((h a ha).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const
  rw [e]
  refine ContinuousAt.const_smul (tendsto_finsetSum _ fun a ha => tendsto_finsetSum _ fun b hb =>
      ?_) _
  rcases eq_or_ne a b with rfl | hab
  · simp only [sub_self, zero_div, zero_smul]
    exact tendsto_const_nhds
  · exact (((hd a ha).sub (hd b hb)).div ((h a ha).continuousAt.sub (h b hb).continuousAt)
      (sub_ne_zero.2 fun e => hab (hi ha hb e))).smul continuousAt_const

/-- An open interval round a compact interval on which a property still holds. -/
theorem exists_Ioo_of_forall_eventually {P : ℝ → Prop} (h : ∀ t ∈ Icc p q, ∀ᶠ u in 𝓝 t, P u) :
    ∃ d > 0, ∀ u ∈ Ioo (p - d) (q + d), P u := by
  rcases lt_or_ge q p with hpq | hpq
  · exact ⟨(p - q) / 2, by linarith, fun u hu => absurd hu.2 (by linarith [hu.1])⟩
  obtain ⟨d, hd, hsub⟩ := isCompact_Icc.exists_thickening_subset_open
    (isOpen_setOfPred_eventually_nhds (p := P)) h
  refine ⟨d, hd, fun u hu => (show ∀ᶠ y in 𝓝 u, P y from hsub ?_).self_of_nhds⟩
  refine Metric.mem_thickening_iff.2 ⟨max p (min q u),
    ⟨le_max_left _ _, max_le hpq (min_le_left _ _)⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  rcases le_total u p with h₁ | h₁
  · rw [min_eq_right (h₁.trans hpq), max_eq_left h₁]; exact ⟨by linarith [hu.1], by linarith⟩
  rcases le_total u q with h₂ | h₂
  · rw [min_eq_right h₂, max_eq_right h₁]; exact ⟨by linarith, by linarith⟩
  · rw [min_eq_left h₂, max_eq_right hpq]; exact ⟨by linarith, by linarith [hu.2]⟩

variable {I : Submodule ℂ 𝔸} {k : ℕ}

/-- The transport carries the value of every solution. -/
theorem IsPathTransport.apply (h : IsPathTransport T S z p q W) (hI : I ^ k = ⊥)
    (hmem : ∀ a b, T a b ∈ I) (hpq : p ≤ q) {Y : ℝ → 𝔸}
    (hY : IsSolutionOn (pathForm T S z) Y (Icc p q)) : Y q = W * Y p := by
  obtain ⟨Z, hZ, hp, hq⟩ := h
  rcases hpq.eq_or_lt with rfl | hlt
  · rw [← hq, hp, one_mul]
  have hd : IsSolutionOn (pathForm T S z) (fun t => Y t - Z t * Y p) (Icc p q) :=
    hY.sub (hZ.mul_const _)
  have h0 : Tendsto (fun t => Y t - Z t * Y p) (𝓝[Ioo p q] p) (𝓝 0) := by
    have := (hd p (left_mem_Icc.2 hpq)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioo p q))
    simpa [hp] using this
  have : (𝓝[Ioo p q] p).NeBot := left_nhdsWithin_Ioo_neBot hlt
  have hz := IsSolutionOn.eq_zero hI (fun t ht => hd t (Ioo_subset_Icc_self ht))
    (fun t _ => kzForm_mem hmem _ _) isOpen_Ioo isPreconnected_Ioo self_mem_nhdsWithin h0
  have : (𝓝[Ioo p q] q).NeBot := right_nhdsWithin_Ioo_neBot hlt
  have hq' := tendsto_nhds_unique ((hd q (right_mem_Icc.2 hpq)).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioo p q)))
    (tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun t ht => (hz t ht).symm))
  simpa [hq, sub_eq_zero] using hq'

/-- A path has at most one transport. -/
theorem IsPathTransport.unique (h : IsPathTransport T S z p q W)
    (h' : IsPathTransport T S z p q W') (hI : I ^ k = ⊥) (hmem : ∀ a b, T a b ∈ I)
    (hpq : p ≤ q) : W' = W := by
  obtain ⟨Y, hY, hp, hq⟩ := h'
  simpa [hp, hq] using h.apply hI hmem hpq hY

/-- A path that does not leave `p` has transport one. -/
theorem IsPathTransport.refl_iff (h : IsPathTransport T S z p p W) : W = 1 := by
  obtain ⟨Y, -, hp, hq⟩ := h
  rw [← hq, hp]

/-- Differentiable paths with the same points on `[p, q]` have the same transport. -/
theorem IsPathTransport.congr {z' : Fin N → ℝ → ℂ} (h : IsPathTransport T S z p q W)
    (hpq : p < q) (hd : ∀ t ∈ Icc p q, ∀ a ∈ S, DifferentiableAt ℝ (z a) t ∧
      DifferentiableAt ℝ (z' a) t) (he : ∀ t ∈ Icc p q, ∀ a, z' a t = z a t) :
    IsPathTransport T S z' p q W := by
  obtain ⟨Y, hY, hp, hq⟩ := h
  refine ⟨Y, fun t ht => ?_, hp, hq⟩
  have e : pathForm T S z' t = pathForm T S z t := by
    simp only [pathForm, kzForm, funext (he t ht)]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨h₁, h₂⟩ := hd t ht a ha
    rw [← h₁.derivWithin (uniqueDiffOn_Icc hpq t ht), ← h₂.derivWithin (uniqueDiffOn_Icc hpq t ht),
      derivWithin_congr (fun u hu => he u hu a) (he t ht a)]
  rw [e]
  exact hY t ht

variable [CompleteSpace 𝔸]

/-- Along a distinct path there is a solution on an interval round it with value one at a given
point. -/
theorem exists_pathSolution (hI : I ^ k = ⊥) (hT : IsInfinitesimalBraidFamily T)
    (hmem : ∀ a b, T a b ∈ I) (hz : IsDistinctPath S z p q) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc p q) :
    ∃ d > 0, ∃ Y, IsSolutionOn (pathForm T S z) Y (Ioo (p - d) (q + d)) ∧ Y t₀ = 1 := by
  obtain ⟨d, hd, hd'⟩ := exists_Ioo_of_forall_eventually
    fun t ht => eventually_distinct (hz t ht).1 (hz t ht).2
  exact ⟨d, hd, exists_solution_eq_one hI
    (fun t ht => (continuousAt_pathForm hT (hd' t ht).1 (hd' t ht).2).continuousWithinAt)
    (fun t _ => kzForm_mem hmem _ _) ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩⟩

/-- Distinct paths have transports. -/
theorem exists_isPathTransport (hI : I ^ k = ⊥) (hT : IsInfinitesimalBraidFamily T)
    (hmem : ∀ a b, T a b ∈ I) (hz : IsDistinctPath S z p q) (hpq : p ≤ q) :
    ∃ W, IsPathTransport T S z p q W := by
  obtain ⟨d, hd, Y, hY, hp⟩ := exists_pathSolution hI hT hmem hz (left_mem_Icc.2 hpq)
  exact ⟨Y q, Y, fun t ht => hY t ⟨by linarith [ht.1], by linarith [ht.2]⟩, hp, rfl⟩

/-- Transports compose. -/
theorem IsPathTransport.trans (h : IsPathTransport T S z p q W)
    (h' : IsPathTransport T S z q r W') (hI : I ^ k = ⊥) (hT : IsInfinitesimalBraidFamily T)
    (hmem : ∀ a b, T a b ∈ I) (hz : IsDistinctPath S z p r) (hpq : p ≤ q) (hqr : q ≤ r) :
    IsPathTransport T S z p r (W' * W) := by
  obtain ⟨d, hd, Y, hY, hp⟩ := exists_pathSolution hI hT hmem hz (left_mem_Icc.2 (hpq.trans hqr))
  have hs : ∀ {a b : ℝ}, p ≤ a → b ≤ r → IsSolutionOn (pathForm T S z) Y (Icc a b) :=
    fun ha hb t ht => hY t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨Y, hs le_rfl le_rfl, hp, ?_⟩
  rw [h'.apply hI hmem hqr (hs hpq le_rfl), h.apply hI hmem hpq (hs le_rfl hqr), hp, mul_one]

omit [CompleteSpace 𝔸] in
/-- The form along a path run with another parameter. -/
theorem pathForm_comp {φ : ℝ → ℝ} {φ' t : ℝ} (hφ : HasDerivAt φ φ' t)
    (hd : ∀ a ∈ S, DifferentiableAt ℝ (z a) (φ t)) :
    pathForm T S (fun a u => z a (φ u)) t = φ' • pathForm T S z (φ t) := by
  simp only [pathForm, kzForm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h : HasDerivAt (fun u => z a (φ u)) (φ' • deriv (z a) (φ t)) t :=
    (hd a ha).hasDerivAt.scomp t hφ
  rw [h.deriv, smul_assoc]

/-- Another parameter gives the same transport. -/
theorem IsPathTransport.comp (h : IsPathTransport T S z p q W) (hI : I ^ k = ⊥)
    (hT : IsInfinitesimalBraidFamily T) (hmem : ∀ a b, T a b ∈ I) (hz : IsDistinctPath S z p q)
    {φ φ' : ℝ → ℝ} {p' q' : ℝ} (hpq : p ≤ q) (hφ : ∀ t ∈ Icc p' q', HasDerivAt φ (φ' t) t)
    (hmaps : MapsTo φ (Icc p' q') (Icc p q)) (hp : φ p' = p) (hq : φ q' = q) :
    IsPathTransport T S (fun a u => z a (φ u)) p' q' W := by
  obtain ⟨d, hd, Y, hY, hY0⟩ := exists_pathSolution hI hT hmem hz (left_mem_Icc.2 hpq)
  have hs : IsSolutionOn (pathForm T S z) Y (Icc p q) :=
    fun t ht => hY t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun u => Y (φ u), fun t ht => ?_, by simp only [hp, hY0],
    by simp only [hq, h.apply hI hmem hpq hs, hY0, mul_one]⟩
  have := (hs.comp hmaps hφ) t ht
  rwa [pathForm_comp (hφ t ht) fun a ha =>
    ((hz _ (hmaps ht)).1 a ha).differentiableAt (by simp)]

omit [CompleteSpace 𝔸] in
/-- The pull-back of the form to a square along its two directions is the form of its lines. -/
theorem pullForm_eq_pathForm {w : Fin N → ℝ × ℝ → ℂ} {u t : ℝ}
    (hd : ∀ a ∈ S, DifferentiableAt ℝ (w a) (u, t)) :
    pullForm T S w (1, 0) (u, t) = pathForm T S (fun a x => w a (x, t)) u ∧
      pullForm T S w (0, 1) (u, t) = pathForm T S (fun a x => w a (u, x)) t := by
  simp only [pullForm, pathForm, kzForm]
  constructor <;> refine Finset.sum_congr rfl fun a ha => ?_
  · have h : HasDerivAt (fun x => w a (x, t)) (fderiv ℝ (w a) (u, t) (1, 0)) u :=
      (hd a ha).hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id' u).prodMk (hasDerivAt_const u t))
    rw [h.deriv]
  · have h : HasDerivAt (fun x => w a (u, x)) (fderiv ℝ (w a) (u, t) (0, 1)) t :=
      (hd a ha).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t u).prodMk (hasDerivAt_id' t))
    rw [h.deriv]

/-- Round a square of configurations the two transports agree. -/
theorem IsPathTransport.square (hI : I ^ k = ⊥) (hT : IsInfinitesimalBraidFamily T)
    (hmem : ∀ a b, T a b ∈ I) {w : Fin N → ℝ × ℝ → ℂ} {u₀ u₁ : ℝ} (hu : u₀ ≤ u₁) (hpq : p ≤ q)
    (hw : ∀ x ∈ Icc u₀ u₁ ×ˢ Icc p q, (∀ a ∈ S, ContDiffAt ℝ 2 (w a) x) ∧
      InjOn (fun a => w a x) S) {W₀ W₁ A B : 𝔸}
    (h₀ : IsPathTransport T S (fun a t => w a (u₀, t)) p q W₀)
    (h₁ : IsPathTransport T S (fun a t => w a (u₁, t)) p q W₁)
    (hA : IsPathTransport T S (fun a u => w a (u, p)) u₀ u₁ A)
    (hB : IsPathTransport T S (fun a u => w a (u, q)) u₀ u₁ B) : W₁ * A = B * W₀ := by
  obtain ⟨d, hd, hsub⟩ := (isCompact_Icc.prod isCompact_Icc).exists_thickening_subset_open
    (isOpen_setOfPred_eventually_nhds
      (p := fun x : ℝ × ℝ => (∀ a ∈ S, ContDiffAt ℝ 2 (w a) x) ∧ InjOn (fun a => w a x) S))
    (fun x hx => eventually_distinct (hw x hx).1 (hw x hx).2)
  have hclamp : ∀ {a b u : ℝ}, a ≤ b → u ∈ Ioo (a - d) (b + d) →
      ∃ v ∈ Icc a b, dist u v < d := by
    intro a b u hab hu'
    rcases le_total u a with h | h
    · exact ⟨a, left_mem_Icc.2 hab, by rw [Real.dist_eq, abs_lt]; exact
        ⟨by linarith [hu'.1], by linarith⟩⟩
    rcases le_total u b with h' | h'
    · exact ⟨u, ⟨h, h'⟩, by simpa using hd⟩
    · exact ⟨b, right_mem_Icc.2 hab, by rw [Real.dist_eq, abs_lt]; exact
        ⟨by linarith, by linarith [hu'.2]⟩⟩
  have hR : ∀ x ∈ Ioo (u₀ - d) (u₁ + d) ×ˢ Ioo (p - d) (q + d),
      (∀ a ∈ S, ContDiffAt ℝ 2 (w a) x) ∧ InjOn (fun a => w a x) S := by
    intro x hx
    obtain ⟨v₁, hv₁, e₁⟩ := hclamp hu hx.1
    obtain ⟨v₂, hv₂, e₂⟩ := hclamp hpq hx.2
    exact (show ∀ᶠ y in 𝓝 x, (∀ a ∈ S, ContDiffAt ℝ 2 (w a) y) ∧ InjOn (fun a => w a y) S from
      hsub (Metric.mem_thickening_iff.2 ⟨(v₁, v₂), ⟨hv₁, hv₂⟩, max_lt e₁ e₂⟩)).self_of_nhds
  obtain ⟨V, hV⟩ := exists_slab_transport hI hT hmem (S := S) (w := w)
    (show p ∈ Ioo (p - d) (q + d) from ⟨by linarith, by linarith⟩)
    (show q ∈ Ioo (p - d) (q + d) from ⟨by linarith, by linarith⟩)
    (fun a ha x hx => ((hR x hx).1 a ha).contDiffWithinAt) fun x hx => (hR x hx).2
  have hR' : ∀ {u t : ℝ}, u ∈ Icc u₀ u₁ → t ∈ Icc p q → ∀ a ∈ S, DifferentiableAt ℝ (w a) (u, t) :=
    fun hu' ht a ha => ((hw _ ⟨hu', ht⟩).1 a ha).differentiableAt (by simp)
  have hline : ∀ u ∈ Icc u₀ u₁, ∀ W, IsPathTransport T S (fun a t => w a (u, t)) p q W →
      V u = W := by
    intro u hu' W hW
    have hu'' : u ∈ Ioo (u₀ - d) (u₁ + d) := ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    have hcont : ContinuousOn (fun t => pullForm T S w (0, 1) (u, t)) (Ioo (p - d) (q + d)) :=
      fun t ht => by
        obtain ⟨D, hD, -⟩ := hasFDerivAt_pullForm hT (hR (u, t) ⟨hu'', ht⟩).1
          (hR (u, t) ⟨hu'', ht⟩).2 ((0, 1) : ℝ × ℝ)
        exact (hD.continuousAt.comp (f := fun t : ℝ => (u, t))
          (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    obtain ⟨Y, hY, hYp⟩ := exists_solution_eq_one hI hcont (fun t _ => kzForm_mem hmem _ _)
      (show p ∈ Ioo (p - d) (q + d) from ⟨by linarith, by linarith⟩)
    have hYI : IsSolutionOn (pathForm T S fun a t => w a (u, t)) Y (Icc p q) := fun t ht => by
      rw [← (pullForm_eq_pathForm (hR' hu' ht)).2]
      exact hY t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have := hW.apply hI hmem hpq hYI
    rw [(hV u hu'').2 Y hY, hYp, mul_one, mul_one] at this
    exact this
  obtain ⟨YA, hYA, hA0, hA1⟩ := hA
  have hsol : IsSolutionOn (pathForm T S fun a u => w a (u, q)) (fun u => V u * YA u)
      (Icc u₀ u₁) := fun u hu' => by
    have h := (hV u ⟨by linarith [hu'.1], by linarith [hu'.2]⟩).1.mul (hYA u hu')
    rw [← (pullForm_eq_pathForm (hR' hu' (right_mem_Icc.2 hpq))).1]
    refine h.congr_deriv ?_
    rw [← (pullForm_eq_pathForm (hR' hu' (left_mem_Icc.2 hpq))).1, sub_mul, mul_assoc, mul_assoc,
      sub_add_cancel]
  have := hB.apply hI hmem hu hsol
  rwa [hline u₁ (right_mem_Icc.2 hu) W₁ h₁, hline u₀ (left_mem_Icc.2 hu) W₀ h₀, hA1, hA0,
    mul_one] at this

omit [CompleteSpace 𝔸] in
/-- The transport along a constant path is one. -/
theorem isPathTransport_const (c : Fin N → ℂ) (p q : ℝ) :
    IsPathTransport T S (fun a _ => c a) p q 1 :=
  ⟨fun _ => 1, fun t _ => by simpa [pathForm, kzForm] using hasDerivAt_const t (1 : 𝔸), rfl, rfl⟩

/-- Homotopic paths with the same ends have the same transport. -/
theorem IsPathTransport.homotopic (hI : I ^ k = ⊥) (hT : IsInfinitesimalBraidFamily T)
    (hmem : ∀ a b, T a b ∈ I) {w : Fin N → ℝ × ℝ → ℂ} (hpq : p ≤ q)
    (hw : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc p q, (∀ a ∈ S, ContDiffAt ℝ 2 (w a) x) ∧
      InjOn (fun a => w a x) S) (hp : ∀ a u, w a (u, p) = w a (0, p))
    (hq : ∀ a u, w a (u, q) = w a (0, q)) {W₀ W₁ : 𝔸}
    (h₀ : IsPathTransport T S (fun a t => w a (0, t)) p q W₀)
    (h₁ : IsPathTransport T S (fun a t => w a (1, t)) p q W₁) : W₁ = W₀ := by
  have hA : IsPathTransport T S (fun a u => w a (u, p)) 0 1 1 := by
    rw [show (fun a u => w a (u, p)) = fun a _ => w a (0, p) from funext₂ hp]
    exact isPathTransport_const _ _ _
  have hB : IsPathTransport T S (fun a u => w a (u, q)) 0 1 1 := by
    rw [show (fun a u => w a (u, q)) = fun a _ => w a (0, q) from funext₂ hq]
    exact isPathTransport_const _ _ _
  simpa using IsPathTransport.square hI hT hmem zero_le_one hpq hw h₀ h₁ hA hB

omit [CompleteSpace 𝔸] in
/-- On a set of real configurations transport is given by a joint solution. -/
theorem IsPathTransport.apply_jointSolution {x x' : ℝ → Fin N → ℝ} {G : (Fin N → ℝ) → 𝔸}
    {C : Set (Fin N → ℝ)}
    (h : IsPathTransport T Finset.univ (fun a t => (x t a : ℂ)) p q W) (hI : I ^ k = ⊥)
    (hT : IsInfinitesimalBraidFamily T) (hmem : ∀ a b, T a b ∈ I) (hpq : p ≤ q)
    (hG : IsJointSolutionOn (configForm T) G C)
    (hx : ∀ t ∈ Icc p q, HasDerivAt x (x' t) t) (hord : ∀ t ∈ Icc p q, x t ∈ C) :
    W * G (x p) = G (x q) := by
  have hsol : IsSolutionOn (pathForm T Finset.univ fun a t => (x t a : ℂ)) (fun t => G (x t))
      (Icc p q) := fun t ht => by
    refine ((hG _ (hord t ht)).comp_hasDerivAt t (hx t ht)).congr_deriv ?_
    have hd : ∀ a, deriv (fun u => (x u a : ℂ)) t = x' t a := fun a =>
      ((hasDerivAt_pi.1 (hx t ht) a).ofReal_comp).deriv
    simp only [pathForm, hd, kzForm_eq_half hT, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', configForm_apply]
    congr 1
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [dlogSub, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul]
    push_cast
    norm_num
  exact (h.apply hI hmem hpq hsol).symm

omit [CompleteSpace 𝔸] in
/-- Renaming the points, with the family pulled back, keeps the transport. -/
theorem IsPathTransport.relabel (h : IsPathTransport T Finset.univ z p q W)
    (σ : Equiv.Perm (Fin N)) :
    IsPathTransport (fun a b => T (σ a) (σ b)) Finset.univ (fun a => z (σ a)) p q W := by
  have e : pathForm (fun a b => T (σ a) (σ b)) Finset.univ (fun a => z (σ a)) =
      pathForm T Finset.univ z := funext fun t => by
    simp only [pathForm, kzForm, gaudin]
    exact Fintype.sum_equiv σ _ _ fun a => congrArg _ (Fintype.sum_equiv σ _ _ fun b => rfl)
  obtain ⟨Y, hY, hp, hq⟩ := h
  exact ⟨Y, e ▸ hY, hp, hq⟩

/-- Two paths joined by segments that never let two points meet, with real ends in convex sets of
configurations that carry joint solutions, have the same value between those solutions. -/
theorem IsPathTransport.straight (hI : I ^ k = ⊥) (hT : IsInfinitesimalBraidFamily T)
    (hmem : ∀ a b, T a b ∈ I) {z₀ z₁ : Fin N → ℝ → ℂ} (hpq : p ≤ q)
    (hz : ∀ t ∈ Icc p q, ∀ a, ContDiffAt ℝ 2 (z₀ a) t ∧ ContDiffAt ℝ 2 (z₁ a) t)
    (hne : ∀ t ∈ Icc p q, ∀ u ∈ Icc (0 : ℝ) 1, ∀ a b, a ≠ b →
      (1 - u : ℂ) * (z₀ a t - z₀ b t) + (u : ℂ) * (z₁ a t - z₁ b t) ≠ 0)
    {C C' : Set (Fin N → ℝ)} (hC : Convex ℝ C) (hC' : Convex ℝ C') {G G' : (Fin N → ℝ) → 𝔸}
    (hG : IsJointSolutionOn (configForm T) G C) (hG' : IsJointSolutionOn (configForm T) G' C')
    {x₀ x₁ y₀ y₁ : Fin N → ℝ} (hx₀ : x₀ ∈ C) (hx₁ : x₁ ∈ C) (hy₀ : y₀ ∈ C') (hy₁ : y₁ ∈ C')
    (ex₀ : ∀ a, z₀ a p = x₀ a) (ex₁ : ∀ a, z₁ a p = x₁ a) (ey₀ : ∀ a, z₀ a q = y₀ a)
    (ey₁ : ∀ a, z₁ a q = y₁ a) {W₀ W₁ V : 𝔸} (h₀ : IsPathTransport T Finset.univ z₀ p q W₀)
    (h₁ : IsPathTransport T Finset.univ z₁ p q W₁) (hV : W₀ * G x₀ = G' y₀ * V) :
    W₁ * G x₁ = G' y₁ * V := by
  set w : Fin N → ℝ × ℝ → ℂ := fun a x => (1 - x.1 : ℂ) * z₀ a x.2 + (x.1 : ℂ) * z₁ a x.2 with
      hw_def
  have hfst : ∀ x : ℝ × ℝ, ContDiffAt ℝ 2 (fun x : ℝ × ℝ => (x.1 : ℂ)) x := fun x =>
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffAt
  have hw : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc p q, (∀ a ∈ Finset.univ, ContDiffAt ℝ 2 (w a) x) ∧
      InjOn (fun a => w a x) (Finset.univ : Finset (Fin N)) := fun x hx => by
    refine ⟨fun a _ => ?_, fun a _ b _ hab => by_contra fun h =>
      hne x.2 hx.2 x.1 hx.1 a b h (by simp only [hw_def] at hab; linear_combination hab)⟩
    exact ((contDiffAt_const.sub (hfst x)).mul ((hz x.2 hx.2 a).1.comp x contDiffAt_snd)).add
      ((hfst x).mul ((hz x.2 hx.2 a).2.comp x contDiffAt_snd))
  have hside : ∀ {t : ℝ} {x y : Fin N → ℝ}, t ∈ Icc p q → (∀ a, z₀ a t = x a) →
      (∀ a, z₁ a t = y a) → ∀ {K : Set (Fin N → ℝ)}, Convex ℝ K → x ∈ K → y ∈ K →
      ∀ {H : (Fin N → ℝ) → 𝔸}, IsJointSolutionOn (configForm T) H K →
      ∃ A, IsPathTransport T Finset.univ (fun a u => w a (u, t)) 0 1 A ∧ A * H x = H y := by
    intro t x y ht ex ey K hK hx hy H hH
    have e : (fun a u => w a (u, t)) =
        fun a u => ((((1 - u) • x + u • y : Fin N → ℝ) a : ℝ) : ℂ) := funext₂ fun a u => by
      simp [hw_def, ex, ey]
    obtain ⟨A, hA⟩ := exists_isPathTransport (p := 0) (q := 1) hI hT hmem
      (z := fun a u => w a (u, t))
      (fun u hu => ⟨fun a ha => ((hw (u, t) ⟨hu, ht⟩).1 a ha).comp u
        (contDiff_id.prodMk contDiff_const).contDiffAt, (hw (u, t) ⟨hu, ht⟩).2⟩) zero_le_one
    refine ⟨A, hA, ?_⟩
    have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => (1 - u) • x + u • y) (y - x) u := fun u =>
      ((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).smul_const x).add
        ((hasDerivAt_id' u).smul_const y)).congr_deriv (by simp [neg_add_eq_sub])
    rw [e] at hA
    have h := hA.apply_jointSolution (x := fun u => (1 - u) • x + u • y) (x' := fun _ => y - x)
      hI hT hmem zero_le_one hH (fun u _ => hd u)
      fun u hu => hK hx hy (by linarith [hu.2]) hu.1 (by ring)
    simpa using h
  obtain ⟨A, hA, eA⟩ := hside (left_mem_Icc.2 hpq) ex₀ ex₁ hC hx₀ hx₁ hG
  obtain ⟨B, hB, eB⟩ := hside (right_mem_Icc.2 hpq) ey₀ ey₁ hC' hy₀ hy₁ hG'
  have e₀ : (fun a t => w a (0, t)) = z₀ := funext₂ fun a t => by simp [hw_def]
  have e₁ : (fun a t => w a (1, t)) = z₁ := funext₂ fun a t => by simp [hw_def]
  have h := IsPathTransport.square hI hT hmem zero_le_one hpq hw (e₀.symm ▸ h₀) (e₁.symm ▸ h₁) hA hB
  calc W₁ * G x₁ = B * (W₀ * G x₀) := by rw [← eA, ← mul_assoc, h, mul_assoc]
    _ = G' y₁ * V := by rw [hV, ← mul_assoc, eB]

omit [CompleteSpace 𝔸] in
/-- A joint solution for a renamed family gives one for the family on the renamed configurations. -/
theorem relabel_jointSolution {σ : Equiv.Perm (Fin N)} {G : (Fin N → ℝ) → 𝔸}
    {C : Set (Fin N → ℝ)}
    (hG : IsJointSolutionOn (configForm fun a b => T (σ a) (σ b)) G C) :
    IsJointSolutionOn (configForm T) (fun y => G (y ∘ σ)) ((fun y => y ∘ σ) ⁻¹' C) := by
  intro y hy
  have hσ : HasFDerivAt (fun y : Fin N → ℝ => y ∘ σ) (ContinuousLinearMap.pi
      fun a => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) (σ a)) y :=
    (ContinuousLinearMap.pi
      fun a => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) (σ a)).hasFDerivAt
  refine ((hG _ hy).comp y hσ).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [ContinuousLinearMap.comp_apply, configForm_apply]
  congr 2
  exact Fintype.sum_equiv σ _ _ fun a => Fintype.sum_equiv σ _ _ fun b => rfl

end Canon.Kontsevich
