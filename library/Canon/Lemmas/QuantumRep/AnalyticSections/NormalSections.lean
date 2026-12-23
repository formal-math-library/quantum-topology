/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Scheme.Morphisms
import Canon.Lemmas.QuantumRep.AnalyticSections.Growth
import Canon.Lemmas.QuantumRep.AnalyticSections.NormalContinuity
import Canon.Lemmas.QuantumRep.AnalyticSections.RationalGrowth
import Canon.Lemmas.StatementNotions.ChernForm.Metric
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-!
# Holomorphic sections of a line bundle on a complete normal variety

On a normal complex variety with a compact space of points let a section of the analytic line bundle
of an algebraic one be given by its coefficients `τ e` with respect to the local generators `e`.  If
it is continuous, and holomorphic on a Zariski open set, then it is algebraic: on an affine open set
its coefficient has polynomial growth, so it is a rational function, and a regular one by normality.

## Main results

* `QuantumRep.AnalyticSections.exists_section_of_coefficients`: **holomorphic sections are
  algebraic.**
-/

open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.ValuedPoints Set Filter Topology
open StatementNotions StatementNotions.SchemePoints

noncomputable section

namespace QuantumRep.AnalyticSections

variable {X : Over (Spec (CommRingCat.of ℂ))} {N : X.left.Modules}
  {τ : ∀ {W : X.left.Opens}, Γ(N, W) → analyticPoints X → ℂ}

/-- The coefficient of a section with respect to a generator on a chart grows no faster than a
polynomial. -/
theorem exists_norm_coefficient_le [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [CompactSpace (analyticPoints X)] (hN : N.IsInvertible)
    (hτ : ∀ {W W' : X.left.Opens} (hW : W' ≤ W) (e : Γ(N, W)) (e' : Γ(N, W')) (f : Γ(X.left, W')),
      IsGenerator N e → IsGenerator N e' → N.res hW e = f • e' → ∀ p ∈ pointsIn W',
        τ e' p = evalOrZero f p * τ e p)
    (hc : ∀ {W : X.left.Opens} (e : Γ(N, W)), IsGenerator N e → ContinuousOn (τ e) (pointsIn W))
    {W : X.left.Opens} (hW : IsAffineOpen W) {e : Γ(N, W)} (he : IsGenerator N e) {σ : Type}
    [Fintype σ] {π : MvPolynomial σ ℂ →+* Γ(X.left, W)} (hπ : Function.Surjective π)
    (hC : π.comp MvPolynomial.C = constHom W) :
    ∃ (A : ℝ) (k : ℕ), ∀ p : pointsIn W, ‖τ e p.1‖ ≤ A * (1 + ‖coordinates π p‖) ^ k := by
  have := t2Space_analyticPoints (X := X)
  have h1 (p : analyticPoints X) : ∃ S ∈ 𝓝 p, ∃ (A : ℝ) (k : ℕ), 0 ≤ A ∧ ∀ q : pointsIn W,
      q.1 ∈ S → ‖τ e q.1‖ ≤ A * (1 + ‖coordinates π q‖) ^ k := by
    obtain ⟨V₀, hpV₀, e₀, he₀⟩ := hN.exists_isGenerator (basePoint p)
    obtain ⟨V, hV, hpV, hVV₀⟩ := exists_isAffineOpen_mem_and_subset hpV₀
    obtain ⟨S, hS, hpS, hSV⟩ := exists_compact_subset (isOpen_pointsIn V) (mem_pointsIn_iff.2 hpV)
    have he₁ := he₀.res hVV₀
    obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn ((hc _ he₁).mono hSV)
    obtain ⟨u, hu⟩ := (he (W ⊓ V) inf_le_left).2 (N.res inf_le_right (N.res hVV₀ e₀))
    obtain ⟨A, k, hA, hk⟩ := exists_norm_evalHom_le hW hV hπ hC u hS hSV
    refine ⟨S, mem_interior_iff_mem_nhds.1 hpS, A * |B|, k, by positivity, fun q hq => ?_⟩
    have hqV : q.1 ∈ pointsIn (W ⊓ V) := by
      rw [pointsIn_inf]
      exact ⟨q.2, hSV hq⟩
    have h2 := hτ inf_le_left e (N.res (inf_le_left : W ⊓ V ≤ W) e) 1 he (he.res _)
      (one_smul _ _).symm q.1 hqV
    have h3 := hτ inf_le_right (N.res hVV₀ e₀) (N.res (inf_le_left : W ⊓ V ≤ W) e) u he₁ (he.res _)
      hu.symm q.1 hqV
    rw [h2, evalOrZero_of_mem _ hqV, evalOrZero_of_mem _ hqV, map_one, one_mul] at h3
    rw [h3, norm_mul, mul_right_comm]
    exact mul_le_mul (hk q.1 q.2 hqV hq) ((hB _ hq).trans (le_abs_self B)) (norm_nonneg _)
      (by positivity)
  choose S hS A k hA hk using h1
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover S fun p _ => hS p
  refine ⟨∑ p ∈ t, A p, ∑ p ∈ t, k p, fun q => ?_⟩
  obtain ⟨p, hp, hq⟩ := mem_iUnion₂.1 (ht (mem_univ q.1))
  refine (hk p q hq).trans ?_
  gcongr
  · exact Finset.sum_nonneg fun p _ => hA p
  · exact Finset.single_le_sum (fun p _ => hA p) hp
  · simp
  · exact Finset.single_le_sum (fun p _ => Nat.zero_le _) hp

/-- The functions on an affine open of a normal variety form an integrally closed domain. -/
theorem isIntegrallyClosed_of_stalks {S : Scheme} [IsIntegral S]
    (hS : ∀ x, IsIntegrallyClosed (S.presheaf.stalk x)) {U : S.Opens} (hU : IsAffineOpen U)
    [Nonempty U] : IsIntegrallyClosed Γ(S, U) := by
  refine .of_localization_maximal fun p _ hp => ?_
  let y : PrimeSpectrum Γ(S, U) := ⟨p, hp.isPrime⟩
  have hy : hU.fromSpec y ∈ U := hU.range_fromSpec.le ⟨y, rfl⟩
  let _ := TopCat.Presheaf.algebra_section_stalk S.presheaf ⟨hU.fromSpec y, hy⟩
  have : IsLocalization.AtPrime (S.presheaf.stalk (hU.fromSpec y)) p :=
    hU.isLocalization_stalk' y hy
  have := hS (hU.fromSpec y)
  exact IsIntegrallyClosed.of_equiv (IsLocalization.algEquiv p.primeCompl
    (S.presheaf.stalk (hU.fromSpec y)) (Localization.AtPrime p)).toRingEquiv

/-- On a chart the coefficient is a regular function. -/
theorem exists_coefficient_eq_evalHom [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [CompactSpace (analyticPoints X)] [IsIntegral X.left]
    (hX : ∀ x, IsIntegrallyClosed (X.left.presheaf.stalk x)) (hN : N.IsInvertible)
    (hτ : ∀ {W W' : X.left.Opens} (hW : W' ≤ W) (e : Γ(N, W)) (e' : Γ(N, W')) (f : Γ(X.left, W')),
      IsGenerator N e → IsGenerator N e' → N.res hW e = f • e' → ∀ p ∈ pointsIn W',
        τ e' p = evalOrZero f p * τ e p)
    (hc : ∀ {W : X.left.Opens} (e : Γ(N, W)), IsGenerator N e → ContinuousOn (τ e) (pointsIn W))
    {U₀ : X.left.Opens} (hU₀ : (U₀ : Set X.left).Nonempty)
    (hd : ∀ {W : X.left.Opens} (e : Γ(N, W)), IsGenerator N e → ∀ {d : ℕ}
      (s : (Fin d → ℂ) → analyticPoints X) (y : Fin d → ℂ), ContinuousAt s y →
        s y ∈ pointsIn W → s y ∈ pointsIn U₀ → (∀ {V : X.left.Opens} (f : Γ(X.left, V)),
          s y ∈ pointsIn V → DifferentiableAt ℂ (fun z => evalOrZero f (s z)) y) →
            DifferentiableAt ℂ (fun z => τ e (s z)) y)
    {W : X.left.Opens} (hW : IsAffineOpen W) {e : Γ(N, W)} (he : IsGenerator N e) :
    ∃ a : Γ(X.left, W), ∀ p ∈ pointsIn W, evalOrZero a p = τ e p := by
  obtain hWe | ⟨x₀, hx₀⟩ := (W : Set X.left).eq_empty_or_nonempty
  · exact ⟨0, fun p hp => (hWe.le (mem_pointsIn_iff.1 hp)).elim⟩
  have : Nonempty W := ⟨⟨x₀, hx₀⟩⟩
  obtain ⟨n, π, hπ, hC⟩ := exists_presentation hW
  obtain ⟨A, k, hA⟩ := exists_norm_coefficient_le hN hτ hc hW he hπ hC
  have hP : (RingHom.ker π).IsPrime := RingHom.ker_isPrime π
  have := isIntegrallyClosed_of_stalks hX hW
  have : IsIntegrallyClosed (MvPolynomial (Fin n) ℂ ⧸ RingHom.ker π) :=
    IsIntegrallyClosed.of_equiv (RingHom.quotientKerEquivOfSurjective hπ).symm
  let ψ : FurtherNotions.WeightFiltration.Zeros (RingHom.ker π) → pointsIn W := (chart hW hπ hC).symm
  have hψ : Continuous ψ := (chart hW hπ hC).symm.continuous
  have hψe (x) (F : MvPolynomial (Fin n) ℂ) :
      evalHom (ψ x).1 (ψ x).2 (π F) = MvPolynomial.eval x.1 F := by
    rw [evalHom_presentation hC]
    exact congrArg (fun c => MvPolynomial.eval c F) (coordinates_chartEquiv_symm hW hπ hC x)
  have hψc (p : pointsIn W) : ψ (chart hW hπ hC p) = p := (chart hW hπ hC).symm_apply_apply p
  -- a hypersurface
  obtain ⟨x₁, hx₁⟩ := nonempty_preirreducible_inter W.2 U₀.2 ⟨x₀, hx₀⟩ hU₀
  obtain ⟨f, hfU₀, hfx⟩ := hW.exists_basicOpen_le ⟨x₁, hx₁.2⟩ hx₁.1
  obtain ⟨F, rfl⟩ := hπ f
  have hF : F ∉ RingHom.ker π := fun h => by
    rw [(RingHom.mem_ker).1 h, Scheme.basicOpen_zero] at hfx
    exact hfx
  obtain ⟨p, q, hq, hpq⟩ := FurtherNotions.WeightFiltration.exists_eval_mul_eq_of_growth hF
    (φ := fun x => τ e (ψ x).1) (C := A) (k := k) (fun x => by
      have h1 := hA (ψ x)
      rwa [show coordinates π (ψ x) = x.1 from coordinates_chartEquiv_symm hW hπ hC x] at h1)
    fun s y hs hy => by
      have h1 : ContinuousAt (fun z => (ψ (s z)).1) y :=
        (continuous_subtype_val.comp hψ).continuousAt.comp
          (IsInducing.subtypeVal.continuousAt_iff.2 hs.continuousAt)
      refine hd e he _ y h1 (ψ (s y)).2 (pointsIn_mono hfU₀
        ((mem_pointsIn_basicOpen hW _ _ (ψ (s y)).2).2 (by rwa [hψe]))) fun f hf => ?_
      obtain ⟨G, hG, hfG⟩ := exists_eq_comp_coordinates hW hπ hC h1 (ψ (s y)).2 f hf
      have h2 (z) : (fun i => evalOrZero (π (MvPolynomial.X i)) (ψ (s z)).1) = (s z).1 :=
        funext fun i => by rw [evalOrZero_of_mem _ (ψ (s z)).2, hψe, MvPolynomial.eval_X]
      simp only [h2] at hfG hG
      exact (hG.differentiableAt.comp y hs).congr_of_eventuallyEq hfG
  obtain ⟨a, ha⟩ := FurtherNotions.WeightFiltration.exists_eval_eq_of_continuous
    ((continuousOn_iff_continuous_domRestrict.1 (hc e he)).comp hψ) hq hpq
  refine ⟨π a, fun x hx => ?_⟩
  have h1 := ha (chart hW hπ hC ⟨x, hx⟩)
  rw [← hψe, hψc] at h1
  rw [evalOrZero_of_mem _ hx, ← h1]
  exact congrArg (fun p : pointsIn W => τ e p.1) (hψc ⟨x, hx⟩)

/-- A regular function on an open set of a reduced complex scheme is determined by its values at
the complex points. -/
theorem eq_of_evalOrZero_eq [LocallyOfFiniteType X.hom] [IsReduced X.left] {W : X.left.Opens}
    {f g : Γ(X.left, W)} (h : ∀ p ∈ pointsIn W, evalOrZero f p = evalOrZero g p) : f = g :=
  FurtherNotions.ComplexVariety.eq_of_evalHom_eq fun p hp => by
    rw [← evalOrZero_of_mem f hp, ← evalOrZero_of_mem g hp, h p hp]

/-- **Holomorphic sections are algebraic.** -/
theorem exists_section_of_coefficients [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [CompactSpace (analyticPoints X)] [IsIntegral X.left]
    (hX : ∀ x, IsIntegrallyClosed (X.left.presheaf.stalk x)) (hN : N.IsInvertible)
    (hτ : ∀ {W W' : X.left.Opens} (hW : W' ≤ W) (e : Γ(N, W)) (e' : Γ(N, W')) (f : Γ(X.left, W')),
      IsGenerator N e → IsGenerator N e' → N.res hW e = f • e' → ∀ p ∈ pointsIn W',
        τ e' p = evalOrZero f p * τ e p)
    (hc : ∀ {W : X.left.Opens} (e : Γ(N, W)), IsGenerator N e → ContinuousOn (τ e) (pointsIn W))
    {U₀ : X.left.Opens} (hU₀ : (U₀ : Set X.left).Nonempty)
    (hd : ∀ {W : X.left.Opens} (e : Γ(N, W)), IsGenerator N e → ∀ {d : ℕ}
      (s : (Fin d → ℂ) → analyticPoints X) (y : Fin d → ℂ), ContinuousAt s y →
        s y ∈ pointsIn W → s y ∈ pointsIn U₀ → (∀ {V : X.left.Opens} (f : Γ(X.left, V)),
          s y ∈ pointsIn V → DifferentiableAt ℂ (fun z => evalOrZero f (s z)) y) →
            DifferentiableAt ℂ (fun z => τ e (s z)) y) :
    ∃ s : Γ(N, ⊤), ∀ {W : X.left.Opens} (e : Γ(N, W)), IsGenerator N e → ∀ a : Γ(X.left, W),
      N.res le_top s = a • e → ∀ p ∈ pointsIn W, evalOrZero a p = τ e p := by
  have h1 (x : X.left) : ∃ (V : X.left.Opens) (e : Γ(N, V)) (a : Γ(X.left, V)), IsAffineOpen V ∧
      x ∈ V ∧ IsGenerator N e ∧ ∀ p ∈ pointsIn V, evalOrZero a p = τ e p := by
    obtain ⟨V₀, hxV₀, e₀, he₀⟩ := hN.exists_isGenerator x
    obtain ⟨V, hV, hxV, hVV₀⟩ := exists_isAffineOpen_mem_and_subset hxV₀
    obtain ⟨a, ha⟩ := exists_coefficient_eq_evalHom hX hN hτ hc hU₀ hd hV (he₀.res hVV₀)
    exact ⟨V, _, a, hV, hxV, he₀.res hVV₀, ha⟩
  choose V e a hV hxV he ha using h1
  -- the coefficients for two generators
  have h2 {W W' : X.left.Opens} {e : Γ(N, W)} (he : IsGenerator N e) {e' : Γ(N, W')}
      (he' : IsGenerator N e') {u : Γ(X.left, W ⊓ W')}
      (hu : u • N.res inf_le_left e = N.res inf_le_right e') {p} (hp : p ∈ pointsIn (W ⊓ W')) :
      τ e p = evalOrZero u p * τ e' p := by
    have h3 := hτ inf_le_left e (N.res (inf_le_left : W ⊓ W' ≤ W) e) 1 he (he.res _)
      (one_smul _ _).symm p hp
    rw [evalOrZero_of_mem _ hp, map_one, one_mul] at h3
    rw [← h3]
    exact hτ inf_le_right e' (N.res (inf_le_left : W ⊓ W' ≤ W) e) u he' (he.res _) hu.symm p hp
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' (⟨N.presheaf, N.isSheaf⟩ :
    TopCat.Sheaf Ab X.left) V ⊤ (fun x => homOfLE le_top)
      (fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxV x⟩) (fun x => a x • e x) fun x y => by
    change N.res inf_le_left (a x • e x) = N.res inf_le_right (a y • e y)
    obtain ⟨u, hu⟩ := (he x (V x ⊓ V y) inf_le_left).2 (N.res inf_le_right (e y))
    dsimp only at hu
    rw [res_smul, res_smul, ← hu, smul_smul]
    congr 1
    refine eq_of_evalOrZero_eq fun p hp => ?_
    rw [evalOrZero_res _ _ hp, evalOrZero_mul _ _ hp, evalOrZero_res _ _ hp,
      ha x p (pointsIn_mono inf_le_left hp), ha y p (pointsIn_mono inf_le_right hp),
      h2 (he x) (he y) hu hp, mul_comm]
  refine ⟨s, fun {W} e' he' a' ha' p hp => ?_⟩
  let x := basePoint p
  have hpx : p ∈ pointsIn (W ⊓ V x) := by
    rw [pointsIn_inf]
    exact ⟨hp, mem_pointsIn_iff.2 (hxV x)⟩
  obtain ⟨u, hu⟩ := (he' (W ⊓ V x) inf_le_left).2 (N.res inf_le_right (e x))
  dsimp only at hu
  have hsx : N.res le_top s = a x • e x := hs x
  have h3 : X.left.presheaf.map (homOfLE (inf_le_left : W ⊓ V x ≤ W)).op a' =
      X.left.presheaf.map (homOfLE (inf_le_right : W ⊓ V x ≤ V x)).op (a x) * u := by
    refine (he' (W ⊓ V x) inf_le_left).1 ?_
    dsimp only
    rw [mul_smul, hu, ← res_smul, ← res_smul, ← ha', ← hsx, res_res, res_res]
  rw [← evalOrZero_res inf_le_left _ hpx, h3, evalOrZero_mul _ _ hpx, evalOrZero_res _ _ hpx,
    ha x p (pointsIn_mono inf_le_right hpx), h2 he' (he x) hu hpx, mul_comm]

end QuantumRep.AnalyticSections
