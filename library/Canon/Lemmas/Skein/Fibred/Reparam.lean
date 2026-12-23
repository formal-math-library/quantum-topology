/-
The span of the framed links with given cores depends only on the set of core points.
-/
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.Fibred.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Core systems with the same core points

Two systems of core curves that cover the same subset of the manifold differ by a renumbering of
the curves and a change of parameter on each of them.  A family of bands along the first system,
read in the new parameters, is a family of bands along the second system that sweeps out the
same framed link.  So the span `Skein.Fibred.coreSpan` of the framed links with given cores
depends only on the set of core points.

## Main results

* `Skein.Fibred.exists_continuous_lift`: a continuous curve on a simple closed curve factors
  continuously through its parametrisation.
* `Skein.Fibred.contDiff_of_comp_eq`: the factor is smooth when the curves are smooth and the
  closed curve is immersed.
* `Skein.Fibred.IsCoreSystem.exists_reparam`: two core systems with the same core points differ
  by a renumbering and smooth changes of parameter.
* `Skein.Fibred.coreSpan_eq_of_iUnion_range_eq`: they have the same span.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-! ### Changing the parameter of a closed curve -/

omit [ChartedSpace H M] in
/-- A continuous curve whose points lie on a simple closed curve `γ` factors continuously through
`γ`: the circle is embedded by `γ`, and the curve, read on the circle, lifts to the line. -/
theorem exists_continuous_lift [T2Space M] {γ γ' : ℝ → M} (hγ : Continuous γ)
    (hper : ∀ s, γ (s + 1) = γ s) (hinj : ∀ s s', γ s = γ s' → ∃ k : ℤ, s' = s + k)
    (hγ' : Continuous γ') (hsub : Set.range γ' ⊆ Set.range γ) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ ∀ s, γ' s = γ (θ s) := by
  have hP : Function.Periodic γ 1 := hper
  -- the closed curve is an embedding of the circle
  have hgc : Continuous (hP.lift : AddCircle (1 : ℝ) → M) := hγ.quotient_liftOn' _
  have hginj : Function.Injective (hP.lift : AddCircle (1 : ℝ) → M) := by
    intro x y hxy
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨s', rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [hP.lift_coe, hP.lift_coe] at hxy
    obtain ⟨k, rfl⟩ := hinj s s' hxy
    exact QuotientAddGroup.eq.2 ⟨k, by simp⟩
  have hemb := hgc.isClosedEmbedding hginj
  -- the second curve, read on the circle
  have hex : ∀ s, ∃ x : AddCircle (1 : ℝ), hP.lift x = γ' s := fun s => by
    obtain ⟨u, hu⟩ := hsub (Set.mem_range_self s)
    exact ⟨(u : AddCircle (1 : ℝ)), by rw [hP.lift_coe, hu]⟩
  choose φ hφ using hex
  have hφc : Continuous φ := by
    rw [hemb.isEmbedding.continuous_iff]
    exact (funext hφ : hP.lift ∘ φ = γ') ▸ hγ'
  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (φ 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨φ, hφc⟩ 0 e₀ he₀
  refine ⟨F, F.continuous, fun s => ?_⟩
  have h1 : ((F s : ℝ) : AddCircle (1 : ℝ)) = φ s := congrFun hF s
  rw [← hφ s, ← h1, hP.lift_coe]

/-- A continuous function `θ` through which a smooth curve `γ'` factors over an immersed smooth
curve `γ` is smooth: in a chart, a linear functional that does not vanish on the velocity of `γ`
turns `γ` into a real function with a smooth local inverse. -/
theorem contDiff_of_comp_eq {γ γ' : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hd : ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ) I γ s)) (hγ' : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ')
    {θ : ℝ → ℝ} (hθ : Continuous θ) (h : ∀ s, γ' s = γ (θ s)) : ContDiff ℝ ∞ θ := by
  refine contDiff_iff_contDiffAt.2 fun s₀ => ?_
  set y : M := γ (θ s₀)
  -- the curve `γ` read in a chart at `y`, and a functional that sees its velocity
  have hmem : θ s₀ ∈ γ ⁻¹' (extChartAt I y).source := mem_extChartAt_source (I := I) y
  have hF : ContDiffAt ℝ ∞ (extChartAt I y ∘ γ) (θ s₀) :=
    (contDiffOn_extChartAt_comp hγ y).contDiffAt
      ((isOpen_preimage_extChartAt_source hγ.continuous y).mem_nhds hmem)
  have hFinj : Function.Injective (fderiv ℝ (extChartAt I y ∘ γ) (θ s₀)) :=
    (injective_mfderiv_iff_fderiv_extChartAt_comp hγ y hmem).1 (hd (θ s₀))
  set v : E := fderiv ℝ (extChartAt I y ∘ γ) (θ s₀) 1
  have hv0 : v ≠ 0 := (map_ne_zero_iff _ hFinj).2 one_ne_zero
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.2 hv0)
  have hℓv : ℓ v ≠ 0 := by
    rw [hℓ]
    exact_mod_cast norm_ne_zero_iff.2 hv0
  -- the inverse function theorem for the real function `ℓ ∘ chart ∘ γ`
  have hg : ContDiffAt ℝ ∞ (fun u => ℓ (extChartAt I y (γ u))) (θ s₀) :=
    ℓ.contDiff.contDiffAt.comp (θ s₀) hF
  have hgd : HasDerivAt (fun u => ℓ (extChartAt I y (γ u))) (ℓ v) (θ s₀) := by
    have h1 : HasFDerivAt (extChartAt I y ∘ γ) (fderiv ℝ (extChartAt I y ∘ γ) (θ s₀)) (θ s₀) :=
      (hF.differentiableAt (by simp)).hasFDerivAt
    exact (ℓ.hasFDerivAt.comp (θ s₀) h1).hasDerivAt
  have hge := hgd.hasFDerivAt_equiv hℓv
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hinv := hg.to_localInverse hge hn
  have hleft : ∀ᶠ u in 𝓝 (θ s₀), hg.localInverse hge hn (ℓ (extChartAt I y (γ u))) = u :=
    (hg.hasStrictFDerivAt' hge hn).eventually_left_inverse
  -- the curve `γ'` read in the same chart
  have hmem' : s₀ ∈ γ' ⁻¹' (extChartAt I y).source := by
    change γ' s₀ ∈ (extChartAt I y).source
    rw [h s₀]
    exact mem_extChartAt_source (I := I) y
  have hG : ContDiffAt ℝ ∞ (fun s => ℓ (extChartAt I y (γ' s))) s₀ :=
    ℓ.contDiff.contDiffAt.comp s₀ ((contDiffOn_extChartAt_comp hγ' y).contDiffAt
      ((isOpen_preimage_extChartAt_source hγ'.continuous y).mem_nhds hmem'))
  have hcomp : ContDiffAt ℝ ∞
      (fun s => hg.localInverse hge hn (ℓ (extChartAt I y (γ' s)))) s₀ := by
    refine ContDiffAt.comp s₀ ?_ hG
    rw [h s₀]
    exact hinv
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hθ.continuousAt.eventually hleft] with s hs
  rw [h s]
  exact hs.symm

omit [IsManifold I ∞ M] in
/-- If an immersed curve `γ'` factors through a smooth curve `γ` by a smooth function `θ`, the
derivative of `θ` does not vanish. -/
theorem deriv_ne_zero_of_comp_eq {γ γ' : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (h : ∀ s, γ' s = γ (θ s)) {s : ℝ}
    (hd' : Function.Injective (mfderiv 𝓘(ℝ, ℝ) I γ' s)) : deriv θ s ≠ 0 := by
  intro h0
  have hfun : γ' = γ ∘ θ := funext h
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (θ s) := (hγ.mdifferentiable (by simp)) (θ s)
  have hθd : DifferentiableAt ℝ θ s := (hθ.differentiable (by simp)) s
  have h1 : mfderiv 𝓘(ℝ, ℝ) I (γ ∘ θ) s =
      (mfderiv 𝓘(ℝ, ℝ) I γ (θ s)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ s) :=
    mfderiv_comp s hγd hθd.mdifferentiableAt
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ s = 0 := by
    rw [mfderiv_eq_fderiv]
    refine ContinuousLinearMap.ext fun x => ?_
    rw [fderiv_eq_smul_deriv, h0, smul_zero]
    rfl
  rw [hfun, h1, h2, ContinuousLinearMap.comp_zero] at hd'
  have h3 : (1 : ℝ) = 0 := @hd' (1 : ℝ) (0 : ℝ) rfl
  exact one_ne_zero h3

/-! ### The curves of two core systems with the same core points -/

omit [IsManifold I ∞ M] in
/-- A curve of a core system all of whose points are core points of a second system lies on one
curve of the second system: it is connected, and the curves of the second system are finitely
many disjoint closed sets. -/
theorem IsCoreSystem.exists_range_subset [T2Space M] {n n' : ℕ} {c : Fin n → ℝ → M}
    {c' : Fin n' → ℝ → M} (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c')
    (h : (⋃ j, Set.range (c' j)) ⊆ ⋃ i, Set.range (c i)) (j : Fin n') :
    ∃ i, Set.range (c' j) ⊆ Set.range (c i) := by
  have hcl : ∀ i, IsClosed (Set.range (c i)) := fun i =>
    (Function.Periodic.compact_of_continuous (hc.2.1 i) one_ne_zero (hc.1 i).continuous).isClosed
  have hsub : Set.range (c' j) ⊆ ⋃ i, Set.range (c i) :=
    (Set.subset_iUnion (fun j => Set.range (c' j)) j).trans h
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.1 (hsub (Set.mem_range_self 0))
  refine ⟨i₀, ?_⟩
  by_contra hne
  obtain ⟨x, hx, hxi⟩ := Set.not_subset.1 hne
  have hT : IsClosed (⋃ i, ⋃ (_ : i ≠ i₀), Set.range (c i)) :=
    isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => hcl i
  have hcov : Set.range (c' j) ⊆ Set.range (c i₀) ∪ ⋃ i, ⋃ (_ : i ≠ i₀), Set.range (c i) := by
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hsub hz)
    by_cases hii : i = i₀
    · exact Or.inl (hii ▸ hi)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨i, hii, hi⟩)
  have hx' : x ∈ ⋃ i, ⋃ (_ : i ≠ i₀), Set.range (c i) := (hcov hx).resolve_left hxi
  obtain ⟨z, -, ⟨u, hu⟩, hz⟩ := isPreconnected_closed_iff.1
    (isPreconnected_range (hc'.1 j).continuous) _ _ (hcl i₀) hT hcov
    ⟨_, Set.mem_range_self 0, hi₀⟩ ⟨x, hx, hx'⟩
  obtain ⟨i, hii, u', hu'⟩ := Set.mem_iUnion₂.1 hz
  exact hii (hc.2.2.2.1 i₀ i u u' (hu.trans hu'.symm)).1.symm

/-- Two core systems with the same core points differ by a renumbering of the curves and, on
every curve, a smooth change of parameter with nowhere vanishing derivative. -/
theorem IsCoreSystem.exists_reparam [T2Space M] {n n' : ℕ} {c : Fin n → ℝ → M}
    {c' : Fin n' → ℝ → M} (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c')
    (h : (⋃ i, Set.range (c i)) = ⋃ j, Set.range (c' j)) :
    ∃ (τ : Fin n' ≃ Fin n) (θ : Fin n' → ℝ → ℝ), (∀ j, ContDiff ℝ ∞ (θ j)) ∧
      (∀ j s, deriv (θ j) s ≠ 0) ∧ (∀ j s, c' j s = c (τ j) (θ j s)) ∧
      ∀ j, Set.range (c (τ j)) ⊆ Set.range (c' j) := by
  choose τ hτ using hc.exists_range_subset hc' h.ge
  choose τ' hτ' using hc'.exists_range_subset hc h.le
  have hleft : ∀ j, τ' (τ j) = j := fun j => by
    obtain ⟨s, hs⟩ := hτ' (τ j) (hτ j (Set.mem_range_self 0))
    exact (hc'.2.2.2.1 _ j s 0 hs).1
  have hright : ∀ i, τ (τ' i) = i := fun i => by
    obtain ⟨s, hs⟩ := hτ (τ' i) (hτ' i (Set.mem_range_self 0))
    exact (hc.2.2.2.1 _ i s 0 hs).1
  have hex : ∀ j, ∃ θ : ℝ → ℝ, Continuous θ ∧ ∀ s, c' j s = c (τ j) (θ s) := fun j =>
    exists_continuous_lift (hc.1 (τ j)).continuous (hc.2.1 (τ j))
      (fun s s' hss => (hc.2.2.2.1 (τ j) (τ j) s s' hss).2) (hc'.1 j).continuous (hτ j)
  choose θ hθc hθ using hex
  have hθs : ∀ j, ContDiff ℝ ∞ (θ j) := fun j =>
    contDiff_of_comp_eq (hc.1 (τ j)) (hc.2.2.1 (τ j)) (hc'.1 j) (hθc j) (hθ j)
  refine ⟨⟨τ, τ', hleft, hright⟩, θ, hθs, fun j s => ?_, hθ, fun j => ?_⟩
  · exact deriv_ne_zero_of_comp_eq (hc.1 (τ j)) (hθs j) (hθ j) (hc'.2.2.1 j s)
  · have h1 := hτ' (τ j)
    rwa [hleft j] at h1

/-! ### Bands in the new parameters -/

omit [IsManifold I ∞ M] in
/-- A family of bands read in new parameters along the cores, with the bands renumbered, is a
family of bands, when the changes of parameter are smooth with nowhere vanishing derivative and
descend to bijections of the circle. -/
theorem isBandFamily_reparam {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (τ : Fin n' ≃ Fin n) {θ : Fin n' → ℝ → ℝ} (hθ : ∀ j, ContDiff ℝ ∞ (θ j))
    (hθ' : ∀ j s, deriv (θ j) s ≠ 0) (hper : ∀ j s, ∃ k : ℤ, θ j (s + 1) = θ j s + k)
    (hinj : ∀ j s s', (∃ k : ℤ, θ j s' = θ j s + k) → ∃ k : ℤ, s' = s + k) :
    IsBandFamily I fun j (p : ℝ × ℝ) => b (τ j) (θ j p.1, p.2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  have hΘ : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (θ j p.1, p.2) := fun j =>
    ((hθ j).comp contDiff_fst).prodMk contDiff_snd
  refine ⟨fun j => (h1 (τ j)).comp (hΘ j).contMDiff, fun j s t => ?_, fun j s t ht => ?_,
    fun j j' s t s' t' ht ht' heq => ?_, fun j s t ht => h5 (τ j) _ t ht⟩
  · obtain ⟨k, hk⟩ := hper j s
    change b (τ j) (θ j (s + 1), t) = b (τ j) (θ j s, t)
    rw [hk]
    exact Skein.apply_add_int_of_periodic (h2 (τ j)) k _ t
  · -- the chain rule: the change of parameter has an injective derivative
    set Θ : ℝ × ℝ → ℝ × ℝ := fun p => (θ j p.1, p.2)
    have hθd : HasDerivAt (θ j) (deriv (θ j) s) s :=
      ((hθ j).differentiable (by simp) s).hasDerivAt
    have hΘd : HasFDerivAt Θ ((deriv (θ j) s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) :=
      (hθd.comp_hasFDerivAt (s, t) hasFDerivAt_fst).prodMk hasFDerivAt_snd
    have hΘm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Θ (s, t) :=
      hΘd.differentiableAt.mdifferentiableAt
    have hbd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b (τ j)) (Θ (s, t)) :=
      (h1 (τ j)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (s, t) hbd hΘm
    rw [mfderiv_eq_fderiv, hΘd.fderiv] at hcomp
    change Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b (τ j) ∘ Θ) (s, t))
    rw [hcomp]
    have hinjΘ : Function.Injective ((deriv (θ j) s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
      intro a a' haa
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 haa
      have e1' : deriv (θ j) s * a.1 = deriv (θ j) s * a'.1 := e1
      exact Prod.ext (mul_left_cancel₀ (hθ' j s) e1') e2
    exact (h3 (τ j) (θ j s) t ht).comp hinjΘ
  · change b (τ j) (θ j s, t) = b (τ j') (θ j' s', t') at heq
    obtain ⟨hjj, htt, hk⟩ := h4 (τ j) (τ j') _ t _ t' ht ht' heq
    have hj : j = j' := τ.injective hjj
    subst hj
    exact ⟨rfl, htt, hinj j s s' hk⟩

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- Bands of period `1` read in new parameters along the cores, with the bands renumbered, sweep
out the same set, when every parameter is reached up to an integer. -/
theorem bandSet_reparam {n n' : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hper : ∀ i s t, b i (s + 1, t) = b i (s, t)) (τ : Fin n' ≃ Fin n) {θ : Fin n' → ℝ → ℝ}
    (hsurj : ∀ j u, ∃ s, ∃ k : ℤ, θ j s = u + k) :
    bandSet (fun j (p : ℝ × ℝ) => b (τ j) (θ j p.1, p.2)) = bandSet b := by
  ext x
  constructor
  · rintro ⟨j, s, t, ht, rfl⟩
    exact ⟨τ j, θ j s, t, ht, rfl⟩
  · rintro ⟨i, u, t, ht, rfl⟩
    obtain ⟨s, k, hk⟩ := hsurj (τ.symm i) u
    refine ⟨τ.symm i, s, t, ht, ?_⟩
    change b (τ (τ.symm i)) (θ (τ.symm i) s, t) = b i (u, t)
    rw [hk, τ.apply_symm_apply]
    exact Skein.apply_add_int_of_periodic (hper i) k u t

/-! ### The span -/

/-- Every framed link with the cores of one core system has the cores of any core system with
the same core points: its bands are read in the parameters of the second system. -/
theorem coreSpan_le_of_iUnion_range_eq [T2Space M] (o : Manifold.Orientation I M) (R : Type*)
    [CommRing R] (A : Rˣ) {n n' : ℕ} {c : Fin n → ℝ → M} {c' : Fin n' → ℝ → M}
    (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c')
    (h : (⋃ i, Set.range (c i)) = ⋃ j, Set.range (c' j)) :
    coreSpan o R A c ≤ coreSpan o R A c' := by
  obtain ⟨τ, θ, hθ, hθ', hcomp, hsub⟩ := hc.exists_reparam hc' h
  refine Submodule.span_le.2 ?_
  rintro x ⟨b, L, hb, hL, hcore, rfl⟩
  have hcP : ∀ i (k : ℤ) s, c i (s + k) = c i s := fun i k s => by
    have hP : Function.Periodic (c i) 1 := hc.2.1 i
    simpa using (hP.int_mul k) s
  have hper : ∀ j s, ∃ k : ℤ, θ j (s + 1) = θ j s + k := fun j s =>
    (hc.2.2.2.1 (τ j) (τ j) (θ j s) (θ j (s + 1)) (by rw [← hcomp, ← hcomp, hc'.2.1])).2
  have hinj : ∀ j s s', (∃ k : ℤ, θ j s' = θ j s + k) → ∃ k : ℤ, s' = s + k := by
    rintro j s s' ⟨k, hk⟩
    refine (hc'.2.2.2.1 j j s s' ?_).2
    rw [hcomp, hcomp, hk, hcP]
  have hsurj : ∀ j u, ∃ s, ∃ k : ℤ, θ j s = u + k := fun j u => by
    obtain ⟨s, hs⟩ := hsub j (Set.mem_range_self u)
    rw [hcomp] at hs
    exact ⟨s, (hc.2.2.2.1 (τ j) (τ j) u (θ j s) hs.symm).2⟩
  refine Submodule.subset_span ⟨fun j (p : ℝ × ℝ) => b (τ j) (θ j p.1, p.2), L,
    isBandFamily_reparam hb τ hθ hθ' hper hinj, ?_, fun j s => ?_, rfl⟩
  · rw [hL, bandSet_reparam hb.2.1 τ hsurj]
  · change b (τ j) (θ j s, 0) = c' j s
    rw [hcore, hcomp]

/-- **The span of the links with given cores depends only on the set of core points.**  Two core
systems whose curves cover the same subset of `M` (they may be numbered, oriented and
parametrised differently) have the same framed links, hence the same span. -/
theorem coreSpan_eq_of_iUnion_range_eq [T2Space M] (o : Manifold.Orientation I M) (R : Type*)
    [CommRing R] (A : Rˣ) {n n' : ℕ} {c : Fin n → ℝ → M} {c' : Fin n' → ℝ → M}
    (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c')
    (h : (⋃ i, Set.range (c i)) = ⋃ j, Set.range (c' j)) :
    coreSpan o R A c = coreSpan o R A c' :=
  le_antisymm (coreSpan_le_of_iUnion_range_eq o R A hc hc' h)
    (coreSpan_le_of_iUnion_range_eq o R A hc' hc h.symm)

end Skein.Fibred
