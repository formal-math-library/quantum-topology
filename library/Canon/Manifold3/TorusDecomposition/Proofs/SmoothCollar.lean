/-
Smooth collars of smooth surfaces with topological collars.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Smooth collars of two-sided smooth surfaces

A smooth compact surface in a smooth three-manifold that separates an open set topologically
into two sides, each adherent to the whole surface, has a smooth collar on the same sides: local
defining functions signed by the sides are added up with a partition of unity, and a flow across
the level of the sum gives the collar.

## Main results

* `NormalSurfaces.TorusIsotopy.injective_mfderiv_of_isImmersionAt`: immersions have injective
  differentials, for any models.
* `NormalSurfaces.TorusIsotopy.exists_smoothCollar`: the collar.
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusIsotopy

section Immersion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N]

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The differential of an immersion is injective. -/
theorem injective_mfderiv_of_isImmersionAt {f : M → N} {x : M}
    (hf : Manifold.IsImmersionAt I J ∞ f x) : Injective (mfderiv I J f x) := by
  obtain ⟨F, _, _, h⟩ := hf
  set φ := h.domChart
  set ψ := h.codChart
  have hφm : φ ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) h.domChart_mem_maximalAtlas
  have hψm : ψ ∈ IsManifold.maximalAtlas J 1 N :=
    IsManifold.maximalAtlas_subset_of_le (by simp) h.codChart_mem_maximalAtlas
  have hx : x ∈ φ.source := h.mem_domChart_source
  have hφd : φ.MDifferentiable I I :=
    ⟨fun y hy => (mdifferentiableAt_of_mem_maximalAtlas hφm hy).mdifferentiableWithinAt,
      fun y hy => (mdifferentiableAt_symm_of_mem_maximalAtlas hφm hy).mdifferentiableWithinAt⟩
  have hfd : MDifferentiableAt I J f x := h.contMDiffAt.mdifferentiableAt (by simp)
  have hψd : MDifferentiableAt J 𝓘(ℝ, E') (ψ.extend J) (f x) :=
    (ψ.contMDiffAt_extend hψm h.mem_codChart_source).mdifferentiableAt one_ne_zero
  let ι : E →L[ℝ] E' := (h.equiv : (E × F) →L[ℝ] E').comp (ContinuousLinearMap.inl ℝ E F)
  have hι : Injective ι := fun u v huv => by simpa using h.equiv.injective huv
  have heq : (ψ.extend J ∘ f) =ᶠ[𝓝 x] (ι ∘ φ.extend I) := by
    filter_upwards [φ.open_source.mem_nhds hx] with y hy
    have hy' : y ∈ (φ.extend I).source := by rwa [φ.extend_source]
    have := h.writtenInCharts ((φ.extend I).map_source hy')
    simpa [ι, ψ, φ, show h.domChart.symm (h.domChart y) = y from φ.left_inv hy] using this
  have hφe : HasMFDerivAt I 𝓘(ℝ, E) (φ.extend I) x
      ((ContinuousLinearMap.id ℝ E).comp (mfderiv I I φ x)) :=
    I.hasMFDerivAt.comp x (hφd.mdifferentiableAt hx).hasMFDerivAt
  have h1 : HasMFDerivAt I 𝓘(ℝ, E') (ψ.extend J ∘ f) x
      ((mfderiv J 𝓘(ℝ, E') (ψ.extend J) (f x)).comp (mfderiv I J f x)) :=
    hψd.hasMFDerivAt.comp x hfd.hasMFDerivAt
  have h2 := (ι.hasFDerivAt.hasMFDerivAt.comp x hφe).congr_of_eventuallyEq heq
  intro u v huv
  have e := DFunLike.congr_fun (h1.mfderiv.symm.trans h2.mfderiv)
  refine hφd.mfderiv_injective hx (hι ?_)
  exact (e u).symm.trans ((congrArg _ huv).trans (e v))

end Immersion

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The derivative of a function along a curve. -/
private theorem hasDerivAt_comp_curve {k : N → ℝ} {γ : ℝ → N}
    (hk : MDifferentiableAt (𝓡 3) 𝓘(ℝ) k (γ 0)) (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 3) γ 0) :
    HasDerivAt (k ∘ γ)
      ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ) k (γ 0))
        ((show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ) (𝓡 3) γ 0) 1)) 0 := by
  let Dk : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ) k (γ 0)
  let Dγ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ) (𝓡 3) γ 0
  have h : HasFDerivAt (k ∘ γ) (Dk.comp Dγ) 0 :=
    (hk.hasMFDerivAt.comp (0 : ℝ) hγ.hasMFDerivAt).hasFDerivAt
  exact h.hasDerivAt

variable [IsManifold (𝓡 3) ∞ N]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {f : S → N} {O P : Set N}

omit [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 2) ∞ S] in
/-- A smooth curve crossing a surface transversely at a point where a function vanishing on the
surface is regular crosses the levels of the function. -/
private theorem mfderiv_apply_ne_zero (hfs : ContMDiff (𝓡 2) (𝓡 3) ∞ f) {w : S}
    (hfd : Injective (mfderiv (𝓡 2) (𝓡 3) f w)) {g h : N → ℝ}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ) g (f w)) (hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ) h (f w))
    (hg0 : g ∘ f =ᶠ[𝓝 w] fun _ => 0) (hh0 : h ∘ f =ᶠ[𝓝 w] fun _ => 0)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ) h (f w) ≠ 0) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : mfderiv (𝓡 3) 𝓘(ℝ) g (f w) v ≠ (0 : ℝ)) :
    mfderiv (𝓡 3) 𝓘(ℝ) h (f w) v ≠ (0 : ℝ) := by
  let Df : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) (𝓡 3) f w
  have hkill : ∀ k : N → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ) k (f w) →
      k ∘ f =ᶠ[𝓝 w] (fun _ => 0) → ∀ u, mfderiv (𝓡 3) 𝓘(ℝ) k (f w) (Df u) = (0 : ℝ) :=
    fun k hk h0 u => by
      have e := (mfderiv_comp w hk ((hfs w).mdifferentiableAt (by simp))).symm.trans
        (h0.mfderiv_eq.trans mfderiv_const)
      exact DFunLike.congr_fun e u
  intro hv0
  let Dh : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ) h (f w)
  let p : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := LinearMap.range Df.toLinearMap
  have hDf : Injective Df.toLinearMap := hfd
  have hp : Module.finrank ℝ p = 2 := by
    show Module.finrank ℝ (LinearMap.range Df.toLinearMap) = 2
    rw [LinearMap.finrank_range_of_inj hDf, finrank_euclideanSpace_fin]
  have hvp : v ∉ p := fun ⟨u, hu⟩ => hv (hu ▸ hkill g hg hg0 u)
  have htop : p ⊔ Submodule.span ℝ {v} = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rw [finrank_euclideanSpace_fin]
    have : p < p ⊔ Submodule.span ℝ {v} := left_lt_sup.2 fun hle =>
      hvp (hle (Submodule.mem_span_singleton_self v))
    have := Submodule.finrank_lt_finrank_of_lt this
    omega
  refine hreg (show Dh = 0 from ContinuousLinearMap.ext fun u => ?_)
  obtain ⟨_, ⟨a, rfl⟩, _, hb, rfl⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : u ∈ _)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
  show Dh (Df a + c • v) = 0
  rw [map_add, map_smul, show Dh v = 0 from hv0, show Dh (Df a) = 0 from hkill h hh hh0 a,
    smul_zero, add_zero]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] in
/-- In a box about a point of the surface the chart coordinate that cuts out the surface is
signed by the sides. -/
private theorem exists_sign {ψc : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
    {l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {w : S} {ρ : ℝ} (hρ : 0 < ρ)
    (hfw : f w ∈ ψc.source) (hB : Metric.ball (ψc (f w)) ρ ⊆ ψc.target)
    (hzero : ∀ z ∈ ψc.source ∩ ψc ⁻¹' Metric.ball (ψc (f w)) ρ, l (ψc z) = 0 ↔ z ∈ range f)
    (hVO : ψc.source ∩ ψc ⁻¹' Metric.ball (ψc (f w)) ρ ⊆ O)
    (hP : IsOpen P) (hN : IsOpen (O \ (P ∪ range f))) (hPf : Disjoint P (range f))
    (hPcl : range f ⊆ closure P) (hNcl : range f ⊆ closure (O \ (P ∪ range f))) :
    ∃ σ : ℝ, (∃ a, (σ • l) a = 1) ∧ ∀ z ∈ ψc.source ∩ ψc ⁻¹' Metric.ball (ψc (f w)) ρ,
      (0 < σ * l (ψc z) ↔ z ∈ P) ∧ (σ * l (ψc z) = 0 ↔ z ∈ range f) := by
  set B := Metric.ball (ψc (f w)) ρ
  set V := ψc.source ∩ ψc ⁻¹' B
  have hV : IsOpen V := ψc.isOpen_inter_preimage Metric.isOpen_ball
  have hdisj : Disjoint P (O \ (P ∪ range f)) :=
    disjoint_left.2 fun z hz hz' => hz'.2 (.inl hz)
  -- each half of the box lies on one side
  have hhalf : ∀ s : ℝ, s ≠ 0 → ∀ Q : Set N, (Q = P ∨ Q = O \ (P ∪ range f)) →
      ∀ p ∈ V, p ∈ Q → 0 < s * l (ψc p) → ∀ z ∈ V, 0 < s * l (ψc z) → z ∈ Q := by
    intro s hs Q hQ p hp hpQ hsp z hz hsz
    set D := ψc.symm '' (B ∩ {z | 0 < (s • l) z})
    have hD : IsPreconnected D :=
      ((convex_ball _ _).inter (convex_halfSpace_gt (s • l).isLinear 0)).isPreconnected.image _
        (ψc.continuousOn_symm.mono fun z hz => hB hz.1)
    have hmem : ∀ r ∈ V, 0 < s * l (ψc r) → r ∈ D := fun r hr hsr =>
      ⟨ψc r, ⟨hr.2, hsr⟩, ψc.left_inv hr.1⟩
    have hcover : D ⊆ P ∪ O \ (P ∪ range f) := by
      rintro r ⟨x, hx, rfl⟩
      have hxV : ψc.symm x ∈ V := ⟨ψc.map_target (hB hx.1), by
        rw [mem_preimage, ψc.right_inv (hB hx.1)]; exact hx.1⟩
      refine or_iff_not_imp_left.2 fun hxP => ⟨hVO hxV, ?_⟩
      rintro (h | h)
      · exact hxP h
      · have h0 := (hzero _ hxV).2 h
        rw [ψc.right_inv (hB hx.1)] at h0
        have hx2 : 0 < s * l x := hx.2
        rw [h0, mul_zero] at hx2
        exact hx2.false
    rcases hD.subset_or_subset hP hN hdisj hcover with h | h <;> rcases hQ with rfl | rfl
    · exact h (hmem z hz hsz)
    · exact absurd hpQ (disjoint_left.1 hdisj (h (hmem p hp hsp)))
    · exact absurd (h (hmem p hp hsp)) (disjoint_left.1 hdisj hpQ)
    · exact h (hmem z hz hsz)
  -- points of the two sides near the centre
  have hwV : f w ∈ V := ⟨hfw, Metric.mem_ball_self hρ⟩
  obtain ⟨p, hpV, hpP⟩ := mem_closure_iff.1 (hPcl ⟨w, rfl⟩) V hV hwV
  obtain ⟨q, hqV, hqN⟩ := mem_closure_iff.1 (hNcl ⟨w, rfl⟩) V hV hwV
  set σ := l (ψc p)
  have hσ0 : σ ≠ 0 := fun h => disjoint_left.1 hPf hpP ((hzero p hpV).1 h)
  have hσ : 0 < σ * l (ψc p) := mul_self_pos.2 hσ0
  have hq : 0 < -σ * l (ψc q) := by
    rcases lt_trichotomy (σ * l (ψc q)) 0 with h | h | h
    · linarith
    · exact absurd ((hzero q hqV).1 ((mul_eq_zero.1 h).resolve_left hσ0)) fun h => hqN.2 (.inr h)
    · exact absurd hqN (disjoint_left.1 hdisj (hhalf σ hσ0 P (.inl rfl) p hpV hpP hσ q hqV h))
  have hsign : ∀ z ∈ V, (0 < σ * l (ψc z) ↔ z ∈ P) ∧ (σ * l (ψc z) = 0 ↔ z ∈ range f) := by
    refine fun z hz => ⟨⟨fun h => hhalf σ hσ0 P (.inl rfl) p hpV hpP hσ z hz h, fun hzP => ?_⟩,
      (mul_eq_zero.trans (or_iff_right hσ0)).trans (hzero z hz)⟩
    rcases lt_trichotomy (σ * l (ψc z)) 0 with h | h | h
    · exact absurd (hhalf (-σ) (neg_ne_zero.2 hσ0) _ (.inr rfl) q hqV hqN hq z hz (by linarith))
        (disjoint_left.1 hdisj hzP)
    · exact absurd ((hzero z hz).1 ((mul_eq_zero.1 h).resolve_left hσ0)) (disjoint_left.1 hPf hzP)
    · exact h
  exact ⟨σ, ⟨(σ * l (ψc p))⁻¹ • ψc p, by
    simp only [map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hσ.ne'⟩, hsign⟩

omit [IsManifold (𝓡 3) ∞ N] [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] in
/-- A linear function that is not zero, read in a chart, is regular, and rises at unit speed along
a curve through each point. -/
private theorem regular_of_linear {ψc : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
    (hψm : ψc ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N) {V : Set N} (hV : V ⊆ ψc.source)
    (k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) {a : EuclideanSpace ℝ (Fin 3)} (ha : k a = 1) :
    (∀ z ∈ V, mfderiv (𝓡 3) 𝓘(ℝ) (fun z => k (ψc z)) z ≠ 0) ∧ ∀ z ∈ V, k (ψc z) = 0 →
      ∃ γ : ℝ → N, γ 0 = z ∧ MDifferentiableAt 𝓘(ℝ) (𝓡 3) γ 0 ∧
        HasDerivAt ((fun z => k (ψc z)) ∘ γ) 1 0 ∧ ∀ᶠ t in 𝓝 0, k (ψc (γ t)) = t := by
  have hcurve : ∀ z ∈ V, ∃ γ : ℝ → N, γ 0 = z ∧ MDifferentiableAt 𝓘(ℝ) (𝓡 3) γ 0 ∧
      ∀ᶠ t in 𝓝 0, k (ψc (γ t)) = k (ψc z) + t := fun z hz => by
    have hl0 : ψc z + (0 : ℝ) • a = ψc z := by simp
    refine ⟨fun t => ψc.symm (ψc z + t • a), by simp [ψc.left_inv (hV hz)], ?_, ?_⟩
    · refine MDifferentiableAt.comp 0 ((contMDiffAt_symm_of_mem_maximalAtlas hψm
        (by rw [hl0]; exact ψc.map_source (hV hz))).mdifferentiableAt (by simp)) ?_
      exact ((contMDiff_const.add (contMDiff_id.smul contMDiff_const)) 0).mdifferentiableAt
        (n := ∞) (by simp)
    · filter_upwards [(show Continuous fun t : ℝ => ψc z + t • a by fun_prop).continuousAt
        (x := (0 : ℝ)) |>.eventually_mem (ψc.open_target.mem_nhds (by
          rw [hl0]; exact ψc.map_source (hV hz)))] with t ht
      rw [ψc.right_inv ht, map_add, map_smul, ha, smul_eq_mul, mul_one]
  refine ⟨fun z hz hd => ?_, fun z hz hz0 => ?_⟩
  · obtain ⟨γ, rfl, hγ, hγh⟩ := hcurve z hz
    have h1 : HasDerivAt (fun t => k (ψc (γ t))) 1 0 :=
      ((hasDerivAt_id' 0).const_add _).congr_of_eventuallyEq hγh
    have hsm : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun z => k (ψc z)) (γ 0) :=
      ((k.contMDiff _).comp _
        (contMDiffAt_of_mem_maximalAtlas hψm (hV hz))).mdifferentiableAt (by simp)
    have h2 := (hasDerivAt_comp_curve hsm hγ).unique h1
    have hd' : (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
        mfderiv (𝓡 3) 𝓘(ℝ) (fun z => k (ψc z)) (γ 0)) = 0 := hd
    rw [hd'] at h2
    exact zero_ne_one h2
  · obtain ⟨γ, hγ0, hγ, hγh⟩ := hcurve z hz
    have h' : ∀ᶠ t in 𝓝 (0 : ℝ), k (ψc (γ t)) = t := hγh.mono fun t ht => by
      rw [ht, show k (ψc z) = 0 from hz0, zero_add]
    exact ⟨γ, hγ0, hγ, (hasDerivAt_id' 0).congr_of_eventuallyEq h', h'⟩

/-- Near a point of the surface there is a defining function signed by the sides, and a curve
through the point along which it rises at unit speed. -/
private theorem exists_localFunction (hf : IsEmbedding f) (hfs : ContMDiff (𝓡 2) (𝓡 3) ∞ f)
    (hfd : ∀ w, Injective (mfderiv (𝓡 2) (𝓡 3) f w)) (hO : IsOpen O) (hfO : range f ⊆ O)
    (hP : IsOpen P) (hN : IsOpen (O \ (P ∪ range f))) (hPf : Disjoint P (range f))
    (hPcl : range f ⊆ closure P) (hNcl : range f ⊆ closure (O \ (P ∪ range f))) (w : S) :
    ∃ (V : Set N) (h : N → ℝ), IsOpen V ∧ f w ∈ V ∧ V ⊆ O ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ h V ∧
      (∀ z ∈ V, (0 < h z ↔ z ∈ P) ∧ (h z = 0 ↔ z ∈ range f)) ∧
      (∀ z ∈ V, mfderiv (𝓡 3) 𝓘(ℝ) h z ≠ 0) ∧ ∀ z ∈ V, h z = 0 →
        ∃ γ : ℝ → N, γ 0 = z ∧ MDifferentiableAt 𝓘(ℝ) (𝓡 3) γ 0 ∧
          HasDerivAt (h ∘ γ) 1 0 ∧ ∀ᶠ t in 𝓝 0, h (γ t) = t := by
  obtain ⟨F, _, _, hi⟩ := Manifold.isImmersionAt_of_injective_mfderiv (by simp) univ_mem
    hfs.contMDiffOn (hfd w)
  set φ := hi.domChart
  set ψc := hi.codChart
  set L := hi.equiv
  have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2) × F) :=
    L.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ F :=
    Module.Finite.of_surjective (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) F) Prod.snd_surjective
  have hF : Module.finrank ℝ F = Module.finrank ℝ ℝ := by
    have := L.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at this
    rw [Module.finrank_self]
    omega
  let l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (ContinuousLinearEquiv.ofFinrankEq hF :
    F →L[ℝ] ℝ).comp ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) F).comp
      (L.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × F))
  have hl : ∀ z, l z = 0 ↔ (L.symm z).2 = 0 := fun z =>
    (ContinuousLinearEquiv.ofFinrankEq hF).map_eq_zero_iff
  have hw : w ∈ φ.source := hi.mem_domChart_source
  have hfw : f w ∈ ψc.source := hi.mem_codChart_source
  have hwr : ∀ u ∈ φ.target, ψc (f (φ.symm u)) = L (u, 0) := fun u hu => by
    have hm : u ∈ (hi.domChart.extend (𝓡 2)).target := by simpa [φ] using hu
    simpa [φ, ψc, L] using hi.writtenInCharts hm
  have hwc : L.symm (ψc (f w)) = (φ w, 0) := by
    conv_lhs => rw [← φ.left_inv hw, hwr _ (φ.map_source hw), L.symm_apply_apply]
  -- the box
  obtain ⟨O', hO', hOeq⟩ := hf.isInducing.isOpen_iff.1 φ.open_source
  have hwO : f w ∈ O' := (Set.ext_iff.1 hOeq w).2 hw
  obtain ⟨ρ, hρ, hρB⟩ := Metric.isOpen_iff.1
    ((ψc.isOpen_inter_preimage_symm (hO'.inter hO)).inter
      (φ.open_target.preimage (continuous_fst.comp L.symm.continuous))) (ψc (f w))
    ⟨⟨ψc.map_source hfw, show ψc.symm (ψc (f w)) ∈ O' ∩ O by
        rw [ψc.left_inv hfw]; exact ⟨hwO, hfO ⟨w, rfl⟩⟩⟩,
      show (L.symm (ψc (f w))).1 ∈ φ.target by rw [hwc]; exact φ.map_source hw⟩
  set B := Metric.ball (ψc (f w)) ρ
  let V := ψc.source ∩ ψc ⁻¹' B
  have hzero : ∀ z ∈ V, l (ψc z) = 0 ↔ z ∈ range f := fun z hz => by
    obtain ⟨⟨-, (hzO : ψc.symm (ψc z) ∈ O'), -⟩, (hzT : (L.symm (ψc z)).1 ∈ φ.target)⟩ := hρB hz.2
    rw [hl]
    refine ⟨fun h => ⟨φ.symm (L.symm (ψc z)).1, ψc.injOn ?_ hz.1 ?_⟩, ?_⟩
    · exact hi.source_subset_preimage_source (φ.map_target hzT)
    · rw [hwr _ hzT, ← h, L.apply_symm_apply]
    · rintro ⟨u, rfl⟩
      rw [ψc.left_inv hz.1] at hzO
      have hu : u ∈ φ.source := (Set.ext_iff.1 hOeq u).1 hzO
      rw [← φ.left_inv hu, hwr _ (φ.map_source hu), L.symm_apply_apply]
  have hV : IsOpen V := ψc.isOpen_inter_preimage Metric.isOpen_ball
  have hVO : V ⊆ O := fun z hz => by
    have h : ψc.symm (ψc z) ∈ O := (hρB hz.2).1.2.2
    rwa [ψc.left_inv hz.1] at h
  obtain ⟨σ, ⟨a, ha⟩, hsign⟩ := exists_sign hρ hfw (fun z hz => (hρB hz).1.1) hzero hVO hP hN
    hPf hPcl hNcl
  have hψm : ψc ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N := hi.codChart_mem_maximalAtlas
  exact ⟨V, fun z => (σ • l) (ψc z), hV, ⟨hfw, Metric.mem_ball_self hρ⟩, hVO,
    (σ • l).contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hψm).mono fun z hz => hz.1),
    hsign, regular_of_linear hψm (fun z hz => hz.1) (σ • l) ha⟩

omit [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 2) ∞ S] in
/-- Two defining functions signed by the same side rise along the same crossing curves. -/
private theorem deriv_pos_of_sign (hfs : ContMDiff (𝓡 2) (𝓡 3) ∞ f) {u : S}
    (hfd : Injective (mfderiv (𝓡 2) (𝓡 3) f u)) {γ : ℝ → N} (hγ0 : γ 0 = f u)
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 3) γ 0) {g h : N → ℝ}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ) g (f u)) (hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ) h (f u))
    (hg0 : g ∘ f =ᶠ[𝓝 u] fun _ => 0) (hh0 : h ∘ f =ᶠ[𝓝 u] fun _ => 0)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ) h (f u) ≠ 0) (hγg : ∀ᶠ t in 𝓝 0, g (γ t) = t)
    (hsign : ∀ᶠ z in 𝓝 (f u), 0 < g z → 0 < h z) :
    0 < (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ) h (f u))
      ((show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ) (𝓡 3) γ 0) 1) := by
  have hchain : ∀ k : N → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ) k (f u) → HasDerivAt (k ∘ γ)
      ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ) k (f u))
        ((show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ) (𝓡 3) γ 0) 1)) 0 := fun k hk => by
    rw [← hγ0] at hk ⊢
    exact hasDerivAt_comp_curve hk hγ
  have hvg := (hchain g hg).unique ((hasDerivAt_id' 0).congr_of_eventuallyEq hγg)
  have hne := mfderiv_apply_ne_zero hfs hfd hg hh hg0 hh0 hreg
    (v := (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ) (𝓡 3) γ 0) 1)
    fun h0 => one_ne_zero (hvg.symm.trans h0)
  refine lt_of_le_of_ne ?_ fun e => hne e.symm
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (((hchain h hh).tendsto_slope).mono_left
    (nhdsWithin_mono 0 fun t (ht : 0 < t) => ne_of_gt ht)) ?_
  filter_upwards [nhdsWithin_le_nhds (hγ.continuousAt.eventually (hγ0.symm ▸ hsign)),
    nhdsWithin_le_nhds hγg, self_mem_nhdsWithin] with t ht hth (htpos : 0 < t)
  have hp : 0 < h (γ t) := ht (by rw [hth]; exact htpos)
  simp only [slope, Function.comp_apply, sub_zero, hγ0,
    show h (f u) = 0 from hh0.self_of_nhds, vsub_eq_sub, smul_eq_mul]
  positivity

/-- A function near the surface, regular on it and signed by the sides. -/
private theorem exists_sideFunction [T2Space N] [CompactSpace S] (hf : IsEmbedding f)
    (hfs : ContMDiff (𝓡 2) (𝓡 3) ∞ f) (hfd : ∀ w, Injective (mfderiv (𝓡 2) (𝓡 3) f w))
    (hO : IsOpen O) (hfO : range f ⊆ O) (hP : IsOpen P) (hN : IsOpen (O \ (P ∪ range f)))
    (hPf : Disjoint P (range f)) (hPcl : range f ⊆ closure P)
    (hNcl : range f ⊆ closure (O \ (P ∪ range f))) :
    ∃ (W : Set N) (H : N → ℝ), IsOpen W ∧ range f ⊆ W ∧ W ⊆ O ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ H W ∧ (∀ z ∈ range f, mfderiv (𝓡 3) 𝓘(ℝ) H z ≠ 0) ∧
      ∀ z ∈ W, (0 < H z ↔ z ∈ P) ∧ (z ∈ range f → H z = 0) := by
  classical
  choose V h hV hwV hVO hhs hsign hreg hcurve using
    exists_localFunction hf hfs hfd hO hfO hP hN hPf hPcl hNcl
  choose χ hχ using fun w : S =>
    ((SmoothBumpFunction.nhds_basis_support (I := 𝓡 3) ((hV w).mem_nhds (hwV w))).ex_mem)
  obtain ⟨s, hs⟩ := (isCompact_range hfs.continuous).elim_finite_subcover
    (fun w => {z | 0 < χ w z}) (fun w => isOpen_lt continuous_const (χ w).continuous) fun z hz => by
      obtain ⟨w, rfl⟩ := hz
      exact mem_iUnion.2 ⟨w, show 0 < χ w (f w) by rw [(χ w).eq_one]; exact one_pos⟩
  let H : N → ℝ := fun z => ∑ w ∈ s, χ w z * h w z
  have hterm : ∀ w, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun z => χ w z * h w z := fun w z => by
    by_cases hz : z ∈ tsupport (χ w)
    · exact (χ w).contMDiff.contMDiffAt.mul
        ((hhs w).contMDiffAt ((hV w).mem_nhds (hχ w hz)))
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
      rw [hy]
      simp
  refine ⟨⋃ w ∈ s, {z | 0 < χ w z}, H,
    isOpen_biUnion fun w _ => isOpen_lt continuous_const (χ w).continuous, hs,
    fun z hz => ?_, (contMDiff_finsetSum fun w _ => hterm w).contMDiffOn, ?_, fun z hz => ?_⟩
  · obtain ⟨w, -, hw⟩ := mem_iUnion₂.1 hz
    exact hVO w (hχ w (subset_tsupport _ (ne_of_gt (show 0 < χ w z from hw))))
  · rintro _ ⟨u, rfl⟩ hd
    obtain ⟨j, hjs, hju⟩ := mem_iUnion₂.1 (hs ⟨u, rfl⟩)
    have hsupp : ∀ w, χ w (f u) ≠ 0 → f u ∈ V w := fun w hw => hχ w (subset_tsupport _ hw)
    have hh0 : ∀ w, f u ∈ V w → h w ∘ f =ᶠ[𝓝 u] fun _ => 0 := fun w hw => by
      filter_upwards [hfs.continuous.continuousAt.eventually_mem ((hV w).mem_nhds hw)] with x hx
      exact (hsign w _ hx).2.2 ⟨x, rfl⟩
    have hju' : f u ∈ V j := hsupp j hju.ne'
    obtain ⟨γ, hγ0, hγ, -, hγh⟩ := hcurve j (f u) hju' (hh0 j hju').self_of_nhds
    have hmd : ∀ w, f u ∈ V w → MDifferentiableAt (𝓡 3) 𝓘(ℝ) (h w) (f u) := fun w hw =>
      ((hhs w).contMDiffAt ((hV w).mem_nhds hw)).mdifferentiableAt (by simp)
    let v : EuclideanSpace ℝ (Fin 3) :=
      (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ) (𝓡 3) γ 0) 1
    let D : (N → ℝ) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun k => mfderiv (𝓡 3) 𝓘(ℝ) k (f u)
    have hchain : ∀ k : N → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ) k (f u) →
        HasDerivAt (k ∘ γ) (D k v) 0 := fun k hk => by
      show HasDerivAt (k ∘ γ) ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
        mfderiv (𝓡 3) 𝓘(ℝ) k (f u)) v) 0
      rw [← hγ0] at hk ⊢
      exact hasDerivAt_comp_curve hk hγ
    have hvw : ∀ w, f u ∈ V w → 0 < D (h w) v := fun w hw =>
      deriv_pos_of_sign hfs (hfd u) hγ0 hγ (hmd j hju') (hmd w hw) (hh0 j hju') (hh0 w hw)
        (hreg w _ hw) hγh (by
          filter_upwards [((hV j).inter (hV w)).mem_nhds ⟨hju', hw⟩] with z hz hpos
          exact (hsign w z hz.2).1.2 ((hsign j z hz.1).1.1 hpos))
    have hsum : HasDerivAt (H ∘ γ)
        (∑ w ∈ s, χ w (f u) * D (h w) v) 0 := by
      refine HasDerivAt.fun_sum fun w _ => ?_
      by_cases hw : f u ∈ V w
      · have e := (hchain _ ((χ w).contMDiff.mdifferentiableAt (by simp))).mul (hchain _ (hmd w hw))
        refine e.congr_deriv ?_
        simp [hγ0, (show h w (f u) = 0 from (hh0 w hw).self_of_nhds)]
      · have hz : χ w (f u) = 0 := by_contra fun h => hw (hsupp w h)
        rw [hz, zero_mul]
        refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
        have hev := (show ContinuousAt γ 0 from hγ.continuousAt).eventually
          (hγ0.symm ▸ notMem_tsupport_iff_eventuallyEq.1 fun h => hw (hχ w h))
        filter_upwards [hev] with t ht
        simp [ht]
    have hzero := (hchain H ((contMDiff_finsetSum fun w _ => hterm w).mdifferentiableAt
      (by simp))).unique hsum
    rw [show D H = 0 from hd] at hzero
    refine (Finset.sum_pos' (fun w _ => ?_) ⟨j, hjs, ?_⟩).ne hzero
    · by_cases hw : χ w (f u) = 0
      · rw [hw, zero_mul]
      · exact (mul_pos ((χ w).nonneg.lt_of_ne' hw) (hvw w (hsupp w hw))).le
    · exact mul_pos hju (hvw j hju')
  · obtain ⟨j, hjs, hjp⟩ := mem_iUnion₂.1 hz
    have hmem : ∀ w, χ w z ≠ 0 → z ∈ V w := fun w hw => hχ w (subset_tsupport _ hw)
    refine ⟨⟨fun hpos => ?_, fun hzP => ?_⟩, fun hzf => Finset.sum_eq_zero fun w _ => ?_⟩
    · obtain ⟨w, -, hw⟩ := Finset.exists_lt_of_sum_lt (s := s) (f := fun _ => (0 : ℝ))
        (g := fun w => χ w z * h w z) (by simpa using hpos)
      have hχw : χ w z ≠ 0 := fun h0 => by simp [h0] at hw
      exact (hsign w z (hmem w hχw)).1.1 (pos_of_mul_pos_right hw (χ w).nonneg)
    · refine Finset.sum_pos' (fun w _ => ?_) ⟨j, hjs, ?_⟩
      · by_cases hw : χ w z = 0
        · simp [hw]
        · exact mul_nonneg (χ w).nonneg ((hsign w z (hmem w hw)).1.2 hzP).le
      · exact mul_pos hjp ((hsign j z (hmem j hjp.ne')).1.2 hzP)
    · by_cases hw : χ w z = 0
      · simp [hw]
      · rw [(hsign w z (hmem w hw)).2.2 hzf, mul_zero]

/-- **A smooth surface with two topological sides has a smooth collar on the same sides**, inside
a given open set. -/
theorem exists_smoothCollar [T2Space N] [CompactSpace S] (hf : IsEmbedding f)
    (hfs : ContMDiff (𝓡 2) (𝓡 3) ∞ f) (hfd : ∀ w, Injective (mfderiv (𝓡 2) (𝓡 3) f w))
    (hO : IsOpen O) (hfO : range f ⊆ O) (hP : IsOpen P) (hN : IsOpen (O \ (P ∪ range f)))
    (hPf : Disjoint P (range f)) (hPcl : range f ⊆ closure P)
    (hNcl : range f ⊆ closure (O \ (P ∪ range f))) :
    ∃ c : S × ℝ → N, IsOpenEmbedding c ∧ ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c ∧
      (∀ p, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c p) ∧ (∀ y, c (y, 0) = f y) ∧
      range c ⊆ O ∧ ∀ p : S × ℝ, c p ∈ P ↔ 0 < p.2 := by
  obtain ⟨W, H, hW, hfW, hWO, hH, hreg, hsign⟩ :=
    exists_sideFunction hf hfs hfd hO hfO hP hN hPf hPcl hNcl
  have hz : ∀ x ∈ range f, H x = 0 := fun x hx => (hsign x (hfW hx)).2 hx
  obtain ⟨Φ, X, δ, Ω, hc, hfΩ, hΩW, hδ⟩ := Canon.exists_isFlowCollar hW hH
    (isCompact_range hfs.continuous) hfW hreg hz
  let τ : ℝ → ℝ := fun t => δ / 2 * Real.arctan t
  have hτ : ContDiff ℝ ∞ τ := contDiff_const.mul Real.contDiff_arctan
  have hτi : StrictMono τ := Real.arctan_strictMono.const_mul (half_pos hδ)
  have hτb : ∀ t, |τ t| < δ := fun t => by
    have h := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
    rw [abs_mul, abs_of_pos (half_pos hδ)]
    calc δ / 2 * |Real.arctan t| < δ / 2 * (Real.pi / 2) := by gcongr
      _ ≤ δ := by nlinarith [Real.pi_le_four]
  let c : S × ℝ → N := fun p => Φ (τ p.2) (f p.1)
  have hmove : ∀ p : S × ℝ, c p ∈ Ω ∧ H (c p) = τ p.2 := fun p => by
    have h := hc.move (f p.1) (hfΩ ⟨_, rfl⟩) (τ p.2) (by rw [hz _ ⟨_, rfl⟩, zero_add]; exact hτb _)
    rwa [hz _ ⟨_, rfl⟩, zero_add] at h
  have hproj : ∀ p : S × ℝ, Canon.collarProjection H Φ (c p) = f p.1 := fun p => by
    rw [hc.projection_flow (hfΩ ⟨_, rfl⟩) (by rw [hz _ ⟨_, rfl⟩, zero_add]; exact hτb _),
      Canon.IsFlowCollar.projection_self hc (hz _ ⟨_, rfl⟩)]
  have hcs : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c := hc.contMDiff_flow.comp
    ((hτ.contMDiff.comp contMDiff_snd).prodMk (hfs.comp contMDiff_fst))
  have hinj : Injective c := fun p q e => by
    refine Prod.ext (hf.injective ?_) (hτi.injective ?_)
    · rw [← hproj, ← hproj, e]
    · rw [← (hmove p).2, ← (hmove q).2, e]
  have hcd : ∀ p, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c p) := fun p => by
    let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c p
    have hD : Injective D := by
      refine (injective_iff_map_eq_zero D).2 fun u hu => ?_
      have hcp := (hcs p).mdifferentiableAt (by simp)
      have hΩn := hc.isOpen.mem_nhds (hmove p).1
      have e1 := ((hc.smooth.contMDiffAt hΩn).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        hcp.hasMFDerivAt
      have e2 := ((hc.contMDiffOn_projection.contMDiffAt hΩn).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp p hcp.hasMFDerivAt
      rw [show H ∘ c = τ ∘ Prod.snd from funext fun q => (hmove q).2] at e1
      rw [show Canon.collarProjection H Φ ∘ c = f ∘ Prod.fst from funext hproj] at e2
      let DH : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ) H (c p)
      let DP : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓡 3) (𝓡 3) (Canon.collarProjection H Φ) (c p)
      let Df : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓡 2) (𝓡 3) f p.1
      have e1' : DH (D u) = fderiv ℝ τ p.2 u.2 := DFunLike.congr_fun (e1.mfderiv.symm.trans
        (((hτ.differentiable (by simp)) p.2).hasFDerivAt.hasMFDerivAt.comp p
          (hasMFDerivAt_snd p)).mfderiv) u
      have e2' : DP (D u) = Df u.1 := DFunLike.congr_fun (e2.mfderiv.symm.trans
        ((((hfs p.1).mdifferentiableAt (by simp)).hasMFDerivAt).comp p
          (hasMFDerivAt_fst p)).mfderiv) u
      rw [hu, map_zero] at e1' e2'
      refine Prod.ext ((show Injective Df from hfd p.1) ?_) ?_
      · exact e2'.symm.trans (map_zero Df).symm
      · have e : (δ / 2 * (1 / (1 + p.2 ^ 2))) * u.2 = 0 := by
          have hd : HasDerivAt τ (δ / 2 * (1 / (1 + p.2 ^ 2))) p.2 :=
            (Real.hasDerivAt_arctan p.2).const_mul _
          rw [← hd.deriv, mul_comm, ← smul_eq_mul, ← fderiv_apply_one_eq_deriv, ← map_smul,
            smul_eq_mul, mul_one]
          exact e1'.symm
        exact (mul_eq_zero.1 e).resolve_left (by positivity)
    refine ⟨hD, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by rw [Module.finrank_prod]; simp)).1 hD
  have hloc : ∀ p, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c p := fun p =>
    Canon.isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image
      BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint univ_mem
      hcs.contMDiffOn (hcd p)
  have hco : IsOpenEmbedding c := .of_continuous_injective_isOpenMap hcs.continuous hinj
    (IsLocalDiffeomorph.isLocalHomeomorph hloc).isOpenMap
  have hτ0 : τ 0 = 0 := by simp [τ]
  refine ⟨c, hco, hcs, hloc, fun y => by simp [c, hτ0, hc.zero],
    range_subset_iff.2 fun p => hWO (hΩW (hmove p).1), fun p => ?_⟩
  rw [← (hsign _ (hΩW (hmove p).1)).1, (hmove p).2, ← hτi.lt_iff_lt (a := 0) (b := p.2), hτ0]

end NormalSurfaces.TorusIsotopy
