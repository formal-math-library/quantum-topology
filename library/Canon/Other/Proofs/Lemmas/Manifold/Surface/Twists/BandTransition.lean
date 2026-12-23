import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandDisplacement
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The change between two bands with the same core

Two bands with the same core differ near it by a map of the strip that commutes with the period
up to the sense of the core; after reversing the core or the normal direction of one of them, the
map keeps both.

## Main results

* `IsAnnularBand.exists_transition`: the change of parameters;
* `IsAnnularBand.exists_oriented_transition`: the same, with the signs normalised.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- A periodic open set containing the axis contains a strip about it. -/
theorem exists_pos_forall_mem_strip {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hp : ∀ x s, (Int.fract x, s) ∈ W → (x, s) ∈ W) (h0 : ∀ x, (x, (0 : ℝ)) ∈ W) :
    ∃ r > 0, ∀ x s, |s| ≤ r → (x, s) ∈ W := by
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ :=
    generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (isCompact_singleton (x := (0 : ℝ)))
      hW (by rintro ⟨x, s⟩ ⟨-, rfl : s = 0⟩; exact h0 x)
  obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  refine ⟨r / 2, half_pos hr, fun x s hs => hp x s (huv ⟨hu ?_, hrv ?_⟩)⟩
  · exact ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e e' : ℝ × ℝ → M}

namespace IsAnnularBand

/-- A band takes the value at any point at the point with the fractional first coordinate. -/
theorem apply_fract (he : IsAnnularBand I e) (x s : ℝ) : e (Int.fract x, s) = e (x, s) := by
  rw [← he.apply_add_int (Int.fract x) s ⌊x⌋, Int.fract_add_floor]

/-- An open set around the core of a band contains a band strip about it. -/
theorem exists_pos_forall_strip_mem (he : IsAnnularBand I e) {U : Set M} (hU : IsOpen U)
    (h0 : ∀ x : ℝ, e (x, 0) ∈ U) : ∃ r > 0, ∀ x s, |s| ≤ r → e (x, s) ∈ U :=
  exists_pos_forall_mem_strip (hU.preimage he.contMDiff.continuous)
    (fun x s (h : e (Int.fract x, s) ∈ U) => show e (x, s) ∈ U from he.apply_fract x s ▸ h) h0

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]

/-- Two bands with the same core differ near it by a map of a strip commuting with the period up
to the degree. -/
theorem exists_transition (he : IsAnnularBand I e) (he' : IsAnnularBand I e')
    (hcore : range (fun x : ℝ => e (x, 0)) = range fun x : ℝ => e' (x, 0)) :
    ∃ f : ℝ × ℝ → ℝ × ℝ, ∃ δ > 0, ∃ k : ℤ, ContDiffOn ℝ ∞ f {q | |q.2| < δ} ∧
      (∀ q : ℝ × ℝ, |q.2| < δ → e' (f q) = e q) ∧
      (∀ q : ℝ × ℝ, f (q + (1, 0)) = f q + ((k : ℝ), 0)) ∧ (∀ x, (f (x, 0)).2 = 0) ∧
      ∀ q : ℝ × ℝ, |q.2| < δ → Bijective (fderiv ℝ f q) := by
  classical
  set C : M → AddCircle (1 : ℝ) × ℝ :=
    extend e' (fun q => ((q.1 : AddCircle (1 : ℝ)), q.2)) (fun _ => (0, 0)) with hCdef
  have hC : ∀ q, C (e' q) = ((q.1 : AddCircle (1 : ℝ)), q.2) := fun q =>
    FactorsThrough.extend_apply (fun a b h => by
      obtain ⟨h₂, m, h₁⟩ := he'.injective_mod a b h
      refine Prod.ext (QuotientAddGroup.eq.2 ⟨m, ?_⟩) h₂
      simp only [zsmul_eq_mul, mul_one]
      linarith) _ q
  have hCc : ∀ z ∈ range e', ContinuousAt C z := by
    rintro - ⟨q, rfl⟩
    have hop := Band.isOpenMap_band he'
    have hmap : map e' (𝓝 q) = 𝓝 (e' q) :=
      le_antisymm he'.contMDiff.continuous.continuousAt (hop.nhds_le q)
    rw [ContinuousAt, ← hmap, tendsto_map'_iff, show C ∘ e' = _ from funext hC, hC]
    exact (((AddCircle.continuous_mk' 1).comp continuous_fst).prodMk continuous_snd).continuousAt
  have hCinv : ∀ z ∈ range e', ∀ u : ℝ, (u : AddCircle (1 : ℝ)) = (C z).1 →
      e' (u, (C z).2) = z := by
    rintro - ⟨⟨v, s⟩, rfl⟩ u hu
    rw [hC] at hu ⊢
    obtain ⟨m, hm⟩ := QuotientAddGroup.eq.1 hu
    simp only [zsmul_eq_mul, mul_one] at hm
    rw [show v = u + m by linarith, he'.apply_add_int]
  obtain ⟨δ, hδ, hrange⟩ := he.exists_pos_forall_strip_mem (Band.isOpenMap_band he').isOpen_range
    fun x => by
      obtain ⟨y, hy⟩ := hcore.le ⟨x, rfl⟩
      exact ⟨_, hy⟩
  set cl : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, max (-δ) (min δ q.2)) with hcl
  have hclc : Continuous cl := by fun_prop
  have hclmem : ∀ q, e (cl q) ∈ range e' := fun q =>
    hrange _ _ (abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  have hclid : ∀ q : ℝ × ℝ, |q.2| ≤ δ → cl q = q := fun q hq => by
    obtain ⟨h1, h2⟩ := abs_le.1 hq
    simp [hcl, min_eq_right h2, max_eq_right h1]
  have hG : Continuous fun q => C (e (cl q)) :=
    continuous_iff_continuousAt.2 fun q =>
      (hCc _ (hclmem q)).comp (x := q) (f := e ∘ cl)
        (he.contMDiff.continuous.comp hclc).continuousAt
  obtain ⟨u₀, hu₀⟩ := QuotientAddGroup.mk_surjective (C (e (cl 0))).1
  obtain ⟨L, ⟨-, hL⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨fun q => (C (e (cl q))).1, hG.fst⟩ 0 u₀ hu₀
  have hL' : ∀ q, ((L q : ℝ) : AddCircle (1 : ℝ)) = (C (e (cl q))).1 := fun q => congrFun hL q
  set f : ℝ × ℝ → ℝ × ℝ := fun q => (L q, (C (e (cl q))).2) with hf
  have hfc : Continuous f := L.continuous.prodMk hG.snd
  have hef : ∀ q : ℝ × ℝ, |q.2| ≤ δ → e' (f q) = e q := fun q hq => by
    change e' (L q, (C (e (cl q))).2) = e q
    rw [hCinv _ (hclmem q) _ (hL' q), hclid q hq]
  have hshift : ∀ q, cl (q + (1, 0)) = cl q + (1, 0) := fun q => by simp [hcl]
  have hper : ∀ q, e (cl (q + (1, 0))) = e (cl q) := fun q => by
    rw [hshift, show cl q + (1, 0) = ((cl q).1 + 1, (cl q).2) by ext <;> simp, he.periodic]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ q, L (q + (1, 0)) = L q + k := by
    have h1 : ∀ q, ∃ m : ℤ, L (q + (1, 0)) - L q = m := fun q => by
      obtain ⟨m, hm⟩ := QuotientAddGroup.eq.1 ((hL' q).trans ((congrArg (fun z => (C z).1)
        (hper q)).symm.trans (hL' (q + (1, 0))).symm))
      simp only [zsmul_eq_mul, mul_one] at hm
      exact ⟨m, by linarith⟩
    choose m hm using h1
    have hmc : Continuous m := by
      rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
      exact ((L.continuous.comp (continuous_id.add continuous_const)).sub L.continuous).congr hm
    exact ⟨m 0, fun q => by
      have := hm q
      rw [PreconnectedSpace.constant inferInstance hmc (x := q) (y := 0)] at this
      linarith⟩
  have hloc : ∀ q : ℝ × ℝ, |q.2| < δ → f =ᶠ[𝓝 q] (he'.isLocalDiffeomorph (f q)).localInverse ∘ e :=
    fun q hq => by
    filter_upwards [hfc.continuousAt.eventually
      (he'.isLocalDiffeomorph (f q)).localInverse_eventuallyEq_left,
      ((isOpen_lt continuous_snd.abs continuous_const).mem_nhds hq : {p : ℝ × ℝ | |p.2| < δ} ∈ 𝓝 q)]
      with p hp hpq
    rw [comp_apply, ← hef p (le_of_lt hpq)]
    exact hp.symm
  refine ⟨f, δ, hδ, k, fun q hq => ?_, fun q hq => hef q hq.le, fun q => ?_, fun x => ?_,
    fun q hq => ?_⟩
  · refine ContDiffAt.contDiffWithinAt (contMDiffAt_iff_contDiffAt.1 ?_)
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (hloc q hq)
    refine ContMDiffAt.comp q ?_ he.contMDiff.contMDiffAt
    rw [← hef q hq.le]
    exact (he'.isLocalDiffeomorph (f q)).localInverse_contMDiffAt
  · refine Prod.ext (hk q) ?_
    change (C (e (cl (q + (1, 0))))).2 = (C (e (cl q))).2 + 0
    rw [hper, add_zero]
  · obtain ⟨y, hy⟩ := hcore.le ⟨x, rfl⟩
    simp only at hy
    change (C (e (cl (x, 0)))).2 = 0
    rw [hclid _ (by simp [hδ.le]), ← hy, hC]
  · have hfd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f q := by
      refine MDifferentiableAt.congr_of_eventuallyEq ?_ (hloc q hq)
      refine MDifferentiableAt.comp q ?_ (he.contMDiff.mdifferentiableAt (by simp))
      rw [← hef q hq.le]
      exact (he'.isLocalDiffeomorph (f q)).localInverse_contMDiffAt.mdifferentiableAt (by simp)
    have heq : e' ∘ f =ᶠ[𝓝 q] e := by
      filter_upwards [((isOpen_lt continuous_snd.abs continuous_const).mem_nhds hq :
        {p : ℝ × ℝ | |p.2| < δ} ∈ 𝓝 q)] with p hp
      exact hef p (le_of_lt hp)
    have hcomp := heq.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I)
    rw [mfderiv_comp q (he'.contMDiff.mdifferentiableAt (by simp)) hfd, mfderiv_eq_fderiv] at hcomp
    have hinj : Injective (fderiv ℝ f q) := fun a b hab =>
      (he.bijective_mfderiv q).1 (by
        rw [← hcomp]
        exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I e' (f q)) hab)
    exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ f q).toLinearMap) hinj⟩

/-- Two bands with the same core differ near it, after signs, by a map commuting with the period
which keeps the core, its sense and its sides. -/
theorem exists_oriented_transition (he : IsAnnularBand I e) (he' : IsAnnularBand I e')
    (hcore : range (fun x : ℝ => e (x, 0)) = range fun x : ℝ => e' (x, 0)) :
    ∃ σ τ : ℝ, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      ∃ f : ℝ × ℝ → ℝ × ℝ, ∃ δ > 0, ContDiffOn ℝ ∞ f {q | |q.2| < δ} ∧
        (∀ q : ℝ × ℝ, |q.2| < δ → e' (f q) = e (σ * q.1, τ * q.2)) ∧
        (∀ q : ℝ × ℝ, f (q + (1, 0)) = f q + (1, 0)) ∧ (∀ x, (f (x, 0)).2 = 0) ∧
        (∀ x, 0 < (fderiv ℝ f (x, 0) (1, 0)).1) ∧ ∀ x, 0 < (fderiv ℝ f (x, 0) (0, 1)).2 := by
  obtain ⟨f, δ, hδ, k, hfs, hef, hfp, hf0, hfb⟩ := he.exists_transition he' hcore
  have hop : IsOpen {q : ℝ × ℝ | |q.2| < δ} := isOpen_lt continuous_snd.abs continuous_const
  have hmem : ∀ x : ℝ, (x, (0 : ℝ)) ∈ {q : ℝ × ℝ | |q.2| < δ} := fun x => by simp [hδ]
  have hfd : ∀ x : ℝ, HasFDerivAt f (fderiv ℝ f (x, 0)) (x, 0) := fun x =>
    ((hfs.contDiffAt (hop.mem_nhds (hmem x))).differentiableAt (by simp)).hasFDerivAt
  have haxis : ∀ x : ℝ, HasDerivAt (fun y : ℝ => ((y, 0) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) x := fun x =>
    HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x (0 : ℝ))
  have h21 : ∀ x, (fderiv ℝ f (x, 0) (1, 0)).2 = 0 := fun x => by
    have h : HasDerivAt (fun y => (f (y, 0)).2) (fderiv ℝ f (x, 0) (1, 0)).2 x :=
      hasFDerivAt_snd.comp_hasDerivAt (f := fun y => f (y, 0)) x
        ((hfd x).comp_hasDerivAt (f := fun y : ℝ => ((y, 0) : ℝ × ℝ)) x (haxis x))
    simp only [hf0] at h
    exact h.unique (hasDerivAt_const x 0)
  have hane : ∀ x, (fderiv ℝ f (x, 0) (1, 0)).1 ≠ 0 := fun x h => by
    have := (hfb _ (hmem x)).1 (a₁ := (1, 0)) (a₂ := 0)
      ((Prod.ext h (h21 x) : fderiv ℝ f (x, 0) (1, 0) = 0).trans (map_zero _).symm)
    simp at this
  have hbne : ∀ x, (fderiv ℝ f (x, 0) (0, 1)).2 ≠ 0 := fun x h => by
    obtain ⟨⟨u, v⟩, huv⟩ := (hfb _ (hmem x)).2 (0, 1)
    have h2 := congrArg Prod.snd huv
    rw [show ((u, v) : ℝ × ℝ) = u • (1, 0) + v • (0, 1) by simp, map_add, map_smul, map_smul]
      at h2
    simp [h21, h] at h2
  have hDc : ∀ v : ℝ × ℝ, Continuous fun x : ℝ => fderiv ℝ f (x, 0) v := fun v =>
    ((hfs.continuousOn_fderiv_of_isOpen hop (by simp)).comp_continuous
      (continuous_id.prodMk continuous_const) hmem).clm_apply continuous_const
  have hsign : ∀ g : ℝ → ℝ, Continuous g → (∀ x, g x ≠ 0) →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x, 0 < σ * g x := fun g hg hne => by
    rcases (hne 0).lt_or_gt with h | h
    · refine ⟨-1, .inr rfl, fun x => ?_⟩
      by_contra hx
      obtain ⟨z, -, hz⟩ := isPreconnected_univ.intermediate_value (mem_univ (0 : ℝ)) (mem_univ x)
        hg.continuousOn (show (0 : ℝ) ∈ Icc (g 0) (g x) from ⟨h.le, by linarith⟩)
      exact hne z hz
    · refine ⟨1, .inl rfl, fun x => ?_⟩
      by_contra hx
      obtain ⟨z, -, hz⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ (0 : ℝ))
        hg.continuousOn (show (0 : ℝ) ∈ Icc (g x) (g 0) from ⟨by linarith, h.le⟩)
      exact hne z hz
  obtain ⟨σ, hσ, hσa⟩ := hsign _ (hDc (1, 0)).fst hane
  obtain ⟨τ, hτ, hτb⟩ := hsign _ (hDc (0, 1)).snd hbne
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (σ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (τ • ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hLap : ∀ q, L q = (σ * q.1, τ * q.2) := fun q => by simp [hL]
  have habs : ∀ q : ℝ × ℝ, |(L q).2| = |q.2| := fun q => by
    rw [hLap, abs_mul]
    rcases hτ with h | h <;> simp [h]
  have hD : ∀ x, fderiv ℝ (f ∘ L) (x, 0) = (fderiv ℝ f (σ * x, 0)).comp L := fun x => by
    have h1 := hfd (σ * x)
    rw [show ((σ * x, 0) : ℝ × ℝ) = L (x, 0) by simp [hLap]] at h1
    rw [(h1.comp (x, (0 : ℝ)) L.hasFDerivAt).fderiv, hLap, mul_zero]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ q : ℝ × ℝ, f (L (q + (1, 0))) = f (L q) + ((n : ℝ), 0) := by
    rcases hσ with h | h
    · refine ⟨k, fun q => ?_⟩
      rw [show L (q + (1, 0)) = L q + (1, 0) by ext <;> simp [hLap, h], hfp]
    · refine ⟨-k, fun q => ?_⟩
      have h' := hfp (L (q + (1, 0)))
      rw [show L (q + (1, 0)) + (1, 0) = L q by ext <;> simp [hLap, h]] at h'
      rw [h', add_assoc]
      simp
  have hef' : ∀ q : ℝ × ℝ, |q.2| < δ → e' (f (L q)) = e (σ * q.1, τ * q.2) := fun q hq => by
    rw [hef (L q) (by rwa [habs]), hLap]
  have hapos : ∀ x, 0 < (fderiv ℝ (f ∘ L) (x, 0) (1, 0)).1 := fun x => by
    rw [hD, ContinuousLinearMap.comp_apply, hLap,
      show (σ * (1, 0).1, τ * ((1 : ℝ), (0 : ℝ)).2) = σ • ((1 : ℝ), (0 : ℝ)) by simp, map_smul]
    exact hσa _
  have hbpos : ∀ x, 0 < (fderiv ℝ (f ∘ L) (x, 0) (0, 1)).2 := fun x => by
    rw [hD, ContinuousLinearMap.comp_apply, hLap,
      show (σ * (0, 1).1, τ * ((0 : ℝ), (1 : ℝ)).2) = τ • ((0 : ℝ), (1 : ℝ)) by simp, map_smul]
    exact hτb _
  have ha : ∀ x, HasDerivAt (fun y => (f (L (y, 0))).1) (fderiv ℝ (f ∘ L) (x, 0) (1, 0)).1 x := by
    intro x
    have h1 : DifferentiableAt ℝ (f ∘ L) (x, 0) :=
      DifferentiableAt.comp _ (by rw [hLap, mul_zero]; exact (hfd _).differentiableAt)
        L.differentiableAt
    exact hasFDerivAt_fst.comp_hasDerivAt x (h1.hasFDerivAt.comp_hasDerivAt x (haxis x))
  have hmono := strictMono_of_hasDerivAt_pos ha hapos
  have h01 : (f (L (1, 0))).1 = (f (L (0, 0))).1 + n := by
    have := congrArg Prod.fst (hn (0, 0))
    simpa using this
  have hn1 : n = 1 := by
    have h0 : (0 : ℝ) < n := by
      have := hmono zero_lt_one
      simp only at this
      linarith
    have h1 : 1 ≤ n := by exact_mod_cast h0
    by_contra hne
    have h2 : (1 : ℝ) + 1 ≤ n := by exact_mod_cast (show 1 + 1 ≤ n by omega)
    obtain ⟨x, hx, hxv⟩ := intermediate_value_Ioo zero_le_one
      (fun x _ => (ha x).continuousAt.continuousWithinAt)
      (show (f (L (0, 0))).1 + 1 ∈ Ioo _ _ from ⟨by simp, by linarith⟩)
    simp only at hxv
    have hfeq : f (L (x, 0)) = ((f (L (0, 0))).1 + 1, (f (L (0, 0))).2) :=
      Prod.ext hxv (by simp [hLap, hf0])
    have hee : e (σ * x, τ * 0) = e (σ * 0, τ * 0) := by
      rw [← hef' (x, 0) (by simp [hδ]), ← hef' (0, 0) (by simp [hδ]), hfeq, he'.periodic]
    obtain ⟨-, m, hm⟩ := he.injective_mod _ _ hee
    simp only [mul_zero] at hm
    rcases hσ with h | h <;> rw [h] at hm <;> simp at hm
    · have : ((-m : ℤ) : ℝ) = x := by push_cast; linarith
      obtain ⟨hx0, hx1⟩ := hx
      rw [← this] at hx0 hx1
      have e0 : (0 : ℤ) < -m := by exact_mod_cast hx0
      have e1 : (-m : ℤ) < 1 := by exact_mod_cast hx1
      omega
    · have : ((m : ℤ) : ℝ) = x := by linarith
      obtain ⟨hx0, hx1⟩ := hx
      rw [← this] at hx0 hx1
      have e0 : (0 : ℤ) < m := by exact_mod_cast hx0
      have e1 : m < 1 := by exact_mod_cast hx1
      omega
  refine ⟨σ, τ, hσ, hτ, f ∘ L, δ, hδ,
    hfs.comp L.contDiff.contDiffOn fun q hq => show |(L q).2| < δ by rwa [habs], hef',
    fun q => ?_, fun x => ?_, hapos, hbpos⟩
  · simp only [comp_apply, hn, hn1, Int.cast_one]
  · simp [hLap, hf0]

end IsAnnularBand

end Canon
