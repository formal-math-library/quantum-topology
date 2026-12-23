/-
Forms with logarithmic corners pulled back along open embeddings of a clopen set.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.SeamSpace
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Pull-back of forms with logarithmic corners

Let `f` be a smooth map of closed manifolds of one dimension which on a clopen set `U` is injective
with invertible differentials.  The image of `U` is clopen, so an embedding of the first manifold in
a Euclidean space gives one of the second in a larger space, equal to it on `U` up to an isometric
inclusion.  Scales of clusters and normalised clusters commute with this inclusion, hence forms with
logarithmic corners pull back to such forms.

## Main results

* `QuantisationTheory.BVBFV.GluedRegular.exists_extended_embedding`
* `QuantisationTheory.BVBFV.GluedRegular.isLogForm_clopenPullback`

This file contains lemmas and auxiliary definitions only.
-/

open Function Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV
open _root_.BVBFV (HomForm PowerVector)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedRegular

variable {n k D M : ℕ}

/-- The map of blow-up spaces given by a linear map of positions. -/
def blowupLift (ι : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin M)) :
    BlowupSpace D k →L[ℝ] BlowupSpace M k :=
  ((ContinuousLinearMap.pi fun i => ι.comp (ContinuousLinearMap.proj i)).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod
    ((ContinuousLinearMap.pi fun S : Finset (Fin k) => ContinuousLinearMap.pi fun i =>
      ι.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => EuclideanSpace ℝ (Fin D))
        i).comp (ContinuousLinearMap.proj S))).comp (ContinuousLinearMap.snd ℝ _ _))

/-- An isometric inclusion of positions keeps the scales and commutes with the blow-up maps. -/
theorem blowupMap_isometry (ι : EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin M))
    (x : Fin k → EuclideanSpace ℝ (Fin D)) :
    blowupMap (ι ∘ x) = blowupLift ι.toContinuousLinearMap (blowupMap x) ∧
      ∀ p, logarithmicMonomial (ι ∘ x) p = logarithmicMonomial x p := by
  have hc : ∀ S i, centredPositions (ι ∘ x) S i = ι (centredPositions x S i) := fun S i => by
    simp only [centredPositions, comp_apply]
    split_ifs <;> simp [map_sum]
  have hs : ∀ S, clusterScale (ι ∘ x) S = clusterScale x S := fun S => by
    simp only [clusterScale, hc, ι.norm_map]
  refine ⟨Prod.ext rfl (funext fun S => funext fun i => ?_), fun p => ?_⟩
  · show (clusterScale (ι ∘ x) S)⁻¹ • centredPositions (ι ∘ x) S i =
      ι ((clusterScale x S)⁻¹ • centredPositions x S i)
    rw [hs, hc, map_smul]
  · simp only [logarithmicMonomial, hs]

variable {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin n)) A]
  [IsManifold (𝓡 n) ∞ A] [CompactSpace A]
  {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
  [IsManifold (𝓡 n) ∞ B] [T2Space B] [CompactSpace B]
  {f : A → B} {U : Set A}

/-- An embedding of the first manifold, moved by an isometric inclusion, extends from a clopen set
to the second. -/
theorem exists_extended_embedding (hU : IsClopen U) (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f)
    (hinj : InjOn f U) (hd : ∀ x ∈ U, Bijective (mfderiv (𝓡 n) (𝓡 n) f x))
    {ε : A → EuclideanSpace ℝ (Fin D)} (hε : ContMDiff (𝓡 n) (𝓡 D) ∞ ε) (hεi : Injective ε)
    (hεd : ∀ y, Injective (mfderiv (𝓡 n) (𝓡 D) ε y)) :
    ∃ (M : ℕ) (ι : EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin M))
      (ε' : B → EuclideanSpace ℝ (Fin M)), ContMDiff (𝓡 n) (𝓡 M) ∞ ε' ∧
      Topology.IsEmbedding ε' ∧ (∀ b, Injective (mfderiv (𝓡 n) (𝓡 M) ε' b)) ∧
      (∀ a ∈ U, ε' (f a) = ι (ε a)) ∧
      ∀ a ∈ U, ∀ v, mfderiv (𝓡 n) (𝓡 M) ε' (f a) (mfderiv (𝓡 n) (𝓡 n) f a v) =
        ι (mfderiv (𝓡 n) (𝓡 D) ε a v) := by
  classical
  obtain ⟨D₁, e, he, hee, hed⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := B)
  let F := WithLp 2 (EuclideanSpace ℝ (Fin D) × WithLp 2 (EuclideanSpace ℝ (Fin D₁) × ℝ))
  let Ψ := (stdOrthonormalBasis ℝ F).repr
  let ι : EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
    Ψ.toLinearIsometry.comp ⟨(WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _,
      fun x => WithLp.norm_toLp_fst 2 _ _ x⟩
  let J : EuclideanSpace ℝ (Fin D₁) →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
    (Ψ.toLinearEquiv.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ
      LinearMap.inr ℝ (EuclideanSpace ℝ (Fin D)) (WithLp 2 (EuclideanSpace ℝ (Fin D₁) × ℝ)) ∘ₗ
      (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ
      LinearMap.inl ℝ _ _).toContinuousLinearMap
  let c := Ψ (WithLp.toLp 2 (0, WithLp.toLp 2 (0, 1)))
  have hsep : ∀ x z, ι x ≠ J z + c := fun x z h => by
    have h' := Ψ.injective (h.trans (map_add Ψ _ _).symm)
    have h'' : (0 : ℝ) = 0 + 1 := congrArg (fun p : F => p.snd.snd) h'
    simp at h''
  have hJ : Injective J := fun x y h => by
    have h' := congrArg (fun p : F => p.snd.fst) (Ψ.injective h)
    simpa using h'
  let ε' : B → EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) := fun b =>
    if h : ∃ a ∈ U, f a = b then ι (ε h.choose) else J (e b) + c
  have hon : ∀ a ∈ U, ε' (f a) = ι (ε a) := fun a ha => by
    have h : ∃ a' ∈ U, f a' = f a := ⟨a, ha, rfl⟩
    show dite _ _ _ = _
    rw [dif_pos h, hinj h.choose_spec.1 ha h.choose_spec.2]
  have hcl : IsClosed (f '' U) :=
    (hU.isClosed.isCompact.image hf.continuous).isClosed
  have hoff : ∀ b ∉ f '' U, ε' =ᶠ[𝓝 b] (fun x => J x + c) ∘ e := fun b hb =>
    (hcl.isOpen_compl.eventually_mem hb).mono fun b' hb' => dif_neg hb'
  have hloc : ∀ a (ha : a ∈ U), ∃ hl : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ f a,
      ε' =ᶠ[𝓝 (f a)] (ι ∘ ε) ∘ hl.localInverse := fun a ha => by
    have hl : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ f a :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hf y) (hd a ha)
    refine ⟨hl, ?_⟩
    have hg := hl.localInverse_contMDiffAt.continuousAt
    have hga : hl.localInverse (f a) = a := hl.localInverse_left_inv hl.localInverse_mem_target
    filter_upwards [hl.localInverse_eventuallyEq_right,
      hg.preimage_mem_nhds (hga.symm ▸ hU.isOpen.mem_nhds ha)] with b hb hbU
    rw [← show f (hl.localInverse b) = b from hb]
    rw [hon _ hbU, show f (hl.localInverse b) = b from hb]
    rfl
  have hsmooth : ContMDiff (𝓡 n) (𝓡 _) ∞ ε' := fun b => by
    by_cases hb : b ∈ f '' U
    · obtain ⟨a, ha, rfl⟩ := hb
      obtain ⟨hl, h⟩ := hloc a ha
      exact (((ι.toContinuousLinearMap.contDiff.contMDiff.comp hε) _).comp (f a)
        hl.localInverse_contMDiffAt).congr_of_eventuallyEq h
    · exact ((((J.contDiff.add contDiff_const).contMDiff).comp he) b).congr_of_eventuallyEq
        (hoff b hb)
  have hder : ∀ a ∈ U, ∀ v, mfderiv (𝓡 n) (𝓡 _) ε' (f a) (mfderiv (𝓡 n) (𝓡 n) f a v) =
      ι (mfderiv (𝓡 n) (𝓡 D) ε a v) := fun a ha v => by
    have he1 : ε' ∘ f =ᶠ[𝓝 a] ⇑ι.toContinuousLinearMap ∘ ε :=
      (hU.isOpen.eventually_mem ha).mono fun a' ha' => hon a' ha'
    have h1 := mfderiv_comp a (hsmooth.mdifferentiableAt (x := f a) (by simp))
      (hf.mdifferentiableAt (x := a) (by simp))
    rw [he1.mfderiv_eq, mfderiv_comp a ι.toContinuousLinearMap.mdifferentiableAt
      (hε.mdifferentiableAt (by simp)), ι.toContinuousLinearMap.mfderiv_eq] at h1
    exact (congrArg (fun T => T v) h1).symm
  refine ⟨_, ι, ε', hsmooth, (hsmooth.continuous.isClosedEmbedding fun b b' h => ?_).isEmbedding,
    fun b => ?_, hon, hder⟩
  · by_cases hb : b ∈ f '' U <;> by_cases hb' : b' ∈ f '' U
    · obtain ⟨a, ha, rfl⟩ := hb
      obtain ⟨a', ha', rfl⟩ := hb'
      rw [hon a ha, hon a' ha'] at h
      rw [hεi (ι.injective h)]
    · obtain ⟨a, ha, rfl⟩ := hb
      rw [hon a ha, (hoff b' hb').self_of_nhds] at h
      exact (hsep _ _ h).elim
    · obtain ⟨a', ha', rfl⟩ := hb'
      rw [hon a' ha', (hoff b hb).self_of_nhds] at h
      exact (hsep _ _ h.symm).elim
    · rw [(hoff b hb).self_of_nhds, (hoff b' hb').self_of_nhds] at h
      exact hee.injective (hJ (add_right_cancel h))
  · by_cases hb : b ∈ f '' U
    · obtain ⟨a, ha, rfl⟩ := hb
      intro u u' h
      obtain ⟨v, rfl⟩ := (hd a ha).2 u
      obtain ⟨v', rfl⟩ := (hd a ha).2 u'
      rw [hder a ha, hder a ha] at h
      rw [hεd a (ι.injective h)]
    · have hJd : HasMFDerivAt (𝓡 D₁) (𝓡 _) (fun x => J x + c) (e b) J :=
        (J.hasFDerivAt.add_const c).hasMFDerivAt
      rw [(hoff b hb).mfderiv_eq, (hJd.comp b (he.mdifferentiableAt
        (x := b) (by simp)).hasMFDerivAt).mfderiv]
      exact hJ.comp (hed b)

omit [CompactSpace A] [CompactSpace B] in
/-- The forms pulled back along `f` are smooth at distinct points. -/
theorem isSmooth_clopenPullback (hU : IsClopen U) (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f)
    (hinj : InjOn f U) {γ : (Fin k → B) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ}
    (hγ : (formTerm γ).IsSmooth) : (formTerm (clopenPullback f U γ)).IsSmooth := by
  intro c u₀ hu₀
  refine ContDiffAt.contDiffWithinAt ?_
  let y : PowerVector n k → Fin k → A := fun u v => (extChartAt (𝓡 n) (c v)).symm (u v)
  have hyc : ∀ v, ContinuousAt (fun u => y u v) u₀ := fun v =>
    ContinuousAt.comp (continuousAt_extChartAt_symm'' (hu₀.1 v))
      (continuous_apply v).continuousAt
  by_cases hall : ∀ v, y u₀ v ∈ U
  swap
  · obtain ⟨v, hv⟩ := not_forall.1 hall
    refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [(hyc v).preimage_mem_nhds (hU.compl.isOpen.mem_nhds hv)] with u hu
    show (clopenPullback f U γ (y u)).compContinuousLinearMap _ = 0
    rw [clopenPullback, if_neg fun h => hu (h v)]
    exact ContinuousAlternatingMap.ext fun _ => rfl
  let b : Fin k → B := fun v => f (y u₀ v)
  let T : ∀ _ : Fin k, EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun v z =>
    extChartAt (𝓡 n) (b v) (f ((extChartAt (𝓡 n) (c v)).symm z))
  let F : PowerVector n k → PowerVector n k := fun u v => T v (u v)
  have hev : ∀ᶠ u in 𝓝 u₀, ∀ v, u v ∈ (extChartAt (𝓡 n) (c v)).target ∧ y u v ∈ U ∧
      f (y u v) ∈ (extChartAt (𝓡 n) (b v)).source := eventually_all.2 fun v =>
    ((continuous_apply v).continuousAt.eventually
        ((isOpen_extChartAt_target (c v)).eventually_mem (hu₀.1 v))).and
      (((hyc v).eventually (hU.isOpen.eventually_mem (hall v))).and
        ((hf.continuous.continuousAt.comp (hyc v)).eventually
          ((isOpen_extChartAt_source (b v)).eventually_mem (mem_extChartAt_source (b v)))))
  have hF : ContDiffAt ℝ ∞ F u₀ := contDiffAt_pi.2 fun v => by
    have h := (contMDiff_iff.1 hf).2 (c v) (b v)
    refine (h.contDiffAt ?_).comp u₀ (contDiff_apply ℝ _ v).contDiffAt
    refine inter_mem ((isOpen_extChartAt_target (c v)).mem_nhds (hu₀.1 v)) ?_
    exact (continuousAt_extChartAt_symm'' (hu₀.1 v)).preimage_mem_nhds
      (hf.continuous.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source (b v))))
  have hFu₀ : (∀ v, F u₀ v ∈ (extChartAt (𝓡 n) (b v)).target) ∧
      Injective fun v => (extChartAt (𝓡 n) (b v)).symm (F u₀ v) := by
    refine ⟨fun v => (extChartAt (𝓡 n) (b v)).map_source (mem_extChartAt_source (b v)),
      fun v v' h => hu₀.2 (hinj (hall v) (hall v') ?_)⟩
    simpa [F, T, y, b] using h
  have hopen : {u : PowerVector n k | (∀ v, u v ∈ (extChartAt (𝓡 n) (b v)).target) ∧
      Injective fun v => (extChartAt (𝓡 n) (b v)).symm (u v)} ∈ 𝓝 (F u₀) := by
    refine Filter.Eventually.and (eventually_all.2 fun v =>
      (continuous_apply v).continuousAt.eventually
        ((isOpen_extChartAt_target (b v)).eventually_mem (hFu₀.1 v))) ?_
    have hci : ContinuousAt (fun u : PowerVector n k =>
        fun v => (extChartAt (𝓡 n) (b v)).symm (u v)) (F u₀) :=
      continuousAt_pi.2 fun v =>
        ContinuousAt.comp (continuousAt_extChartAt_symm'' (hFu₀.1 v))
          (continuous_apply v).continuousAt
    refine hci.eventually ((eventually_all.2 fun i => eventually_all.2 fun j => ?_).mono
      fun g (hg : ∀ i j, g i = g j → i = j) => hg)
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    · exact ((isClosed_eq (continuous_apply i) (continuous_apply j)).isOpen_compl.eventually_mem
        (hFu₀.2.ne h)).mono fun g hg he => absurd he hg
  refine (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffAt u₀
    ((((hγ b).contDiffAt hopen).comp u₀ hF).prodMk
      (hF.fderiv_right (m := ∞) (by simp)))).congr_of_eventuallyEq ?_
  filter_upwards [hev] with u hu
  have hsymm : ∀ v, (extChartAt (𝓡 n) (b v)).symm (F u v) = f (y u v) := fun v =>
    (extChartAt (𝓡 n) (b v)).left_inv (hu v).2.2
  have hd : HasFDerivAt F (ContinuousLinearMap.pi fun v =>
      (((tangentCoordChange (𝓡 n) (f (y u v)) (b v) (f (y u v))).comp
        (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
          mfderiv (𝓡 n) (𝓡 n) f (y u v))).comp
        (tangentCoordChange (𝓡 n) (c v) (y u v) (y u v))).comp
          (ContinuousLinearMap.proj v)) u := hasFDerivAt_pi.2 fun v => by
    have hsrc : y u v ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (c v)).source := by
      rw [← extChartAt_source (I := 𝓡 n)]
      exact (extChartAt (𝓡 n) (c v)).map_target (hu v).1
    have h1 := (mdifferentiableWithinAt_extChartAt_symm
      (I := 𝓡 n) (x := c v) (hu v).1).hasMFDerivWithinAt.hasMFDerivAt
        (by rw [(𝓡 n).range_eq_univ]; exact univ_mem)
    have e1 := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 n) hsrc
    rw [(extChartAt (𝓡 n) (c v)).right_inv (hu v).1] at e1
    replace h1 := h1.congr_mfderiv e1
    have hbc : f (y u v) ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (b v)).source := by
      rw [← extChartAt_source (I := 𝓡 n)]
      exact (hu v).2.2
    have h3 := ((contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) hbc).mdifferentiableAt
      (by simp)).hasMFDerivAt
    replace h3 := h3.congr_mfderiv (Manifold.mfderiv_extChartAt_eq_tangentCoordChange hbc)
    exact HasFDerivAt.comp (f := fun u' : PowerVector n k => u' v) (g := T v) u
      (h3.comp (u v) ((hf.mdifferentiableAt (x := y u v) (by simp)).hasMFDerivAt.comp (u v)
        h1)).hasFDerivAt (hasFDerivAt_apply v u)
  show (clopenPullback f U γ (y u)).compContinuousLinearMap _ = _
  rw [clopenPullback, if_pos fun v => (hu v).2.1]
  simp only [comp_apply, hd.fderiv]
  refine ContinuousAlternatingMap.ext fun w => ?_
  show γ (f ∘ y u) _ = γ (fun v => (extChartAt (𝓡 n) (b v)).symm (F u v)) _
  rw [show (fun v => (extChartAt (𝓡 n) (b v)).symm (F u v)) = f ∘ y u from funext hsymm]
  refine congrArg _ (funext fun r => funext fun v => ?_)
  show _ = tangentCoordChange (𝓡 n) (b v) ((extChartAt (𝓡 n) (b v)).symm (F u v))
    ((extChartAt (𝓡 n) (b v)).symm (F u v)) _
  rw [hsymm]
  exact ((tangentCoordChange_comp (I := 𝓡 n) ⟨⟨mem_extChartAt_source _, (hu v).2.2⟩,
    mem_extChartAt_source _⟩).trans
      (tangentCoordChange_self (I := 𝓡 n) (mem_extChartAt_source _))).symm

/-- **Forms with logarithmic corners pull back** along maps which on a clopen set are injective
with invertible differentials. -/
theorem isLogForm_clopenPullback (hU : IsClopen U) (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f)
    (hinj : InjOn f U) (hd : ∀ x ∈ U, Bijective (mfderiv (𝓡 n) (𝓡 n) f x))
    {γ : (Fin k → B) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ} (hγ : IsLogForm γ) :
    IsLogForm (clopenPullback f U γ) := by
  refine ⟨isSmooth_clopenPullback hU hf hinj hγ.1, fun E ε hε hemb hεd => ?_⟩
  obtain ⟨M, ι, ε', hε', hemb', hε'd, hon, hder⟩ :=
    exists_extended_embedding hU hf hinj hd hε hemb.injective hεd
  obtain ⟨J, p, Θ, hΘ, hv⟩ := hγ.2 M ε' hε' hemb' hε'd
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤)
    𝓘(ℝ, EuclideanSpace ℝ (Fin E)) (s := ε '' Uᶜ) (t := ε '' U)
    ((hU.compl.isClosed.isCompact.image hemb.continuous).isClosed)
    ((hU.isClosed.isCompact.image hemb.continuous).isClosed)
    (Set.disjoint_image_of_injective hemb.injective disjoint_compl_left)
  have hχs : ContDiff ℝ ∞ (⇑χ) := χ.contMDiff.contDiff
  refine ⟨J, p, fun j z => (∏ i, χ (z.1 i)) •
    (Θ j (blowupLift ι.toContinuousLinearMap z)).compContinuousLinearMap
      (blowupLift ι.toContinuousLinearMap), fun j => ?_, fun y hy w => ?_⟩
  · exact (contDiff_prod (t := Finset.univ) fun i _ => hχs.comp
      ((contDiff_apply ℝ (EuclideanSpace ℝ (Fin E)) i).comp contDiff_fst)).smul
        ((ContinuousAlternatingMap.compContinuousLinearMapCLM
          (blowupLift ι.toContinuousLinearMap) :
          (BlowupSpace M k [⋀^Fin D]→L[ℝ] ℝ) →L[ℝ] _).contDiff.comp
            ((hΘ j).comp (blowupLift ι.toContinuousLinearMap).contDiff))
  by_cases hall : ∀ i, y i ∈ U
  swap
  · obtain ⟨i, hi⟩ := not_forall.1 hall
    show clopenPullback f U γ y w = _
    rw [clopenPullback, if_neg hall]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    exact mul_eq_zero_of_right _ (mul_eq_zero_of_left
      (Finset.prod_eq_zero (Finset.mem_univ i) (hχ0 ⟨y i, hi, rfl⟩)) _)
  have hx : Injective (ε ∘ y) := hemb.injective.comp hy
  have hfy : ε' ∘ f ∘ y = ι ∘ ε ∘ y := funext fun i => hon _ (hall i)
  have hχ : ∏ i, χ ((blowupMap (ε ∘ y)).1 i) = 1 :=
    Finset.prod_eq_one fun i _ => hχ1 ⟨y i, hall i, rfl⟩
  show clopenPullback f U γ y w = _
  rw [clopenPullback, if_pos hall]
  refine (hv (f ∘ y) (fun i i' h => hy (hinj (hall i) (hall i') h))
    fun a => powerDeriv f y (w a)).trans (Finset.sum_congr rfl fun j _ => ?_)
  let P : (Fin k → EuclideanSpace ℝ (Fin E)) →L[ℝ] Fin k → EuclideanSpace ℝ (Fin M) :=
    ContinuousLinearMap.pi fun i => ι.toContinuousLinearMap.comp (ContinuousLinearMap.proj i)
  have hd' : (blowupLift ι.toContinuousLinearMap).comp (fderiv ℝ blowupMap (ε ∘ y)) =
      (fderiv ℝ blowupMap (ι ∘ ε ∘ y)).comp P := by
    have h1 := (blowupLift ι.toContinuousLinearMap).hasFDerivAt.comp (ε ∘ y)
      ((contDiffAt_blowupMap hx).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((contDiffAt_blowupMap (ι.injective.comp hx)).differentiableAt
      (by simp)).hasFDerivAt.comp (ε ∘ y) (P.hasFDerivAt (x := ε ∘ y))
    rw [show (⇑(blowupLift ι.toContinuousLinearMap) ∘ blowupMap :
      (Fin k → EuclideanSpace ℝ (Fin E)) → _) = blowupMap ∘ ⇑P from
        funext fun x => (blowupMap_isometry ι x).1.symm] at h1
    exact h1.unique h2
  rw [hfy, (blowupMap_isometry ι (ε ∘ y)).2]
  refine congrArg _ ?_
  show Θ j (blowupMap (ε' ∘ f ∘ y)) _ = (∏ i, χ ((blowupMap (ε ∘ y)).1 i)) *
    Θ j (blowupLift ι.toContinuousLinearMap (blowupMap (ε ∘ y))) _
  rw [hχ, one_mul, ← (blowupMap_isometry ι (ε ∘ y)).1, hfy]
  refine congrArg _ (funext fun a => ?_)
  refine Eq.trans ?_ (congrArg (fun T => T fun i => (show EuclideanSpace ℝ (Fin E) from
    mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin E)) ε (y i) (w a i))) hd').symm
  exact congrArg (fderiv ℝ blowupMap (ι ∘ ε ∘ y)) (funext fun i => hder _ (hall i) _)

end QuantisationTheory.BVBFV.GluedRegular

end
