/-
The embedding of `L²_1` in `L⁴` on stretched manifolds.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch
import Canon.Lemmas.Manifold.StraightParametrisation.Flat
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedFlat
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.Manifold.FrameHodge.Operator
import Canon.Lemmas.Manifold.SobolevEmbedding.CompactProduct
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Spaces
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The Sobolev embedding does not see the length of the neck

On the collar the turned frame is a coordinate frame with the coordinate across as last coordinate,
so in the arclength instead of that coordinate the turned stretched frame is one as well.  Cutting a function
off to finitely many such regions and to the part where nothing is stretched, and using in each
region the inequality of the model space, bounds its norm of `L⁶`, hence of `L⁴`, by that of its
jet, with a constant which is the same for all profiles.

## Main results

* `SeibergWitten.Cylinder.exists_straightParametrisation_stretchFrame`: the reparametrisation.
* `SeibergWitten.Cylinder.IsCollar.exists_eLpNorm_six_le_stretchFrame`: smooth functions.
* `SeibergWitten.Cylinder.IsCollar.exists_eLpNorm_four_le_stretchFrame`: jets.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold Manifold.FrameHodge Filter MeasureTheory Module TopologicalSpace

noncomputable section

namespace SeibergWitten.Cylinder

/-- The arclength grows at least like the coordinate. -/
theorem monotone_arcLength_sub_id {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) :
    Monotone fun t => arcLength ρ t - t :=
  monotone_of_hasDerivAt_nonneg (fun t => (hasDerivAt_arcLength hρ t).sub (hasDerivAt_id t))
    fun t => sub_nonneg.2 (hρ.one_le t)

/-- The arclength takes every value. -/
theorem surjective_arcLength {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) :
    Function.Surjective (arcLength ρ) := by
  have h0 : arcLength ρ 0 = 0 := intervalIntegral.integral_same
  refine (contDiff_arcLength hρ).continuous.surjective
    (tendsto_atTop_mono' _ ?_ tendsto_id) (tendsto_atBot_mono' _ ?_ tendsto_id)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h := monotone_arcLength_sub_id hρ ht
    simp only [h0, sub_zero, id_eq] at h ⊢
    linarith
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    have h := monotone_arcLength_sub_id hρ ht
    simp only [h0, sub_zero, id_eq] at h ⊢
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M} {τ : M → ℝ}

omit [IsManifold I ∞ M] in
/-- **In the arclength the stretched frame is a coordinate frame**, on the image of a straight
parametrisation of the frame in the collar in which the coordinate across is the last one. -/
theorem exists_straightParametrisation_stretchFrame {b : Basis (Fin 3) ℝ E}
    {f : OpenPartialHomeomorph E M} (hfs : ContMDiffOn 𝓘(ℝ, E) I ∞ f f.source)
    (hfd : ∀ z ∈ f.source, ∀ i, mfderiv 𝓘(ℝ, E) I f z (b i) = e i (f z)) (hfU : f.target ⊆ U)
    (hτ : ∀ z ∈ f.source, τ (f z) = b.repr z 2) {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) :
    ∃ g : OpenPartialHomeomorph E M,
      ContMDiffOn 𝓘(ℝ, E) I ∞ g g.source ∧ g.target = f.target ∧
        ∀ z ∈ g.source, ∀ i, mfderiv 𝓘(ℝ, E) I g z (b i) = stretchFrame U τ ρ e i (g z) := by
  set a : ℝ ≃ₜ ℝ := ((strictMono_arcLength hρ).orderIsoOfSurjective _
    (surjective_arcLength hρ)).toHomeomorph with ha
  have hat : ∀ t, a t = arcLength ρ t := fun t => rfl
  have hρ0 : ∀ t, ρ t ≠ 0 := fun t => by linarith [hρ.one_le t]
  have has : ContDiff ℝ ∞ a.symm :=
    a.contDiff_symm_deriv (f' := ρ) hρ0 (fun t => hasDerivAt_arcLength hρ t)
      (contDiff_arcLength hρ)
  have had : ∀ s, HasDerivAt a.symm (ρ (a.symm s))⁻¹ s := fun s =>
    (hasDerivAt_arcLength hρ (a.symm s)).of_local_left_inverse a.symm.continuous.continuousAt
      (hρ0 _) (Eventually.of_forall a.apply_symm_apply)
  -- change the last coordinate
  set P : E →L[ℝ] ℝ := (b.coord 2).toContinuousLinearMap
  have hP : ∀ i, P (b i) = (Pi.single 2 1 : Fin 3 → ℝ) i := fun i => by
    simp [P, Finsupp.single_apply, Pi.single_apply]
  have hP2 : P (b 2) = 1 := by simp [hP]
  set σ : E → E := fun z => z + (a.symm (P z) - P z) • b 2
  set σ' : E → E := fun z => z + (a (P z) - P z) • b 2
  have hPσ : ∀ z, P (σ z) = a.symm (P z) := fun z => by simp [σ, hP2]
  have hPσ' : ∀ z, P (σ' z) = a (P z) := fun z => by simp [σ', hP2]
  let S : E ≃ₜ E :=
    { toFun := σ
      invFun := σ'
      left_inv := fun z => by
        show σ z + (a (P (σ z)) - P (σ z)) • b 2 = z
        rw [hPσ, a.apply_symm_apply]
        simp only [σ, add_assoc, ← add_smul]
        rw [sub_add_sub_cancel', sub_self, zero_smul, add_zero]
      right_inv := fun z => by
        show σ' z + (a.symm (P (σ' z)) - P (σ' z)) • b 2 = z
        rw [hPσ', a.symm_apply_apply]
        simp only [σ', add_assoc, ← add_smul]
        rw [sub_add_sub_cancel', sub_self, zero_smul, add_zero]
      continuous_toFun := continuous_id.add
        (((a.symm.continuous.comp P.continuous).sub P.continuous).smul continuous_const)
      continuous_invFun := continuous_id.add
        (((a.continuous.comp P.continuous).sub P.continuous).smul continuous_const) }
  have hσs : ContDiff ℝ ∞ σ :=
    contDiff_id.add (((has.comp P.contDiff).sub P.contDiff).smul contDiff_const)
  refine ⟨S.toOpenPartialHomeomorph.trans f, ?_, ?_, ?_⟩
  · intro z hz
    exact ((hfs.contMDiffAt (f.open_source.mem_nhds hz.2)).comp z
      hσs.contMDiff.contMDiffAt).contMDiffWithinAt
  · simp
  · intro z hz i
    have hw : σ z ∈ f.source := hz.2
    have hfm : MDifferentiableAt 𝓘(ℝ, E) I f (σ z) :=
      (hfs.contMDiffAt (f.open_source.mem_nhds hw)).mdifferentiableAt (by simp)
    have hd : HasFDerivAt σ (ContinuousLinearMap.id ℝ E +
        (((ρ (a.symm (P z)))⁻¹ • P) - P).smulRight (b 2)) z :=
      (hasFDerivAt_id z).add
        ((((had (P z)).comp_hasFDerivAt z P.hasFDerivAt).sub P.hasFDerivAt).smul_const (b 2))
    have hsc : stretchFactor U τ ρ i (f (σ z)) • b i = fderiv ℝ σ z (b i) := by
      rw [hd.fderiv]
      have hn : neckScale U τ ρ (f (σ z)) = ρ (a.symm (P z)) := by
        rw [neckScale_of_mem (hfU (f.map_source hw)), hτ _ hw, ← hPσ z]
        rfl
      by_cases hi : i = 2
      · subst hi
        simp [stretchFactor, hn, hP2, sub_smul]
      · simp [stretchFactor, hi, hP]
    show mfderiv 𝓘(ℝ, E) I (f ∘ σ) z (b i) = _
    rw [mfderiv_comp z hfm
      ((hσs.differentiable (by simp)) z).mdifferentiableAt, mfderiv_eq_fderiv]
    refine (congrArg (mfderiv 𝓘(ℝ, E) I f (σ z)) hsc.symm).trans ?_
    refine (map_smul _ _ _).trans ?_
    rw [hfd _ hw i]
    rfl

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- A stretched derivative is no larger. -/
theorem norm_frameDeriv_stretchFrame_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) (i : Fin 3) (f : M → V) (x : M) :
    ‖frameDeriv (stretchFrame U τ ρ e) i f x‖ ≤ ‖frameDeriv e i f x‖ := by
  rw [frameDeriv_stretchFrame, norm_smul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  have h := one_le_neckScale (U := U) (τ := τ) hρ x
  unfold stretchFactor
  split_ifs
  · rw [norm_inv, Real.norm_of_nonneg (zero_le_one.trans h)]
    exact inv_le_one_of_one_le₀ h
  · simp

omit [FiniteDimensional ℝ E] in
/-- Off the middle of the collar the stretched frame is identified with the frame. -/
theorem IsCollar.isFrameIdentification_compl_core (hU : IsCollar he u U τ) {ρ : ℝ → ℝ}
    (hρ : IsNeckProfile ρ) :
    IsFrameIdentification (stretchFrame U τ ρ e) e
      (OpenPartialHomeomorph.ofSet (U ∩ τ ⁻¹' Icc (-(1 / 2)) (1 / 2))ᶜ
        hU.isClosed_core.isOpen_compl) where
  contMDiffOn := contMDiff_id.contMDiffOn
  contMDiffOn_symm := contMDiff_id.contMDiffOn
  mfderiv_eq x hx i := by
    show mfderiv I I id x (stretchFrame U τ ρ e i x) = e i x
    rw [mfderiv_id]
    refine (ContinuousLinearMap.id_apply (stretchFrame U τ ρ e i x)).trans ?_
    have hs : neckScale U τ ρ x = 1 := by
      by_cases h : x ∈ U
      · rw [neckScale_of_mem h]
        exact hρ.eq_one _ (le_of_not_gt fun hlt => hx ⟨h, abs_le.1 hlt.le⟩)
      · simp [neckScale, indicator_of_notMem h]
    simp [stretchFrame, stretchFactor, hs]

/-- **Regions of the collar with straight parametrisations for all profiles at once.** -/
theorem IsCollar.exists_straightParametrisation [BoundarylessManifold I M]
    (hU : IsCollar he u U τ) (hE : finrank ℝ E = 3) {p : M} (hp : p ∈ U) :
    ∃ O : Set M, IsOpen O ∧ p ∈ O ∧ ∀ ρ, IsNeckProfile ρ → ∃ g : OpenPartialHomeomorph E M,
      IsStraightParametrisation (coordBasis hE) (stretchFrame U τ ρ e) g ∧ g.target = O := by
  set S := hU.opens
  have : Nonempty S := ⟨⟨p, hp⟩⟩
  set f' := opensFlatFrame S he u
  set τ' : S → ℝ := fun x => τ (x : M)
  have hτ : ContMDiffOn I 𝓘(ℝ) ∞ τ' ((Subtype.val : S → M) ⁻¹' (chartAt H p).source) := fun x _ =>
    ((hU.contMDiffOn.contMDiffAt (hU.isOpen.mem_nhds x.2)).comp x
      (contMDiff_subtype_val x)).contMDiffWithinAt
  have hd : ∀ x : S, ∀ i, frameDeriv f' i τ' x = (Pi.single 2 1 : Fin 3 → ℝ) i := fun x i => by
    have h : frameDeriv f' i τ' x = frameDeriv (flatField he u) i τ (x : M) := by
      show mfderiv I 𝓘(ℝ) (τ ∘ Subtype.val) x (f' i x) = _
      rw [mfderiv_comp x ((hU.contMDiffOn.contMDiffAt (hU.isOpen.mem_nhds x.2)).mdifferentiableAt
        (by simp)) ((contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp)),
        mfderiv_opens_subtype_val]
      rfl
    rw [h]
    simp only [frameDeriv, flatField, map_sum, map_smul]
    refine (Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (hU.frameDeriv_eq x x.2 k)).trans ?_
    show ∑ k, (axisTurn (direction he u (x : M)) i k * (Pi.single 2 1 : Fin 3 → ℝ) k : ℝ) =
      (Pi.single 2 1 : Fin 3 → ℝ) i
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp [axisTurn]
  obtain ⟨F, hFs, hFd, hpF, hFV, hFτ⟩ := Manifold.exists_straightParametrisation hE
    hU.isLocalFrameOn_opensFlatFrame ((chartAt H p).open_source.preimage continuous_subtype_val)
    (fun x _ i j k => hU.structureFunction_opensFlatFrame i j k x) hτ (fun x _ i => hd x i)
    (p := ⟨p, hp⟩) (mem_chart_source H p)
  set j : OpenPartialHomeomorph S M := S.openPartialHomeomorphSubtypeCoe ⟨⟨p, hp⟩⟩
  refine ⟨Subtype.val '' F.target, S.isOpen.isOpenMap_subtype_val _ F.open_target, ⟨_, hpF, rfl⟩,
    fun ρ hρ => ?_⟩
  obtain ⟨G, hGs, hGt, hGd⟩ := exists_straightParametrisation_stretchFrame (U := (univ : Set S))
    hFs hFd (subset_univ _) hFτ hρ
  refine ⟨G.trans j, ⟨?_, fun z hz => ?_, p, ?_⟩, ?_⟩
  · exact fun z hz => ((contMDiff_subtype_val _).comp z
      (hGs.contMDiffAt (G.open_source.mem_nhds hz.1))).contMDiffWithinAt
  · have hy : (G z : M) ∈ U := (G z).2
    refine ⟨axisTurn (direction he u (G z : M)), ?_, fun i k => ?_, fun i => ?_⟩
    · rw [(axisTurn_orthogonal (hU.direction_two _ hy) (hU.sum_direction_sq _ hy)).2, abs_one]
    · have h1 := hU.sum_direction_sq _ hy
      have hle : ∀ m, |direction he u (G z : M) m| ≤ 1 := fun m =>
        (sq_le_one_iff_abs_le_one _).1 ((Finset.single_le_sum (fun l _ => sq_nonneg
          (direction he u (G z : M) l)) (Finset.mem_univ m)).trans h1.le)
      fin_cases i <;> fin_cases k <;> simp [axisTurn, hle]
    · show mfderiv 𝓘(ℝ, E) I (Subtype.val ∘ G) z (coordBasis hE i) = _
      rw [mfderiv_comp z ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp))
        ((hGs.contMDiffAt (G.open_source.mem_nhds hz.1)).mdifferentiableAt (by simp)),
        mfderiv_opens_subtype_val]
      refine (hGd z hz.1 i).trans ?_
      have h := hU.flatField_stretchFrame hρ i (G z : M)
      rw [flatField, hU.direction_stretchFrame hρ] at h
      refine Eq.trans ?_ h.symm
      simp [stretchFrame, stretchFactor, neckScale_of_mem hy, neckScale_of_mem (mem_univ (G z)),
        τ']
      rfl
  · rintro _ ⟨hy, hy'⟩
    have := hFV (hGt ▸ hy')
    rwa [mem_preimage, show (j.symm _ : M) = _ from j.right_inv hy] at this
  · ext y
    constructor
    · rintro ⟨hy, hy'⟩
      exact ⟨j.symm y, hGt ▸ hy', j.right_inv hy⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨j.map_source (mem_univ w), ?_⟩
      rw [mem_preimage, show j.symm (w : M) = w from j.left_inv (mem_univ w), hGt]
      exact hw

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace IsCollar

variable (hU : IsCollar he u U τ)
include hU

omit [T2Space M] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Off the middle of the collar the norms are those of the frame. -/
theorem eLpNorm_stretchFrame_of_support_subset {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) {g : M → V}
    (hg : ∀ x ∈ U ∩ τ ⁻¹' Icc (-(1 / 2)) (1 / 2), g x = 0) (p : ℝ≥0∞) :
    eLpNorm g p (frameVolume (stretchFrame U τ ρ e)) = eLpNorm g p (frameVolume e) := by
  have hs : Function.support g ⊆ (U ∩ τ ⁻¹' Icc (-(1 / 2)) (1 / 2))ᶜ :=
    fun x hx hxc => hx (hg x hxc)
  have h := (hU.isFrameIdentification_compl_core hρ).map_restrict
  simp only [OpenPartialHomeomorph.ofSet_source, OpenPartialHomeomorph.ofSet_target,
    OpenPartialHomeomorph.ofSet_apply, Measure.map_id] at h
  rw [← eLpNorm_restrict_eq_of_support_subset hs, h, eLpNorm_restrict_eq_of_support_subset hs]

/-- **The inequality of Sobolev on smooth functions**, with one constant for all profiles. -/
theorem exists_eLpNorm_six_le_stretchFrame (hE : finrank ℝ E = 3) :
    ∃ C : ℝ≥0, ∀ ρ, IsNeckProfile ρ → ∀ w : M → V, ContMDiff I 𝓘(ℝ, V) ∞ w →
      eLpNorm w 6 (frameVolume (stretchFrame U τ ρ e)) ≤
        C * (eLpNorm w 2 (frameVolume (stretchFrame U τ ρ e)) +
          ∑ i, eLpNorm (frameDeriv (stretchFrame U τ ρ e) i w) 2
            (frameVolume (stretchFrame U τ ρ e))) := by
  set Z := U ∩ τ ⁻¹' Icc (-(1 / 2)) (1 / 2)
  have hZ : IsClosed Z := hU.isClosed_core
  choose O hO hpO hg using fun x : Z => hU.exists_straightParametrisation hE x.2.1
  obtain ⟨t, ht⟩ := hZ.isCompact.elim_finite_subcover (fun x => O x) hO
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hpO _⟩
  set W : Option t → Set M := fun i => i.elim Zᶜ fun x => O x
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ W
    (fun i => Option.rec hZ.isOpen_compl (fun x => hO x) i) fun x _ => by
      by_cases hx : x ∈ Z
      · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (ht hx)
        exact mem_iUnion.2 ⟨some ⟨z, hz⟩, hxz⟩
      · exact mem_iUnion.2 ⟨none, hx⟩
  have hb : ∀ i j, ∃ B : ℝ≥0, ∀ x, ‖frameDeriv e j (φ i) x‖ ≤ B := fun i j => by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j).continuous
        (φ i).contMDiff (by simp)).continuousOn
    exact ⟨B.toNNReal, fun x => (hB x (mem_univ x)).trans (Real.le_coe_toNNReal B)⟩
  choose B hB using hb
  obtain ⟨K, hK⟩ := exists_eLpNorm_six_le_straight (I := I) (M := M) (V := V) hE
  obtain ⟨K₀, hK₀⟩ := SobolevEmbedding.exists_eLpNorm_le_sobolev (V := V) hE he (le_refl 6)
  refine ⟨∑ i, (K + K₀) * (1 + ∑ j, (1 + B i j)), fun ρ hρ w hw => ?_⟩
  have he' := hU.isLocalFrameOn_stretchFrame hρ
  set e' := stretchFrame U τ ρ e
  set ν := frameVolume e'
  set N := eLpNorm w 2 ν + ∑ i, eLpNorm (frameDeriv e' i w) 2 ν
  have hφw : ∀ i, ContMDiff I 𝓘(ℝ, V) ∞ fun x => φ i x • w x :=
    fun i => (φ i).contMDiff.smul hw
  have hts : ∀ i, tsupport (fun x => φ i x • w x) ⊆ W i := fun i =>
    (tsupport_smul_subset_left (φ i) w).trans (hφ i)
  -- the pieces
  have hd : ∀ i j, eLpNorm (frameDeriv e' j fun x => φ i x • w x) 2 ν ≤
      (1 + B i j : ℝ≥0) * N := fun i j => by
    refine le_trans (le_of_eq (congrArg (fun g => eLpNorm g 2 ν) (funext fun x =>
      frameDeriv_fun_smul e' j ((φ i).contMDiff.mdifferentiable (by simp) x)
        (hw.mdifferentiable (by simp) x)))) ?_
    have hm := (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he' j).continuous
      (φ i).contMDiff (by simp)).smul hw.continuous
    have hm' := (φ i).contMDiff.continuous.smul (continuous_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he' j).continuous hw (by simp))
    refine (eLpNorm_add_le hm'.aestronglyMeasurable hm.aestronglyMeasurable one_le_two).trans ?_
    rw [ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
    refine add_le_add (le_trans (eLpNorm_mono fun x => ?_)
      ((Finset.single_le_sum (f := fun k => eLpNorm (frameDeriv e' k w) 2 ν) (fun _ _ => zero_le)
        (Finset.mem_univ j)).trans le_add_self)) ?_
    · rw [Pi.smul_apply', norm_smul, Real.norm_of_nonneg (φ.nonneg i x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (φ.le_one i x)
    · refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2).trans
        (mul_le_mul' le_rfl le_self_add)
      rw [Pi.smul_apply', nnnorm_smul]
      refine mul_le_mul' ?_ le_rfl
      exact NNReal.coe_le_coe.1 ((norm_frameDeriv_stretchFrame_le hρ j _ x).trans (hB i j x))
  have h2 : ∀ i, eLpNorm (fun x => φ i x • w x) 2 ν ≤ N := fun i => by
    refine (eLpNorm_mono fun x => ?_).trans le_self_add
    rw [norm_smul, Real.norm_of_nonneg (φ.nonneg i x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (φ.le_one i x)
  have hpiece : ∀ i, eLpNorm (fun x => φ i x • w x) 6 ν ≤
      ((K + K₀) * (1 + ∑ j, (1 + B i j)) : ℝ≥0) * N := fun i => by
    rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_one,
      ENNReal.ofNNReal_finsetSum, mul_assoc, add_mul (1 : ℝ≥0∞), one_mul, Finset.sum_mul, add_mul]
    rcases i with _ | x
    · refine le_trans ?_ le_add_self
      have h0 : ∀ y ∈ Z, φ none y • w y = 0 := fun y hy =>
        image_eq_zero_of_notMem_tsupport (f := fun x => φ none x • w x) fun h => hts none h hy
      have h0' : ∀ j, ∀ y ∈ Z, frameDeriv e j (fun x => φ none x • w x) y = 0 := fun j y hy =>
        frameDeriv_eq_zero_of_notMem_tsupport e j fun h => hts none h hy
      have := isLocallyFiniteMeasure_frameVolume he
      refine le_trans (le_of_eq (hU.eLpNorm_stretchFrame_of_support_subset hρ h0 6)) ?_
      refine ((hK₀ _ (fun j => frameDeriv e j fun x => φ none x • w x)
        ((hφw none).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun j => (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j).continuous
          (hφw none) (by simp)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        fun j => isWeakFrameDeriv_frameDeriv he j ((hφw none).of_le (by simp))).2).trans ?_
      refine mul_le_mul' le_rfl (add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_))
      · rw [← hU.eLpNorm_stretchFrame_of_support_subset hρ h0]
        exact h2 none
      · rw [← hU.eLpNorm_stretchFrame_of_support_subset hρ (h0' j)]
        refine le_trans (le_of_eq (eLpNorm_congr_norm_ae (ae_of_all _ fun y => ?_))) (hd none j)
        by_cases hy : y ∈ Z
        · rw [h0' j y hy, frameDeriv_eq_zero_of_notMem_tsupport e' j fun h => hts none h hy]
        · exact congrArg norm ((hU.isFrameIdentification_compl_core hρ).frameDeriv_comp
            (x := y) hy j ((hφw none _).mdifferentiableAt (by simp))).symm
    · refine le_trans ?_ le_self_add
      obtain ⟨g, hg, hgt⟩ := hg x.1 ρ hρ
      refine (hK e' g he' hg _ (hφw _) (HasCompactSupport.of_compactSpace _)
        (hgt ▸ hts (some x))).trans ?_
      exact mul_le_mul' le_rfl ((Finset.sum_le_sum fun j _ => hd _ j).trans le_add_self)
  calc eLpNorm w 6 ν = eLpNorm (∑ i, fun x => φ i x • w x) 6 ν := by
        congr 1
        funext x
        rw [Finset.sum_apply, ← Finset.sum_smul, ← finsum_eq_sum_of_fintype,
          φ.sum_eq_one (mem_univ x), one_smul]
    _ ≤ ∑ i, eLpNorm (fun x => φ i x • w x) 6 ν :=
        eLpNorm_sum_le (fun i _ => (hφw i).continuous.aestronglyMeasurable) (by norm_num)
    _ ≤ _ := by
        rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => hpiece i

/-- **The embedding of `L²_1` in `L⁴`**, with one constant for all profiles. -/
theorem exists_eLpNorm_four_le_stretchFrame (hE : finrank ℝ E = 3) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ ρ (hρ : IsNeckProfile ρ)
      (J : ↥(frameSobolevJets V (hU.isLocalFrameOn_stretchFrame hρ))),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume (stretchFrame U τ ρ e)) ≤
        ENNReal.ofReal (S * ‖J‖) := by
  obtain ⟨C, hC⟩ := hU.exists_eLpNorm_six_le_stretchFrame (V := V) hE
  set c : ℝ := (C * 4 : ℝ≥0) ^ (3 / 4 : ℝ)
  refine ⟨c, Real.rpow_nonneg NNReal.zero_le_coe _, fun ρ hρ J => ?_⟩
  have := fact_one_le_four
  have he' := hU.isLocalFrameOn_stretchFrame hρ
  set e' := stretchFrame U τ ρ e
  set T := jetValueFour hE he' V
  have key : ∀ (w : M → V) (hw : ContMDiff I 𝓘(ℝ, V) ∞ w),
      ‖T (smoothJet he' hw)‖ ≤ c * ‖smoothJet he' hw‖ := fun w hw => by
    set G := smoothJet he' hw
    have hG := coeFn_smoothJet he' hw
    have h1 : eLpNorm w 2 (frameVolume e') ≤ eLpNorm G.1 2 (frameVolume e') :=
      eLpNorm_mono_ae (hG.mono fun x hx => by rw [hx]; exact le_max_left _ _)
    have h2 : ∀ i, eLpNorm (frameDeriv e' i w) 2 (frameVolume e') ≤
        eLpNorm G.1 2 (frameVolume e') := fun i =>
      eLpNorm_mono_ae (hG.mono fun x hx => by
        rw [hx]; exact (norm_le_pi_norm (fun j => frameDeriv e' j w x) i).trans (le_max_right _ _))
    have h6 : eLpNorm w 6 (frameVolume e') ≤
        (C * 4 : ℝ≥0) * eLpNorm G.1 2 (frameVolume e') := by
      refine (hC ρ hρ w hw).trans (le_trans (mul_le_mul' le_rfl
        (add_le_add h1 (Finset.sum_le_sum fun i _ => h2 i))) (le_of_eq ?_))
      rw [Fin.sum_univ_three, ENNReal.coe_mul, mul_assoc]
      congr 1
      push_cast
      ring
    have h4 := (SobolevEmbedding.eLpNorm_four_le_interpolation
      (hw.continuous.aestronglyMeasurable (μ := frameVolume e'))).trans
      (mul_le_mul' (ENNReal.rpow_le_rpow h1 (by norm_num))
        (ENNReal.rpow_le_rpow h6 (by norm_num)))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 4), mul_left_comm,
      ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)] at h4
    norm_num only [ENNReal.rpow_one] at h4
    have hT : eLpNorm (T G) 4 (frameVolume e') = eLpNorm w 4 (frameVolume e') :=
      eLpNorm_congr_ae ((coeFn_jetValueFour hE he' G).trans
        (hG.mono fun x hx => congrArg Prod.fst hx))
    rw [Submodule.coe_norm, Lp.norm_def, Lp.norm_def, hT,
      show c = (((C * 4 : ℝ≥0) : ℝ≥0∞) ^ (3 / 4 : ℝ)).toReal by
        rw [← ENNReal.toReal_rpow]; rfl, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ?_ (Lp.eLpNorm_ne_top _)) h4
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top
  obtain ⟨w, hw, hlim⟩ := exists_seq_smoothJet_tendsto he' J
  have hle : ‖T J‖ ≤ c * ‖J‖ :=
    le_of_tendsto_of_tendsto' (((T.continuous.tendsto J).comp hlim).norm)
      (hlim.norm.const_mul c) fun n => key (w n) (hw n)
  rw [← eLpNorm_congr_ae (coeFn_jetValueFour hE he' J), ← Lp.enorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hle

end IsCollar

end SeibergWitten.Cylinder
