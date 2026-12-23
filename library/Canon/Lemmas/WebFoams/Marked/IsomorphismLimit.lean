/-
Limits of isomorphisms of bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapChange
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Field
import Canon.Lemmas.WebFoams.Finiteness.Homs
import Canon.Lemmas.WebFoams.Marked.CommonGauges
import Canon.Lemmas.WebFoams.Marked.OverManifold
import Canon.Lemmas.WebFoams.Marked.ParallelLimit

/-!
# Limits of isomorphisms of bundles

Isomorphisms of two bundles of quaternion algebras over larger and larger open parts of an orbifold
are given.  If the differences of the connections tend to zero in square mean on compact sets, then
a part of the sequence tends to an isomorphism which keeps the connections.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isBundleMap_limit`
-/

open scoped ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T T' : MetricFrame I X n} {O : Set X}
  {hO : IsOpen O} {F : QuaternionBundle T} {F' : QuaternionBundle T'} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {B : X → Matrix (Fin n) (Fin n) ℝ} {b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {x : X}

/-- The bundle of the linear maps from the fibres of `F` to those of `F'`. -/
private def maps (F : QuaternionBundle T) (F' : QuaternionBundle T') :=
  (F.refineRight T').toMetricBundle.homs (F'.refine T).toMetricBundle

/-- The inverse of an isomorphism as a section. -/
private def inverseSection (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (x : X) :
    PiLp 2 fun _ : Fin (Module.finrank ℝ ℍ[ℝ]) => ℍ[ℝ] :=
  homMap.symm ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])

omit [TopologicalSpace X] in
private theorem homMap_inverseSection (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (x : X) (p : ℍ[ℝ]) :
    homMap (inverseSection U x) p = (U x).symm p := by
  rw [inverseSection, ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- The norm of a linear map is at most twice its largest value at a basis. -/
private theorem norm_le_two_mul {a : PiLp 2 fun _ : Fin (Module.finrank ℝ ℍ[ℝ]) => ℍ[ℝ]} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ v : ℍ[ℝ], ‖v‖ = 1 → ‖homMap a v‖ ≤ c) : ‖a‖ ≤ 2 * c := by
  set e := stdOrthonormalBasis ℝ ℍ[ℝ]
  have h1 (j) : ‖a j‖ ≤ c := by
    have h2 : homMap a (e j) = a j := by
      rw [homMap_apply]
      simp [e, orthonormal_iff_ite.1 (stdOrthonormalBasis ℝ ℍ[ℝ]).orthonormal]
    exact h2 ▸ h _ (e.orthonormal.1 j)
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.2 ⟨by positivity, (Finset.sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h1 j) 2).trans_eq ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Quaternion.finrank_eq_four]
  ring

omit [I.Boundaryless] in
/-- Isomorphisms over the identity of the manifold are smooth sections. -/
private theorem isSmoothAt_inverseSection
    (hU : F'.cover.IsCovered F.cover (.ofSet _ (hO.preimage continuous_proj)) (U ∘ proj))
    (hx : x ∈ O) : (F.maps F').IsSmoothAt (inverseSection U) x := by
  have h1 := InstantonKnot.MetricBundle.IsCovered.symm hU contMDiff_id.contMDiffOn
  have h2 : (F.refineRight T').cover.IsCovered (F'.refine T).cover
      (.ofSet _ (hO.preimage continuous_proj)) fun y => (U (proj y)).symm :=
    fun k l y hy hk hl => h1 k.1 l.2 y hy hk.1 hl.2
  exact (InstantonKnot.MetricBundle.isCovered_ofSet_iff _).1 h2 (lift x)
    (by rwa [mem_preimage, proj_lift])

omit [I.Boundaryless] in
/-- At a regular point the matrices are those between the frames. -/
private theorem IsBundleMap.matrix_eq (h : F'.IsBundleMap F (.ofSet O hO) U B b) (hx : x ∈ O)
    (hr : lift x ∈ (regular : Set (Cover I X))) :
    B x = T'.cover.changeMatrix T.cover (lift x) := by
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
  have h1 := he.toIsLift.derivMatrix_eq T' T he.lift_mem_source hr
    (isLift_ofSet hO (x := proj (lift x)) (by rwa [proj_lift]))
  rw [he.derivMatrix_eq, proj_lift] at h1
  exact h1

/-- Isomorphisms over identifications of the frames.  If they are chosen anew at the singular
points, then the frames correspond. -/
private theorem exists_isBundleMap_one_of_isIdentification
    (hT : T.IsIdentification T' (.ofSet O hO))
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F.toMetricBundle.IsCovered F'.toMetricBundle (.ofSet O hO) U) :
    ∃ U' b, F.IsBundleMap F' (.ofSet O hO) U' 1 b ∧
      ∀ x ∈ O, lift x ∈ (regular : Set (Cover I X)) → U' x = U x := by
  classical
  obtain ⟨U₁, h1, h2, h3⟩ := exists_isCovered_comp_proj hmul hU
  choose e he using fun x : O => hT x x.2
  have hm (x : O) : IsMove I (proj : Cover I X → X) (e x) :=
    ⟨(he x).contMDiffOn, (he x).contMDiffOn_symm, fun hy => (he x).proj_apply hy⟩
  choose A hA hA' using fun x : O => (F'.isIdentificationOn_of_isMove (hm x)).exists_isCovered
  let U' (x : X) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    if hx : x ∈ O then (U₁ x).trans (A ⟨x, hx⟩ (lift x)) else .refl ℝ ℍ[ℝ]
  have hU' {x : X} (hx : x ∈ O) : U' x = (U₁ x).trans (A ⟨x, hx⟩ (lift x)) := dif_pos hx
  have h4 {x : X} (hx : x ∈ O) (hr : lift x ∈ (regular : Set (Cover I X))) : U' x = U₁ x := by
    rw [hU' hx, hA' _ _ ⟨(he _).lift_mem_source, hr⟩]
    rfl
  have h5 (x : O) : F.toMetricBundle.IsCoveredLift F'.toMetricBundle (.ofSet O hO) U' x (e x)
      fun y => (U₁ (proj y)).trans (A x y) := by
    refine ⟨(he x).toIsLift, fun k l y hy => (h2.trans (hA x) contMDiff_id.contMDiffOn) k l y
      ⟨(he x).proj_mem_source hy, hy⟩, fun {y} hy hy' => ?_⟩
    obtain rfl | hr := hy'
    · rw [proj_lift, hU' x.2]
    · rw [hA' x y ⟨hy, hr⟩, h4 ((he x).proj_mem_source hy) (lift_mem_regular_iff.2 hr)]
      rfl
  have h6 (x : X) (p q : ℍ[ℝ]) : U' x (p * q) = U' x p * U' x q := by
    by_cases hx : x ∈ O
    · have h7 := map_mul_of_isCoveredLift (h5 ⟨x, hx⟩) (fun z hz hr => ?_)
        (he ⟨x, hx⟩).lift_mem_source p q
      · simpa only [hU' hx, proj_lift] using h7
      · rw [h4 ((he ⟨x, hx⟩).proj_mem_source hz) (lift_mem_regular_iff.2 hr)]
        exact h1 _
    · simp [U', hx]
  obtain ⟨b, hb⟩ := exists_isBundleMap_of_derivMatrix (B := 1) hT.isPositive h6 fun x hx =>
    ⟨_, _, h5 ⟨x, hx⟩, (he ⟨x, hx⟩).derivMatrix_eq_one⟩
  exact ⟨U', b, hb, fun x hx hr => (h4 hx hr).trans (h3 x hx hr)⟩

variable [T2Space X]

/-- The derivative of an isomorphism is given by the difference of the connections. -/
private theorem homMap_deriv (h : F'.IsBundleMap F (.ofSet O hO) U B b) (hx : x ∈ O)
    (hr : lift x ∈ (regular : Set (Cover I X)))
    {f : X → PiLp 2 fun _ : Fin (Module.finrank ℝ ℍ[ℝ]) => ℍ[ℝ]} (hf : (F.maps F').IsSmoothAt f x)
    (hfU : f =ᶠ[𝓝 x] inverseSection U) (i : Fin n) (v : ℍ[ℝ]) :
    homMap ((F.maps F').deriv i f x) v = -⁅b x i, (U x).symm v⁆ := by
  have hk := T.cover.mem_source_index (lift x)
  obtain ⟨φ, hφ, h1⟩ := F.exists_read_eventuallyEq hr hk (F.cover.turn _ (lift x) v)
  have hφv : φ x = v := by
    have h2 := (F.cover.turn _ (lift x)).injective h1.self_of_nhds
    rwa [Function.comp_apply, proj_lift] at h2
  have h3 : (F.refineRight T').IsSmoothAt φ x :=
    InstantonKnot.MetricBundle.isSmoothAt_refineRight.2 (hφ.isSmoothAt x)
  have h4 := (MetricBundle.isParallelPairing_homs (F.refineRight T').toMetricBundle
    (F'.refine T).toMetricBundle).deriv hf.isDiffAt h3.isDiffAt i
  have h5 : (F'.refine T).deriv i (fun y => homValue (f y) (φ y)) x =
      (U x).symm (∑ l, B x i l • F.deriv l φ x) - ⁅b x i, (U x).symm (φ x)⁆ := by
    refine (MetricBundle.deriv_congr_of_eventuallyEq (g := fun y => (U y).symm (φ y)) ?_ i).trans
      ((InstantonKnot.MetricBundle.deriv_refine (h.isSmoothAt_comp hx
        (hφ.isSmoothAt x)).isDiffAt.lift).trans (h.deriv_comp i hx (hφ.isDiffAt x)))
    filter_upwards [hfU] with y hy
    rw [hy, homValue_apply, inverseSection, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have h6 : (F.refineRight T').deriv i φ x = ∑ l, B x i l • F.deriv l φ x := by
    rw [h.matrix_eq hx hr]
    exact InstantonKnot.MetricBundle.deriv_refineRight (hφ.isDiffAt x).lift
  have h7 (w : ℍ[ℝ]) : homValue (f x) w = (U x).symm w := by
    rw [hfU.self_of_nhds, homValue_apply, inverseSection, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [h5, h6, h7, hφv, sub_eq_neg_add] at h4
  exact (add_right_cancel h4).symm

/-- The norm of the derivative of an isomorphism. -/
private theorem norm_deriv_le (h : F'.IsBundleMap F (.ofSet O hO) U B b) (hx : x ∈ O)
    (hr : lift x ∈ (regular : Set (Cover I X)))
    {f : X → PiLp 2 fun _ : Fin (Module.finrank ℝ ℍ[ℝ]) => ℍ[ℝ]} (hf : (F.maps F').IsSmoothAt f x)
    (hfU : f =ᶠ[𝓝 x] inverseSection U) (i : Fin n) : ‖(F.maps F').deriv i f x‖ ≤ 4 * ‖b x‖ := by
  rw [show (4 : ℝ) * ‖b x‖ = 2 * (2 * ‖b x‖) by ring]
  refine norm_le_two_mul (by positivity) fun v hv => ?_
  have h1 : ‖b x i‖ ≤ ‖b x‖ := PiLp.norm_apply_le _ _
  rw [homMap_deriv h hx hr hf hfU, norm_neg, Ring.lie_def, two_mul]
  refine (norm_sub_le _ _).trans ?_
  rwa [norm_mul, norm_mul, LinearIsometryEquiv.norm_map, hv, mul_one, one_mul,
    ← two_mul, ← two_mul, mul_le_mul_iff_right₀ two_pos]

/-- The linear map is an automorphism of the quaternions. -/
private def IsAutomorphism (a : PiLp 2 fun _ : Fin (Module.finrank ℝ ℍ[ℝ]) => ℍ[ℝ]) : Prop :=
  (∀ p : ℍ[ℝ], ‖homMap a p‖ = ‖p‖) ∧ ∀ p q : ℍ[ℝ], homMap a (p * q) = homMap a p * homMap a q

private theorem isClosed_isAutomorphism : IsClosed {a | IsAutomorphism a} := by
  have h1 (p : ℍ[ℝ]) : Continuous fun a : PiLp 2 fun _ : Fin (Module.finrank ℝ ℍ[ℝ]) => ℍ[ℝ] =>
      homMap a p := homMap.continuous.clm_apply continuous_const
  simp only [IsAutomorphism, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun p => isClosed_eq (h1 p).norm continuous_const).inter
    (isClosed_iInter fun p => isClosed_iInter fun q => isClosed_eq (h1 _) ((h1 p).mul (h1 q)))

private theorem IsAutomorphism.exists_inverseSection
    {a : PiLp 2 fun _ : Fin (Module.finrank ℝ ℍ[ℝ]) => ℍ[ℝ]} (ha : IsAutomorphism a) :
    ∃ W : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ p q, W (p * q) = W p * W q) ∧
      homMap.symm (W.symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) = a := by
  let W : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    LinearIsometry.toLinearIsometryEquiv ⟨(homMap a : ℍ[ℝ] →L[ℝ] ℍ[ℝ]).toLinearMap, ha.1⟩ rfl
  have hW (p q : ℍ[ℝ]) : W (p * q) = W p * W q := ha.2 p q
  refine ⟨W.symm, fun p q => W.injective (by simp [hW]), homMap.injective ?_⟩
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

private theorem IsAutomorphism.congr {a a' : PiLp 2 fun _ : Fin (Module.finrank ℝ ℍ[ℝ]) => ℍ[ℝ]}
    (ha : IsAutomorphism a) {R S : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hR : ∀ p q, R (p * q) = R p * R q)
    (hS : ∀ p q, S (p * q) = S p * S q) (h : ∀ v, homMap a' v = R (homMap a (S v))) :
    IsAutomorphism a' :=
  ⟨fun p => by rw [h, R.norm_map, ha.1, S.norm_map], fun p q => by simp only [h, hS, ha.2, hR]⟩

private theorem symm_mul {R : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hR : ∀ p q, R (p * q) = R p * R q) (p q : ℍ[ℝ]) :
    R.symm (p * q) = R.symm p * R.symm q :=
  R.injective (by simp [hR])

omit [I.Boundaryless] [T2Space X] in
/-- In the gauges automorphisms stay automorphisms. -/
private theorem isAutomorphism_turn_iff (F : QuaternionBundle T) (F' : QuaternionBundle T')
    (k : (T'.refine T).cover.Index) (y : Cover I X)
    (a : PiLp 2 fun _ : Fin (Module.finrank ℝ ℍ[ℝ]) => ℍ[ℝ]) :
    IsAutomorphism ((F.maps F').cover.turn k y a) ↔ IsAutomorphism a := by
  have h (v : ℍ[ℝ]) := (F.refineRight T').cover.homMap_turn (F'.refine T).cover k y a v
  have h1 := (F.refineRight T').turn_mul k y
  have h2 := (F'.refine T).turn_mul k y
  exact ⟨fun ha => ha.congr (symm_mul h2) h1 fun v => (((F'.refine T).cover.turn k y).injective
    ((LinearIsometryEquiv.apply_symm_apply _ _).trans ((h _).trans (by simp)))).symm,
      fun ha => ha.congr h2 (symm_mul h1) h⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]

omit [T2Space X] in
/-- A smooth section consists of automorphisms if it does so almost everywhere. -/
private theorem isAutomorphism_of_ae {f : X → PiLp 2 fun _ : Fin (Module.finrank ℝ ℍ[ℝ]) => ℍ[ℝ]}
    (hf : (F.maps F').IsSmooth f) (h : ∀ᵐ x ∂T'.volume, IsAutomorphism (f x)) (x : X) :
    IsAutomorphism (f x) := by
  set k := (T'.refine T).cover.index (lift x)
  have hk := (T'.refine T).cover.mem_source_index (lift x)
  have h1 := Measure.dense_of_ae (T'.ae_volume_iff.1 h)
  have h2 : ContinuousAt ((F.maps F').cover.read k (f ∘ proj)) (lift x) :=
    (hf.contMDiffAt hk).continuousAt
  have h3 := isClosed_isAutomorphism.mem_of_frequently_of_tendsto
    ((mem_closure_iff_frequently.1 (h1 (lift x))).mono fun y hy =>
      (isAutomorphism_turn_iff F F' k y _).2 hy) h2
  have h4 := (isAutomorphism_turn_iff F F' k _ _).1 h3
  rwa [Function.comp_apply, proj_lift] at h4

omit [I.Boundaryless] [T2Space X] in
private theorem ae_lift_mem_regular (T : MetricFrame I X n) [I.Boundaryless] :
    ∀ᵐ x ∂T.volume, lift x ∈ (regular : Set (Cover I X)) := by
  refine T.ae_volume_iff.2 ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular] with y hy
  exact lift_mem_regular_iff.2 (not_not.1 hy)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [I.Boundaryless]
  [T2Space X] in
private theorem eventually_lift_mem_regular (hr : lift x ∈ (regular : Set (Cover I X))) :
    ∀ᶠ y in 𝓝 x, lift y ∈ (regular : Set (Cover I X)) := by
  filter_upwards [((isOpenQuotientMap_proj I X).isOpenMap _ isOpen_regular).mem_nhds
    ⟨lift x, hr, proj_lift x⟩]
  rintro _ ⟨y, hy, rfl⟩
  exact lift_mem_regular_iff.2 hy

/-- **Limits of isomorphisms.** -/
theorem exists_isBundleMap_limit (hT : T'.IsIdentification T (.refl X)) {O : ℕ → Set X}
    {hO : ∀ m, IsOpen (O m)} (hK : ∀ K : Set X, IsCompact K → ∀ᶠ m in atTop, K ⊆ O m)
    {U : ℕ → X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : ℕ → X → Matrix (Fin n) (Fin n) ℝ}
    {b : ℕ → X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h : ∀ m, F'.IsBundleMap F (.ofSet (O m) (hO m)) (U m) (B m) (b m))
    (hb : ∀ K : Set X, IsCompact K →
      Tendsto (fun m => eLpNorm (b m) 2 (T'.volume.restrict K)) atTop (𝓝 0)) :
    ∃ U₀, F'.IsBundleMap F (.refl X) U₀ 1 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂T'.volume, ∀ v, Tendsto (fun k => U (φ k) x v) atTop (𝓝 (U₀ x v)) := by
  choose U' hU'm hU' hUU' using fun m => exists_isCovered_comp_proj (h m).map_mul (h m).isCovered
  have hs (m : ℕ) {x : X} (hx : x ∈ O m) := isSmoothAt_inverseSection (hO := hO m) (hU' m) hx
  have hreg := ae_lift_mem_regular T'
  have hd (m : ℕ) (i : Fin n) {x : X} (hx : x ∈ O m) (hr : lift x ∈ (regular : Set (Cover I X))) :
      ‖(F.maps F').deriv i (inverseSection (U' m)) x‖ ≤ 4 * ‖b m x‖ := by
    refine norm_deriv_le (h m) hx hr (hs m hx) ?_ i
    filter_upwards [(hO m).mem_nhds hx, eventually_lift_mem_regular hr] with y hy hy'
    rw [inverseSection, inverseSection, hUU' m y hy hy']
  obtain ⟨φ, v, hφ, hv, hv0, hae⟩ := MetricBundle.exists_parallel_limit (F := F.maps F')
    (w := fun m => inverseSection (U' m)) (R := 2) zero_le_two (fun K hK' => by
      filter_upwards [hK K hK'] with m hm x hx
      exact ⟨hs m (hm hx), (norm_le_two_mul zero_le_one fun v hv => by
        rw [homMap_inverseSection, LinearIsometryEquiv.norm_map, hv]).trans_eq (mul_one 2)⟩)
    (fun i K hK' => by
      have h1 := ENNReal.Tendsto.const_mul (a := 4) (hb K hK') (.inr (by simp))
      rw [mul_zero] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
        (.of_forall fun _ => zero_le) ?_
      filter_upwards [hK K hK'] with m hm
      refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := 4) ?_ 2
      filter_upwards [ae_restrict_of_ae hreg, ae_restrict_mem hK'.measurableSet] with x hr hx
        using hd m i (hm hx) hr)
  have hva (x : X) : IsAutomorphism (v x) := isAutomorphism_of_ae hv (by
    filter_upwards [hae] with x hx
    refine isClosed_isAutomorphism.mem_of_tendsto hx (.of_forall fun k => ⟨fun p => ?_,
      fun p q => ?_⟩)
    · rw [homMap_inverseSection, LinearIsometryEquiv.norm_map]
    · simp only [homMap_inverseSection, symm_mul (hU'm _ x)]) x
  choose U₀ hU₀ hU₀v using fun x => (hva x).exists_inverseSection
  obtain rfl : inverseSection U₀ = v := funext hU₀v
  have h1 : (F.refineRight T').toMetricBundle.IsCovered (F'.refine T).toMetricBundle
      (.ofSet univ isOpen_univ) fun x => (U₀ x).symm :=
    MetricBundle.isCovered_ofSet isOpen_univ fun x _ => hv.isSmoothAt x
  have h2 : F.toMetricBundle.IsCovered F'.toMetricBundle (.ofSet univ isOpen_univ)
      fun x => (U₀ x).symm := fun x hx => by
    obtain ⟨e, W, he⟩ := h1 x hx
    exact ⟨e, W, he.toIsLift, fun k l y hy hk hl =>
      he.isCovered (k, T.cover.index (e y)) (T'.cover.index y, l) y hy
        ⟨hk, T.cover.mem_source_index _⟩ ⟨T'.cover.mem_source_index _, hl⟩, he.apply_eq⟩
  rw [← OpenPartialHomeomorph.ofSet_univ_eq_refl] at hT ⊢
  obtain ⟨U₁, b₀, h₀, hU₁⟩ :=
    exists_isBundleMap_one_of_isIdentification (hT := hT) (hmul := hU₀) (hU := h2.symm)
  have hU₁' {x : X} (hr : lift x ∈ (regular : Set (Cover I X))) :
      inverseSection U₀ =ᶠ[𝓝 x] inverseSection U₁ := by
    filter_upwards [eventually_lift_mem_regular hr] with y hy
    rw [inverseSection, inverseSection, hU₁ y (mem_univ y) hy]
  obtain rfl : b₀ = 0 := funext fun x => by
    refine MetricBundle.eqOn_of_ae_eq (F := F'.forms) isOpen_univ (g := 0)
      (fun x hx => h₀.isSmoothAt_shift hx) (fun x _ => MetricBundle.isSmooth_zero.isSmoothAt x) ?_
        (mem_univ x)
    filter_upwards [hreg] with x hr _
    refine PiLp.ext fun i => InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie
      (h₀.re_eq_zero x i) fun w => ?_
    have h3 := homMap_deriv h₀ (mem_univ x) hr (hv.isSmoothAt x) (hU₁' hr) i (U₁ x w)
    have h4 : (F.maps F').deriv i (inverseSection U₀) x = 0 := congrArg (· i) (congrFun hv0 x)
    rwa [h4, map_zero, LinearIsometryEquiv.symm_apply_apply, zero_apply, eq_comm, neg_eq_zero] at h3
  refine ⟨U₁, h₀, φ, hφ, ?_⟩
  filter_upwards [hae, hreg] with x hx hr w
  have h3 : Tendsto (fun k => (U' (φ k) x).symm (U₁ x w)) atTop (𝓝 w) := by
    have h4 : Continuous fun a : PiLp 2 fun _ : Fin (Module.finrank ℝ ℍ[ℝ]) => ℍ[ℝ] =>
        homMap a (U₁ x w) := homMap.continuous.clm_apply continuous_const
    have h5 := (h4.tendsto _).comp hx
    rw [(hU₁' hr).eq_of_nhds] at h5
    simpa only [Function.comp_def, homMap_inverseSection,
      LinearIsometryEquiv.symm_apply_apply] using h5
  refine tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 h3).congr' ?_)
  filter_upwards [hφ.tendsto_atTop.eventually (hK {x} isCompact_singleton)] with k hk
  rw [← hUU' (φ k) x (hk rfl) hr, ← (U' (φ k) x).dist_map, LinearIsometryEquiv.apply_symm_apply,
    dist_comm]

end FurtherProofs.Orbifold.QuaternionBundle
