import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.CyclicChain
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.OrbitVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.SignedVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.CouplingAtoms
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.CouplingExists
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.NaturalMapJacobian
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.OrientationSubgroup

/-!
# Rigidity of the straight volume

An orientation preserving action of a cocompact group on hyperbolic space with the same non-zero
volume on a cycle as the group itself is conjugate to the group by an orientation preserving
isometry: the natural map of the action has Jacobian one somewhere, and there its coupling lies on
the graph of an isometry. So a representation that factors through a cocompact filling and has the
volume of the holonomy of the filling on a peripheral chain is conjugate to that holonomy.

## Main results

* `Canon.UpperHalfSpace3.exists_conj_of_cycleVolume_eq`
* `Canon.IsPeripheralChain.exists_cycleVolume_eq`
* `Canon.IsPeripheralChain.exists_conj_of_chainVolume_eq`
-/

noncomputable section

open MeasureTheory Matrix Set Filter Topology
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3

/-- A form with positive square and positive product with a form of the interior is in it. -/
theorem mem_timelike_of_formInner_pos {x y : Fin 4 → ℝ} (hy : y ∈ timelike)
    (hx : 0 < formInner x x) (hyx : 0 < formInner y x) : x ∈ timelike := by
  have hq : x 2 ^ 2 + x 3 ^ 2 < x 0 * x 1 := by
    simp only [formInner] at hx
    nlinarith
  refine ⟨lt_of_not_ge fun h1 => ?_, hq⟩
  have h1' : x 1 < 0 := h1.lt_of_ne fun h => by
    rw [h] at hq
    nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  have hn : -x ∈ timelike :=
    ⟨by simpa using h1', by simpa using hq⟩
  have := formInner_pos hy (isConeForm_of_timelike hn)
  simp only [formInner, Pi.neg_apply] at this hyx
  linarith

/-- A form orthogonal to all forms is zero. -/
theorem eq_zero_of_formInner {v : Fin 4 → ℝ} (h : ∀ w, formInner w v = 0) : v = 0 := by
  have h0 := h ![2, 0, 0, 0]
  have h1 := h ![0, 2, 0, 0]
  have h2 := h ![0, 0, -1, 0]
  have h3 := h ![0, 0, 0, -1]
  simp [formInner] at h0 h1 h2 h3
  funext k
  fin_cases k <;> assumption

/-- The conjugation acts on forms with determinant minus one. -/
theorem det_formAction_conjugation :
    LinearMap.det (formAction conjugation : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) = -1 := by
  have h : (formAction conjugation : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) =
      Matrix.toLin' (Matrix.diagonal ![1, 1, 1, -1]) := formMap_ext fun p => by
    simp only [ContinuousLinearMap.coe_coe, formAction_lorentzPoint, lorentzPoint_conjugation,
      Matrix.toLin'_apply]
    funext k
    fin_cases k <;> simp [Matrix.mulVec_diagonal]
  rw [h, LinearMap.det_toLin', Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

/-- A linear map of forms with positive determinant that keeps the product and carries a point to a
point is the action of a Poincaré extension. -/
theorem exists_formAction_eq {L : (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ} {x y : UpperHalfSpace3}
    (hxy : L (lorentzPoint x) = lorentzPoint y) (hL : ∀ a b, formInner (L a) (L b) = formInner a b)
    (hdet : 0 < LinearMap.det (L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ)) :
    ∃ g : SL(2, ℂ), formAction (toIsometryEquiv g) = L := by
  have key : ∀ (M : (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ) {a b : UpperHalfSpace3},
      M (lorentzPoint a) = lorentzPoint b → (∀ u v, formInner (M u) (M v) = formInner u v) →
      ∀ p, lorentzPoint (rayPoint (M (lorentzPoint p))) = M (lorentzPoint p) :=
    fun M a b hab hM p => by
    have h1 : formInner (M (lorentzPoint p)) (M (lorentzPoint p)) = 1 := by
      rw [hM, formInner_lorentzPoint, dist_self, Real.cosh_zero]
    have hmem := mem_timelike_of_formInner_pos (lorentzPoint_timelike b) (h1 ▸ one_pos)
      (by rw [← hab, hM, formInner_lorentzPoint]; exact Real.cosh_pos _)
    conv_rhs => rw [eq_smul_lorentzPoint hmem, h1, Real.sqrt_one, one_smul]
  set f : UpperHalfSpace3 → UpperHalfSpace3 := fun p => rayPoint (L (lorentzPoint p)) with hf
  have hlp := key L hxy hL
  have hiso : Isometry f := Isometry.of_dist_eq fun p q => by
    refine Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg ?_
    rw [← formInner_lorentzPoint, hlp, hlp, hL, formInner_lorentzPoint]
  let E := (L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ).equivOfDetNeZero hdet.ne'
  have hE : ∀ v, E v = L v := fun _ => rfl
  let M : (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ := LinearMap.toContinuousLinearMap E.symm.toLinearMap
  have hMv : ∀ v, L (M v) = v := fun v => (hE _).symm.trans (E.apply_symm_apply v)
  have hM' := key M (a := y) (b := x) (by rw [← hxy]; exact E.symm_apply_apply _) fun u v => by
    rw [← hL (M u) (M v), hMv, hMv]
  have hsurj : Function.Surjective f := fun q => ⟨rayPoint (M (lorentzPoint q)), by
    simp only [hf, hM', hMv]
    simpa using rayPoint_smul_lorentzPoint one_pos q⟩
  let e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 :=
    ⟨Equiv.ofBijective f ⟨hiso.injective, hsurj⟩, hiso⟩
  have he : formAction e = L :=
    ContinuousLinearMap.coe_injective (formMap_ext fun p => by
      simp only [ContinuousLinearMap.coe_coe, formAction_lorentzPoint]
      exact hlp p)
  by_cases hr : e ∈ toIsometryEquiv.range
  · obtain ⟨g, hg⟩ := hr
    exact ⟨g, hg ▸ he⟩
  · obtain ⟨A, hA⟩ := exists_eq_mul_conjugation hr
    rw [← he, hA, map_mul, ContinuousLinearMap.toLinearMap_mul, map_mul,
      det_formAction_toIsometryEquiv, det_formAction_conjugation] at hdet
    norm_num at hdet

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {X : Type*} [TopologicalSpace X]

/-- The lift of the identity to the cone has Jacobian one. -/
theorem liftJacobian_id (p : UpperHalfSpace3) : liftJacobian id p = 1 := by
  have h : coneLift id =ᶠ[𝓝 (lorentzPoint p)] id := eventually_of_mem
    (isOpen_timelike.mem_nhds (lorentzPoint_timelike p)) fun _ ht => (eq_smul_lorentzPoint ht).symm
  rw [liftJacobian, h.fderiv_eq, fderiv_id, ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
    LinearMap.det_id]

/-- The lift of the identity to the cone is continuously differentiable. -/
theorem contDiffOn_coneLift_id : ContDiffOn ℝ 1 (coneLift id) timelike :=
  contDiffOn_id.congr fun _ ht => (eq_smul_lorentzPoint ht).symm

/-- Where the natural map of a coupling has Jacobian one the homomorphism is conjugate to the
inclusion by an orientation preserving isometry. -/
theorem IsBoundaryCoupling.exists_conj {σ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    {P : Measure (IdealSphere × IdealSphere)} (hP : IsBoundaryCoupling σ P)
    (hat : ∀ x, NullSingletonClass (targetMeasure P x)) {F : UpperHalfSpace3 → UpperHalfSpace3}
    (hF : ∀ x, IsBarycentre (targetMeasure P x) (F x)) {x : UpperHalfSpace3}
    (hx : liftJacobian F x = 1) :
    ∃ g : SL(2, ℂ), ∀ γ : Γ, σ γ = toIsometryEquiv g * γ.1 * (toIsometryEquiv g)⁻¹ := by
  have := hP.isProbabilityMeasure_targetMeasure x
  have := hat x
  obtain ⟨hX, hL⟩ := hP.fderiv_coneLift_spec hat hF x
  set L := fderiv ℝ (coneLift F) (lorentzPoint x)
  have hdet : L.det = 1 := hx
  obtain ⟨hform, hgraph⟩ := (hP.det_linearised_le hX hL).2 (by rw [hdet, abs_one])
  obtain ⟨g, hg⟩ := exists_formAction_eq hX hform (by
    rw [show LinearMap.det (L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) = 1 from hdet]
    exact one_pos)
  refine ⟨g, ?_⟩
  set h := toIsometryEquiv g with hh
  have hsurj : Function.Surjective L := fun w => ⟨formAction h⁻¹ w, by
    rw [← hg, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      mul_inv_cancel, map_one]
    rfl⟩
  have hS : IsClosed {z : IdealSphere × IdealSphere | h • z.1 = z.2} :=
    isClosed_eq ((continuous_const_smul h).comp continuous_fst) continuous_snd
  have h1 : ∀ᵐ z ∂P, h • z.1 = z.2 := by
    filter_upwards [hgraph] with z hz
    set X := lorentzPoint x
    set Y := lorentzPoint (F x)
    have hXX : formInner X X = 1 := by rw [formInner_lorentzPoint, dist_self, Real.cosh_zero]
    have hc : 0 < formInner Y z.2.1 := z.2.formInner_pos (F x)
    have hd : 0 < formInner X z.1.1 := z.1.formInner_pos x
    set c := formInner Y z.2.1 / formInner X z.1.1 with hcdef
    have hall : ∀ w, formInner (L w) z.2.1 = c * formInner w z.1.1 := fun w => by
      have horth : formInner X (w - formInner X w • X) = 0 := by
        rw [← formBilin_apply, map_sub, _root_.map_smul, formBilin_apply, formBilin_apply, hXX,
          smul_eq_mul, mul_one, sub_self]
      have := hz _ horth
      simp only [formRatio, ← formBilin_apply, map_sub, _root_.map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul] at this
      simp only [formBilin_apply] at this
      rw [hX, div_eq_div_iff hc.ne' hd.ne'] at this
      rw [hcdef, div_mul_eq_mul_div, eq_div_iff hd.ne']
      linear_combination this
    have hη : z.2.1 - c • L z.1.1 = 0 := eq_zero_of_formInner fun w => by
      obtain ⟨u, rfl⟩ := hsurj w
      rw [← formBilin_apply, map_sub, _root_.map_smul, formBilin_apply, formBilin_apply, hall,
        hform, smul_eq_mul, sub_self]
    rw [sub_eq_zero, ← hg] at hη
    have hc0 : c ≠ 0 := (div_pos hc hd).ne'
    exact IdealSphere.smul_eq_of_formAction_eq (inv_ne_zero hc0) (by
      rw [hη, smul_smul, inv_mul_cancel₀ hc0, one_smul])
  intro γ
  have hm : Continuous fun z : IdealSphere × IdealSphere => (γ.1 • z.1, σ γ • z.2) := by fun_prop
  have h2 : ∀ᵐ z ∂P.map (fun z => (γ.1 • z.1, σ γ • z.2)), h • z.1 = z.2 := by
    rw [hP.map_smul]
    exact (withDensity_absolutelyContinuous P _).ae_le h1
  rw [ae_map_iff hm.measurable.aemeasurable hS.measurableSet] at h2
  have h3 : ∀ᵐ θ ∂visualMeasure, (h * γ.1) • θ = (σ γ * h) • θ := by
    rw [← hP.map_fst, ae_map_iff measurable_fst.aemeasurable (isClosed_eq
      (continuous_const_smul (h * γ.1)) (continuous_const_smul (σ γ * h))).measurableSet]
    filter_upwards [h1, h2] with z hz hz'
    rw [mul_smul, mul_smul, hz, hz']
  have hfun := Continuous.ae_eq_iff_eq visualMeasure (continuous_const_smul (h * γ.1))
    (continuous_const_smul (σ γ * h)) |>.1 h3
  have heq : h * γ.1 = σ γ * h := inv_mul_eq_one.1 <| IdealSphere.eq_one_of_forall_smul_eq
    fun θ => by rw [mul_smul, ← congrFun hfun θ, inv_smul_smul]
  rw [heq, mul_inv_cancel_right]

/-- An orientation preserving action of a cocompact group with the same non-zero straight volume on
a cycle as the group is conjugate to the group by an orientation preserving isometry. -/
theorem exists_conj_of_cycleVolume_eq [CompactSpace X] (hΓ : IsUniformizingGroup Γ X)
    (horient : ∀ γ : Γ, ∃ g : SL(2, ℂ), toIsometryEquiv g = γ.1) {z : (Fin 4 → Γ) →₀ ℤ}
    (hz : IsBarCycle z) {σ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    (hσ : ∀ γ, ∃ g : SL(2, ℂ), toIsometryEquiv g = σ γ) {Q Q' : Fin 4 → ℝ} (hQ : IsConeForm Q)
    (hQ' : IsConeForm Q') (h0 : cycleVolume Γ.subtype z Q ≠ 0)
    (he : cycleVolume σ z Q' = cycleVolume Γ.subtype z Q) :
    ∃ g : SL(2, ℂ), ∀ γ : Γ, σ γ = toIsometryEquiv g * γ.1 * (toIsometryEquiv g)⁻¹ := by
  obtain ⟨D, -, hD⟩ := hΓ.exists_isFundamentalDomain
  obtain ⟨K, hK, hcov⟩ := hΓ.exists_isCompact_cover
  have hDf : hyperbolicMeasure D ≠ ⊤ :=
    ne_top_of_le_ne_top (hyperbolicMeasure_ne_top_of_isCompact hK) (hΓ.measure_le hD hcov)
  have : IsFiniteMeasure (hyperbolicMeasure.restrict D) := isFiniteMeasure_restrict.2 hDf
  obtain ⟨n, hn⟩ := exists_cycleDegree hΓ horient hz hD
  have hvol := hn Γ.subtype horient id (fun _ _ => rfl) contDiffOn_coneLift_id
    (fun x => by rw [liftJacobian_id, abs_one]) hQ
  simp only [liftJacobian_id] at hvol
  obtain ⟨P, hP⟩ := exists_isBoundaryCoupling hΓ σ
  have hat : ∀ x, NullSingletonClass (targetMeasure P x) :=
    hP.noAtoms_targetMeasure hΓ hD hDf fun S hS hne => by
      by_contra hall
      push Not at hall
      exact h0 (he ▸ cycleVolume_eq_zero_of_finite_orbit hσ hz hS hne hall hQ')
  obtain ⟨F, hF, heq, hsm, hjac, -⟩ := hP.exists_naturalMap hat
  have hvol' := hn σ hσ F heq hsm hjac hQ'
  rw [he, hvol] at hvol'
  have hn0 : (n : ℝ) ≠ 0 ∧ hyperbolicMeasure.restrict D ≠ 0 :=
    ⟨fun h => h0 (by rw [hvol, h, zero_mul]), fun h => h0 (by rw [hvol, h]; simp)⟩
  have : NeZero (hyperbolicMeasure.restrict D) := ⟨hn0.2⟩
  have hi : Integrable (liftJacobian F) (hyperbolicMeasure.restrict D) :=
    Integrable.of_bound (continuous_liftJacobian hsm).aestronglyMeasurable 1
      (Eventually.of_forall hjac)
  have hzero : ∫ p in D, (1 - liftJacobian F p) ∂hyperbolicMeasure = 0 := by
    rw [integral_sub (integrable_const 1) hi, sub_eq_zero]
    exact mul_left_cancel₀ hn0.1 hvol'
  obtain ⟨x, hx⟩ := ((integral_eq_zero_iff_of_nonneg
    (fun p => sub_nonneg.2 (abs_le.1 (hjac p)).2) ((integrable_const 1).sub hi)).1 hzero).exists
  exact hP.exists_conj hat hF (sub_eq_zero.1 hx).symm

end Canon.UpperHalfSpace3

namespace Canon

open UpperHalfSpace3 IdealTetrahedron

/-- Under a homomorphism that sends the pair of a peripheral chain into a cyclic subgroup there is
a cycle whose straight volume, at every action through which a representation with an eigenvector
of the pair factors, is the volume of the representation on the chain. -/
theorem IsPeripheralChain.exists_cycleVolume_eq {G H : Type*} [Group G] [Group H] {m l : G}
    {c : (Fin 4 → G) →₀ ℤ} {N : ℕ} (hc : IsPeripheralChain m l c N) (φ : G →* H)
    (hk : ∃ k, φ m ∈ Subgroup.zpowers k ∧ φ l ∈ Subgroup.zpowers k) :
    ∃ z : (Fin 4 → H) →₀ ℤ, IsBarCycle z ∧
      ∀ (σ : H →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) (ρ : G →* SL(2, ℂ)) {v : Fin 2 → ℂ},
        (∀ g, σ (φ g) = toIsometryEquiv (ρ g)) → v ≠ 0 → (∃ a : ℂ, (ρ m).1 *ᵥ v = a • v) →
          (∃ a : ℂ, (ρ l).1 *ᵥ v = a • v) →
            cycleVolume σ z (idealForm v) = chainVolume c ρ v := by
  obtain ⟨k₀, hm₀, hl₀⟩ := hk
  have : IsCyclic (Subgroup.closure {φ m, φ l}) :=
    isCyclic_of_injective _ (Subgroup.inclusion_injective
      ((Subgroup.closure_le _).2 (Set.insert_subset_iff.2 ⟨hm₀, by simpa using hl₀⟩)))
  obtain ⟨k, hk⟩ := (Subgroup.closure {φ m, φ l}).isCyclic_iff_exists_zpowers_eq_top.1 ‹_›
  obtain ⟨e, hesupp, hcyc⟩ := hc.exists_isCycle_mapDomain φ
    (k := k) (hk ▸ Subgroup.subset_closure (by simp)) (hk ▸ Subgroup.subset_closure (by simp))
  refine ⟨c.mapDomain (φ ∘ ·) - N • e, hcyc, fun σ ρ v hσ hv hm hl => ?_⟩
  have hcone := isConeForm_idealForm hv
  have ht := hcone.2.2.2
  let θ : IdealSphere := ⟨(2 / formTrace (idealForm v)) • idealForm v, by
    have hnull : formInner (idealForm v) (idealForm v) = 0 := by
      simp [idealForm_apply, formInner, Complex.normSq_apply]
      ring
    rw [formInner_smul_smul, hnull, mul_zero],
    by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ ht.ne']⟩
  have hstab : ∀ {g : G}, (∃ a : ℂ, (ρ g).1 *ᵥ v = a • v) → σ (φ g) • θ = θ := by
    rintro g ⟨a, ha⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hv (Matrix.eq_zero_of_mulVec_eq_zero (by rw [(ρ g).2]; exact one_ne_zero)
        (by simpa using ha))
    refine IdealSphere.smul_eq_of_formAction_eq (k := Complex.normSq a)
      (by simpa using ha0) ?_
    show formAction _ ((2 / formTrace (idealForm v)) • idealForm v) = _
    rw [map_smul, hσ, formAction_toIsometryEquiv, congrMatrix_mulVec_idealForm, ha,
      idealForm_smul, smul_comm]
  have hfix : ∀ h ∈ Subgroup.zpowers k, σ h • θ = θ := fun h hh => by
    have hle : Subgroup.closure {φ m, φ l} ≤ (MulAction.stabilizer _ θ).comap σ := by
      rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hstab hm, hstab hl⟩
    exact hle (hk ▸ hh)
  have hezero : ∀ s ∈ e.support, straightVolume (fun i => formAction (σ (s i)) (idealForm v)) = 0 :=
    fun s hs => by
      choose r hr hrθ using fun i => IdealSphere.exists_formAction_eq_smul
        (hfix _ (hesupp s hs i))
      have hrow : ∀ i, formAction (σ (s i)) (idealForm v) = r i • idealForm v := fun i => by
        have := hrθ i
        simp only [θ, map_smul, smul_comm (r i)] at this
        exact smul_right_injective _ (div_pos two_pos ht).ne' this
      have hdet : (Matrix.of fun i => formAction (σ (s i)) (idealForm v)).det = 0 := by
        rw [← Matrix.exists_vecMul_eq_zero_iff]
        refine ⟨Pi.single 0 (r 1) - Pi.single 1 (r 0), fun h0 => (hr 1).ne' ?_, ?_⟩
        · simpa using congrFun h0 0
        · rw [Matrix.sub_vecMul, Matrix.single_vecMul, Matrix.single_vecMul]
          show r 1 • formAction (σ (s 0)) (idealForm v) - r 0 • formAction (σ (s 1)) (idealForm v)
            = 0
          rw [hrow, hrow, smul_comm, sub_self]
      simp [straightVolume, coneSign_eq_zero_of_det_eq_zero hdet]
  rw [cycleVolume, Finsupp.sum_sub_index (fun s x y => by push_cast; ring),
    Finsupp.sum_mapDomain_index (by simp) (fun s x y => by push_cast; ring),
    Finsupp.sum_smul_index' (by simp)]
  rw [show (e.sum fun s k' => ((N • k' : ℤ) : ℝ) *
      straightVolume fun i => formAction (σ (s i)) (idealForm v)) = 0 from
      Finset.sum_eq_zero fun s hs => by simp [hezero s hs], sub_zero]
  refine Finsupp.sum_congr fun s _ => congrArg _ ?_
  rw [idealVolume_eq_straightVolume]
  refine congrArg straightVolume (funext fun i => ?_)
  rw [Function.comp_apply, hσ, formAction_toIsometryEquiv, congrMatrix_mulVec_idealForm]

/-- A representation that factors through a cocompact filling and has the same non-zero volume on a
peripheral chain as the holonomy of the filling is conjugate to it by an orientation preserving
isometry. -/
theorem IsPeripheralChain.exists_conj_of_chainVolume_eq {G : Type*} [Group G] {m l : G}
    {c : (Fin 4 → G) →₀ ℤ} {N : ℕ} (hc : IsPeripheralChain m l c N)
    {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (hΓ : IsUniformizingGroup Γ X) {ρ₁ ρ₂ : G →* SL(2, ℂ)} {φ : G →* Γ}
    (hφ : Function.Surjective φ) (hρ₁ : ∀ g, toIsometryEquiv (ρ₁ g) = (φ g).1)
    (hker : ∀ g, φ g = 1 → toIsometryEquiv (ρ₂ g) = 1)
    (hk : ∃ k, φ m ∈ Subgroup.zpowers k ∧ φ l ∈ Subgroup.zpowers k) {v₁ v₂ : Fin 2 → ℂ}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hm₁ : ∃ a : ℂ, (ρ₁ m).1 *ᵥ v₁ = a • v₁)
    (hl₁ : ∃ a : ℂ, (ρ₁ l).1 *ᵥ v₁ = a • v₁) (hm₂ : ∃ a : ℂ, (ρ₂ m).1 *ᵥ v₂ = a • v₂)
    (hl₂ : ∃ a : ℂ, (ρ₂ l).1 *ᵥ v₂ = a • v₂) (h0 : chainVolume c ρ₁ v₁ ≠ 0)
    (he : chainVolume c ρ₂ v₂ = chainVolume c ρ₁ v₁) :
    ∃ h : SL(2, ℂ), ∀ g, toIsometryEquiv (ρ₂ g) = toIsometryEquiv (h * ρ₁ g * h⁻¹) := by
  obtain ⟨z, hz, hvol⟩ := hc.exists_cycleVolume_eq φ hk
  set σ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :=
    φ.liftOfSurjective hφ ⟨toIsometryEquiv.comp ρ₂, fun g hg => hker g hg⟩ with hσdef
  have hσ : ∀ g, σ (φ g) = toIsometryEquiv (ρ₂ g) := fun g =>
    φ.liftOfRightInverse_comp_apply _ _ _ g
  have hor : ∀ γ : Γ, ∃ g : SL(2, ℂ), toIsometryEquiv g = γ.1 := fun γ => by
    obtain ⟨g, rfl⟩ := hφ γ
    exact ⟨_, hρ₁ g⟩
  have hσor : ∀ γ, ∃ g : SL(2, ℂ), toIsometryEquiv g = σ γ := fun γ => by
    obtain ⟨g, rfl⟩ := hφ γ
    exact ⟨_, (hσ g).symm⟩
  have e₁ := hvol Γ.subtype ρ₁ (fun g => (hρ₁ g).symm) hv₁ hm₁ hl₁
  have e₂ := hvol σ ρ₂ hσ hv₂ hm₂ hl₂
  obtain ⟨h, hh⟩ := exists_conj_of_cycleVolume_eq hΓ hor hz hσor (isConeForm_idealForm hv₁)
    (isConeForm_idealForm hv₂) (e₁ ▸ h0) (by rw [e₁, e₂, he])
  refine ⟨h, fun g => ?_⟩
  rw [← hσ g, hh, map_mul, map_mul, map_inv, hρ₁]

end Canon

end
