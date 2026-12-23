/-
The sphere of dimension zero.
-/
import Canon.Lemmas.OrientedStratified.FrontierFinite
import Canon.Lemmas.OrientedStratified.LocalSign
import Canon.Lemmas.OrientedStratified.ModelsTopOriented
import Canon.Lemmas.OrientedStratified.SphereOrientation

/-!
# The sphere of dimension zero

* `OrientedStratified.PointPair.point`: its point of a given sign.
* `OrientedStratified.PointPair.strat`: the stratified manifold, oriented as the boundary of the
  interval.
-/

open Set Filter Topology SignedModel

noncomputable section

namespace SignedModel

/-- A continuous map of the line that goes in the direction `σ` has the local degree `σ`. -/
theorem hasLocalDegree_of_direction {σ : ℤˣ} {g : (Fin 1 → ℝ) → Fin 1 → ℝ} {U : Set (Fin 1 → ℝ)}
    (hU : IsOpen U) (hc : ContinuousOn g U)
    (h : ∀ v ∈ U, ∀ w ∈ U, v 0 < w 0 → 0 < sign σ * (g w 0 - g v 0)) {x : Fin 1 → ℝ} (hx : x ∈ U) :
    HasLocalDegree σ g x := by
  have hi : InjOn g U := fun v hv w hw e => by
    ext i
    rw [Subsingleton.elim i 0]
    rcases lt_trichotomy (v 0) (w 0) with h' | h' | h'
    · simpa [e] using h v hv w hw h'
    · exact h'
    · simpa [e] using h w hw v hv h'
  obtain ⟨τ, hτ⟩ := exists_hasLocalDegree hU hc hi hx
  have ht : Tendsto (fun t : ℝ => fun _ : Fin 1 => x 0 + t) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => fun _ : Fin 1 => x 0 + t := by fun_prop
    refine (this.tendsto' 0 x ?_).mono_left nhdsWithin_le_nhds
    ext i
    simp [Subsingleton.elim i 0]
  obtain ⟨t, ⟨h1, h2⟩, h3⟩ := ((ht.eventually (hτ.eventually_pos.and (hU.eventually_mem hx))).and
    self_mem_nhdsWithin).exists
  have h3 : 0 < t := h3
  have h4 := h1 fun e => h3.ne' (by simpa using congrFun e 0)
  have h5 := h x hx _ h2 (by simpa using h3)
  rw [add_sub_cancel_left, ← mul_assoc] at h4
  have h6 := pos_of_mul_pos_left h4 h3.le
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl
  · exact hτ
  · simp [sign] at h5 h6; linarith
  · simp [sign] at h5 h6; linarith
  · exact hτ

end SignedModel

namespace OrientedStratified.PointPair

/-- The point of the sphere of dimension zero with the sign `σ`. -/
def point (σ : ℤˣ) : UnitSphere 0 :=
  ⟨EuclideanSpace.single 0 (SignedModel.sign σ), by
    rcases sign_eq_one_or σ with h | h <;> simp [h]⟩

theorem coe_point (σ : ℤˣ) : (point σ : Euc 1) 0 = SignedModel.sign σ := by
  simp [point]

theorem point_bijective : Function.Bijective point := by
  refine ⟨fun σ τ h => ?_, fun x => ?_⟩
  · have h1 := congrArg (fun y : UnitSphere 0 => (y : Euc 1) 0) h
    simp only [coe_point, SignedModel.sign] at h1
    exact Units.ext (by exact_mod_cast h1)
  · have hx : |(x : Euc 1) 0| = 1 := by
      have := norm_eq_of_mem_sphere x
      rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)] at this
    have key : ∀ σ : ℤˣ, (x : Euc 1) 0 = SignedModel.sign σ → point σ = x := fun σ h =>
      Subtype.ext (PiLp.ext fun i => by
        rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0, coe_point, h])
    rcases (abs_eq zero_le_one).1 hx with h | h
    · exact ⟨1, key 1 (by simp [h, sign])⟩
    · exact ⟨-1, key (-1) (by simp [h, sign])⟩

theorem discreteTopology : DiscreteTopology (UnitSphere 0) :=
  have : Finite (UnitSphere 0) := Finite.of_surjective point point_bijective.2
  inferInstance

/-- The points of the sphere and their signs. -/
def signHomeomorph : UnitSphere 0 ≃ₜ ℤˣ where
  toEquiv := (Equiv.ofBijective point point_bijective).symm
  continuous_toFun := have := discreteTopology; continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

theorem signHomeomorph_point (σ : ℤˣ) : signHomeomorph (point σ) = σ :=
  signHomeomorph.apply_symm_apply σ

theorem coe_apply_zero (x : UnitSphere 0) :
    (x : Euc 1) 0 = SignedModel.sign (signHomeomorph x) := by
  rw [← coe_point]
  exact congrArg (fun y : UnitSphere 0 => (y : Euc 1) 0) (signHomeomorph.symm_apply_apply x).symm

/-- The chart that takes each point to its sign. -/
def chart : OpenPartialHomeomorph (UnitSphere 0) (SignedModel (fullSpace 0)) :=
  (signHomeomorph.trans
    { toFun := fun σ => (σ, ⟨fun i => i.elim0, trivial⟩)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun _ => Prod.ext rfl (Subtype.ext (Subsingleton.elim _ _))
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_fst }).toOpenPartialHomeomorph

theorem isLocalHomeomorph_val (A : Set (UnitSphere 0)) :
    IsLocalHomeomorph (Subtype.val : A → UnitSphere 0) :=
  have := discreteTopology
  (isOpen_discrete A).isOpenEmbedding_subtypeVal.isLocalHomeomorph

/-- The two points, oriented as the boundary of the interval. -/
def strat : Stratification fullSpace 0 (UnitSphere 0) where
  skeleton _ := univ
  monotone _ _ _ := subset_rfl
  skeleton_top := rfl
  orientation := singleChartAtlas chart fun _ => trivial
  strataAtlas
    | 0 => (singleChartAtlas chart fun _ => trivial).comap Subtype.val (isLocalHomeomorph_val _)
    | j + 1 => MaximalAtlas.generate ∅ (fun x => absurd trivial (x.2.2 0 j.succ_pos))
        fun _ h => absurd h id
  isModel := Or.inl rfl

theorem chart_mem {G : StructureGroupoid (SignedModel (fullSpace 0))} [ClosedUnderRestriction G] :
    chart ∈ (singleChartAtlas chart fun _ => trivial : MaximalAtlas G (UnitSphere 0)).charts := by
  unfold singleChartAtlas
  exact MaximalAtlas.subset_generate _ _ rfl

theorem isSphereOriented : strat.IsSphereOriented := by
  intro p
  have hc' : eucChart 1 ∈ (eucAtlas 1 (degreeGroupoid (fullSpace 1))).charts := by
    unfold eucAtlas singleChartAtlas
    exact MaximalAtlas.subset_generate _ _ rfl
  refine (MaximalAtlas.isIsoAt_iff_hasLocalDegree
    (f := fun q : UnitSphere 0 × (univ : Set ℝ) => Real.exp q.2.1 • (q.1 : Euc (0 + 1)))
    (MaximalAtlas.prodChart_mem_prod (G' := degreeGroupoid (lastIn 0 (univ : Set ℝ)))
      strat.orientation (fun _ => liftPartial_mem_degreeGroupoid univ) chart_mem)
    ⟨⟨trivial, trivial⟩, trivial⟩ hc' trivial isOpen_univ trivial (by fun_prop) ?_).2 ?_
  · rintro ⟨x, s⟩ - ⟨y, t⟩ - h
    have h1 := congrArg norm h
    simp only [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, Real.abs_exp,
      Real.exp_eq_exp] at h1
    obtain rfl := Subtype.ext h1
    exact Prod.ext (Subtype.ext (smul_right_injective _ (Real.exp_ne_zero _) h)) rfl
  · have hr : ∀ σ, MaximalAtlas.readIn (MaximalAtlas.prodChart univ chart) (eucChart 1) σ
        (fun q : UnitSphere 0 × (univ : Set ℝ) => Real.exp q.2.1 • (q.1 : Euc (0 + 1))) =
          fun w _ => Real.exp (w 0) * SignedModel.sign σ := fun σ => by
      ext w i
      rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0, ← coe_point]
      rfl
    rw [hr]
    refine hasLocalDegree_of_direction isOpen_univ (by fun_prop) (fun v _ w _ hvw => ?_) trivial
    refine (sub_pos.2 (Real.exp_lt_exp.2 hvw)).trans_eq ?_
    show _ = SignedModel.sign ((chart p.1).1 * 1) *
      (Real.exp (w 0) * SignedModel.sign (chart p.1).1 -
        Real.exp (v 0) * SignedModel.sign (chart p.1).1)
    rw [mul_one]
    linear_combination (Real.exp (v 0) - Real.exp (w 0)) *
      SignedModel.sign_mul_self (chart p.1).1

theorem isTopOriented : strat.IsTopOriented :=
  Stratification.isTopOriented_of_forall fun _ => Stratification.topOrientedAt_of_restrict
    (singleChartAtlas chart fun _ => trivial) (fun e he => by
      show e ∈ (singleChartAtlas chart fun _ => trivial).charts
      unfold singleChartAtlas at he ⊢
      exact fun g hg => smoothGroupoid_le_degreeGroupoid (he g hg))
    fun _ => MaximalAtlas.isIsoAt_comap _ Subtype.val (isLocalHomeomorph_val _) _

/-- The frontier and finiteness conditions hold. -/
theorem isFrontierFinite : strat.IsFrontierFinite univ := by
  have := discreteTopology
  have : Finite (UnitSphere 0) := Finite.of_surjective point point_bijective.2
  refine ⟨fun A hA B hB ⟨x, hxA, hxB⟩ => ?_, toFinite _⟩
  rw [closure_discrete] at hxB ⊢
  rw [Stratification.strataIn_eq_of_mem hA hB hxA hxB]

/-- In any oriented stratification of the two points their signs are those of the orientation. -/
theorem exists_chart {S : Stratification fullSpace 0 (UnitSphere 0)} (hS : S.IsSphereOriented)
    (hT : S.IsTopOriented) (x : UnitSphere 0) : ∃ hx : x ∈ S.stratum 0,
      ∃ c ∈ (S.strataAtlas 0).charts, ⟨x, hx⟩ ∈ c.source ∧ (c ⟨x, hx⟩).1 = signHomeomorph x := by
  have hx : x ∈ S.stratum 0 := ⟨S.skeleton_top.ge trivial, fun i hi => absurd hi i.not_lt_zero⟩
  obtain ⟨c, hc, hxc, d, hd, hxd, hdc⟩ := hT.topOrientedAt x hx
  refine ⟨hx, c, hc, hxc, ?_⟩
  rw [← hdc.self_of_nhds]
  rw [hS.orientation_eq isSphereOriented] at hd
  have h := ((MaximalAtlas.isIsoAt_id strat.orientation x).hasLocalDegree hd hxd chart_mem
    trivial).eq_one
  rwa [mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at h

end OrientedStratified.PointPair

end
