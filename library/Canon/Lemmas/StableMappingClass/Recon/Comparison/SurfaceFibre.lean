/-
The singular homology of a compact connected curve above degree one.
-/
import Canon.Lemmas.StableMappingClass.GroupCompletion.WeakEquivalence
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Forms
import Canon.Lemmas.StableMappingClass.Recon.Comparison.Basic

/-!
# A compact connected curve as a fibre

A space homeomorphic to a Riemann surface is an orbifold of dimension one with trivial groups.
When it is compact and connected, duality on its fundamental cycle gives the homology above degree
one: the cycles of degree at least three bound, and a cocycle of degree two which is no coboundary
detects those of degree two.  These are the conditions on the fibres of a surface fibration.

## Main results

* `StableMappingClass.Moduli.exists_isOrbifoldAtlas_lifts`: the atlas, with lifts of discs.
* `StableMappingClass.FibreTransfer.exists_chainBoundary_eq_of_three_le`,
  `exists_chainBoundary_eq_of_value_eq_zero`, `exists_cycle_value_eq_one`: the three conditions.
-/

open CategoryTheory Simplicial Opposite
open AlgebraicTopology Set Metric Topology
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

/-- The point of the plane given by a vector with one entry, moved by `a`. -/
def planePoint (a : ℂ) : (Fin 1 → ℂ) ≃ₜ ℂ :=
  (Homeomorph.funUnique (Fin 1) ℂ).trans (Homeomorph.addLeft a)

/-- The value of the moved point. -/
theorem planePoint_apply (a : ℂ) (v : Fin 1 → ℂ) : planePoint a v = a + v 0 :=
  rfl

/-- **A space homeomorphic to a Riemann surface is an orbifold of dimension one**, with trivial
groups, into whose charts holomorphic discs lift near their centres. -/
theorem exists_isOrbifoldAtlas_lifts {S F : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [TopologicalSpace F] (Φ : S ≃ₜ F) :
    ∃ chart : F → OrbifoldChart 1 F, IsOrbifoldAtlas (fun _ => 1) chart ∧
      ∀ φ : (Fin 1 → ℂ) → S, MDifferentiableOn 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, ℂ) φ (ball 0 1) →
        ∃ (U : Set (Fin 1 → ℂ)) (f : (Fin 1 → ℂ) → (Fin 1 → ℂ)), IsOpen U ∧ 0 ∈ U ∧
          U ⊆ ball 0 1 ∧ DifferentiableOn ℂ f U ∧ MapsTo f U (chart (Φ (φ 0))).source ∧
          ∀ v ∈ U, (chart (Φ (φ 0))).toFun (f v) = Φ (φ v) := by
  let e : F → OpenPartialHomeomorph S ℂ := fun y => chartAt ℂ (Φ.symm y)
  let a : F → ℂ := fun y => e y (Φ.symm y)
  have hr : ∀ y, ∃ r > (0 : ℝ), planePoint (a y) '' ball 0 r ⊆ (e y).target := fun y => by
    have ha : planePoint (a y) 0 ∈ (e y).target := by
      rw [planePoint_apply, Pi.zero_apply, add_zero]
      exact (e y).map_source (mem_chart_source ℂ _)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      ((planePoint (a y)).continuous.continuousAt.preimage_mem_nhds
        ((e y).open_target.mem_nhds ha))
    exact ⟨r, hr, image_subset_iff.2 hball⟩
  choose r hr htarget using hr
  have hinj : ∀ y, InjOn (fun v => Φ ((e y).symm (planePoint (a y) v))) (ball 0 (r y)) :=
    fun y v hv w hw hvw => (planePoint (a y)).injective ((e y).symm.injOn
      (htarget y (mem_image_of_mem _ hv)) (htarget y (mem_image_of_mem _ hw)) (Φ.injective hvw))
  let c : F → OrbifoldChart 1 F := fun y =>
    { G := PUnit
      act := 1
      source := ball 0 (r y)
      isOpen_source := isOpen_ball
      convex_source := convex_ball 0 _
      zero_mem := mem_ball_self (hr y)
      act_mem := fun _ _ hv => hv
      toFun := fun v => Φ ((e y).symm (planePoint (a y) v))
      continuousOn := Φ.continuous.comp_continuousOn ((e y).symm.continuousOn.comp
        (planePoint (a y)).continuous.continuousOn fun v hv => htarget y (mem_image_of_mem _ hv))
      isOpen_image := fun U hU hUo => by
        rw [show (fun v => Φ ((e y).symm (planePoint (a y) v))) '' U =
          Φ '' ((e y).symm '' (planePoint (a y) '' U)) by simp only [image_image]]
        exact Φ.isOpenMap _ ((e y).isOpen_image_symm_of_subset_target
          ((planePoint (a y)).isOpenMap _ hUo) ((image_mono hU).trans (htarget y)))
      eq_iff := fun v hv w hw => ⟨fun hvw => ⟨PUnit.unit, hinj y hv hw hvw⟩,
        fun ⟨_, h⟩ => congrArg (fun v => Φ ((e y).symm (planePoint (a y) v))) h⟩ }
  refine ⟨c, ⟨fun y => ?_, fun y v _ => ?_, fun y y' U hU hUo hUne hUt => ?_⟩, fun φ hφ => ?_⟩
  rotate_left 3
  · let y := Φ (φ 0)
    have hy : φ 0 = Φ.symm y := (Φ.symm_apply_apply _).symm
    have hO : IsOpen ((e y).source ∩ e y ⁻¹' ball (a y) (r y)) :=
      (e y).isOpen_inter_preimage isOpen_ball
    refine ⟨ball 0 1 ∩ φ ⁻¹' ((e y).source ∩ e y ⁻¹' ball (a y) (r y)),
      fun v _ => e y (φ v) - a y, hφ.continuousOn.isOpen_inter_preimage isOpen_ball hO,
      ⟨mem_ball_self one_pos, ?_⟩, inter_subset_left, fun v hv => ?_, fun v hv => ?_,
      fun v hv => ?_⟩
    · rw [mem_preimage, hy]
      exact ⟨mem_chart_source ℂ _, mem_ball_self (hr y)⟩
    · refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.2 fun _ => ?_)
      exact (mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp v
        (mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hv.2.1)
        ((hφ v hv.1).mdifferentiableAt (isOpen_ball.mem_nhds hv.1)))).sub_const _
    · exact mem_ball_zero_iff.2 ((pi_norm_lt_iff (hr y)).2 fun _ => mem_ball_iff_norm.1 hv.2.2)
    · change Φ ((e y).symm (planePoint (a y) fun _ => e y (φ v) - a y)) = Φ (φ v)
      rw [planePoint_apply, add_sub_cancel, (e y).left_inv hv.2.1]
  · change Φ ((e y).symm (planePoint (a y) 0)) = y
    rw [planePoint_apply, Pi.zero_apply, add_zero, (e y).left_inv (mem_chart_source ℂ _)]
    exact Φ.apply_symm_apply y
  · exact (Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨⟨PUnit.unit, rfl⟩⟩⟩).symm
  · let τ := (e y).symm.trans (e y')
    let φ : (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun v _ => τ (planePoint (a y) v) - a y'
    have hmem : ∀ v ∈ U, planePoint (a y) v ∈ τ.source ∧ ∃ w ∈ ball 0 (r y'),
        φ v = w ∧ (c y').toFun w = (c y).toFun v := fun v hv => by
      obtain ⟨w, hw, hwv⟩ := hUt hv
      have h1 : (e y').symm (planePoint (a y') w) = (e y).symm (planePoint (a y) v) :=
        Φ.injective hwv
      have h2 := htarget y' (mem_image_of_mem _ hw)
      refine ⟨⟨htarget y (mem_image_of_mem _ (hU hv)),
        show _ ∈ (e y').source from h1 ▸ (e y').map_target h2⟩, w, hw, funext fun i => ?_, hwv⟩
      change e y' ((e y).symm (planePoint (a y) v)) - a y' = w i
      rw [← h1, (e y').right_inv h2, planePoint_apply, add_sub_cancel_left, Subsingleton.elim i 0]
    refine ⟨U, Subset.rfl, hUo, hUne, φ, ?_, fun v hv w hw hvw => ?_, fun v hv => ?_,
      fun v hv => ?_⟩
    · refine differentiableOn_pi.2 fun _ => ((differentiableOn_transition
        ⟨e y', chart_mem_atlas ℂ _⟩ ⟨e y, chart_mem_atlas ℂ _⟩).comp
          ?_ fun v hv => (hmem v hv).1).sub (differentiableOn_const _)
      exact (differentiable_apply (0 : Fin 1)).differentiableOn.const_add _
    · obtain ⟨v', -, hv', hv''⟩ := (hmem v hv).2
      obtain ⟨w', -, hw', hw''⟩ := (hmem w hw).2
      refine hinj y (hU hv) (hU hw) ?_
      change (c y).toFun v = (c y).toFun w
      rw [← hv'', ← hw'', ← hv', ← hw', hvw]
    · obtain ⟨w, hw, hv', -⟩ := (hmem v hv).2
      exact hv'.symm ▸ hw
    · obtain ⟨w, -, hv', hw⟩ := (hmem v hv).2
      exact (congrArg (c y').toFun hv').trans hw

/-- A space homeomorphic to a Riemann surface has an atlas of dimension one. -/
theorem exists_isOrbifoldAtlas_of_homeomorph {S F : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [TopologicalSpace F] (Φ : S ≃ₜ F) :
    ∃ chart : F → OrbifoldChart 1 F, IsOrbifoldAtlas (fun _ => 1) chart :=
  (exists_isOrbifoldAtlas_lifts Φ).imp fun _ h => h.1

end StableMappingClass.Moduli

namespace StableMappingClass.FibreTransfer

open StableMappingClass.Moduli

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F] {weight : F → ℕ}
  {chart : F → OrbifoldChart 1 F}

/-- In an orbifold of dimension one the cocycles of degree at least three vanish on cycles. -/
theorem linearCombination_eq_zero_of_three_le (h : IsOrbifoldAtlas weight chart) {l : ℕ}
    (hl : 3 ≤ l) {γ : singularCochain F ℂ l} (hγ : singularCoboundary ℂ F ℂ l γ = 0)
    {w : singularChain F l} (hw : singularChainBoundary F l w = 0) :
    Finsupp.linearCombination ℤ γ w = 0 := by
  let j : C(F, (univ : Set F)) := ⟨fun x => ⟨x, trivial⟩, by fun_prop⟩
  let i : C((univ : Set F), F) := ⟨Subtype.val, continuous_subtype_val⟩
  have hγ' : singularCoboundary ℂ (univ : Set F) ℂ l (singularCochainMap ℂ ℂ l i γ) = 0 := by
    rw [← singularCochainMap_singularCoboundary, hγ, map_zero]
  have h1 := IsCycleDualityOn.linearCombination_eq_zero_of_lt
    (h.isIntegrationCycle.isCycleDualityOn one_ne_zero univ isOpen_univ)
    (w := singularChainPush l j w) (by rw [singularChainBoundary_singularChainPush, hw, map_zero])
    (show 2 * 1 < l by omega) hγ'
  rw [linearCombination_singularChainPush] at h1
  refine Eq.trans (congrArg (fun f => Finsupp.linearCombination ℤ f w) ?_) h1
  funext σ
  exact congrArg γ (SingularSimplex.ext_toMap fun _ => rfl)

/-- In a connected orbifold of dimension one a cocycle of degree two with the value zero on the
fundamental cycle is a coboundary. -/
theorem mem_singularCoboundariesB_of_value_eq_zero [ConnectedSpace F]
    (h : IsOrbifoldAtlas weight chart) (γ : singularCocyclesB ℂ F ℂ 2)
    (h0 : Finsupp.linearCombination ℤ γ.1 h.fundamentalCycle.1 = 0) :
    γ.1 ∈ singularCoboundariesB ℂ F ℂ 2 := by
  suffices hb : (Submodule.Quotient.mk γ : singularCohomologyB ℂ F ℂ 2) = 0 by
    have h1 := (Submodule.Quotient.mk_eq_zero _).1 hb
    exact h1
  refine h.eq_zero_of_forall_integral_mul_eq_zero one_ne_zero (k := 0) (l := 2) rfl fun x => ?_
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq x
  rw [h.integral_mul_of rfl]
  obtain ⟨x₀⟩ := (inferInstance : Nonempty F)
  have : PathConnectedSpace F := pathConnectedSpace_iff_eq.2 ⟨x₀, by
    refine IsClopen.eq_univ ⟨?_, ?_⟩ ⟨x₀, mem_pathComponent_self _⟩
    · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
      filter_upwards [h.eventually_joinedIn isOpen_univ (mem_univ x)] with y hy
      exact fun hy' => hx (Joined.trans hy' hy.joined.symm)
    · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
      filter_upwards [h.eventually_joinedIn isOpen_univ (mem_univ x)] with y hy
      exact Joined.trans hx hy.joined⟩
  have hψ : IsVanishingOn (singularCoboundary ℤ F ℂ 0 ψ.1) univ := fun σ _ =>
    congrFun (mem_singularCocycles_iff.1 ψ.2) σ
  have hc : ∀ x ∈ (univ : Set F), ψ.1 (SingularSimplex.vertexAt x) =
      ψ.1 (SingularSimplex.vertexAt x₀) := fun x _ =>
    apply_vertexAt_eq_of_joinedIn hψ (joinedIn_univ.2 (PathConnectedSpace.joined x x₀))
  rw [linearCombination_cup_of_forall_eq hc γ.1
    ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _), h0, mul_zero, mul_zero]

/-- A cycle on which all cocycles vanish bounds. -/
theorem exists_chainBoundary_eq_of_forall {k : Type} [Field k] {S : SSet.{0}} {n : ℕ}
    {z : Chains k S n}
    (h : ∀ γ : S _⦋n⦌ → k, SSet.coboundary γ = 0 → Finsupp.linearCombination k γ z = 0) :
    ∃ w, chainBoundary n w = z := by
  by_contra hz
  obtain ⟨f, hfz, hfB⟩ := Submodule.exists_le_ker_of_notMem
    (show z ∉ LinearMap.range (chainBoundary (k := k) (K := S) n) from hz)
  obtain ⟨γ, hγ⟩ := exists_cochain_of_functional f
  exact hfz ((hγ z).symm.trans (h γ
    (coboundary_eq_zero_of_functional fun w => (hγ _).trans (hfB ⟨w, rfl⟩))))

omit [T2Space F] [CompactSpace F] in
/-- A coboundary vanishes on cycles. -/
theorem linearCombination_eq_zero_of_mem_singularCoboundariesB {l : ℕ}
    {γ : singularCochain F ℂ (l + 1)} (hγ : γ ∈ singularCoboundariesB ℂ F ℂ (l + 1))
    {z : Chains ℂ (TopCat.toSSet.obj (TopCat.of F)) (l + 1)} (hz : chainBoundary l z = 0) :
    Finsupp.linearCombination ℂ γ z = 0 := by
  obtain ⟨u, rfl⟩ := hγ
  exact (linearCombination_coboundary u z).trans (by rw [hz, map_zero])

/-- **Cycles of degree at least three bound** in an orbifold of dimension one. -/
theorem exists_chainBoundary_eq_of_three_le (h : IsOrbifoldAtlas weight chart) {j : ℕ}
    {z : Chains ℂ (TopCat.toSSet.obj (TopCat.of F)) (j + 3)} (hz : chainBoundary (j + 2) z = 0) :
    ∃ w, chainBoundary (j + 3) w = z :=
  exists_chainBoundary_eq_of_forall fun γ hγ =>
    linearCombination_eq_zero_of_mem_singularCoboundariesB (mem_singularCoboundariesB_of_forall
      fun _ hw => linearCombination_eq_zero_of_three_le h (by omega) hγ hw) hz

/-- **A cocycle of degree two which is no coboundary detects the cycles of degree two.** -/
theorem exists_chainBoundary_eq_of_value_eq_zero [ConnectedSpace F]
    (h : IsOrbifoldAtlas weight chart) {ε : singularCochain F ℂ 2}
    (hε : singularCoboundary ℂ F ℂ 2 ε = 0) (hne : ε ∉ singularCoboundariesB ℂ F ℂ 2)
    {z : Chains ℂ (TopCat.toSSet.obj (TopCat.of F)) 2} (hz : chainBoundary 1 z = 0)
    (h0 : Finsupp.linearCombination ℂ ε z = 0) : ∃ w, chainBoundary 2 w = z := by
  refine exists_chainBoundary_eq_of_forall fun γ hγ => ?_
  let v := fun δ : singularCochain F ℂ 2 => Finsupp.linearCombination ℤ δ h.fundamentalCycle.1
  have hv : v ε ≠ 0 := fun hv => hne (mem_singularCoboundariesB_of_value_eq_zero h
    ⟨ε, mem_singularCocycles_iff.2 hε⟩ hv)
  let γ' : singularCocyclesB ℂ F ℂ 2 := ⟨γ, mem_singularCocycles_iff.2 hγ⟩
  let ε' : singularCocyclesB ℂ F ℂ 2 := ⟨ε, mem_singularCocycles_iff.2 hε⟩
  have h1 := linearCombination_eq_zero_of_mem_singularCoboundariesB
    (mem_singularCoboundariesB_of_value_eq_zero h (γ' - (v γ / v ε) • ε') (by
      change Finsupp.linearCombination ℤ (γ - (v γ / v ε) • ε) _ = 0
      rw [linearCombination_sub_cochain, linearCombination_smul_cochain, smul_eq_mul]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ hv).symm)) hz
  change Finsupp.linearCombination ℂ (γ - (v γ / v ε) • ε) z = 0 at h1
  let B : singularCochain F ℂ 2 →ₗ[ℂ] Chains ℂ (TopCat.toSSet.obj (TopCat.of F)) 2 →ₗ[ℂ] ℂ :=
    Finsupp.bilinearCombination ℂ ℂ
  change B (γ - (v γ / v ε) • ε) z = 0 at h1
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    show B ε z = 0 from h0, smul_zero, sub_zero] at h1
  exact h1

omit [T2Space F] [CompactSpace F] in
/-- A cocycle of degree two which is no coboundary has the value one on a cycle. -/
theorem exists_cycle_value_eq_one {ε : singularCochain F ℂ 2}
    (hne : ε ∉ singularCoboundariesB ℂ F ℂ 2) :
    ∃ z : Chains ℂ (TopCat.toSSet.obj (TopCat.of F)) 2,
      chainBoundary 1 z = 0 ∧ Finsupp.linearCombination ℂ ε z = 1 := by
  by_contra hno
  refine hne (isCoboundary_of_cycles (k := ℂ) fun z hz => by_contra fun hv => hno
    ⟨(Finsupp.linearCombination ℂ ε z)⁻¹ • z, by rw [map_smul, isCycle_succ_iff.1 hz, smul_zero],
      by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩)

end StableMappingClass.FibreTransfer
