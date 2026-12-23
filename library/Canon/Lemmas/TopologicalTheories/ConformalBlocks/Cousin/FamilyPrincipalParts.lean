/-
Principal parts with bounds uniform along a family.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.DiscPrincipalPart
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.FamilyForms
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.FamilyOscillation

/-!
# Principal parts along a family

Along a continuous family of complex structures and coordinates at fixed points, the functions
with one high pole have poles of one bounded order at the given points and one geometric bound
for all parameters near a given one: the discs, the separation and the oscillation constants
stay fixed there.

## Main results

* `FarTopology.ConformalBlocks.isPreconnected_connectedComponent_sdiff_discs`: closed discs do
  not separate components.
* `FarTopology.ConformalBlocks.eventually_exists_principalParts_bound`: the uniform bounds.
-/

noncomputable section

open Complex MeasureTheory Set Filter Metric RiemannSurface StableMappingClass.Moduli BordismB
open scoped Topology ContDiff Manifold ComplexConjugate

namespace FarTopology.ConformalBlocks

/-- Finitely many disjoint closed discs of charts do not separate a component of a surface. -/
theorem isPreconnected_connectedComponent_sdiff_discs {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] {ι : Type*} [Fintype ι] {ζ : ι → OpenPartialHomeomorph X ℂ} {ρ : ι → ℝ}
    (hρ : ∀ i, 0 < ρ i) (hsub : ∀ i, closedBall 0 (ρ i) ⊆ (ζ i).target)
    (hdisj : ∀ i i', i ≠ i' →
      Disjoint ((ζ i).symm '' closedBall 0 (ρ i)) ((ζ i').symm '' closedBall 0 (ρ i')))
    (z : X) : IsPreconnected (connectedComponent z \ ⋃ i, (ζ i).symm '' closedBall 0 (ρ i)) := by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ X
  let D : ι → Set X := fun i => (ζ i).symm '' closedBall 0 (ρ i)
  have hDc : ∀ i, IsCompact (D i) := fun i => (isCompact_closedBall _ _).image_of_continuousOn
    ((ζ i).continuousOn_symm.mono (hsub i))
  have hDconn : ∀ i, D i ⊆ connectedComponent ((ζ i).symm 0) := fun i =>
    (((convex_closedBall (0 : ℂ) (ρ i)).isPreconnected).image _
      ((ζ i).continuousOn_symm.mono (hsub i))).subset_connectedComponent
      (mem_image_of_mem _ (mem_closedBall_self (hρ i).le))
  suffices h : ∀ s : Finset ι, IsPreconnected (connectedComponent z \ ⋃ i ∈ s, D i) by
    simpa [D] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using isPreconnected_connectedComponent
  | insert i s hi ih =>
    have hsplit : connectedComponent z \ ⋃ j ∈ insert i s, D j =
        (connectedComponent z \ ⋃ j ∈ s, D j) \ D i := by
      ext y
      simp only [Finset.set_biUnion_insert, Set.mem_sdiff, mem_union, not_or]
      tauto
    rw [hsplit]
    by_cases hz : (ζ i).symm 0 ∈ connectedComponent z
    · have hsub' : D i ⊆ connectedComponent z \ ⋃ j ∈ s, D j := fun y hy =>
        ⟨connectedComponent_eq hz ▸ hDconn i hy, fun h => by
          obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 h
          exact (hdisj i j fun hij => hi (hij ▸ hj)).le_bot ⟨hy, hyj⟩⟩
      have himg : (fun v : ℂ => (ζ i).symm ((ρ i : ℂ) * v)) '' closedBall 0 1 = D i := by
        rw [show (fun v : ℂ => (ζ i).symm ((ρ i : ℂ) * v)) =
          (ζ i).symm ∘ fun v : ℂ => (ρ i : ℂ) * v from rfl, image_comp]
        congr 1
        ext w
        simp only [mem_image, mem_closedBall, dist_zero_right]
        refine ⟨?_, fun hw => ⟨w / ρ i, ?_, ?_⟩⟩
        · rintro ⟨v, hv, rfl⟩
          simpa [abs_of_pos (hρ i)] using mul_le_of_le_one_right (hρ i).le hv
        · simpa [abs_of_pos (hρ i), div_le_one (hρ i)] using hw
        · field_simp [ofReal_ne_zero.2 (hρ i).ne']
      have hmaps : MapsTo (fun v : ℂ => (ρ i : ℂ) * v) (closedBall 0 1) (closedBall 0 (ρ i)) :=
        fun v hv => by
          rw [mem_closedBall, dist_zero_right] at hv
          simpa [abs_of_pos (hρ i)] using mul_le_of_le_one_right (hρ i).le hv
      rw [← himg] at hsub' ⊢
      refine Manifold.isPreconnected_sdiff_image_closedBall
        (isOpen_connectedComponent.sdiff
          (isClosed_biUnion_finset fun j _ => (hDc j).isClosed)) ih
        (((ζ i).continuousOn_symm.mono (hsub i)).comp (by fun_prop) hmaps)
        (fun v hv v' hv' hvv => ?_) hsub'
      exact mul_left_cancel₀ (ofReal_ne_zero.2 (hρ i).ne')
        ((ζ i).symm.injOn (hsub i (hmaps hv)) (hsub i (hmaps hv')) hvv)
    · rwa [sdiff_eq_left.2 (Set.disjoint_left.2 fun y hy hyD => hz ?_)]
      rw [connectedComponent_eq hy.1, ← connectedComponent_eq (hDconn i hyD)]
      exact mem_connectedComponent

/-- **Principal parts along a family**: fixed points `x j` and `p` with coordinate families
`η j` and `ξ`.  One `n`, one `M` and one `R` serve for every parameter near `s₀` and every `k`:
a function holomorphic for `C s` off the points has poles of order at most `n` at the `x j`, is
`ξ s ^ (-k)` plus a holomorphic part on the disc of radius `r`, and this part and its values on
`K` are at most `M R ^ k`. -/
theorem eventually_exists_principalParts_bound {P : Type*} [TopologicalSpace P]
    {S : ClosedOrientedManifold 2} {C : P → ComplexStructure S} {s₀ : P}
    (hC : ∀ y : S.carrier, ∃ ζ, IsCoordinateFamilyNear C s₀ ζ ∧ y ∈ (ζ s₀).source)
    {κ : Type*} [Finite κ] {x : κ → S.carrier} (hxi : Function.Injective x)
    (hx : ∀ y, ∃ j, x j ∈ connectedComponent y)
    {η : κ → P → OpenPartialHomeomorph S.carrier ℂ} (hη : ∀ j, IsCoordinateFamilyNear C s₀ (η j))
    (hηx : ∀ j, ∀ᶠ s in 𝓝 s₀, x j ∈ (η j s).source ∧ η j s (x j) = 0)
    {p : S.carrier} (hpx : ∀ j, x j ≠ p) {ξ : P → OpenPartialHomeomorph S.carrier ℂ}
    (hξ : IsCoordinateFamilyNear C s₀ ξ) (hξp : ∀ᶠ s in 𝓝 s₀, p ∈ (ξ s).source ∧ ξ s p = 0)
    {r : ℝ} (hr : 0 < r) (hsub : closedBall 0 r ⊆ (ξ s₀).target)
    (hfree : ∀ j, x j ∉ (ξ s₀).symm '' closedBall 0 r)
    {K : Set S.carrier} (hK : IsCompact K) (hKp : p ∉ K) (hKx : ∀ j, x j ∉ K) :
    ∃ (n : ℕ) (M R : ℝ), 0 ≤ M ∧ 1 ≤ R ∧ ∀ᶠ s in 𝓝 s₀, ∀ k : ℕ, ∃ g : S.carrier → ℂ,
      (∀ y, y ≠ p → (∀ j, x j ≠ y) → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (C s).Curve) g y) ∧
      (∀ j, ∃ h, AnalyticAt ℂ h 0 ∧
        g ∘ (η j s).symm =ᶠ[𝓝[≠] 0] fun w => (w ^ n)⁻¹ * h w) ∧
      (∃ h, DiffContOnCl ℂ h (ball 0 r) ∧
        (∀ w ∈ closedBall 0 r, w ≠ 0 → g ((ξ s).symm w) = (w ^ k)⁻¹ + h w) ∧
        ∀ w ∈ closedBall 0 r, ‖h w‖ ≤ M * R ^ k) ∧
      ∀ y ∈ K, ‖g y‖ ≤ M * R ^ k := by
  classical
  let := Fintype.ofFinite κ
  have : LocallyConnectedSpace S.carrier :=
    ChartedSpace.locallyConnectedSpace ℂ (C s₀).Curve
  let pt : Option κ → S.carrier := fun i => i.elim p x
  let ζ : Option κ → P → OpenPartialHomeomorph S.carrier ℂ := fun i => i.elim ξ η
  have hζ : ∀ i, IsCoordinateFamilyNear C s₀ (ζ i) := by
    rintro (_ | j)
    · exact hξ
    · exact hη j
  have hζpt : ∀ i, ∀ᶠ s in 𝓝 s₀, pt i ∈ (ζ i s).source ∧ ζ i s (pt i) = 0 := by
    rintro (_ | j)
    · exact hξp
    · exact hηx j
  have hpt : Function.Injective pt := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd h.symm (hpx j)
    · exact absurd h (hpx i)
    · exact congrArg some (hxi h)
  have ht0 : ∀ i, (0 : ℂ) ∈ (ζ i s₀).target ∧ (ζ i s₀).symm 0 = pt i := fun i => by
    obtain ⟨h1, h2⟩ := (hζpt i).self_of_nhds
    exact ⟨h2 ▸ (ζ i s₀).map_source h1, by rw [← h2, (ζ i s₀).left_inv h1]⟩
  -- a compact set about the circle, and the set where values are bounded
  have hsph : (ξ s₀).symm '' sphere 0 r ⊆ (range pt)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ ⟨(_ | j), hi⟩
    · have h0 := (ξ s₀).symm.injOn (hsub (sphere_subset_closedBall hw))
        (hsub (mem_closedBall_self hr.le)) (hi.symm.trans (ht0 none).2.symm)
      rw [h0, mem_sphere, dist_self] at hw
      exact hr.ne hw
    · exact hfree j ⟨w, sphere_subset_closedBall hw, hi.symm⟩
  obtain ⟨L, hL, hsL, hLp⟩ := exists_compact_between ((isCompact_sphere (0 : ℂ) r
    ).image_of_continuousOn ((ξ s₀).continuousOn_symm.mono (sphere_subset_closedBall.trans hsub)))
    (finite_range pt).isClosed.isOpen_compl hsph
  set K' : Set S.carrier := K ∪ L with hK'
  have hK'c : IsCompact K' := hK.union hL
  have hptK' : ∀ i, pt i ∉ K' := by
    rintro i (h | h)
    · cases i with
      | none => exact hKp h
      | some j => exact hKx j h
    · exact hLp h (mem_range_self i)
  -- fixed discs
  obtain ⟨U, hU, hdisj⟩ := (Set.finite_range pt).t2_separation
  have hε : ∀ i, ∃ ε, 0 < ε ∧ ε < r ∧ closedBall 0 (2 * ε) ⊆ (ζ i s₀).target ∧
      (ζ i s₀).symm '' closedBall 0 (2 * ε) ⊆ U (pt i) ∩ K'ᶜ := by
    intro i
    obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (inter_mem ((ζ i s₀).open_target.mem_nhds (ht0 i).1)
        (((ζ i s₀).continuousAt_symm (ht0 i).1).preimage_mem_nhds
          (((hU (pt i)).2.inter hK'c.isClosed.isOpen_compl).mem_nhds
            (by rw [(ht0 i).2]; exact ⟨(hU (pt i)).1, hptK' i⟩))))
    have hm : 2 * min (ε / 2) (r / 2) ≤ ε := by
      calc 2 * min (ε / 2) (r / 2) ≤ 2 * (ε / 2) := by gcongr; exact min_le_left _ _
        _ = ε := by ring
    exact ⟨min (ε / 2) (r / 2), lt_min (half_pos hε) (half_pos hr),
      (min_le_right _ _).trans_lt (half_lt_self hr),
      fun w hw => (h (closedBall_subset_closedBall hm hw)).1,
      image_subset_iff.2 fun w hw => (h (closedBall_subset_closedBall hm hw)).2⟩
  choose ε hε hεr hεt hεO using hε
  let Φ : Option κ → Set S.carrier := fun i => (ζ i s₀).symm '' closedBall 0 (2 * ε i)
  have hΦdisj : ∀ i i', i ≠ i' → Disjoint (Φ i) (Φ i') := fun i i' hii =>
    Disjoint.mono (fun y hy => (hεO i hy).1) (fun y hy => (hεO i' hy).1)
      (hdisj (mem_range_self i) (mem_range_self i') (hpt.ne hii))
  set F : Set S.carrier := ⋃ i, Φ i with hF
  have hFc : IsClosed F := isClosed_iUnion_of_finite fun i => ((isCompact_closedBall _ _
    ).image_of_continuousOn ((ζ i s₀).continuousOn_symm.mono (hεt i))).isClosed
  have hKF : ∀ y ∈ K', y ∉ F := fun y hy h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact (hεO i hi).2 hy
  have hVc : ∀ z : S.carrier, IsPreconnected (connectedComponent z \ F) := fun z =>
    @isPreconnected_connectedComponent_sdiff_discs (C s₀).Curve (C s₀).instTopologicalSpaceCurve
      (inferInstanceAs (T2Space S.carrier)) (C s₀).instChartedSpaceComplexCurve (Option κ) _ (fun i => ζ i s₀) (fun i => 2 * ε i)
      (fun i => mul_pos two_pos (hε i)) hεt hΦdisj z
  -- the two constants
  obtain ⟨n, C', hC', hsep⟩ := exists_formEnergy_le_circleIntegrals hC hx hη
    (fun j => (hηx j).self_of_nhds) (δ := fun j => ε (some j)) (fun j => hε (some j))
    fun j => (closedBall_subset_closedBall (by linarith [hε (some j)])).trans (hεt (some j))
  let base : S.carrier → S.carrier := fun y =>
    if h : (connectedComponent y \ F).Nonempty then h.some else p
  have hbase : ∀ y, ∀ y' ∈ connectedComponent y, base y' = base y := fun y y' hy => by
    simp only [base, ← connectedComponent_eq hy]
  have hbaseV : ∀ y ∉ F, base y ∈ connectedComponent y \ F := fun y hy => by
    have h : (connectedComponent y \ F).Nonempty := ⟨y, mem_connectedComponent, hy⟩
    simp only [base, dif_pos h]
    exact h.some_mem
  obtain ⟨C₁, hC₁, hosc⟩ : ∃ D, 0 ≤ D ∧ ∀ᶠ s in 𝓝 s₀, ∀ g B,
      HasDerivIntegralBound (X := MaximalSurface (C s).Curve) Fᶜ g B →
        ∀ y ∈ K', ‖g y - g (base y)‖ ≤ D * B := by
    refine hK'c.induction_on (p := fun W => ∃ D, 0 ≤ D ∧ ∀ᶠ s in 𝓝 s₀, ∀ g B,
        HasDerivIntegralBound (X := MaximalSurface (C s).Curve) Fᶜ g B →
          ∀ y ∈ W, ‖g y - g (base y)‖ ≤ D * B)
      ⟨0, le_rfl, Eventually.of_forall fun _ _ _ _ y hy => hy.elim⟩
      (fun A A' hAA ⟨D, hD0, hD⟩ => ⟨D, hD0, hD.mono fun s h g B hg y hy => h g B hg y (hAA hy)⟩)
      (fun A A' ⟨D, hD0, hD⟩ ⟨D', hD0', hD'⟩ => ⟨D + D', add_nonneg hD0 hD0', ?_⟩) fun z hz => ?_
    · filter_upwards [hD, hD'] with s h h' g B hg y hy
      have h1 := mul_nonneg hD0 hg.1
      have h2 := mul_nonneg hD0' hg.1
      rcases hy with hy | hy
      · linarith [h g B hg y hy]
      · linarith [h' g B hg y hy]
    · obtain ⟨D, hD0, hD⟩ := exists_eventually_norm_sub_le hC
        (isOpen_connectedComponent.sdiff hFc) (hVc z) (hbaseV z (hKF z hz))
        (hK'c.inter_right isClosed_connectedComponent)
        (fun y hy => ⟨hy.2, hKF y hy.1⟩ : K' ∩ connectedComponent z ⊆ connectedComponent z \ F)
      refine ⟨K' ∩ connectedComponent z, inter_mem_nhdsWithin K'
        (isOpen_connectedComponent.mem_nhds mem_connectedComponent), D, hD0, ?_⟩
      filter_upwards [hD] with s h g B hg y hy
      rw [hbase z y hy.2]
      exact h g B (hg.mono fun w hw => hw.2) y hy
  obtain ⟨M, R, hM, hR, hmain⟩ :=
    exists_principalPart_bound_of_discs.{0} (fun i => hε i) (hεr none) n hC' hC₁
  refine ⟨n, M, R, hM, hR, ?_⟩
  -- near the parameter the data are those of the constants
  have hdisc : ∀ i, ∀ᶠ s in 𝓝 s₀, closedBall 0 (ε i) ⊆ (ζ i s).target ∧
      (ζ i s).symm '' closedBall 0 (ε i) ⊆ Φ i := fun i => by
    have hle : closedBall (0 : ℂ) (ε i) ⊆ ball 0 (2 * ε i) :=
      closedBall_subset_ball (by linarith [hε i])
    refine ((hζ i).eventually_symm _ (isCompact_closedBall (0 : ℂ) (ε i))
      ((hle.trans ball_subset_closedBall).trans (hεt i))
      ((ζ i s₀).symm '' ball 0 (2 * ε i))
      ((ζ i s₀).isOpen_image_symm_of_subset_target isOpen_ball
        (ball_subset_closedBall.trans (hεt i))) (image_mono hle)).mono fun s h => ?_
    exact ⟨h.1, h.2.trans (image_mono ball_subset_closedBall)⟩
  have hballr := hξ.eventually_symm _ (isCompact_closedBall (0 : ℂ) r) hsub (range x)ᶜ
    (finite_range x).isClosed.isOpen_compl (by
      rintro _ ⟨w, hw, rfl⟩ ⟨j, hj⟩
      exact hfree j ⟨w, hw, hj.symm⟩)
  have hcirc := hξ.eventually_symm _ (isCompact_sphere (0 : ℂ) r)
    (sphere_subset_closedBall.trans hsub) (interior L) isOpen_interior hsL
  filter_upwards [eventually_all.2 fun i => (hζ i).mem_maximalAtlas, eventually_all.2 hdisc,
    eventually_all.2 hζpt, hballr, hcirc, hsep, hosc] with s hm hd hc hb hs hsp hos k
  let e : Option κ → atlas ℂ (MaximalSurface (C s).Curve) := fun i => ⟨ζ i s, hm i⟩
  have he0 : ∀ i, (ζ i s).symm 0 = pt i := fun i => by rw [← (hc i).2, (ζ i s).left_inv (hc i).1]
  obtain ⟨g, hg, hgη, ⟨h, hh, hgξ, hhb⟩, hgK⟩ := hmain e F K' base (fun i => (hd i).1)
    (fun i i' hii => (hΦdisj i i' hii).mono (hd i).2 (hd i').2) hFc
    (fun i => (hd i).2.trans (subset_iUnion Φ i)) hb.1
    (fun j => by
      rintro ⟨w, hw, hwj⟩
      exact hb.2 ⟨w, hw, rfl⟩ ⟨j, (hwj.trans (he0 (some j))).symm⟩)
    (hs.2.trans (interior_subset.trans subset_union_right))
    (Set.disjoint_left.2 hKF) hbase
    (fun θ hθ => by
      have h := hsp θ hθ
      refine h.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [show formIn θ (η j s) = θ (e (some j)) from
        formIn_of_mem (X := MaximalSurface (C s).Curve) θ (e (some j)).2]) hos k
  refine ⟨g, fun y hyp hyx => mdifferentiableAt_maximalSurface_iff.1 (hg y fun i => ?_), hgη,
    ⟨h, hh, hgξ, hhb⟩, fun y hy => hgK y (Or.inl hy)⟩
  cases i with
  | none => exact fun h0 => hyp (h0.trans (he0 none))
  | some j => exact fun h0 => hyx j (h0.trans (he0 (some j))).symm

end FarTopology.ConformalBlocks

end
