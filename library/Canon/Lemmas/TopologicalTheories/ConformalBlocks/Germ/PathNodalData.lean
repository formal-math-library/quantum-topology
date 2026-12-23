/-
Bounds at a node, uniform along a smooth path of pointed curves with fixed points.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.CentredPrincipalParts
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.PathData
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.NodalBounds

/-!
# Nodal bounds along a path

Along a smooth path with fixed points the functions with one monomial at a marked or further
point can be corrected by functions with one constant at a branch to functions of the nodal curve.
So near a time the curves have common nodal bounds.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.eventually_exists_monomialFunctions`: one monomial at
  any point.
* `FarTopology.ConformalBlocks.eventually_hasNodalBounds`: the common bounds.
-/

noncomputable section

open BordismB CFT Metric Set Filter
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

/-- A function holomorphic near a marked point has an expansion there without poles. -/
theorem exists_expansion_of_eventually_mdifferentiableAt {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [RiemannSurface X] {κ : Type*} (P : InsertionData X κ) {f : X → ℂ} {j : κ}
    (hf : ∀ᶠ y in 𝓝 (P.point j), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) :
    ∃ d : LaurentSeries ℂ, d.IsExpansionAtZero (f ∘ (P.coord j).symm) ∧
      ∀ n < (0 : ℤ), d.coeff n = 0 := by
  obtain ⟨hφ, hsrc, hzero⟩ := P.2 j
  have h0 : (0 : ℂ) ∈ (P.coord j).target := hzero ▸ (P.coord j).map_source hsrc
  exact LaurentSeries.exists_isExpansionAtZero_of_analyticAt
    (Complex.analyticAt_iff_eventually_differentiableAt.2 (by
      filter_upwards [((P.coord j).continuousAt_symm h0).eventually
        ((coord_symm_zero P j).symm ▸ hf), (P.coord j).open_target.mem_nhds h0] with w hw hwt
      exact mdifferentiableAt_iff_differentiableAt.1 <| hw.comp w
        (((contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp) w
          hwt).mdifferentiableAt ((P.coord j).open_target.mem_nhds hwt))))

variable {S : MarkedSurface} {m : ℕ} {p q : S.points}

namespace PointedCurve

/-- **One monomial at a further point**: a function without poles at the marked points whose
principal part at the further point `l` is `ξ ^ (-k)` up to poles of bounded order, which it also
has at the other further points, with values on `K` growing geometrically in `k`. -/
theorem eventually_exists_polarFunctions_further {c : ℝ → PointedCurve S m} (hc : IsSmoothPath c)
    (hpt : ∀ s, (c s).point = (c 0).point)
    (hp : ∀ s x, ∃ k, (c s).point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    (s₀ : ℝ) (l : Fin m) {K : Set S.surface.carrier} (hK : IsCompact K)
    (hKp : ∀ i, (c s₀).point i ∉ K) :
    ∃ (n : ℕ) (M R : ℝ), 0 ≤ M ∧ 1 ≤ R ∧ ∀ᶠ s in 𝓝 s₀, ∀ k : ℕ,
      ∃ g : markedFunctions (c s).insertion,
        (∀ r : S.points, ∀ j < (0 : ℤ),
          (expansionHom (c s).insertion g (Sum.inl r)).coeff j = 0) ∧
        (∀ j < -(n : ℤ), (expansionHom (c s).insertion g (Sum.inr l)).coeff j =
          if j = -(k : ℤ) then 1 else 0) ∧
        (∀ i, i ≠ Sum.inr l → ∀ j < -(n : ℤ), (expansionHom (c s).insertion g i).coeff j = 0) ∧
        ∀ y ∈ K, ‖g.1 y‖ ≤ M * R ^ k := by
  classical
  have hpt' : ∀ s i, (c s).point i = (c s₀).point i := fun s i => by rw [hpt s, hpt s₀]
  choose ζ hζ hζ0 hζd hζs using fun i => hc.exists_isCoordinateFamilyNear_coord s₀ i
  have hζpt : ∀ i, ∀ᶠ s in 𝓝 s₀, (c s₀).point i ∈ (ζ i s).source ∧
      ζ i s ((c s₀).point i) = 0 := fun i => (hζ0 i).mono fun s hs => by rwa [hpt' s i] at hs
  have hinj := (c s₀).insertion.point_injective
  obtain ⟨n, M, R, hM, hR, hev⟩ := eventually_exists_principalParts_bound_at
    (C := fun τ => (c τ).complexStructure) (fun y => hc.exists_isCoordinateFamilyNear s₀ y)
    (x := fun k => (c s₀).point (Sum.inr k)) (fun k l h => Sum.inr_injective (hinj h))
    (fun y => (hp s₀ y).imp fun k hk => hk)
    (η := fun k => ζ (Sum.inr k)) (fun k => hζ _) (fun k => hζpt _) l hK (fun k => hKp _)
  refine ⟨n, M, R, hM, hR, ?_⟩
  filter_upwards [hev, eventually_all.2 hζpt] with s hs hsx k
  obtain ⟨g, hg, hgη, ⟨hl, hla, hgl⟩, hgK⟩ := hs k
  let P := (c s).insertion
  have hoff : ∀ y : S.surface.carrier, y ∉ range P.point →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (c s).complexStructure.Curve) g y := fun y hy =>
    hg y fun j e => hy ⟨Sum.inr j, (hpt' s _).trans e⟩
  have hnear : ∀ i, (ζ i s).symm =ᶠ[𝓝[≠] (0 : ℂ)] (P.coord i).symm := fun i =>
    eventually_of_mem (mem_nhdsWithin_of_mem_nhds ((ζ i s).open_target.mem_nhds
      ((hsx i).2 ▸ (ζ i s).map_source (hsx i).1))) fun w hw => hζs i s w hw
  have hexp : ∀ i, ∃ d : LaurentSeries ℂ, d.IsExpansionAtZero (g ∘ (P.coord i).symm) ∧
      (∀ r : S.points, i = Sum.inl r → ∀ j < (0 : ℤ), d.coeff j = 0) ∧
      ∀ j < -(n : ℤ), d.coeff j = if i = Sum.inr l ∧ j = -(k : ℤ) then 1 else 0 := by
    rintro (r | r)
    · obtain ⟨d, hd, hd0⟩ := exists_expansion_of_eventually_mdifferentiableAt P (f := g)
        (j := Sum.inl r) ((eventually_all.2 fun j : Fin m => isOpen_ne.eventually_mem
          (P.point_injective.ne (Sum.inl_ne_inr (a := r) (b := j)))).mono fun y hy =>
            hg y fun j e => hy j ((hpt' s _).trans e).symm)
      exact ⟨d, hd, fun _ _ => hd0, fun j hj => by
        rw [hd0 j (by omega), if_neg fun h => Sum.inl_ne_inr h.1]⟩
    · rcases eq_or_ne r l with rfl | hrl
      · obtain ⟨d, hd, hd0⟩ := LaurentSeries.exists_isExpansionAtZero_of_analyticAt hla
        refine ⟨HahnSeries.single (-(k : ℤ)) (1 : ℂ) + HahnSeries.single (-(n : ℤ)) (1 : ℂ) * d,
          ((LaurentSeries.isExpansionAtZero_monomial (-(k : ℤ)) (1 : ℂ)).add_series
            ((LaurentSeries.isExpansionAtZero_monomial (-(n : ℤ)) (1 : ℂ)).mul_series
              hd)).of_eventuallyEq ?_, fun r' e => absurd e Sum.inr_ne_inl, fun j hj => ?_⟩
        · filter_upwards [hnear (Sum.inr r), hgl] with w hw hgw
          show _ = g ((P.coord (Sum.inr r)).symm w)
          rw [← hw, show g ((ζ (Sum.inr r) s).symm w) = _ from hgw]
          simp [zpow_neg]
        · rw [HahnSeries.coeff_add, HahnSeries.coeff_single_mul, one_mul, hd0 _ (by omega),
            add_zero, HahnSeries.coeff_single]
          simp
      · obtain ⟨f, hf, hgf⟩ := hgη r hrl
        obtain ⟨d, hd, hd0⟩ := LaurentSeries.exists_isExpansionAtZero_of_analyticAt hf
        refine ⟨HahnSeries.single (-(n : ℤ)) (1 : ℂ) * d,
          ((LaurentSeries.isExpansionAtZero_monomial (-(n : ℤ)) (1 : ℂ)).mul_series
            hd).of_eventuallyEq ?_, fun r' e => absurd e Sum.inr_ne_inl, fun j hj => ?_⟩
        · filter_upwards [hnear (Sum.inr r), hgf] with w hw hgw
          show _ = g ((P.coord (Sum.inr r)).symm w)
          rw [← hw, show g ((ζ (Sum.inr r) s).symm w) = _ from hgw]
          simp [zpow_neg]
        · rw [HahnSeries.coeff_single_mul, one_mul, hd0 _ (by omega),
            if_neg fun h => hrl (Sum.inr_injective h.1)]
  choose d hd hdm hdl using hexp
  let gm : markedFunctions P := ⟨g, hoff, fun i => ⟨d i, hd i⟩⟩
  have he : ∀ i, expansionHom P gm i = d i := fun i =>
    (isExpansionAtZero_expansionHom P gm i).eq_series (hd i)
  refine ⟨gm, fun r j hj => by rw [he]; exact hdm _ r rfl j hj, fun j hj => ?_,
    fun i hi j hj => ?_, hgK⟩
  · rw [he, hdl _ j hj]
    exact if_congr (and_iff_right rfl) rfl rfl
  · rw [he, hdl _ j hj, if_neg fun h => hi h.1]

/-- **One monomial at any point**: a function whose principal part at the point `i` is `ξ ^ (-k)`
up to poles of bounded order, without poles at the other marked points and with poles of bounded
order at the further points, with bounds uniform in time. -/
theorem eventually_exists_monomialFunctions {c : ℝ → PointedCurve S m} (hc : IsSmoothPath c)
    (hpt : ∀ s, (c s).point = (c 0).point)
    (hp : ∀ s x, ∃ k, (c s).point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    (s₀ : ℝ) (i : PointIndex S m) {ρ : ℝ} {K : Set S.surface.carrier} (hK : IsCompact K)
    (hKp : ∀ i, (c s₀).point i ∉ K) :
    ∃ (n : ℕ) (M R : ℝ), 0 ≤ M ∧ 1 ≤ R ∧ ∀ᶠ s in 𝓝 s₀, ∀ k : ℕ, 1 ≤ k →
      discExterior (c s).insertion ρ ⊆ K → ∃ g : markedFunctions (c s).insertion,
        (∀ r : S.points, Sum.inl r ≠ i → ∀ j < (0 : ℤ),
          (expansionHom (c s).insertion g (Sum.inl r)).coeff j = 0) ∧
        (∀ j < -(n : ℤ), (expansionHom (c s).insertion g i).coeff j =
          if j = -(k : ℤ) then 1 else 0) ∧
        (∀ i', i' ≠ i → ∀ j < -(n : ℤ), (expansionHom (c s).insertion g i').coeff j = 0) ∧
        ∀ y ∈ discExterior (c s).insertion ρ, ‖g.1 y‖ ≤ M * R ^ k := by
  rcases i with r | l
  · obtain ⟨n, M, R, hM, hR, hev⟩ :=
      eventually_exists_polarFunctions hc hpt hp s₀ r (ρ := ρ) hK hKp
    refine ⟨n, M, R, hM, hR, hev.mono fun s hs k hk hsK => ?_⟩
    obtain ⟨g, hg₀, hgq, hgn, hgb⟩ := hs k hk hsK
    exact ⟨g, fun r' hr' => hgq r' fun h => hr' (congrArg Sum.inl h),
      fun j hj => hg₀ j (by omega), hgn, hgb⟩
  · obtain ⟨n, M, R, hM, hR, hev⟩ := eventually_exists_polarFunctions_further hc hpt hp s₀ l hK hKp
    refine ⟨n, M, R, hM, hR, hev.mono fun s hs k _ hsK => ?_⟩
    obtain ⟨g, hgm, hgl, hgn, hgb⟩ := hs k
    exact ⟨g, fun r _ => hgm r, hgl, hgn, fun y hy => hgb y (hsK hy)⟩

end PointedCurve

open PointedCurve

/-- **Nodal bounds uniform along a path with fixed points.** -/
theorem eventually_hasNodalBounds {c : ℝ → PointedCurve S m} (hc : PointedCurve.IsSmoothPath c)
    (hpt : ∀ s, (c s).point = (c 0).point) (hpq : p ≠ q)
    (hp : ∀ s x, ∃ k, (c s).point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    (s₀ : ℝ) :
    ∃ (ρ : ℝ) (n : ℕ) (M R : ℝ), 0 < ρ ∧ 0 ≤ M ∧ 1 ≤ R ∧
      ∀ᶠ s in 𝓝 s₀, HasNodalBounds (c s) p q ρ n M R := by
  obtain ⟨ρ, K, hρ, hρ1, hK, hKp, hev⟩ := eventually_isDiscRadius hc hpt s₀
  obtain ⟨n₁, M₁, R₁, hM₁, hR₁, hgF⟩ :=
    eventually_exists_exactParts hc hpt hpq hp s₀ hρ hρ1 hK hKp hev
  choose n₂ M₂ R₂ hM₂ hR₂ hφ using fun i : PointIndex S m =>
    eventually_exists_monomialFunctions hc hpt hp s₀ i (ρ := ρ) hK hKp
  obtain ⟨n₃, hn₃⟩ := Finite.exists_le n₂
  obtain ⟨M₃, hM₃⟩ := Finite.exists_le M₂
  obtain ⟨R₃, hR₃⟩ := Finite.exists_le R₂
  refine ⟨ρ, max n₁ n₃, M₁ + max M₃ 0 * (1 + 2 * M₁), max R₁ R₃, hρ,
    add_nonneg hM₁ (mul_nonneg (le_max_right _ _) (by linarith)), hR₁.trans (le_max_left _ _), ?_⟩
  filter_upwards [hev, hgF, eventually_all.2 hφ] with s hdisc ⟨g, F, hg, hF⟩ hφs
  refine ⟨hdisc.1, fun b k hk => ⟨g b k, fun b' j hj => (hg b k hk).exact_part b' j (by omega),
    fun i hip hiq j hj => (hg b k hk).poles i hip hiq j (by omega), fun y hy =>
      ((hg b k hk).bound y hy).trans (mul_le_mul (le_add_of_nonneg_right (mul_nonneg
        (le_max_right _ _) (by linarith))) (pow_le_pow_left₀ (zero_le_one.trans hR₁)
          (le_max_left _ _) k) (by positivity) (add_nonneg hM₁ (mul_nonneg (le_max_right _ _)
            (by linarith))))⟩, fun i hip hiq k hk => ?_⟩
  obtain ⟨φ, hφm, hφi, hφn, hφb⟩ := hφs i k (by omega) hdisc.2
  let P := (c s).insertion
  let br : Bool → PointIndex S m := fun b => Sum.inl (cond b q p)
  have hbr : ∀ b, br b ≠ i := by rintro (_ | _) <;> [exact hip.symm; exact hiq.symm]
  let f : markedFunctions P := φ - ∑ b : Bool, (expansionHom P φ (br b)).coeff 0 • F b 0
  have hexp : ∀ i' j, (expansionHom P f i').coeff j = (expansionHom P φ i').coeff j -
      ∑ b : Bool, (expansionHom P φ (br b)).coeff 0 * (expansionHom P (F b 0) i').coeff j :=
    fun i' j => by
      simp only [f, map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, P]
  have hbr0 : ∀ b, ∀ j ≤ (0 : ℤ), (expansionHom P f (br b)).coeff j = 0 := fun b j hj => by
    rw [hexp]
    simp only [br, P, (hF _ 0 zero_le_one).exact_part b j (by omega)]
    rcases eq_or_ne j 0 with rfl | hj0
    · cases b <;> simp
    · rw [Finset.sum_eq_zero fun b' _ => by
        rw [if_neg fun h => hj0 (by simpa using h.2), mul_zero], sub_zero]
      exact hφm _ (hbr b) j (lt_of_le_of_ne hj hj0)
  have hoth : ∀ i', i' ≠ Sum.inl p → i' ≠ Sum.inl q → ∀ j < -((max n₁ n₃ : ℕ) : ℤ),
      (expansionHom P f i').coeff j = (expansionHom P φ i').coeff j := fun i' hp' hq' j hj => by
    rw [hexp, Finset.sum_eq_zero fun b _ => by
      rw [(hF b 0 zero_le_one).poles i' hp' hq' j (by omega), mul_zero], sub_zero]
  have hn : n₂ i ≤ max n₁ n₃ := (hn₃ i).trans (le_max_right _ _)
  refine ⟨f, (mem_nodalFunctions_iff P _ _).2 ⟨fun b j hj => ?_, ?_⟩, fun j hj => ?_,
    fun i' hi' hp' hq' j hj => ?_, fun y hy => ?_⟩
  · cases b
    exacts [hbr0 false j hj.le, hbr0 true j hj.le]
  · exact (hbr0 false 0 le_rfl).trans (hbr0 true 0 le_rfl).symm
  · rw [hoth i hip hiq j hj]
    exact hφi j (by omega)
  · rw [hoth i' hp' hq' j hj]
    exact hφn i' hi' j (by omega)
  · have hco : ∀ b, ‖(expansionHom P φ (br b)).coeff 0‖ ≤ M₂ i * R₂ i ^ k := fun b => by
      simpa using norm_coeff_expansionHom_le hdisc.1 hφb le_rfl (by linarith) (br b) 0
    simp only [f, Submodule.coe_sub, Submodule.coe_sum]
    erw [Pi.sub_apply, Finset.sum_apply]
    refine (norm_sub_le _ _).trans ((add_le_add (hφb y hy) (norm_sum_le_of_le _ fun b _ =>
      ((norm_mul _ _).trans_le (mul_le_mul (hco b) ((hF b 0 zero_le_one).bound y hy)
        (norm_nonneg _) (mul_nonneg (hM₂ i) (pow_nonneg (zero_le_one.trans (hR₂ i)) k)))))).trans
          ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
    calc M₂ i * R₂ i ^ k + (2 : ℕ) * (M₂ i * R₂ i ^ k * M₁)
        = M₂ i * (1 + 2 * M₁) * R₂ i ^ k := by push_cast; ring
      _ ≤ (M₁ + max M₃ 0 * (1 + 2 * M₁)) * max R₁ R₃ ^ k := by
        refine mul_le_mul ((mul_le_mul_of_nonneg_right ((hM₃ i).trans (le_max_left _ 0))
          (by linarith)).trans (le_add_of_nonneg_left hM₁)) (pow_le_pow_left₀
            (zero_le_one.trans (hR₂ i)) ((hR₃ i).trans (le_max_right _ _)) k)
          (pow_nonneg (zero_le_one.trans (hR₂ i)) k)
          (add_nonneg hM₁ (mul_nonneg (le_max_right _ _) (by linarith)))

end FarTopology.ConformalBlocks

end
