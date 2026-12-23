/-
Discs, functions with one pole and their bounds along a smooth path with fixed points.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Speed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.PolarField
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.FamilyPrincipalParts
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.PathFamilies
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.FieldLift

/-!
# Bounds along a path with fixed points

Near a time of a smooth path of pointed curves with fixed points, discs of one radius serve the
nearby curves and their exteriors lie in one compact set free of points.  So the functions with
one high pole at a point, and poles of bounded order at the further points, have bounds which do
not depend on the time.

## Main results

* `LaurentSeries.norm_coeff_inv_le`: the coefficients of an inverse power series.
* `FarTopology.ConformalBlocks.PointedCurve.eventually_isDiscRadius`: the discs.
* `FarTopology.ConformalBlocks.PointedCurve.eventually_exists_polarFunctions`: the functions.
-/

noncomputable section

open BordismB CFT Metric Set Filter Finset
open scoped Manifold ContDiff Topology

namespace LaurentSeries

/-- A power series with nonzero constant term has a power series as inverse, with geometric
growth. -/
theorem norm_coeff_inv_le {v : LaurentSeries ℂ} {M R a : ℝ} (hR : 0 ≤ R) (ha : 0 < a)
    (hv : ∀ j < (0 : ℤ), v.coeff j = 0) (hva : a ≤ ‖v.coeff 0‖)
    (hvb : ∀ j : ℕ, ‖v.coeff (j : ℤ)‖ ≤ M * R ^ j) :
    v⁻¹ * v = 1 ∧ (∀ j < (0 : ℤ), v⁻¹.coeff j = 0) ∧
      ∀ j : ℕ, ‖v⁻¹.coeff (j : ℤ)‖ ≤ a⁻¹ * ((1 + M / a) * R) ^ j := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (hvb 0)
  have hv0 : v.coeff 0 ≠ 0 := fun h => by rw [h, norm_zero] at hva; linarith
  have hne : v ≠ 0 := fun h => hv0 (by rw [h, HahnSeries.coeff_zero])
  have hinv : v⁻¹ * v = 1 := inv_mul_cancel₀ hne
  have hord : v.order = 0 := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hv0)
    (not_lt.1 fun h => HahnSeries.coeff_order_eq_zero.not.2 hne (hv _ h))
  have hlow : ∀ j < (0 : ℤ), v⁻¹.coeff j = 0 := fun j hj => by
    have h := HahnSeries.order_mul (inv_ne_zero hne) hne
    rw [hinv, HahnSeries.order_one, hord, add_zero] at h
    exact HahnSeries.coeff_eq_zero_of_lt_order (h ▸ hj)
  refine ⟨hinv, hlow, fun j => ?_⟩
  set w : ℕ → ℂ := fun i => v⁻¹.coeff (i : ℤ)
  set x : ℝ := (1 + M / a) * R
  have hx : 0 ≤ x := by positivity
  have hsum : ∀ j : ℕ, ∑ i ∈ Finset.range (j + 1), w i * v.coeff ((j - i : ℕ) : ℤ) =
      if j = 0 then 1 else 0 := fun j => by
    have h := FarTopology.ConformalBlocks.coeff_mul_eq_sum hlow hv (j : ℤ)
    rw [hinv, HahnSeries.coeff_one] at h
    simp only [Nat.cast_eq_zero] at h
    rw [h, sub_zero]
    refine Finset.sum_bij' (fun i _ => (i : ℤ)) (fun k _ => k.toNat) (fun i hi => ?_)
      (fun k hk => ?_) (fun i _ => Int.toNat_natCast i) (fun k hk => ?_) (fun i hi => ?_)
    · rw [Finset.mem_Icc]; rw [Finset.mem_range] at hi; omega
    · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Icc] at hk; exact Int.toNat_of_nonneg hk.1
    · rw [Finset.mem_range] at hi
      simp only [w]
      rw [Nat.cast_sub (by omega : i ≤ j)]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hj := hsum j
    rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero] at hj
    have hgeom : M * ∑ i ∈ Finset.range j, x ^ i * R ^ (j - i) = a * (x ^ j - R ^ j) := by
      have h := geom_sum₂_mul x R j
      have hxR : x - R = M / a * R := by ring
      rw [← h, hxR, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [show j - i = j - 1 - i + 1 by omega, pow_succ]
      field_simp
    have hkey : ‖w j * v.coeff 0‖ ≤ x ^ j := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · rw [Finset.range_zero, Finset.sum_empty, zero_add, if_pos rfl] at hj
        rw [hj, norm_one, pow_zero]
      · rw [if_neg hpos.ne'] at hj
        rw [eq_neg_of_add_eq_zero_right hj, norm_neg]
        refine (norm_sum_le_of_le (Finset.range j)
          (n := fun i => a⁻¹ * (M * (x ^ i * R ^ (j - i)))) fun i hi => ?_).trans ?_
        · rw [norm_mul]
          refine (mul_le_mul (ih i (Finset.mem_range.1 hi)) (hvb _) (norm_nonneg _)
            (by positivity)).trans_eq ?_
          ring
        · rw [← Finset.mul_sum, ← Finset.mul_sum, hgeom, ← mul_assoc, inv_mul_cancel₀ ha.ne',
            one_mul]
          linarith [pow_nonneg hR j]
    rw [norm_mul] at hkey
    calc ‖w j‖ = a⁻¹ * (‖w j‖ * a) := by field_simp
      _ ≤ a⁻¹ * x ^ j := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hva (norm_nonneg _)).trans hkey) (by positivity)

end LaurentSeries

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ} {c : ℝ → PointedCurve S m}

/-- The fields of the constant path add to motions. -/
theorem IsMotion.add_const {t : ℝ} {V W : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y}
    {ℓ k : PointIndex S m → LaurentSeries ℂ} (hV : IsMotion c t V ℓ)
    (hW : IsMotion (fun _ => c t) 0 W k) : IsMotion c t (fun y => V y + W y) (ℓ + k) := by
  have hsplit : ∀ (z : ℝ → S.surface.carrier → ℂ) y, flowSpeed z t (fun y => V y + W y) y =
      flowSpeed z t V y + flowSpeed (fun _ => z t) 0 W y := fun z y => by
    simp only [flowSpeed, map_add, deriv_const]
    erw [zero_add, add_assoc]
    rfl
  refine ⟨fun x hx => ?_, fun i => ?_⟩
  · obtain ⟨z, hz, N, hN, hhol⟩ := hV.1 x hx
    obtain ⟨z', hz', N', hN', hhol'⟩ := hW.1 x hx
    obtain ⟨U, hU, hzs, hzh, -⟩ := id hz
    have hj : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun q : ℝ × S.surface.carrier => ((t, q.2) : ℝ × S.surface.carrier)) :=
      contMDiff_const.prodMk contMDiff_snd
    have hev := FarTopology.ConformalBlocks.PointedCurve.eventually_mdifferentiableAt_flowSpeed hz'
      hN' hhol'
      (w := fun _ => z t) (hj.continuous.continuousAt.preimage_mem_nhds (x := ((0 : ℝ), x)) hU)
      (hzs.comp hj.contMDiffOn fun q hq => hq) fun _ => hzh t
    exact ⟨z, hz, _, inter_mem hN hev, fun y hy => ((hhol y hy.1).add hy.2).congr_of_eventuallyEq
      (Eventually.of_forall fun y' => hsplit z y')⟩
  · refine ((hV.2 i).add_series (hW.2 i)).of_eventuallyEq (Eventually.of_forall fun s => ?_)
    exact (hsplit (fun τ => (c τ).coord i) _).symm

/-- **Uniform discs**: one radius serves the nearby curves, and the exteriors of their discs lie
in one compact set free of points. -/
theorem eventually_isDiscRadius (hc : IsSmoothPath c) (hpt : ∀ s, (c s).point = (c 0).point)
    (s₀ : ℝ) :
    ∃ (ρ : ℝ) (K : Set S.surface.carrier), 0 < ρ ∧ ρ ≤ 1 ∧ IsCompact K ∧
      (∀ i, (c s₀).point i ∉ K) ∧
      ∀ᶠ s in 𝓝 s₀, IsDiscRadius (c s).insertion ρ ∧ discExterior (c s).insertion ρ ⊆ K := by
  have hpt' : ∀ s i, (c s).point i = (c s₀).point i := fun s i => by rw [hpt s, hpt s₀]
  obtain ⟨U, hU, hdisj⟩ := (Set.finite_range (c s₀).point).t2_separation
  have h : ∀ i, ∀ᶠ b : ℝ × ℂ in 𝓝 (s₀, 0), b.2 ∈ ((c b.1).insertion.coord i).target ∧
      (c b.1).coordInv i b.2 ∈ U ((c s₀).point i) := fun i => by
    have hinv := hc.eventually_coordInv s₀ i
    refine (hinv.mono fun b hb => hb.1).and
      (hinv.self_of_nhds.2.continuousAt.preimage_mem_nhds ((hU _).2.mem_nhds ?_))
    show (c s₀).coordInv i 0 ∈ U ((c s₀).point i)
    rw [coordInv_zero]
    exact (hU _).1
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (eventually_all.2 h)
  set ρ := min 1 (δ / 4)
  have hρ : 0 < ρ := lt_min one_pos (by positivity)
  have h4 : ρ ≤ δ / 4 := min_le_right _ _
  -- each point has a fixed neighbourhood in the discs
  have hW : ∀ i, ∀ᶠ q : ℝ × S.surface.carrier in 𝓝 (s₀, (c s₀).point i),
      q.2 ∈ (c q.1).coordDomain i ∧ (c q.1).coord i q.2 ∈ ball (0 : ℂ) ρ := fun i => by
    obtain ⟨O, hO, hdom, hsm⟩ := hc.2 s₀ i
    refine (eventually_of_mem hO hdom).and
      ((hsm.contMDiffAt hO).continuousAt.preimage_mem_nhds ?_)
    show ball (0 : ℂ) ρ ∈ 𝓝 ((c s₀).coord i ((c s₀).point i))
    rw [show (c s₀).coord i ((c s₀).point i) = 0 from ((c s₀).insertion.2 i).2.2]
    exact ball_mem_nhds 0 hρ
  have hW' : ∀ i, ∃ W : Set S.surface.carrier, IsOpen W ∧ (c s₀).point i ∈ W ∧
      ∀ᶠ s in 𝓝 s₀, ∀ y ∈ W, y ∈ (c s).coordDomain i ∧ (c s).coord i y ∈ ball (0 : ℂ) ρ := fun i => by
    have hWi := hW i
    rw [nhds_prod_eq] at hWi
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hWi
    obtain ⟨W, hWs, hWo, hWm⟩ := _root_.mem_nhds_iff.1 hpb
    exact ⟨W, hWo, hWm, hpa.mono fun s hs y hy => hab hs (hWs hy)⟩
  choose W hWo hWm hWev using hW'
  refine ⟨ρ, (⋃ i, W i)ᶜ, hρ, min_le_left _ _, (isOpen_iUnion hWo).isClosed_compl.isCompact,
    fun i h => h (mem_iUnion.2 ⟨i, hWm i⟩), ?_⟩
  filter_upwards [ball_mem_nhds s₀ (half_pos hδ), eventually_all.2 hWev] with s hs hWs
  have hin : ∀ i, ∀ z ∈ closedBall (0 : ℂ) (2 * ρ), z ∈ ((c s).insertion.coord i).target ∧
      (c s).coordInv i z ∈ U ((c s₀).point i) := fun i z hz => hball (show (s, z) ∈ ball (s₀, (0 : ℂ)) δ by
    rw [mem_ball, Prod.dist_eq]
    refine max_lt ?_ ?_
    · linarith [mem_ball.1 hs]
    · linarith [mem_closedBall.1 hz]) i
  refine ⟨⟨hρ, fun i z hz => (hin i z hz).1, fun i j hij => ?_⟩, fun y hy hyW => ?_⟩
  · refine (hdisj (mem_range_self i) (mem_range_self j) ((c s₀).insertion.point_injective.ne hij)
      ).mono ?_ ?_ <;> exact image_subset_iff.2 fun z hz => (hin _ z hz).2
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hyW
    exact hy (mem_iUnion.2 ⟨i, _, (hWs i y hi).2, (c s).coordInv_coord (hWs i y hi).1⟩)

/-- **Functions with one pole**: their principal part at the point `i` is `ξ ^ (-k)`, their other
poles are at the further points and of bounded order, and off the discs they grow at most
geometrically in `k`, uniformly in time. -/
theorem eventually_exists_polarFunctions (hc : IsSmoothPath c)
    (hpt : ∀ s, (c s).point = (c 0).point)
    (hp : ∀ s x, ∃ k, (c s).point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    (s₀ : ℝ) (p : S.points) {ρ : ℝ} {K : Set S.surface.carrier} (hK : IsCompact K)
    (hKp : ∀ i, (c s₀).point i ∉ K) :
    ∃ (n : ℕ) (M R : ℝ), 0 ≤ M ∧ 1 ≤ R ∧ ∀ᶠ s in 𝓝 s₀, ∀ k : ℕ, 1 ≤ k →
      discExterior (c s).insertion ρ ⊆ K → ∃ g : markedFunctions (c s).insertion,
        (∀ j < (0 : ℤ), (expansionHom (c s).insertion g (Sum.inl p)).coeff j =
          if j = -(k : ℤ) then 1 else 0) ∧
        (∀ q : S.points, q ≠ p → ∀ j < (0 : ℤ),
          (expansionHom (c s).insertion g (Sum.inl q)).coeff j = 0) ∧
        (∀ i, i ≠ Sum.inl p → ∀ j < -(n : ℤ), (expansionHom (c s).insertion g i).coeff j = 0) ∧
        ∀ y ∈ discExterior (c s).insertion ρ, ‖g.1 y‖ ≤ M * R ^ k := by
  have hpt' : ∀ s i, (c s).point i = (c s₀).point i := fun s i => by rw [hpt s, hpt s₀]
  choose ζ hζ hζ0 hζd hζs using fun i => hc.exists_isCoordinateFamilyNear_coord s₀ i
  have hζpt : ∀ i, ∀ᶠ s in 𝓝 s₀, (c s₀).point i ∈ (ζ i s).source ∧
      ζ i s ((c s₀).point i) = 0 := fun i => (hζ0 i).mono fun s hs => by rwa [hpt' s i] at hs
  have hz0 : ∀ i, ∀ᶠ s in 𝓝 s₀, (0 : ℂ) ∈ (ζ i s).target := fun i => (hζpt i).mono fun s hs =>
    hs.2 ▸ (ζ i s).map_source hs.1
  let x : Fin m → S.surface.carrier := fun k => (c s₀).point (Sum.inr k)
  have hinj := (c s₀).insertion.point_injective
  have hmem : (ζ (Sum.inl p) s₀).symm 0 ∈ (range x)ᶜ := by
    rw [hζs _ _ _ (hz0 _).self_of_nhds, coordInv_zero]
    rintro ⟨k, hk⟩
    exact Sum.inr_ne_inl (hinj hk)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem ((ζ (Sum.inl p) s₀).open_target.mem_nhds (hz0 _).self_of_nhds)
      (((ζ (Sum.inl p) s₀).continuousAt_symm (hz0 _).self_of_nhds).preimage_mem_nhds
        ((finite_range x).isClosed.isOpen_compl.mem_nhds hmem)))
  obtain ⟨n, M, R, hM, hR, hev⟩ := eventually_exists_principalParts_bound
    (C := fun τ => (c τ).complexStructure) (fun y => hc.exists_isCoordinateFamilyNear s₀ y)
    (x := x) (fun k l h => Sum.inr_injective (hinj h))
    (fun y => (hp s₀ y).imp fun k hk => hk)
    (η := fun k => ζ (Sum.inr k)) (fun k => hζ _) (fun k => hζpt _)
    (p := (c s₀).point (Sum.inl p)) (fun k h => Sum.inr_ne_inl (hinj h))
    (hζ (Sum.inl p)) (hζpt _) hr (fun w hw => (hsub hw).1)
    (fun k => by rintro ⟨w, hw, hwk⟩; exact (hsub hw).2 ⟨k, hwk.symm⟩)
    hK (hKp _) (fun k => hKp _)
  refine ⟨n, M, R, hM, hR, ?_⟩
  filter_upwards [hev, eventually_all.2 hz0] with s hs ht k hk hsK
  obtain ⟨g, hg, hgη, ⟨h, hh, hgξ, -⟩, hgK⟩ := hs k
  let P := (c s).insertion
  have hzero : ∀ i, (0 : ℂ) ∈ (P.coord i).target := fun i =>
    (P.2 i).2.2 ▸ (P.coord i).map_source (P.2 i).2.1
  have hnear : ∀ i, (ζ i s).symm =ᶠ[𝓝[≠] (0 : ℂ)] (P.coord i).symm := fun i =>
    eventually_of_mem (mem_nhdsWithin_of_mem_nhds ((ζ i s).open_target.mem_nhds (ht i)))
      fun w hw => hζs i s w hw
  have hoff : ∀ y : S.surface.carrier, y ∉ range P.point →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (c s).complexStructure.Curve) g y := fun y hy =>
    hg y (fun e => hy ⟨Sum.inl p, (hpt' s _).trans e.symm⟩)
      fun j e => hy ⟨Sum.inr j, (hpt' s _).trans e⟩
  -- the expansions
  have hexp : ∀ i, ∃ d : LaurentSeries ℂ, d.IsExpansionAtZero (g ∘ (P.coord i).symm) ∧
      (i = Sum.inl p → ∀ j < (0 : ℤ), d.coeff j = if j = -(k : ℤ) then 1 else 0) ∧
      (∀ q : S.points, q ≠ p → i = Sum.inl q → ∀ j < (0 : ℤ), d.coeff j = 0) ∧
      (i ≠ Sum.inl p → ∀ j < -(n : ℤ), d.coeff j = 0) := by
    intro i
    rcases i with q | l
    · rcases eq_or_ne q p with rfl | hqp
      · obtain ⟨d, hd, hd0⟩ := LaurentSeries.exists_isExpansionAtZero_of_analyticAt
          ((hh.differentiableOn.analyticOnNhd isOpen_ball) 0 (mem_ball_self hr))
        refine ⟨HahnSeries.single (-(k : ℤ)) (1 : ℂ) + d,
          ((LaurentSeries.isExpansionAtZero_monomial (-(k : ℤ)) (1 : ℂ)).add_series
            hd).of_eventuallyEq ?_, fun _ j hj => ?_, fun q' hq' e => absurd
              (Sum.inl_injective e).symm hq', fun h => absurd rfl h⟩
        · filter_upwards [hnear (Sum.inl q), self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) hr)] with w hw (hw0 : w ≠ 0) hwr
          show _ = g ((P.coord (Sum.inl q)).symm w)
          rw [← hw, hgξ w hwr hw0]
          simp [zpow_neg]
        · rw [HahnSeries.coeff_add, hd0 j hj, add_zero, HahnSeries.coeff_single]
          split_ifs <;> rfl
      · have hne : ∀ i, i ≠ Sum.inl q → ∀ᶠ y in 𝓝 (P.point (Sum.inl q)), P.point i ≠ y :=
          fun i hi => (isOpen_ne.eventually_mem (P.point_injective.ne hi.symm)).mono
            fun y hy => Ne.symm hy
        have h0 : (0 : ℂ) ∈ (P.coord (Sum.inl q)).target := hzero _
        have hg' : ∀ᶠ w in 𝓝 (0 : ℂ),
            MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (c s).complexStructure.Curve) g
              ((P.coord (Sum.inl q)).symm w) := by
          refine ((P.coord (Sum.inl q)).continuousAt_symm h0).eventually ?_
          rw [coord_symm_zero P]
          filter_upwards [hne (Sum.inl p) (Sum.inl_injective.ne hqp.symm),
            eventually_all.2 fun l : Fin m => hne (Sum.inr l) Sum.inr_ne_inl] with y hy hyl
          exact hg y (fun e => hy ((hpt' s _).trans e.symm))
            fun j e => hyl j ((hpt' s _).trans e)
        have han : AnalyticAt ℂ (g ∘ (P.coord (Sum.inl q)).symm) 0 := by
          rw [Complex.analyticAt_iff_eventually_differentiableAt]
          filter_upwards [hg', (P.coord (Sum.inl q)).open_target.mem_nhds h0] with w hw hwt
          exact mdifferentiableAt_iff_differentiableAt.1 <| hw.comp w
            (((contMDiffOn_symm_of_mem_maximalAtlas (P.2 (Sum.inl q)).1).mdifferentiableOn (by simp) w
              hwt).mdifferentiableAt ((P.coord (Sum.inl q)).open_target.mem_nhds hwt))
        obtain ⟨d, hd, hd0⟩ := LaurentSeries.exists_isExpansionAtZero_of_analyticAt han
        exact ⟨d, hd, fun e => absurd (Sum.inl_injective e) hqp,
          fun _ _ _ => hd0, fun _ j hj => hd0 j (by omega)⟩
    · obtain ⟨f, hf, hgf⟩ := hgη l
      obtain ⟨d, hd, hd0⟩ := LaurentSeries.exists_isExpansionAtZero_of_analyticAt hf
      refine ⟨HahnSeries.single (-(n : ℤ)) (1 : ℂ) * d,
        ((LaurentSeries.isExpansionAtZero_monomial (-(n : ℤ)) (1 : ℂ)).mul_series
          hd).of_eventuallyEq ?_, fun e => absurd e Sum.inr_ne_inl,
        fun _ _ e => absurd e Sum.inr_ne_inl, fun _ j hj => ?_⟩
      · filter_upwards [hnear (Sum.inr l), hgf] with w hw hgw
        show _ = g ((P.coord (Sum.inr l)).symm w)
        rw [← hw, show g ((ζ (Sum.inr l) s).symm w) = _ from hgw]
        simp [zpow_neg]
      · rw [HahnSeries.coeff_single_mul, one_mul]
        exact hd0 _ (by omega)
  choose d hd hdp hdq hdn using hexp
  let gm : markedFunctions P := ⟨g, hoff, fun i => ⟨d i, hd i⟩⟩
  have he : ∀ i, expansionHom P gm i = d i := fun i =>
    (isExpansionAtZero_expansionHom P gm i).eq_series (hd i)
  refine ⟨gm, fun j hj => by rw [he]; exact hdp _ rfl j hj,
    fun q hq j hj => by rw [he]; exact hdq _ q hq rfl j hj,
    fun i hi j hj => by rw [he]; exact hdn i hi j hj, fun y hy => hgK y (hsK hy)⟩

end FarTopology.ConformalBlocks.PointedCurve

end
