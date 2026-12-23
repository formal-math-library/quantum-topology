/-
Plumbed curves exist for every parameter below the square of the radius.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Existence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Stretch
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Unique
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.PlumbedFunctions

/-!
# Plumbed curves for every parameter

An adapted curve with a further point on each component and disjoint discs of radius `δ` about the
two points is plumbed with every parameter `t < δ ^ 2`.  For small parameters such curves are known;
stretching their band gives the others.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsPlumbed.exists_bandCoord`: the coordinate on the band
  over the discs of a given radius.
* `FarTopology.ConformalBlocks.PointedCurve.exists_isPlumbed`: the curves.
-/

open BordismB BordismB.MarkedSurface Set Filter Metric Manifold
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

/-- An open annulus about zero is connected. -/
theorem isPreconnected_setOf_norm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsPreconnected {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
  have h : IsPreconnected {u : ℂ | Real.log a < u.re ∧ u.re < Real.log b} :=
    ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPreconnected
  convert h.image _ Complex.continuous_exp.continuousOn using 1
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    have h0 : 0 < ‖z‖ := ha.trans h1
    exact ⟨Complex.log z, ⟨by rw [Complex.log_re]; exact Real.log_lt_log ha h1,
      by rw [Complex.log_re]; exact Real.log_lt_log h0 h2⟩, Complex.exp_log (norm_pos_iff.1 h0)⟩
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    show a < ‖Complex.exp u‖ ∧ ‖Complex.exp u‖ < b
    rw [Complex.norm_exp]
    exact ⟨(Real.log_lt_iff_lt_exp ha).1 h1, (Real.lt_log_iff_exp_lt hb).1 h2⟩

namespace PointedCurve

variable {S S' : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q g S'} {c : PointedCurve S m} {t r δ : ℝ} {c' : PointedCurve S' m}

/-- **The coordinate on the band over the discs of a given radius** of a plumbed curve, when the
collapse is holomorphic outside smaller discs. -/
theorem IsPlumbed.exists_bandCoord (hpl : IsPlumbed G c t c') (hδ : c.IsPlumbingRadius p q δ)
    (hr : 0 < r) (hrδ : r < δ)
    (hhol : ∀ y, G.collapse y ∉ c.coordPreimage (Sum.inl p) (closedBall 0 r) ∪
        c.coordPreimage (Sum.inl q) (closedBall 0 r) →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c'.complexStructure.Curve)
        (M' := c.complexStructure.Curve) G.collapse y) :
    ∃ w : S'.surface.carrier → ℂ,
      (let band := G.collapse ⁻¹' (c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
        c.coordPreimage (Sum.inl q) (ball 0 δ))
      BijOn w band {z | t / δ < ‖z‖ ∧ ‖z‖ < δ} ∧ c'.complexStructure.IsHolomorphicOn w band) ∧
      (∀ y, G.collapse y ∈ c.coordPreimage (Sum.inl p) (ball 0 δ \ closedBall 0 r) →
        w y = c.coord (Sum.inl p) (G.collapse y)) ∧
      (∀ y, G.collapse y ∈ c.coordPreimage (Sum.inl q) (ball 0 δ \ closedBall 0 r) →
        w y = t / c.coord (Sum.inl q) (G.collapse y)) ∧
      (∀ y ∉ range G.seam,
        (G.collapse y ∈ c.coordPreimage (Sum.inl p) (ball 0 δ) →
          w y * conj (c.coord (Sum.inl p) (G.collapse y)) ∈ Complex.slitPlane) ∧
        (G.collapse y ∈ c.coordPreimage (Sum.inl q) (ball 0 δ) →
          w y * c.coord (Sum.inl q) (G.collapse y) ∈ Complex.slitPlane)) ∧
      (∀ (v : TangentSpace (𝓡 2) (p : S.surface.carrier)) (hv : v ≠ 0),
        w (G.seam (rayOfNeZero ℝ v hv)) *
          conj (coordinateDifferential (c.coord (Sum.inl p)) p v) ∈ Complex.slitPlane) := by
  obtain ⟨ht, δ₂, ρ, hrad₂, hρ0, hρ₂, -, hdata⟩ := hpl.exists_data
  obtain ⟨R, hδR, hδ₂R, hradR⟩ : ∃ R, δ ≤ R ∧ δ₂ ≤ R ∧ c.IsPlumbingRadius p q R :=
    (le_total δ δ₂).elim (fun h => ⟨δ₂, h, le_rfl, hrad₂⟩) fun h => ⟨δ, le_rfl, h, hδ⟩
  have hρR : ρ < R := hρ₂.trans_le hδ₂R
  have hrR : r < R := hrδ.trans_le hδR
  obtain ⟨w, -, ⟨hbij, hw⟩, hcp, hcq, hslit, hseam⟩ := hdata R ρ hδ₂R le_rfl hρR hradR
  have hR : 0 < R := hradR.1
  have hδ0 : 0 < δ := hδ.1
  have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hbc : ball (0 : ℂ) R ⊆ closedBall 0 R := ball_subset_closedBall
  have hcc : closedBall (0 : ℂ) r ⊆ closedBall 0 R := closedBall_subset_closedBall hrR.le
  have hdr : ball (0 : ℂ) R \ closedBall 0 r ⊆ closedBall 0 R := sdiff_subset.trans hbc
  obtain ⟨κ, hκ, hκs, hκt, -, hκsymm⟩ := hradR.exists_collapseChart hr.le hrR.le hhol
  -- the formulas on the collars hold down to the radius `r`
  have key : ∀ (i : PointIndex S m) (T : ℂ → ℂ), closedBall 0 R ⊆ (c.insertion.coord i).target →
      DifferentiableOn ℂ T {z | r < ‖z‖ ∧ ‖z‖ < R} →
      (∀ x ∈ c.coordPreimage i (ball 0 R \ closedBall 0 r),
        x ∉ c.coordPreimage (Sum.inl p) (closedBall 0 r) ∪
          c.coordPreimage (Sum.inl q) (closedBall 0 r) ∧
        x ∈ c.coordPreimage (Sum.inl p) (ball 0 R) ∪ c.coordPreimage (Sum.inl q) (ball 0 R)) →
      (∀ y, G.collapse y ∈ c.coordPreimage i (ball 0 R \ closedBall 0 ρ) →
        w y = T (c.coord i (G.collapse y))) →
      ∀ y, G.collapse y ∈ c.coordPreimage i (ball 0 R \ closedBall 0 r) →
        w y = T (c.coord i (G.collapse y)) := by
    intro i T hi hT hmem hcol y hy
    have hopen : ∀ a : ℝ, IsOpen {z : ℂ | a < ‖z‖ ∧ ‖z‖ < R} := fun a =>
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    let F : ℂ → ℂ := fun z => w (κ.symm (c.coordInv i z))
    have hspec : ∀ z : ℂ, r < ‖z‖ ∧ ‖z‖ < R →
        c.coordInv i z ∈ c.coordPreimage i (ball 0 R \ closedBall 0 r) ∧
          c.coord i (c.coordInv i z) = z := fun z hz => by
      have hT := hi (mem_closedBall_zero_iff.2 hz.2.le)
      have h : c.coord i (c.coordInv i z) = z := (c.insertion.coord i).right_inv hT
      refine ⟨⟨(c.insertion.coord i).map_target hT, ?_⟩, h⟩
      rw [mem_preimage, h]
      exact ⟨mem_ball_zero_iff.2 hz.2, fun h' => (mem_closedBall_zero_iff.1 h').not_gt hz.1⟩
    have hcolκ : ∀ z : ℂ, r < ‖z‖ ∧ ‖z‖ < R → c.coordInv i z ∈ κ.target ∧
        G.collapse (κ.symm (c.coordInv i z)) = c.coordInv i z := fun z hz => by
      have hx : c.coordInv i z ∈ κ.target := by rw [hκt]; exact (hmem _ (hspec z hz).1).1
      exact ⟨hx, by rw [← hκ]; exact κ.right_inv hx⟩
    have hFd : DifferentiableOn ℂ F {z | r < ‖z‖ ∧ ‖z‖ < R} := fun z hz => by
      obtain ⟨hx, hxy⟩ := hcolκ z hz
      have hinv : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M' := c.complexStructure.Curve) (c.coordInv i) z :=
        ((contMDiffOn_symm_of_mem_maximalAtlas (c.insertion.2 i).1).contMDiffAt
          ((c.insertion.coord i).open_target.mem_nhds
            (hi (mem_closedBall_zero_iff.2 hz.2.le)))).mdifferentiableAt (by simp)
      exact (mdifferentiableAt_iff_differentiableAt.1
        (MDifferentiableAt.comp (M := ℂ) (M' := c'.complexStructure.Curve) (M'' := ℂ) z
          (hw _ (show G.collapse _ ∈ _ from hxy.symm ▸ (hmem _ (hspec z hz).1).2))
          (MDifferentiableAt.comp (M := ℂ) (M' := c.complexStructure.Curve)
            (M'' := c'.complexStructure.Curve) z
            ((hκsymm _ hx).mdifferentiableAt (κ.open_target.mem_nhds hx)) hinv)))
        |>.differentiableWithinAt
    obtain ⟨s, hs1, hs2⟩ := exists_between (max_lt hrR hρR)
    have hs0 : ‖(s : ℂ)‖ = s := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hr.le.trans ((le_max_left _ _).trans hs1.le))]
    have hev : F =ᶠ[𝓝 (s : ℂ)] T := by
      filter_upwards [(hopen (max r ρ)).mem_nhds
        (show max r ρ < ‖(s : ℂ)‖ ∧ ‖(s : ℂ)‖ < R by rw [hs0]; exact ⟨hs1, hs2⟩)] with z hz
      have hz' : r < ‖z‖ ∧ ‖z‖ < R := ⟨(le_max_left _ _).trans_lt hz.1, hz.2⟩
      obtain ⟨h1, h2⟩ := hspec z hz'
      have h3 := (hcolκ z hz').2
      have h4 := hcol (κ.symm (c.coordInv i z)) (by
        rw [h3]
        refine ⟨h1.1, ?_⟩
        rw [mem_preimage, h2]
        exact ⟨mem_ball_zero_iff.2 hz.2, fun h' =>
          (mem_closedBall_zero_iff.1 h').not_gt ((le_max_right _ _).trans_lt hz.1)⟩)
      rwa [h3, h2] at h4
    have heq := (hFd.analyticOnNhd (hopen r)).eqOn_of_preconnected_of_eventuallyEq
      (hT.analyticOnNhd (hopen r)) (isPreconnected_setOf_norm hr hR)
      (show r < ‖(s : ℂ)‖ ∧ ‖(s : ℂ)‖ < R by
        rw [hs0]; exact ⟨(le_max_left _ _).trans_lt hs1, hs2⟩) hev
    have h := heq (show r < ‖c.coord i (G.collapse y)‖ ∧ ‖c.coord i (G.collapse y)‖ < R from
      ⟨not_le.1 fun h => hy.2.2 (mem_closedBall_zero_iff.2 h), mem_ball_zero_iff.1 hy.2.1⟩)
    have hyκ : y ∈ κ.source := by rw [hκs]; exact (hmem _ hy).1
    rw [← h]
    show w y = w (κ.symm (c.coordInv i (c.coord i (G.collapse y))))
    rw [c.coordInv_coord hy.1, ← hκ]
    exact congrArg w (κ.left_inv hyκ).symm
  have hp' := key (Sum.inl p) (fun z => z) hradR.2.1 differentiableOn_id
    (fun x hx => ⟨fun h => h.elim (fun h => hx.2.2 h.2) (hradR.notMem_right hdr hcc hx),
      Or.inl ⟨hx.1, hx.2.1⟩⟩) hcp
  have hq' := key (Sum.inl q) (fun z => t / z) hradR.2.2.1
    (fun z hz => ((differentiableAt_const _).div differentiableAt_id
      (norm_pos_iff.1 (hr.trans hz.1))).differentiableWithinAt)
    (fun x hx => ⟨fun h => h.elim (fun h => hradR.notMem_right hcc hdr h hx) fun h => hx.2.2 h.2,
      Or.inr ⟨hx.1, hx.2.1⟩⟩) hcq
  have hsub : ball (0 : ℂ) δ ⊆ ball 0 R := ball_subset_ball hδR
  have hband : ∀ y, G.collapse y ∈ c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
      c.coordPreimage (Sum.inl q) (ball 0 δ) → G.collapse y ∈ c.coordPreimage (Sum.inl p)
        (ball 0 R) ∪ c.coordPreimage (Sum.inl q) (ball 0 R) := fun y hy =>
    hy.imp (fun h => ⟨h.1, hsub h.2⟩) fun h => ⟨h.1, hsub h.2⟩
  have hmemp : ∀ y, G.collapse y ∈ c.coordDomain (Sum.inl p) →
      δ ≤ ‖c.coord (Sum.inl p) (G.collapse y)‖ → ‖c.coord (Sum.inl p) (G.collapse y)‖ < R →
      G.collapse y ∈ c.coordPreimage (Sum.inl p) (ball 0 R \ closedBall 0 r) := fun y h1 h2 h3 =>
    ⟨h1, mem_ball_zero_iff.2 h3, fun h => (mem_closedBall_zero_iff.1 h).not_gt (hrδ.trans_le h2)⟩
  have hmemq : ∀ y, G.collapse y ∈ c.coordDomain (Sum.inl q) →
      δ ≤ ‖c.coord (Sum.inl q) (G.collapse y)‖ → ‖c.coord (Sum.inl q) (G.collapse y)‖ < R →
      G.collapse y ∈ c.coordPreimage (Sum.inl q) (ball 0 R \ closedBall 0 r) := fun y h1 h2 h3 =>
    ⟨h1, mem_ball_zero_iff.2 h3, fun h => (mem_closedBall_zero_iff.1 h).not_gt (hrδ.trans_le h2)⟩
  refine ⟨w, ⟨⟨fun y hy => ?_, hbij.injOn.mono hband, fun z hz => ?_⟩, fun y hy =>
      hw y (hband y hy)⟩, fun y hy => hp' y ⟨hy.1, hsub hy.2.1, hy.2.2⟩,
    fun y hy => hq' y ⟨hy.1, hsub hy.2.1, hy.2.2⟩, fun y hy => ⟨fun h => (hslit y hy).1
      ⟨h.1, hsub h.2⟩, fun h => (hslit y hy).2 ⟨h.1, hsub h.2⟩⟩, hseam⟩
  · obtain ⟨h1, h2⟩ := hbij.mapsTo (hband y hy)
    have h0 : 0 < ‖w y‖ := (div_pos ht hR).trans h1
    constructor <;> by_contra hn
    · have hn' : ‖(t : ℂ) / w y‖ = t / ‖w y‖ := by rw [norm_div, hnt]
      have h3 : δ ≤ ‖(t : ℂ) / w y‖ := by
        rw [hn', le_div_iff₀ h0]
        have := (le_div_iff₀ hδ0).1 (not_lt.1 hn)
        linarith
      have h4 : ‖(t : ℂ) / w y‖ < R := by
        rw [hn', div_lt_iff₀ h0]
        have := (div_lt_iff₀ hR).1 h1
        linarith
      obtain ⟨y', -, hy', he⟩ := hradR.exists_collapse_right G
        (div_ne_zero htne (norm_pos_iff.1 h0)) h4.le
      have h5 := hmemq y' hy' (he ▸ h3) (he ▸ h4)
      have h6 := hq' y' h5
      rw [he, div_div_cancel₀ htne] at h6
      have h7 := hbij.injOn (Or.inr ⟨h5.1, h5.2.1⟩) (hband y hy) h6
      subst h7
      rcases hy with hy | hy
      · exact hradR.notMem_right (hsub.trans hbc) hdr hy h5
      · exact (mem_ball_zero_iff.1 hy.2).not_ge (he ▸ h3)
    · have h3 := not_lt.1 hn
      obtain ⟨y', -, hy', he⟩ := hradR.exists_collapse_left G (norm_pos_iff.1 h0) h2.le
      have h5 := hmemp y' hy' (he ▸ h3) (he ▸ h2)
      have h7 := hbij.injOn (Or.inl ⟨h5.1, h5.2.1⟩) (hband y hy) ((hp' y' h5).trans he)
      subst h7
      rcases hy with hy | hy
      · exact (mem_ball_zero_iff.1 hy.2).not_ge (he ▸ h3)
      · exact hradR.notMem_right hdr (hsub.trans hbc) h5 hy
  · obtain ⟨y, hy, rfl⟩ := hbij.surjOn (show t / R < ‖z‖ ∧ ‖z‖ < R from
      ⟨(div_le_div_of_nonneg_left ht.le hδ0 hδR).trans_lt hz.1, hz.2.trans_le hδR⟩)
    refine ⟨y, hy.imp (fun h => ⟨h.1, mem_ball_zero_iff.2 ?_⟩)
      fun h => ⟨h.1, mem_ball_zero_iff.2 ?_⟩, rfl⟩ <;> by_contra hn
    · have h1 := hp' y (hmemp y h.1 (not_lt.1 hn) (mem_ball_zero_iff.1 h.2))
      exact hn (h1 ▸ hz.2)
    · have h1 := hq' y (hmemq y h.1 (not_lt.1 hn) (mem_ball_zero_iff.1 h.2))
      refine hz.1.not_ge ?_
      rw [h1, norm_div, hnt]
      exact div_le_div_of_nonneg_left ht.le hδ0 (not_lt.1 hn)

/-- **Plumbed curves exist for every parameter** below the square of a radius of disjoint discs. -/
theorem exists_isPlumbed (G : S.Glueing p q g S') (hc : c.IsAdapted g)
    (hp : ∀ x, ∃ k, c.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    (hδ : c.IsPlumbingRadius p q δ) (ht : 0 < t) (htδ : t < δ ^ 2) :
    ∃ c' : PointedCurve S' m, IsPlumbed G c t c' := by
  classical
  have hδ0 : 0 < δ := hδ.1
  obtain ⟨ρ, hρ1, hρδ⟩ := exists_between ((Real.sqrt_lt' hδ0).2 htδ)
  have hρ0 : 0 < ρ := (Real.sqrt_pos.2 ht).trans hρ1
  have htρ : t < ρ ^ 2 := (Real.sqrt_lt' hρ0).1 hρ1
  -- a curve with a small parameter
  obtain ⟨t₀, ⟨c₀, h₀, hhol₀⟩, ht₀⟩ := ((eventually_exists_isPlumbed_outside G c hc hp
    (((c.insertion.coord (Sum.inl p)).isOpen_inter_preimage isOpen_ball).union
      ((c.insertion.coord (Sum.inl q)).isOpen_inter_preimage isOpen_ball))
    (Or.inl (c.marked_mem_coordPreimage p (mem_ball_self hρ0)))
    (Or.inr (c.marked_mem_coordPreimage q (mem_ball_self hρ0)))).and
      (Ioo_mem_nhdsGT (pow_pos hρ0 2))).exists
  have hhol : ∀ y, G.collapse y ∉ c.coordPreimage (Sum.inl p) (closedBall 0 ρ) ∪
      c.coordPreimage (Sum.inl q) (closedBall 0 ρ) → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (M := c₀.complexStructure.Curve) (M' := c.complexStructure.Curve) G.collapse y :=
    fun y hy => hhol₀ y fun h => hy (h.imp (fun h => ⟨h.1, ball_subset_closedBall h.2⟩)
      fun h => ⟨h.1, ball_subset_closedBall h.2⟩)
  obtain ⟨w, ⟨hbij, hw⟩, hcp, hcq, hslit, hseam⟩ := h₀.exists_bandCoord hδ hρ0 hρδ hhol
  obtain ⟨F, hFs, hFk, hFid, hFt, hFb⟩ := exists_annulusStretch h₀.1 ht hρ0 ht₀.2 htρ
  set C₀ := c₀.complexStructure
  set B := G.collapse ⁻¹' (c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
    c.coordPreimage (Sum.inl q) (ball 0 δ)) with hB
  have hBo : IsOpen B := isOpen_band G c hδ0
  have : Nonempty S'.surface.carrier := by
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
    exact ⟨G.seam (rayOfNeZero ℝ v hv)⟩
  obtain ⟨e, hes, het, hew, hesm, -, -⟩ := exists_bandChart C₀ hBo hbij hw
  obtain ⟨κ, hκ, hκs, -, -, -⟩ := hδ.exists_collapseChart hρ0.le hρδ.le hhol
  set D := c.coordPreimage (Sum.inl p) (closedBall 0 ρ) ∪
    c.coordPreimage (Sum.inl q) (closedBall 0 ρ) with hD
  have hEo : IsOpen (G.collapse ⁻¹' Dᶜ) := hκs ▸ κ.open_source
  have hoff : G.collapse ⁻¹' Dᶜ ⊆ (range G.seam)ᶜ := fun y hy hs => hy (Or.inl (by
    rw [(G.mem_range_seam_iff y).1 hs]
    exact c.marked_mem_coordPreimage p (mem_closedBall_self hρ0.le)))
  have hnt₀ : ‖(t₀ : ℂ)‖ = t₀ := by rw [Complex.norm_real, Real.norm_of_nonneg h₀.1.le]
  have ht₀ne : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h₀.1.ne'
  -- the coordinate on the band of that curve as a chart
  have hew' : ∀ y ∈ B, (e : S'.surface.carrier → ℂ) =ᶠ[𝓝 y] w := fun y hy =>
    eventually_of_mem (hBo.mem_nhds hy) hew
  have hehol : C₀.IsHolomorphicOn e B := fun y hy => (hw y hy).congr_of_eventuallyEq (hew' y hy)
  have heA : (e : OpenPartialHomeomorph C₀.Curve ℂ) ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C₀.Curve :=
    C₀.mem_maximalAtlas_of_isHolomorphicOn (by rw [hes]; exact hehol)
  have hesm' : ∀ y ∈ B, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ e y := fun y hy =>
    hesm.contMDiffAt (hBo.mem_nhds hy)
  have heb : BijOn e B {z | t₀ / δ < ‖z‖ ∧ ‖z‖ < δ} := hbij.congr fun y hy => (hew y hy).symm
  have he0 : ∀ y ∈ B, e y ≠ 0 := fun y hy h0 => by
    have h := (heb.mapsTo hy).1
    rw [h0, norm_zero] at h
    exact (div_pos h₀.1 hδ0).not_gt h
  have hep : ∀ y, G.collapse y ∈ c.coordPreimage (Sum.inl p) (ball 0 δ \ closedBall 0 ρ) →
      e y = c.coord (Sum.inl p) (G.collapse y) ∧ ρ < ‖e y‖ := fun y hy => by
    rw [hew y (Or.inl ⟨hy.1, hy.2.1⟩), hcp y hy]
    exact ⟨rfl, not_le.1 fun h => hy.2.2 (mem_closedBall_zero_iff.2 h)⟩
  have heq : ∀ y, G.collapse y ∈ c.coordPreimage (Sum.inl q) (ball 0 δ \ closedBall 0 ρ) →
      e y = t₀ / c.coord (Sum.inl q) (G.collapse y) ∧ ‖e y‖ < t₀ / ρ := fun y hy => by
    rw [hew y (Or.inr ⟨hy.1, hy.2.1⟩), hcq y hy, norm_div, hnt₀]
    exact ⟨rfl, div_lt_div_of_pos_left h₀.1 hρ0
      (not_le.1 fun h => hy.2.2 (mem_closedBall_zero_iff.2 h))⟩
  have hcollar : ∀ y ∈ B, G.collapse y ∉ D →
      G.collapse y ∈ c.coordPreimage (Sum.inl p) (ball 0 δ \ closedBall 0 ρ) ∨
        G.collapse y ∈ c.coordPreimage (Sum.inl q) (ball 0 δ \ closedBall 0 ρ) := fun y hy hy' =>
    hy.imp (fun h => ⟨h.1, h.2, fun h' => hy' (Or.inl ⟨h.1, h'⟩)⟩)
      fun h => ⟨h.1, h.2, fun h' => hy' (Or.inr ⟨h.1, h'⟩)⟩
  -- the stretched coordinate is a multiple of it on the collars
  have hmul : ∀ y ∈ B, G.collapse y ∉ D → ∃ b : ℂ, b ≠ 0 ∧ ∀ v,
      coordinateDifferential (F ∘ e) y v = b * coordinateDifferential (e : _ → ℂ) y v := by
    intro y hy hy'
    have hec := (hesm' y hy).continuousAt.norm
    rcases hcollar y hy hy' with h | h
    · refine ⟨1, one_ne_zero, fun v => ?_⟩
      have hev : F ∘ e =ᶠ[𝓝 y] (e : S'.surface.carrier → ℂ) :=
        (continuousAt_const.eventually_lt hec (hep y h).2).mono fun y' h' => hFid _ h'.le
      rw [coordinateDifferential, hev.mfderiv_eq, one_mul]
      rfl
    · refine ⟨t / t₀, div_ne_zero (Complex.ofReal_ne_zero.2 ht.ne') ht₀ne, fun v => ?_⟩
      have hev : F ∘ e =ᶠ[𝓝 y] (fun z : ℂ => t / t₀ * z) ∘ e := by
        filter_upwards [hec.eventually_lt continuousAt_const (heq y h).2, hBo.mem_nhds hy]
          with y' h1 h2 using hFt _ (he0 y' h2) h1.le
      have hd : HasDerivAt (fun z : ℂ => t / t₀ * z) (t / t₀ : ℂ) (e y) := by
        simpa using (hasDerivAt_id (e y)).const_mul (t / t₀ : ℂ)
      rw [coordinateDifferential, hev.mfderiv_eq]
      exact DFunLike.congr_fun ((hd.complexToReal_fderiv.hasMFDerivAt).comp
        (f := (e : S'.surface.carrier → ℂ)) y
        ((hesm' y hy).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v
  -- the new complex structure
  let χ : S'.surface.carrier → OpenPartialHomeomorph S'.surface.carrier ℂ :=
    fun y => chartAt ℂ (M := C₀.Curve) y
  have hχ : ∀ y, χ y ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C₀.Curve := fun y =>
    IsManifold.chart_mem_maximalAtlas (M := C₀.Curve) y
  have hχd : ∀ x y : S'.surface.carrier, y ∈ (χ x).source →
      MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (χ x) y := fun x y hy =>
    ((C₀.contMDiffOn_chart _ (chart_mem_atlas ℂ (M := C₀.Curve) x)).contMDiffAt
      ((χ x).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hχh : ∀ x y : S'.surface.carrier, y ∈ (χ x).source →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C₀.Curve) (χ x : S'.surface.carrier → ℂ) y :=
    fun x y hy => mdifferentiableAt_atlas (chart_mem_atlas ℂ (M := C₀.Curve) x) hy
  let U : Option S'.surface.carrier → Set S'.surface.carrier := fun o =>
    o.elim B fun x => G.collapse ⁻¹' Dᶜ ∩ (χ x).source
  let f : Option S'.surface.carrier → S'.surface.carrier → ℂ := fun o =>
    o.elim (F ∘ e) fun x => χ x
  obtain ⟨J, hJ⟩ : ∃ J : ComplexStructure S'.surface, ∀ o, J.IsHolomorphicOn (f o) (U o) := by
    refine ComplexStructure.exists_of_coordinates U f (fun o => ?_) (fun y => ?_) (fun o y hy => ?_)
      (fun o y hy => ?_) fun o o' y hy hy' => ?_
    · cases o
      · exact hBo
      · exact hEo.inter (χ _).open_source
    · by_cases hy : G.collapse y ∈ D
      · exact ⟨none, hy.imp (fun h => ⟨h.1, closedBall_subset_ball hρδ h.2⟩)
          fun h => ⟨h.1, closedBall_subset_ball hρδ h.2⟩⟩
      · exact ⟨some y, hy, mem_chart_source ℂ (M := C₀.Curve) y⟩
    · cases o with
      | none => exact ((hFs _ (he0 y hy)).1.contMDiffAt.comp y (hesm' y hy)).contMDiffWithinAt
      | some x => exact ((C₀.contMDiffOn_chart _ (chart_mem_atlas ℂ (M := C₀.Curve) x)).contMDiffAt
          ((χ x).open_source.mem_nhds hy.2)).contMDiffWithinAt
    · cases o with
      | none =>
        obtain ⟨T, hT, hdet⟩ := (hFs _ (he0 y hy)).2
        exact (preservesAt_plane_of_det_pos hT hdet).comp
          (C₀.preservesAt_of_mem_maximalAtlas heA (show y ∈ e.source from hes.symm ▸ hy)
            ((hesm' y hy).mdifferentiableAt (by simp)))
          hT.differentiableAt.mdifferentiableAt ((hesm' y hy).mdifferentiableAt (by simp))
      | some x => exact C₀.preservesAt_chart _ (chart_mem_atlas ℂ (M := C₀.Curve) x) _ hy.2
    · cases o with
      | none =>
        cases o' with
        | none => exact ⟨1, fun v => (one_mul _).symm⟩
        | some x =>
          obtain ⟨b, hb, hbv⟩ := hmul y hy hy'.1
          obtain ⟨k, hk⟩ := C₀.exists_eq_mul_of_mdifferentiableAt heA
            (show y ∈ e.source from hes.symm ▸ hy) ((hesm' y hy).mdifferentiableAt (by simp))
            (hχh x y hy'.2)
          refine ⟨k / b, fun v => ?_⟩
          show _ = k / b * coordinateDifferential (F ∘ e) y v
          rw [hbv, ← mul_assoc, div_mul_cancel₀ _ hb]
          exact hk v
      | some x =>
        cases o' with
        | none =>
          obtain ⟨b, -, hbv⟩ := hmul y hy' hy.1
          obtain ⟨k, hk⟩ := C₀.exists_eq_mul_of_mdifferentiableAt (hχ x) hy.2 (hχd x y hy.2)
            (hehol y hy')
          refine ⟨b * k, fun v => ?_⟩
          show coordinateDifferential (F ∘ e) y v = _
          rw [hbv, hk, mul_assoc]
          rfl
        | some x' =>
          exact C₀.exists_eq_mul_of_mdifferentiableAt (hχ x) hy.2 (hχd x y hy.2) (hχh x' y hy'.2)
  have hcol : ∀ y ∈ G.collapse ⁻¹' Dᶜ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := J.Curve)
      (M' := c.complexStructure.Curve) G.collapse y := fun y hy => by
    have hy' : y ∈ (χ y).source := mem_chart_source ℂ (M := C₀.Curve) y
    exact MDifferentiableAt.comp (M := J.Curve) (M' := C₀.Curve)
      (M'' := c.complexStructure.Curve) (f := id) y (hhol y hy)
      (mdifferentiableAt_id_of_common (hJ (some y) y ⟨hy, hy'⟩) (hχh y y hy')
        (bijective_coordinateDifferential_of_preservesAt
          (C₀.preservesAt_chart _ (chart_mem_atlas ℂ (M := C₀.Curve) y) _ hy')))
  have hpts : ∀ i, i ≠ Sum.inl p → i ≠ Sum.inl q →
      ∃ y ∈ G.collapse ⁻¹' Dᶜ, G.collapse y = c.point i := by
    intro i hip hiq
    have hi : c.point i ∉ D := fun h => hδ.2.2.2.2 i hip hiq
      (h.imp (fun h => ⟨h.1, closedBall_subset_closedBall hρδ.le h.2⟩)
        fun h => ⟨h.1, closedBall_subset_closedBall hρδ.le h.2⟩)
    obtain ⟨y, -, hy⟩ := G.bijOn_collapse.surjOn (a := c.point i) (by
      rintro (h | h) <;> refine hi (h ▸ ?_)
      · exact Or.inl (c.marked_mem_coordPreimage p (mem_closedBall_self hρ0.le))
      · exact Or.inr (c.marked_mem_coordPreimage q (mem_closedBall_self hρ0.le)))
    exact ⟨y, by rw [mem_preimage, hy]; exact hi, hy⟩
  obtain ⟨c', rfl, hc'⟩ := exists_of_collapse G c J hEo hoff hcol hpts hp
  have hpos : ∀ {k : ℝ} {z : ℂ}, 0 < k → z ∈ Complex.slitPlane → (k : ℂ) * z ∈ Complex.slitPlane :=
    fun {k z} hk hz => by
      rw [Complex.mem_slitPlane_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      exact (Complex.mem_slitPlane_iff.1 hz).imp (mul_pos hk) (mul_ne_zero hk.ne')
  have hslit' : ∀ y ∈ B, ∀ z : ℂ, w y * z ∈ Complex.slitPlane →
      (F ∘ e) y * z ∈ Complex.slitPlane := fun y hy z hz => by
    obtain ⟨k, hk, hkz⟩ := hFk _ (he0 y hy)
    show F (e y) * z ∈ _
    rw [hkz, hew y hy, mul_assoc]
    exact hpos hk hz
  refine ⟨c', ht, δ, ρ, F ∘ e, ⟨hρ0, hρδ⟩, hδ, hcol, ⟨(hFb δ hρδ).comp heb, hJ none⟩,
    fun y hy => ?_, fun y hy => ?_, fun y hy => ⟨fun h => hslit' y (Or.inl h) _ ((hslit y hy).1 h),
      fun h => hslit' y (Or.inr h) _ ((hslit y hy).2 h)⟩, fun v hv => hslit' _ (Or.inl ?_) _
      (hseam v hv), fun y x hx => ?_, fun k => ⟨hoff (hc' (Sum.inr k)).1, (hc' (Sum.inr k)).2.1,
      .of_eq (funext (hc' (Sum.inr k)).2.2.2)⟩⟩
  · exact (hFid _ (hep y hy).2.le).trans (hep y hy).1
  · have h0 := (heq y hy).1
    refine (hFt _ (he0 y (Or.inr ⟨hy.1, hy.2.1⟩)) (heq y hy).2.le).trans ?_
    rw [h0, ← mul_div_assoc, div_mul_cancel₀ _ ht₀ne]
  · rw [(G.mem_range_seam_iff _).1 (mem_range_self _)]
    exact c.marked_mem_coordPreimage p (mem_ball_self hδ0)
  · have he : glueingPointIndex G (Sum.inl y : PointIndex S' m) = Sum.inl x :=
      congrArg Sum.inl (Subtype.ext hx)
    exact .of_eq (he ▸ funext (hc' (Sum.inl y)).2.2.2)

end PointedCurve

end FarTopology.ConformalBlocks

end
