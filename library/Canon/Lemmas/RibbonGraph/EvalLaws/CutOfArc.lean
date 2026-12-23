/-
A cut of a ribbon diagram from an arc of a ribbon across a square.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.AnnularFigure
import Canon.Lemmas.RibbonGraph.EvalLaws.InsertCouponPieces
import Canon.Lemmas.RibbonGraph.LegDirection
import Canon.Lemmas.RibbonGraph.TransverseDisc

/-!
# Cuts from arcs

A cut of a ribbon diagram names a ribbon and two of its parameters. Here a cut is produced from
data that do not mention the parametrisation: a square that meets the ribbons of the diagram in
one arc, given as the image of a curve of the unit square from its bottom base to its top base,
at whose two ends the ribbon is tangent to the square, crosses the base and is framed on the
front side.

* `RibbonGraphB.Diagram.exists_cut_of_arc`: such a square is the square of a cut, whose arc is
  the given one.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-! ### Three facts of analysis -/

/-- A map into a compact set is continuous as soon as its composite with a continuous map that
is injective on the compact set is. -/
theorem continuousOn_of_comp_injOn {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z] {f : Y → Z} {K : Set Y} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hinj : InjOn f K) {g : X → Y} {S : Set X} (hg : MapsTo g S K)
    (hfg : ContinuousOn (fun x => f (g x)) S) : ContinuousOn g S := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have e : Topology.IsClosedEmbedding (K.domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).isClosedEmbedding
      (injOn_iff_injective.mp hinj)
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous fun x : S => (⟨g x, hg x.2⟩ : K) := by
    rw [e.isInducing.continuous_iff]
    exact continuousOn_iff_continuous_domRestrict.mp hfg
  exact continuous_subtype_val.comp h1

/-- A function with a negative derivative at a point is smaller just after the point. -/
theorem eventually_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (hneg : f' < 0) : ∀ᶠ s in 𝓝[>] x, f s < f x := by
  have h2 : ∀ᶠ s in 𝓝[≠] x, slope f x s < 0 :=
    (hasDerivAt_iff_tendsto_slope.1 hf).eventually (Iio_mem_nhds hneg)
  have h3 : ∀ᶠ s in 𝓝[>] x, slope f x s < 0 :=
    h2.filter_mono (nhdsWithin_mono _ fun s hs => ne_of_gt hs)
  filter_upwards [h3, self_mem_nhdsWithin] with s hs hs'
  rw [slope_def_field] at hs
  have h4 : 0 < s - x := sub_pos.2 hs'
  have h5 := mul_neg_of_neg_of_pos hs h4
  rw [div_mul_cancel₀ _ h4.ne'] at h5
  linarith

/-- A function with a positive derivative from the right at a point is larger just after the
point. -/
theorem eventually_gt_of_hasDerivWithinAt_pos {h : ℝ → ℝ} {h' x : ℝ}
    (hh : HasDerivWithinAt h h' (Ici x) x) (hpos : 0 < h') : ∀ᶠ u in 𝓝[>] x, h x < h u := by
  have h1 := hasDerivWithinAt_iff_tendsto_slope.1 hh
  rw [Ici_sdiff_left] at h1
  have h2 : ∀ᶠ u in 𝓝[>] x, 0 < slope h x u := h1.eventually (Ioi_mem_nhds hpos)
  filter_upwards [h2, self_mem_nhdsWithin] with u hu hu'
  rw [slope_def_field] at hu
  have h4 : 0 < u - x := sub_pos.2 hu'
  have h5 := mul_pos hu h4
  rw [div_mul_cancel₀ _ h4.ne'] at h5
  linarith

/-- If `f ∘ g = h` on `[0, 1]` for a continuous strictly increasing `g`, and `h` grows to first
order to the right of `0`, then the derivative of `f` at `g 0` is not negative. -/
theorem deriv_nonneg_of_comp_right {f g h : ℝ → ℝ} {f' h' : ℝ}
    (hf : HasDerivAt f f' (g 0)) (hh : HasDerivWithinAt h h' (Ici 0) 0) (hh' : 0 < h')
    (hgc : ContinuousOn g (Icc 0 1)) (hgm : StrictMonoOn g (Icc 0 1))
    (hfg : ∀ u ∈ Icc (0 : ℝ) 1, f (g u) = h u) : 0 ≤ f' := by
  by_contra hneg
  push Not at hneg
  have h1 := eventually_lt_of_hasDerivAt_neg hf hneg
  have h2 := eventually_gt_of_hasDerivWithinAt_pos hh hh'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h3 : Tendsto g (𝓝[>] 0) (𝓝[>] (g 0)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT (zero_lt_one' ℝ)]
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (hgc 0 h0).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact hgm h0 (Ioo_subset_Icc_self hu) hu.1
  have h4 : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨u, hu1, hu2, hu3⟩ := ((h3.eventually h1).and (h2.and h4)).exists
  rw [hfg u (Ioo_subset_Icc_self hu3), hfg 0 h0] at hu1
  exact lt_asymm hu1 hu2

/-- If `f ∘ g = h` on `[0, 1]` for a continuous strictly increasing `g`, and `h` grows to first
order to the left of `1`, then the derivative of `f` at `g 1` is not negative. -/
theorem deriv_nonneg_of_comp_left {f g h : ℝ → ℝ} {f' h' : ℝ}
    (hf : HasDerivAt f f' (g 1)) (hh : HasDerivWithinAt h h' (Iic 1) 1) (hh' : 0 < h')
    (hgc : ContinuousOn g (Icc 0 1)) (hgm : StrictMonoOn g (Icc 0 1))
    (hfg : ∀ u ∈ Icc (0 : ℝ) 1, f (g u) = h u) : 0 ≤ f' := by
  have hf' : HasDerivAt (fun s => -f (-s)) f' ((fun u => -g (1 - u)) 0) := by
    have h1 : HasDerivAt (fun s : ℝ => -s) (-1) (-g 1) := hasDerivAt_neg _
    have h2 : HasDerivAt f f' ((fun s : ℝ => -s) (-g 1)) := by simpa using hf
    have h3 := (h2.comp (-g 1) h1).neg
    have e : (fun u => -g (1 - u)) 0 = -g 1 := by simp
    rw [e]
    refine (h3.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp
  have hh2 : HasDerivWithinAt (fun u => -h (1 - u)) h' (Ici 0) 0 := by
    have h1 : HasDerivWithinAt (fun u : ℝ => 1 - u) (-1) (Ici 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_sub 1).hasDerivWithinAt
    have h2 : HasDerivWithinAt h h' (Iic 1) ((fun u : ℝ => 1 - u) 0) := by simpa using hh
    have h3 := (h2.comp (0 : ℝ) h1 (fun u hu => by
      simp only [mem_Ici] at hu
      simp only [mem_Iic]
      linarith)).neg
    refine (h3.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      (by simp)
    simp
  refine deriv_nonneg_of_comp_right (g := fun u => -g (1 - u)) hf' hh2 hh' ?_ ?_ ?_
  · have : ContinuousOn (fun u : ℝ => g (1 - u)) (Icc 0 1) :=
      hgc.comp (continuous_const.sub continuous_id).continuousOn fun u hu =>
        ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact this.neg
  · intro u hu u' hu' huu
    have := hgm (a := 1 - u') (b := 1 - u) ⟨by linarith [hu'.2], by linarith [hu'.1]⟩
      ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by linarith)
    simpa using this
  · intro u hu
    have := hfg (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    simp [this]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- An end of a ribbon that is not an annulus lies on a face of the cube or on a coupon. -/
theorem strand_level_not_mem_openCube_or (D : Diagram A B) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = false) (e : Bool) :
    D.strand r (level e) ∉ openCube ∨
      ∃ c, ∃ q ∈ unitSquare, D.strand r (level e) = D.plaque c q := by
  by_cases hl : ∃ c top, (r, e) ∈ D.graph.legs c top
  · obtain ⟨c, top, h⟩ := hl
    obtain ⟨x, hx, hleg⟩ := D.exists_isLegAt h
    exact Or.inr ⟨c, (x, level top), mem_unitSquare_level hx top, hleg.1⟩
  · obtain ⟨top, a, -, -, -, h3⟩ := D.free_end (r, e) ⟨hr, fun c top h => hl ⟨c, top, h⟩⟩
    left
    rw [h3.1]
    intro hmem
    have := hmem.2
    cases top <;> simp [level] at this

/-- The side to which a ribbon crosses a base of a square, from the side on which the arc of
the ribbon inside the square lies: an auxiliary statement for the two ends of the arc. -/
theorem pos_of_tangent_aux (D : Diagram A B) (r : Fin D.graph.ribbons)
    {κ : ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ) {θ : ℝ → ℝ × ℝ} {g : ℝ → ℝ} {up : Bool}
    (hg : ∀ u ∈ Icc (0 : ℝ) 1, D.strand r (g u) = κ (θ u))
    {u₀ : ℝ} {S : Set ℝ} {v : ℝ × ℝ} (hd : HasDerivWithinAt θ v S u₀)
    (hv : 0 < v.2 * outward up)
    (hnn : ∀ (f h : ℝ → ℝ) (f' h' : ℝ), HasDerivAt f f' (g u₀) → HasDerivWithinAt h h' S u₀ →
      0 < h' → (∀ u ∈ Icc (0 : ℝ) 1, f (g u) = h u) → 0 ≤ f')
    {a b : ℝ} (hb : b ≠ 0)
    (hder : deriv (D.strand r) (g u₀) =
      a • fderiv ℝ κ (θ u₀) (1, 0) + b • fderiv ℝ κ (θ u₀) (0, 1))
    (hfront : 0 < det3 (fderiv ℝ κ (θ u₀) (1, 0)) (fderiv ℝ κ (θ u₀) (0, 1))
      (D.framing r (g u₀))) : 0 < b * outward up := by
  set u₁ := fderiv ℝ κ (θ u₀) (1, 0) with hu₁
  set u₂ := fderiv ℝ κ (θ u₀) (0, 1) with hu₂
  set ν := D.framing r (g u₀) with hν
  let L : ℝ × ℝ × ℝ →L[ℝ] ℝ := outward up • TangleB.dotL (TangleB.cross ν u₁)
  have hL : ∀ p, L p = outward up * det3 ν u₁ p := fun p => by
    simp [L, det3_eq_dotL_cross]
  have hL1 : L u₁ = 0 := by
    rw [hL]
    simp only [det3]
    ring
  have hL2 : L u₂ = outward up * det3 u₁ u₂ ν := by
    rw [hL]
    simp only [det3]
    ring
  have hγ : HasDerivAt (D.strand r) (deriv (D.strand r) (g u₀)) (g u₀) :=
    ((D.strand_contDiff r).differentiable (by simp)).differentiableAt.hasDerivAt
  have hf : HasDerivAt (fun s => L (D.strand r s)) (L (deriv (D.strand r) (g u₀))) (g u₀) :=
    L.hasFDerivAt.comp_hasDerivAt _ hγ
  have hκd : HasFDerivAt κ (fderiv ℝ κ (θ u₀)) (θ u₀) :=
    ((hκ.differentiable (by simp)).differentiableAt).hasFDerivAt
  have hh : HasDerivWithinAt (fun u => L (κ (θ u))) (L (fderiv ℝ κ (θ u₀) v)) S u₀ :=
    L.hasFDerivAt.comp_hasDerivWithinAt _ (hκd.comp_hasDerivWithinAt _ hd)
  have e1 : L (fderiv ℝ κ (θ u₀) v) = (v.2 * outward up) * det3 u₁ u₂ ν := by
    rw [fderiv_apply_eq_add, map_add, map_smul, map_smul, hL1, hL2]
    simp only [smul_eq_mul, mul_zero, zero_add]
    ring
  have e2 : L (deriv (D.strand r) (g u₀)) = (b * outward up) * det3 u₁ u₂ ν := by
    rw [hder, map_add, map_smul, map_smul, hL1, hL2]
    simp only [smul_eq_mul, mul_zero, zero_add]
    ring
  have h3 := hnn _ _ _ _ hf hh (by rw [e1]; exact mul_pos hv hfront)
    (fun u hu => by rw [hg u hu])
  rw [e2] at h3
  have h4 : 0 ≤ b * outward up := nonneg_of_mul_nonneg_left h3 hfront
  have h5 : b * outward up ≠ 0 := mul_ne_zero hb (by cases up <;> simp [outward])
  exact lt_of_le_of_ne h4 (Ne.symm h5)

/-- A square that meets the ribbons of a diagram in the arc of a ribbon whose parameter grows
along a curve of the unit square from one base to the other is the square of a cut. -/
theorem exists_cut_of_strictMonoOn (D : Diagram A B) {κ : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hup : ∀ q ∈ unitSquare, 0 < (fderiv ℝ κ q (0, 1)).2.2)
    (himm : ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ κ q)) (hinj : InjOn κ unitSquare)
    (hcube : ∀ q ∈ unitSquare, κ q ∈ openCube)
    (hpl : ∀ q ∈ unitSquare, ∀ c, ∀ q' ∈ unitSquare, κ q ≠ D.plaque c q')
    {θ : ℝ → ℝ × ℝ} {up : Bool} {xin xout : ℝ} (hxin : xin ∈ Ioo (0 : ℝ) 1)
    (hxout : xout ∈ Ioo (0 : ℝ) 1) (hθm : ∀ u ∈ Icc (0 : ℝ) 1, θ u ∈ unitSquare)
    (hθ0 : θ 0 = (xin, level (!up))) (hθ1 : θ 1 = (xout, level up))
    {v₀ v₁ : ℝ × ℝ} (hd0 : HasDerivWithinAt θ v₀ (Ici 0) 0) (hv₀ : 0 < v₀.2 * outward up)
    (hd1 : HasDerivWithinAt θ v₁ (Iic 1) 1) (hv₁ : 0 < v₁.2 * outward up)
    {r : Fin D.graph.ribbons} {g : ℝ → ℝ}
    (hg : ∀ u ∈ Icc (0 : ℝ) 1, g u ∈ Ioo (0 : ℝ) 1 ∧ D.strand r (g u) = κ (θ u))
    (hgc : ContinuousOn g (Icc 0 1)) (hgm : StrictMonoOn g (Icc 0 1))
    (hmeet : ∀ q ∈ unitSquare, ∀ r' s, s ∈ Icc (0 : ℝ) 1 → D.strand r' s = κ q →
      q ∈ θ '' Icc 0 1)
    (htan : ∀ u ∈ ({0, 1} : Set ℝ),
      (∃ a b : ℝ, b ≠ 0 ∧ deriv (D.strand r) (g u) =
        a • fderiv ℝ κ (θ u) (1, 0) + b • fderiv ℝ κ (θ u) (0, 1)) ∧
      0 < det3 (fderiv ℝ κ (θ u) (1, 0)) (fderiv ℝ κ (θ u) (0, 1)) (D.framing r (g u))) :
    ∃ x : D.Cut, x.square = κ ∧ x.r = r ∧ x.lo = g 0 ∧ x.hi = g 1 ∧ x.up = up ∧
      x.xin = xin ∧ x.xout = xout := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨⟨a₀, b₀, hb₀, hder₀⟩, hfr₀⟩ := htan 0 (by simp)
  obtain ⟨⟨a₁, b₁, hb₁, hder₁⟩, hfr₁⟩ := htan 1 (by simp)
  have hpos₀ : 0 < b₀ * outward up :=
    D.pos_of_tangent_aux r hκ (fun u hu => (hg u hu).2) hd0 hv₀
      (fun f h f' h' hf hh hh' hfg => deriv_nonneg_of_comp_right hf hh hh' hgc hgm hfg)
      hb₀ hder₀ hfr₀
  have hpos₁ : 0 < b₁ * outward up :=
    D.pos_of_tangent_aux r hκ (fun u hu => (hg u hu).2) hd1 hv₁
      (fun f h f' h' hf hh hh' hfg => deriv_nonneg_of_comp_left hf hh hh' hgc hgm hfg)
      hb₁ hder₁ hfr₁
  have hoo : outward up * outward up = 1 := by cases up <;> simp [outward]
  refine ⟨{ r := r, lo := g 0, hi := g 1, up := up, square := κ, xin := xin, xout := xout
            lo_pos := (hg 0 h0).1.1
            lo_lt_hi := hgm h0 h1 zero_lt_one
            hi_lt_one := (hg 1 h1).1.2
            square_contDiff := hκ
            square_upward := hup
            square_immersion := himm
            square_injOn := hinj
            square_mem_openCube := hcube
            square_ne_plaque := hpl
            xin_mem := hxin
            xout_mem := hxout
            square_entry := by rw [← hθ0]; exact (hg 0 h0).2.symm
            square_exit := by rw [← hθ1]; exact (hg 1 h1).2.symm
            arc_subset := ?_
            meets := ?_
            tangent_lo := ?_
            tangent_hi := ?_
            front_lo := ?_
            front_hi := ?_ }, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc zero_le_one hgc ht
    exact ⟨θ u, hθm u hu, (hg u hu).2.symm⟩
  · intro q hq r' s hs h
    obtain ⟨u, hu, rfl⟩ := hmeet q hq r' s hs h
    rw [← (hg u hu).2] at h
    obtain ⟨hrr, h2⟩ := D.strand_injective r' r s (g u) hs (Ioo_subset_Icc_self (hg u hu).1) h
    refine ⟨hrr, ?_⟩
    have hsu : s = g u := by
      rcases h2 with h2 | ⟨-, h2⟩
      · exact h2
      · exfalso
        have := (hg u hu).1
        rcases abs_eq (zero_le_one' ℝ) |>.1 h2 with h3 | h3 <;>
          linarith [hs.1, hs.2, this.1, this.2]
    rw [hsu]
    exact ⟨hgm.monotoneOn h0 hu hu.1, hgm.monotoneOn hu h1 hu.2⟩
  · rw [← hθ0]
    refine ⟨a₀, b₀ * outward up, hpos₀, ?_⟩
    rw [mul_assoc, hoo, mul_one]
    exact hder₀
  · rw [← hθ1]
    refine ⟨a₁, b₁ * outward up, hpos₁, ?_⟩
    rw [mul_assoc, hoo, mul_one]
    exact hder₁
  · rw [← hθ0]
    exact hfr₀
  · rw [← hθ1]
    exact hfr₁

/-- The arc of a ribbon whose parameter grows along a curve of a square, without its ends, is
the image of the open interval of parameters. -/
theorem image_Ioo_of_strictMonoOn (D : Diagram A B) {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {θ : ℝ → ℝ × ℝ}
    {r : Fin D.graph.ribbons} {g : ℝ → ℝ}
    (hg : ∀ u ∈ Icc (0 : ℝ) 1, D.strand r (g u) = κ (θ u))
    (hgc : ContinuousOn g (Icc 0 1)) (hgm : StrictMonoOn g (Icc 0 1)) :
    D.strand r '' Ioo (g 0) (g 1) = (fun u => κ (θ u)) '' Ioo 0 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc zero_le_one hgc (Ioo_subset_Icc_self hs)
    have hu0 : u ≠ 0 := fun h => by rw [h] at hs; exact lt_irrefl _ hs.1
    have hu1 : u ≠ 1 := fun h => by rw [h] at hs; exact lt_irrefl _ hs.2
    exact ⟨u, ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hu1⟩, (hg u hu).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨g u, ⟨hgm h0 (Ioo_subset_Icc_self hu) hu.1, hgm (Ioo_subset_Icc_self hu) h1 hu.2⟩,
      hg u (Ioo_subset_Icc_self hu)⟩

/-- **A cut from an arc.** Let a square in the open cube, off the coupons of a diagram, meet the
ribbons of the diagram exactly in the image of a curve `θ` of the unit square from the point
`x₀` of its bottom base to the point `x₁` of its top base, which leaves the bottom base and
reaches the top base upwards. Suppose that the square contains no point at which the parameter
of an annulus starts, and that at the two ends of the arc the ribbon is tangent to the square,
not to the base, with its framing on the front side. Then the square is the square of a cut of
the diagram, whose arc is the given one, run from the bottom base to the top base or from the
top base to the bottom base. -/
theorem exists_cut_of_arc (D : Diagram A B) {κ : ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hup : ∀ q ∈ unitSquare, 0 < (fderiv ℝ κ q (0, 1)).2.2)
    (himm : ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ κ q)) (hinj : InjOn κ unitSquare)
    (hcube : ∀ q ∈ unitSquare, κ q ∈ openCube)
    (hpl : ∀ q ∈ unitSquare, ∀ c, ∀ q' ∈ unitSquare, κ q ≠ D.plaque c q')
    {θ : ℝ → ℝ × ℝ} {x₀ x₁ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hx₁ : x₁ ∈ Ioo (0 : ℝ) 1)
    (hθc : ContinuousOn θ (Icc 0 1)) (hθi : InjOn θ (Icc 0 1))
    (hθm : ∀ u ∈ Icc (0 : ℝ) 1, θ u ∈ unitSquare) (hθ0 : θ 0 = (x₀, 0)) (hθ1 : θ 1 = (x₁, 1))
    {v₀ v₁ : ℝ × ℝ} (hd0 : HasDerivWithinAt θ v₀ (Ici 0) 0) (hv₀ : 0 < v₀.2)
    (hd1 : HasDerivWithinAt θ v₁ (Iic 1) 1) (hv₁ : 0 < v₁.2)
    (hmeet : ∀ q ∈ unitSquare,
      (∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = κ q) ↔ q ∈ θ '' Icc 0 1)
    (hseam : ∀ r, D.graph.annular r = true → D.strand r 0 ∉ κ '' unitSquare)
    (htan : ∀ q ∈ ({(x₀, 0), (x₁, 1)} : Set (ℝ × ℝ)), ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      D.strand r s = κ q →
      (∃ a b : ℝ, b ≠ 0 ∧ deriv (D.strand r) s =
        a • fderiv ℝ κ q (1, 0) + b • fderiv ℝ κ q (0, 1)) ∧
      0 < det3 (fderiv ℝ κ q (1, 0)) (fderiv ℝ κ q (0, 1)) (D.framing r s)) :
    ∃ x : D.Cut, x.square = κ ∧
      D.strand x.r '' Ioo x.lo x.hi = (fun u => κ (θ u)) '' Ioo 0 1 ∧
      (x.up = true ∧ x.xin = x₀ ∧ x.xout = x₁ ∨ x.up = false ∧ x.xin = x₁ ∧ x.xout = x₀) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hβc : ContinuousOn (fun u => κ (θ u)) (Icc 0 1) := hκ.continuous.comp_continuousOn hθc
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = κ (θ u) :=
    fun u hu => (hmeet _ (hθm u hu)).2 ⟨u, hu, rfl⟩
  -- the arc lies in one ribbon
  obtain ⟨r, hr⟩ : ∃ r, ∀ u ∈ Icc (0 : ℝ) 1, κ (θ u) ∈ D.strand r '' Icc 0 1 := by
    have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, h0⟩⟩
    obtain ⟨r, hr⟩ := exists_range_subset_of_pairwise_disjoint
      (K := fun r => D.strand r '' Icc (0 : ℝ) 1) D.isClosed_image_strand
      (fun _ _ h => D.disjoint_image_strand h) (γ := fun u : Icc (0 : ℝ) 1 => κ (θ u))
      (continuousOn_iff_continuous_domRestrict.1 hβc) (by
        rintro _ ⟨u, rfl⟩
        obtain ⟨r, s, hs, h⟩ := hpt u u.2
        exact mem_iUnion.2 ⟨r, s, hs, h⟩)
    exact ⟨r, fun u hu => hr ⟨⟨u, hu⟩, rfl⟩⟩
  choose! g hg using hr
  have hsq : ∀ u ∈ Icc (0 : ℝ) 1, κ (θ u) ∈ κ '' unitSquare := fun u hu => ⟨θ u, hθm u hu, rfl⟩
  -- the parameters of the arc are not ends of the ribbon
  have hend : ∀ e : Bool, ∀ u ∈ Icc (0 : ℝ) 1, g u ≠ level e := by
    intro e u hu he
    have h2 := (hg u hu).2
    rw [he] at h2
    cases hann : D.graph.annular r
    · rcases D.strand_level_not_mem_openCube_or hann e with h3 | ⟨c, q, hq, h3⟩
      · exact h3 (h2 ▸ hcube _ (hθm u hu))
      · exact hpl _ (hθm u hu) c q hq (h2.symm.trans h3)
    · have h3 : D.strand r (level e) = D.strand r 0 := by
        cases e
        · simp [level]
        · simpa [level] using (D.annular_periodic r hann).1 0
      exact hseam r hann (h3 ▸ h2 ▸ hsq u hu)
  have hgo : ∀ u ∈ Icc (0 : ℝ) 1, g u ∈ Ioo (0 : ℝ) 1 := fun u hu =>
    ⟨lt_of_le_of_ne (hg u hu).1.1 fun h => hend false u hu (by simpa [level] using h.symm),
      lt_of_le_of_ne (hg u hu).1.2 fun h => hend true u hu (by simpa [level] using h)⟩
  have hgi : InjOn g (Icc 0 1) := by
    intro u hu u' hu' h
    have := (hg u hu).2.symm.trans ((congrArg (D.strand r) h).trans (hg u' hu').2)
    exact hθi hu hu' (hinj (hθm u hu) (hθm u' hu') this)
  have hgc : ContinuousOn g (Icc 0 1) := by
    let K : Set ℝ := {s | s ∈ Icc (0 : ℝ) 1 ∧ D.strand r s ∈ (fun u => κ (θ u)) '' Icc 0 1}
    have hKc : IsCompact K := by
      have : IsClosed K := isClosed_Icc.inter
        ((isCompact_Icc.image_of_continuousOn hβc).isClosed.preimage
          (D.strand_contDiff r).continuous)
      exact isCompact_Icc.of_isClosed_subset this fun s hs => hs.1
    have hKi : InjOn (D.strand r) K := by
      rintro s ⟨hs, u, hu, hsu⟩ s' ⟨hs', -⟩ h
      rcases (D.strand_injective r r s s' hs hs' h).2 with h2 | ⟨hann, h2⟩
      · exact h2
      · exfalso
        have hs01 : s = 0 ∨ s = 1 := by
          rcases abs_eq (zero_le_one' ℝ) |>.1 h2 with h3 | h3
          · right; linarith [hs.2, hs'.1]
          · left; linarith [hs.1, hs'.2]
        have h3 : D.strand r s = D.strand r 0 := by
          rcases hs01 with rfl | rfl
          · rfl
          · simpa using (D.annular_periodic r hann).1 0
        exact hseam r hann (h3 ▸ hsu ▸ hsq u hu)
    exact continuousOn_of_comp_injOn hKc (D.strand_contDiff r).continuous.continuousOn hKi
      (fun u hu => ⟨(hg u hu).1, u, hu, (hg u hu).2.symm⟩) (hβc.congr fun u hu => (hg u hu).2)
  have hmeet' : ∀ q ∈ unitSquare, ∀ r' s, s ∈ Icc (0 : ℝ) 1 → D.strand r' s = κ q →
      q ∈ θ '' Icc 0 1 := fun q hq r' s hs h => (hmeet q hq).1 ⟨r', s, hs, h⟩
  have htan0 := htan (x₀, 0) (by simp) r (g 0) (hg 0 h0).1 (by rw [(hg 0 h0).2, hθ0])
  have htan1 := htan (x₁, 1) (by simp) r (g 1) (hg 1 h1).1 (by rw [(hg 1 h1).2, hθ1])
  rcases hgc.strictMonoOn_of_injOn_Icc' zero_le_one hgi with hmono | hanti
  · -- the parameter of the ribbon grows from the bottom base to the top base
    obtain ⟨x, hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩ := D.exists_cut_of_strictMonoOn hκ hup himm
      hinj hcube hpl (up := true) hx₀ hx₁ hθm (by simpa [level] using hθ0)
      (by simpa [level] using hθ1) hd0 (by simpa [outward] using hv₀) hd1
      (by simpa [outward] using hv₁) (fun u hu => ⟨hgo u hu, (hg u hu).2⟩) hgc hmono hmeet'
      (by
        intro u hu
        rcases hu with rfl | rfl
        · rw [hθ0]; exact htan0
        · rw [hθ1]; exact htan1)
    refine ⟨x, hx1, ?_, Or.inl ⟨hx5, hx6, hx7⟩⟩
    rw [hx2, hx3, hx4]
    exact D.image_Ioo_of_strictMonoOn (fun u hu => (hg u hu).2) hgc hmono
  · -- the parameter of the ribbon grows from the top base to the bottom base
    have hrefl : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ∈ Icc (0 : ℝ) 1 := fun u hu =>
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hgc' : ContinuousOn (fun u => g (1 - u)) (Icc 0 1) :=
      hgc.comp (continuous_const.sub continuous_id).continuousOn hrefl
    have hmono' : StrictMonoOn (fun u => g (1 - u)) (Icc 0 1) := by
      intro u hu u' hu' huu
      exact hanti (hrefl u' hu') (hrefl u hu) (by linarith)
    have hd0' : HasDerivWithinAt (fun u => θ (1 - u)) (-v₁) (Ici 0) 0 := by
      have e1 : HasDerivWithinAt (fun u : ℝ => 1 - u) (-1) (Ici 0) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_sub 1).hasDerivWithinAt
      have e2 : HasDerivWithinAt θ v₁ (Iic 1) ((fun u : ℝ => 1 - u) 0) := by simpa using hd1
      have e3 := HasDerivWithinAt.scomp (0 : ℝ) e2 e1 fun u hu => by
        simp only [mem_Ici] at hu
        simp only [mem_Iic]
        linarith
      exact e3.congr_deriv (by simp)
    have hd1' : HasDerivWithinAt (fun u => θ (1 - u)) (-v₀) (Iic 1) 1 := by
      have e1 : HasDerivWithinAt (fun u : ℝ => 1 - u) (-1) (Iic 1) 1 :=
        ((hasDerivAt_id (1 : ℝ)).const_sub 1).hasDerivWithinAt
      have e2 : HasDerivWithinAt θ v₀ (Ici 0) ((fun u : ℝ => 1 - u) 1) := by simpa using hd0
      have e3 := HasDerivWithinAt.scomp (1 : ℝ) e2 e1 fun u hu => by
        simp only [mem_Iic] at hu
        simp only [mem_Ici]
        linarith
      exact e3.congr_deriv (by simp)
    obtain ⟨x, hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩ := D.exists_cut_of_strictMonoOn hκ hup himm
      hinj hcube hpl (up := false) (θ := fun u => θ (1 - u)) (g := fun u => g (1 - u)) hx₁ hx₀
      (fun u hu => hθm _ (hrefl u hu)) (by simpa [level] using hθ1)
      (by simpa [level] using hθ0) hd0' (by simpa [outward] using hv₁) hd1'
      (by simpa [outward] using hv₀)
      (fun u hu => ⟨hgo _ (hrefl u hu), (hg _ (hrefl u hu)).2⟩) hgc' hmono'
      (fun q hq r' s hs h => by
        obtain ⟨u, hu, rfl⟩ := hmeet' q hq r' s hs h
        exact ⟨1 - u, hrefl u hu, by simp⟩)
      (by
        intro u hu
        rcases hu with rfl | rfl
        · simp only [sub_zero]
          rw [hθ1]
          exact htan1
        · simp only [sub_self]
          rw [hθ0]
          exact htan0)
    refine ⟨x, hx1, ?_, Or.inr ⟨hx5, hx6, hx7⟩⟩
    rw [hx2, hx3, hx4]
    rw [D.image_Ioo_of_strictMonoOn (θ := fun u => θ (1 - u)) (g := fun u => g (1 - u))
      (fun u hu => (hg _ (hrefl u hu)).2) hgc' hmono']
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by simp⟩

end Diagram

end RibbonGraphB

end
