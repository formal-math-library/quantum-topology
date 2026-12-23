import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Topology.FiniteArcs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Flat zeros of functions on surfaces

A function has flat zeros when near each of them it has the sign of a coordinate of a plane chart.
Then small neighbourhoods of a zero have connected sides and the zeros form a curve system: each
component is a circle or is exhausted by open arcs.

## Main definitions

* `Canon.IsFlatZero`

## Main results

* `Canon.IsFlatZero.exists_sides`
* `Canon.IsFlatZero.hasArcs`
* `Canon.HasArcs.exists_arc_superset_of_isCompact`: a compact connected part of a noncompact
  component lies in an open arc.
-/

noncomputable section

open Set Metric Filter Topology Function Complex
open scoped Real

namespace Canon

variable {X : Type*} [TopologicalSpace X] {q : X → ℝ}

/-- Near each of its zeros the function has the sign of a coordinate of a plane chart. -/
def IsFlatZero (q : X → ℝ) : Prop :=
  ∀ x, q x = 0 → ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source ∧
    ∀ y ∈ e.source, (0 < q y ↔ 0 < (e y).im) ∧ (q y < 0 ↔ (e y).im < 0)

namespace IsFlatZero

/-- Flat zeros are pulled back along local homeomorphisms. -/
theorem comp_isLocalHomeomorph (hq : IsFlatZero q) {Y : Type*} [TopologicalSpace Y] {p : Y → X}
    (hp : IsLocalHomeomorph p) : IsFlatZero (q ∘ p) := fun y hy => by
  obtain ⟨φ, hφy, rfl⟩ := hp y
  obtain ⟨e, hex, he⟩ := hq (φ y) hy
  exact ⟨φ.trans e, ⟨hφy, hex⟩, fun z hz => he (φ z) hz.2⟩

/-- The negative of a function with flat zeros has flat zeros. -/
theorem neg (hq : IsFlatZero q) : IsFlatZero fun x => -q x := fun x hx => by
  obtain ⟨e, hex, he⟩ := hq x (neg_eq_zero.1 hx)
  refine ⟨e.transHomeomorph conjCLE.toHomeomorph, hex, fun y hy => ?_⟩
  have := he y hy
  simp only [OpenPartialHomeomorph.transHomeomorph_apply, comp_apply,
    ContinuousLinearEquiv.coe_toHomeomorph, conjCLE_apply, conj_im, Left.neg_pos_iff,
    Left.neg_neg_iff]
  exact ⟨this.2, this.1⟩

/-- A zero has arbitrarily small open neighbourhoods with connected negative and positive sides,
both of which reach it. -/
theorem exists_sides (hq : IsFlatZero q) {x : X} (hx : q x = 0) {V : Set X} (hV : V ∈ 𝓝 x) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      IsPreconnected (W ∩ {y | q y < 0}) ∧ IsPreconnected (W ∩ {y | 0 < q y}) ∧
      x ∈ closure (W ∩ {y | q y < 0}) ∧ x ∈ closure (W ∩ {y | 0 < q y}) := by
  obtain ⟨e, hex, he⟩ := hq x hx
  have hx0 : (e x).im = 0 := by
    obtain ⟨h1, h2⟩ := he x hex
    rw [hx] at h1 h2
    exact le_antisymm (not_lt.1 fun h => lt_irrefl _ (h1.2 h))
      (not_lt.1 fun h => lt_irrefl _ (h2.2 h))
  obtain ⟨r, hr, hsub⟩ : ∃ r > 0, ball (e x) r ⊆ e.target ∩ e.symm ⁻¹' V :=
    Metric.mem_nhds_iff.1 (inter_mem (e.open_target.mem_nhds (e.map_source hex))
      ((e.continuousAt_symm (e.map_source hex)).preimage_mem_nhds (by rwa [e.left_inv hex])))
  have hmem : ∀ z ∈ ball (e x) r, z ∈ e.target := fun z hz => (hsub hz).1
  have himg : ∀ P : ℂ → Prop, ∀ Q : X → Prop, (∀ y ∈ e.source, (Q y ↔ P (e y))) →
      e.source ∩ e ⁻¹' ball (e x) r ∩ {y | Q y} = e.symm '' (ball (e x) r ∩ {z | P z}) :=
    fun P Q hPQ => by
      ext y
      constructor
      · rintro ⟨⟨hy, hyb⟩, hyQ⟩
        exact ⟨e y, ⟨hyb, (hPQ y hy).1 hyQ⟩, e.left_inv hy⟩
      · rintro ⟨z, ⟨hzb, hzP⟩, rfl⟩
        have hz := e.map_target (hmem z hzb)
        refine ⟨⟨hz, ?_⟩, (hPQ _ hz).2 ((e.right_inv (hmem z hzb)).symm ▸ hzP)⟩
        show e (e.symm z) ∈ ball (e x) r
        rwa [e.right_inv (hmem z hzb)]
  have hconn : ∀ C : Set ℂ, Convex ℝ C → IsPreconnected (e.symm '' (ball (e x) r ∩ C)) :=
    fun C hC => ((convex_ball _ _).inter hC).isPreconnected.image _
      (e.continuousOn_symm.mono fun z hz => hmem z hz.1)
  have hclos : ∀ s : ℝ, s ≠ 0 → ∀ C : Set ℂ, (∀ δ ∈ Ioo (0 : ℝ) r, e x + (s * δ : ℝ) * I ∈ C) →
      |s| ≤ 1 → x ∈ closure (e.symm '' (ball (e x) r ∩ C)) := fun s hs C hC hs1 => by
    have ht : Tendsto (fun δ : ℝ => e.symm (e x + (s * δ : ℝ) * I)) (𝓝[>] 0) (𝓝 x) := by
      have h1 : Tendsto (fun δ : ℝ => e x + (s * δ : ℝ) * I) (𝓝[>] 0) (𝓝 (e x)) := by
        refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        simpa using (by fun_prop : Continuous fun δ : ℝ => e x + (s * δ : ℝ) * I).tendsto 0
      have h2 := (e.continuousAt_symm (e.map_source hex)).tendsto.comp h1
      rwa [e.left_inv hex] at h2
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
    refine mem_image_of_mem _ ⟨?_, hC δ hδ⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos hδ.1]
    exact (mul_le_of_le_one_left hδ.1.le hs1).trans_lt hδ.2
  refine ⟨e.source ∩ e ⁻¹' ball (e x) r, e.isOpen_inter_preimage isOpen_ball,
    ⟨hex, mem_ball_self hr⟩, fun y hy => e.left_inv hy.1 ▸ (hsub hy.2).2, ?_, ?_, ?_, ?_⟩
  all_goals first
    | rw [himg (fun z => z.im < 0) _ fun y hy => (he y hy).2]
    | rw [himg (fun z => 0 < z.im) _ fun y hy => (he y hy).1]
  · exact hconn _ (convex_halfSpace_im_lt 0)
  · exact hconn _ (convex_halfSpace_im_gt 0)
  · exact hclos (-1) (by norm_num) _ (fun δ hδ => by simpa [hx0] using hδ.1) (by norm_num)
  · exact hclos 1 one_ne_zero _ (fun δ hδ => by simpa [hx0] using hδ.1) (by norm_num)

/-- Flat zeros form open arcs. -/
theorem hasArcs (hq : IsFlatZero q) : HasArcs (q ⁻¹' {0}) := by
  rintro ⟨x, hx⟩
  obtain ⟨e, hex, he⟩ := hq x hx
  have hzero : ∀ y ∈ e.source, (q y = 0 ↔ (e y).im = 0) := fun y hy => by
    obtain ⟨h1, h2⟩ := he y hy
    constructor <;> intro h <;>
      refine le_antisymm (not_lt.1 fun h' => ?_) (not_lt.1 fun h' => ?_)
    · exact absurd (h1.2 h') (by rw [h]; exact lt_irrefl _)
    · exact absurd (h2.2 h') (by rw [h]; exact lt_irrefl _)
    · exact absurd (h1.1 h') (by rw [h]; exact lt_irrefl _)
    · exact absurd (h2.1 h') (by rw [h]; exact lt_irrefl _)
  have hx0 := (hzero x hex).1 hx
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source hex))
  set c : ℝ → ℝ := fun t => r / π * Real.arctan t
  have hc : ∀ t, |c t| < r := fun t => by
    rw [abs_mul, abs_div, abs_of_pos hr, abs_of_pos Real.pi_pos, div_mul_eq_mul_div,
      div_lt_iff₀ Real.pi_pos]
    exact mul_lt_mul_of_pos_left (abs_lt.2 ⟨by linarith [Real.neg_pi_div_two_lt_arctan t,
      Real.pi_pos], by linarith [Real.arctan_lt_pi_div_two t, Real.pi_pos]⟩) hr
  have hball : ∀ t, e x + (c t : ℂ) ∈ e.target := fun t => hsub (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    exact hc t)
  have hsrc : ∀ t, e.symm (e x + (c t : ℂ)) ∈ e.source := fun t => e.map_target (hball t)
  have hZ : ∀ t, e.symm (e x + (c t : ℂ)) ∈ q ⁻¹' {0} := fun t =>
    (hzero _ (hsrc t)).2 (by rw [e.right_inv (hball t)]; simp [hx0])
  set g : ℝ → q ⁻¹' {0} := fun t => ⟨_, hZ t⟩
  have hgc : Continuous g := (e.continuousOn_symm.comp_continuous
    (by fun_prop : Continuous fun t => e x + (c t : ℂ)) hball).subtype_mk _
  set O : Set (q ⁻¹' {0}) :=
    Subtype.val ⁻¹' (e.source ∩ e ⁻¹' {z | |z.re - (e x).re| < r / 2})
  have hO : IsOpen O :=
    (e.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)).preimage
    continuous_subtype_val
  set inv : q ⁻¹' {0} → ℝ := fun y => Real.tan (π / r * ((e y).re - (e x).re))
  have hgO : ∀ t, g t ∈ O := fun t => ⟨hsrc t, by
    show |(e (e.symm _)).re - (e x).re| < r / 2
    rw [e.right_inv (hball t)]
    simp only [add_re, ofReal_re, add_sub_cancel_left, c, abs_mul, abs_div, abs_of_pos hr,
      abs_of_pos Real.pi_pos, div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]
    calc r * |Real.arctan t| < r * (π / 2) :=
          mul_lt_mul_of_pos_left (abs_lt.2 ⟨by linarith [Real.neg_pi_div_two_lt_arctan t],
            Real.arctan_lt_pi_div_two t⟩) hr
      _ = r * π / 2 := by ring⟩
  have hleft : ∀ t, inv (g t) = t := fun t => by
    show Real.tan (π / r * ((e (e.symm (e x + (c t : ℂ)))).re - (e x).re)) = t
    rw [e.right_inv (hball t)]
    simp only [add_re, ofReal_re, add_sub_cancel_left, c]
    rw [show π / r * (r / π * Real.arctan t) = Real.arctan t by field_simp, Real.tan_arctan]
  have hang : ∀ y ∈ O, π / r * ((e y).re - (e x).re) ∈ Ioo (-(π / 2)) (π / 2) := fun y hy => by
    have h := abs_lt.1 (show |(e y).re - (e x).re| < r / 2 from hy.2)
    have hp := div_pos Real.pi_pos hr
    have e1 : π / r * (r / 2) = π / 2 := by field_simp
    exact ⟨by nlinarith, by nlinarith⟩
  have hinv : ContinuousOn inv O := Real.continuousOn_tan_Ioo.comp
    (continuousOn_const.mul ((continuous_re.comp_continuousOn (e.continuousOn.comp
      continuous_subtype_val.continuousOn fun y hy => hy.1)).sub continuousOn_const)) hang
  have hright : ∀ y ∈ O, g (inv y) = y := fun y hy => Subtype.ext (by
    show e.symm (e x + (c (inv y) : ℂ)) = y
    simp only [c, inv]
    rw [Real.arctan_tan (hang y hy).1 (hang y hy).2,
      show r / π * (π / r * ((e y).re - (e x).re)) = (e y).re - (e x).re by field_simp]
    rw [show e x + (((e y).re - (e x).re : ℝ) : ℂ) = e y from
      Complex.ext (by simp) (by simp [hx0, (hzero y hy.1).1 y.2]), e.left_inv hy.1])
  have hrange : range g = O := Subset.antisymm (range_subset_iff.2 hgO) fun y hy =>
    ⟨inv y, hright y hy⟩
  refine ⟨g, .of_continuous_injective_isOpenMap hgc (LeftInverse.injective hleft) fun U hU => ?_,
    hrange ▸ ⟨hex, by simpa using half_pos hr⟩⟩
  rw [show g '' U = O ∩ inv ⁻¹' U from Set.ext fun y => ⟨fun ⟨t, ht, h⟩ =>
    h ▸ ⟨hgO t, by rwa [mem_preimage, hleft]⟩, fun h => ⟨inv y, h.2, hright y h.1⟩⟩]
  exact hinv.isOpen_inter_preimage hO hU

end IsFlatZero

variable [T2Space X]

/-- A compact connected part of a component that is not compact lies in an open arc. -/
theorem HasArcs.exists_arc_superset_of_isCompact (hX : HasArcs X) {K : Set X} (hK : IsCompact K)
    (hKc : IsPreconnected K) {x : X} (hx : x ∈ K) (hnc : ¬ IsCompact (connectedComponent x)) :
    ∃ G : ℝ → X, IsOpenEmbedding G ∧ K ⊆ range G := by
  classical
  have := hX.locallyConnectedSpace
  choose g hg hmem using hX
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun y => range (g y))
    (fun y => (hg y).isOpen_range) fun y _ => mem_iUnion.2 ⟨y, hmem y⟩
  set O : Set X := ⋃ y ∈ s, range (g y)
  have hO : IsOpen O := isOpen_biUnion fun y _ => (hg y).isOpen_range
  have hgO : ∀ (y : s) (t : ℝ), g y t ∈ O := fun y t => mem_biUnion y.2 (mem_range_self t)
  set k : s → ℝ → O := fun y t => ⟨g y t, hgO y t⟩
  have hk : ∀ y, IsOpenEmbedding (k y) := fun y =>
    IsOpenEmbedding.of_comp (k y) hO.isOpenEmbedding_subtypeVal (hg y)
  have hcov : ⋃ y, range (k y) = univ := eq_univ_of_forall fun ⟨y, hy⟩ => by
    obtain ⟨i, hi, t, rfl⟩ := mem_iUnion₂.1 hy
    exact mem_iUnion.2 ⟨⟨i, hi⟩, t, rfl⟩
  have hA : HasArcs O := fun y => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.ge (mem_univ y))
    exact ⟨k i, hk i, hi⟩
  have := hA.locallyConnectedSpace
  set K' : Set O := Subtype.val ⁻¹' K
  have hK'c : IsPreconnected K' :=
    hKc.preimage_of_isOpenMap Subtype.val_injective hO.isOpenMap_subtype_val (by simpa using hs)
  have hsub : K' ⊆ connectedComponent (⟨x, hs hx⟩ : O) := hK'c.subset_connectedComponent hx
  rcases nonempty_homeomorph_real_or_circle_of_arcs hk hcov ⟨x, hs hx⟩ with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
  · refine ⟨fun t => ((φ.symm t : O) : X), ?_, fun y hy => ?_⟩
    · exact (hO.isOpenEmbedding_subtypeVal.comp
        isOpen_connectedComponent.isOpenEmbedding_subtypeVal).comp φ.symm.isOpenEmbedding
    · exact ⟨φ ⟨⟨y, hs hy⟩, hsub hy⟩, by simp⟩
  · refine absurd ?_ hnc
    have hcpt : CompactSpace (connectedComponent (⟨x, hs hx⟩ : O)) := φ.symm.compactSpace
    set C := (Subtype.val : O → X) '' connectedComponent ⟨x, hs hx⟩
    have hC : IsCompact C := (isCompact_iff_compactSpace.2 hcpt).image continuous_subtype_val
    have hclopen : IsClopen C := ⟨hC.isClosed, hO.isOpenMap_subtype_val _ isOpen_connectedComponent⟩
    rw [show connectedComponent x = C from Subset.antisymm
      (hclopen.connectedComponent_subset ⟨_, mem_connectedComponent, rfl⟩)
      ((isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn)
        |>.subset_connectedComponent ⟨_, mem_connectedComponent, rfl⟩)]
    exact hC

end Canon
