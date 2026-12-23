/-
The thickening of a fat graph completed by circles.
-/
import Canon.Lemmas.Surface.CircleCompletion
import Canon.Lemmas.Surface.FatGraph.StripEnds

/-!
# The completed thickening

The strips of the thickening of a fat graph are half-infinite.  Cut off at height one they form a
compact surface with one boundary circle for each boundary cycle, whose open piece below height one
is again the thickening.

## Main definitions and results

* `Surface.FatGraph.squash`: the thickening is the part of itself below height one.
* `Surface.FatGraph.exists_isCircleCompletion`: the part up to height one is a completion by
  circles.
-/

noncomputable section

open Set Topology unitInterval
open scoped NNReal

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- A point of a half-cylinder by its angle and height. -/
def endPoint (G : FatGraph) (d : G.Dart) (p : AddCircle (G.cyclePeriod d : ℝ) × ℝ≥0) :
    G.Thickening :=
  G.stripPoint d (Quotient.out p.1) p.2

/-- The point over a number taken as an angle. -/
theorem endPoint_coe (d : G.Dart) (x : ℝ) (y : ℝ≥0) : G.endPoint d (x, y) = G.stripPoint d x y := by
  obtain ⟨m, hm⟩ := coe_eq_coe_iff_exists.1 (show (x : AddCircle (G.cyclePeriod d : ℝ)) =
    ((Quotient.out (x : AddCircle (G.cyclePeriod d : ℝ)) : ℝ) : AddCircle (G.cyclePeriod d : ℝ))
    from (Quotient.out_eq _).symm)
  rw [endPoint, ← hm, stripPoint_add_period]

/-- The point depends continuously on angle and height. -/
theorem continuous_endPoint (d : G.Dart) : Continuous (G.endPoint d) := by
  have h : IsQuotientMap (Prod.map (QuotientAddGroup.mk (s := AddSubgroup.zmultiples
      (G.cyclePeriod d : ℝ))) (id : ℝ≥0 → ℝ≥0)) :=
    (QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
  exact h.continuous_iff.2 ((continuous_stripPoint d).congr fun p => (endPoint_coe d p.1 p.2).symm)

/-- The half-cylinders lie at positive height. -/
theorem height_ne_zero {d : G.Dart} {z : G.Thickening} (hz : z ∈ G.endSet d) : G.height z ≠ 0 := by
  induction z using Quot.ind with
  | mk p => exact hz.1

/-- At positive height the point is on the half-cylinder. -/
theorem endPoint_mem_endSet {d : G.Dart} {p : AddCircle (G.cyclePeriod d : ℝ) × ℝ≥0}
    (hp : p.2 ≠ 0) : G.endPoint d p ∈ G.endSet d :=
  stripPoint_mem_endSet hp

/-- Its angle. -/
theorem endCoord_endPoint {d : G.Dart} {p : AddCircle (G.cyclePeriod d : ℝ) × ℝ≥0}
    (hp : p.2 ≠ 0) : G.endCoord d (G.endPoint d p) = p.1 :=
  (endCoord_stripPoint d _ hp).trans (Quotient.out_eq _)

/-- Points of a half-cylinder are given by angle and height. -/
theorem endPoint_endCoord {d : G.Dart} {z : G.Thickening} (hz : z ∈ G.endSet d) :
    G.endPoint d (G.endCoord d z, G.height z) = z :=
  (eq_stripPoint hz (Quotient.out_eq _)).symm

/-- The strips with changed heights. -/
def changeHeight (G : FatGraph) (f : ℝ≥0 → ℝ≥0) (hf : f 0 = 0) : G.Thickening → G.Thickening :=
  Quot.map (fun p => (p.1, p.2.1, f p.2.2)) fun _ _ h => by
    cases h with
    | bottom d t =>
      rw [hf]
      exact .bottom d t
    | side d y => exact .side d (f y)

/-- The changed height. -/
theorem height_changeHeight (f : ℝ≥0 → ℝ≥0) (hf : f 0 = 0) (z : G.Thickening) :
    G.height (G.changeHeight f hf z) = f (G.height z) := by
  induction z using Quot.ind with
  | mk p => rfl

/-- A continuous change of heights is continuous. -/
theorem continuousOn_changeHeight {f : ℝ≥0 → ℝ≥0} (hf : f 0 = 0) {U : Set ℝ≥0} (hU : IsOpen U)
    (hfU : ContinuousOn f U) : ContinuousOn (G.changeHeight f hf) (G.height ⁻¹' U) := by
  refine (isQuotientMap_quot_mk.continuousOn_isOpen_iff (hU.preimage G.height.continuous)).2 ?_
  refine continuous_quot_mk.comp_continuousOn (continuousOn_fst.prodMk
    ((continuous_fst.comp continuous_snd).continuousOn.prodMk ?_))
  exact hfU.comp (continuous_snd.comp continuous_snd).continuousOn fun p hp => hp

/-- The thickening is the part of itself below height one. -/
def squash (G : FatGraph) : G.Thickening ≃ₜ {z : G.Thickening // G.height z < 1} where
  toFun z := ⟨G.changeHeight (fun y => y / (1 + y)) (by simp) z, by
    rw [height_changeHeight, div_lt_one (by positivity)]
    exact lt_one_add _⟩
  invFun z := G.changeHeight (fun y => y / (1 - y)) (by simp) z.1
  left_inv := by
    rintro ⟨d, t, y⟩
    refine congrArg (fun y => Thickening.mk d t y) ?_
    have h : (1 : ℝ≥0) - y / (1 + y) = 1 / (1 + y) := by
      rw [tsub_eq_iff_eq_add_of_le (div_le_one_of_le₀ (le_add_of_nonneg_left zero_le) zero_le),
        ← add_div, div_self (by positivity)]
    show y / (1 + y) / (1 - y / (1 + y)) = y
    rw [h]
    field_simp
  right_inv := by
    rintro ⟨⟨d, t, y⟩, hy⟩
    refine Subtype.ext (congrArg (fun y => Thickening.mk d t y) ?_)
    have hy' : y < 1 := hy
    have h0 : (1 : ℝ≥0) - y ≠ 0 := (tsub_pos_of_lt hy').ne'
    have h : (1 : ℝ≥0) + y / (1 - y) = 1 / (1 - y) := by
      rw [eq_div_iff h0, add_mul, div_mul_cancel₀ _ h0, one_mul, tsub_add_cancel_of_le hy'.le]
    show y / (1 - y) / (1 + y / (1 - y)) = y
    rw [h]
    field_simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h := continuousOn_changeHeight (G := G) (f := fun y => y / (1 + y)) (by simp) isOpen_univ
      (continuousOn_id.div (by fun_prop) fun y _ => by positivity)
    exact continuousOn_univ.1 h
  continuous_invFun := by
    have h := continuousOn_changeHeight (G := G) (f := fun y => y / (1 - y)) (by simp)
      (isOpen_Iio (a := 1))
      (continuousOn_id.div (by fun_prop) fun y hy => (tsub_pos_of_lt hy).ne')
    exact h.comp_continuous continuous_subtype_val fun z => z.2

/-- The part of the thickening up to height one is the part below height one completed by
circles, one for each boundary cycle. -/
theorem exists_isCircleCompletion (G : FatGraph) :
    ∃ (κ : Type) (_ : TopologicalSpace κ) (_ : DiscreteTopology κ) (_ : Finite κ)
      (c : κ × Circle × ℝ≥0 → {z : G.Thickening // G.height z ≤ 1}),
      IsCircleCompletion (fun z : {z : G.Thickening // G.height z < 1} => ⟨z.1, z.2.le⟩) c := by
  let r : Setoid G.Dart := ⟨G.OnCycle, onCycle_refl, OnCycle.symm, OnCycle.trans⟩
  let κ := Quotient r
  let top : TopologicalSpace κ := ⊥
  have hd : DiscreteTopology κ := ⟨rfl⟩
  have hfin : Finite κ := Quotient.finite r
  let e : ∀ k : κ, AddCircle (G.cyclePeriod k.out : ℝ) ≃ₜ Circle := fun k =>
    AddCircle.homeomorphCircle (Nat.cast_ne_zero.2 (cyclePeriod_pos k.out).ne')
  have hpos : ∀ y : ℝ≥0, (1 + y)⁻¹ ≠ 0 := fun y => by positivity
  let c₀ : κ × Circle × ℝ≥0 → G.Thickening := fun p =>
    G.endPoint p.1.out ((e p.1).symm p.2.1, (1 + p.2.2)⁻¹)
  have hc₀ : ∀ p, G.height (c₀ p) = (1 + p.2.2)⁻¹ := fun p => rfl
  have hle : ∀ p, G.height (c₀ p) ≤ 1 := fun p => by
    rw [hc₀]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right zero_le)
  let c : κ × Circle × ℝ≥0 → {z : G.Thickening // G.height z ≤ 1} := fun p => ⟨c₀ p, hle p⟩
  -- the coordinates of a point of a half-cylinder
  let g : κ → G.Thickening → κ × Circle × ℝ≥0 := fun k z =>
    (k, e k (G.endCoord k.out z), (G.height z)⁻¹ - 1)
  have hgc : ∀ k, ContinuousOn (g k) (G.endSet k.out) := fun k => by
    refine continuousOn_const.prodMk (((e k).continuous.comp_continuousOn
      (continuousOn_endCoord _)).prodMk ?_)
    exact (G.height.continuous.continuousOn.inv₀ fun z hz => height_ne_zero hz).sub
      continuousOn_const
  have hcg : ∀ p, g p.1 (c₀ p) = p := fun p => by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show e p.1 (G.endCoord p.1.out (c₀ p)) = p.2.1
      rw [endCoord_endPoint (hpos _), Homeomorph.apply_symm_apply]
    · show (G.height (c₀ p))⁻¹ - 1 = p.2.2
      rw [hc₀, inv_inv, add_tsub_cancel_left]
  have hgc' : ∀ k, ∀ z ∈ G.endSet k.out, G.height z ≤ 1 → c₀ (g k z) = z := fun k z hz h => by
    have h1 : 1 + ((G.height z)⁻¹ - 1) = (G.height z)⁻¹ := add_tsub_cancel_of_le
      ((one_le_inv₀ (pos_iff_ne_zero.2 (height_ne_zero hz))).2 h)
    show G.endPoint k.out ((e k).symm (e k (G.endCoord k.out z)), (1 + ((G.height z)⁻¹ - 1))⁻¹) = z
    rw [Homeomorph.symm_apply_apply, h1, inv_inv, endPoint_endCoord hz]
  have hce : ∀ p, c₀ p ∈ G.endSet p.1.out := fun p => endPoint_mem_endSet (hpos _)
  refine ⟨κ, top, hd, hfin, c, ?_, .of_continuous_injective_isOpenMap ?_ ?_ ?_, ?_⟩
  · refine .of_continuous_injective_isOpenMap (by fun_prop)
      (fun y y' h => Subtype.ext (congrArg (fun z => z.1) h)) fun U hU => ?_
    obtain ⟨V, hV, rfl⟩ := hU
    have h : (fun z : {z : G.Thickening // G.height z < 1} =>
        (⟨z.1, z.2.le⟩ : {z : G.Thickening // G.height z ≤ 1})) '' (Subtype.val ⁻¹' V) =
        Subtype.val ⁻¹' (V ∩ G.height ⁻¹' Iio 1) := by
      ext z
      exact ⟨fun ⟨y, hy, h⟩ => h ▸ ⟨hy, y.2⟩, fun h => ⟨⟨z.1, h.2⟩, h.1, rfl⟩⟩
    rw [h]
    exact (hV.inter (isOpen_Iio.preimage G.height.continuous)).preimage continuous_subtype_val
  · refine Continuous.subtype_mk (continuous_prod_of_discrete_left.2 fun k => ?_) _
    have h : Continuous fun q : Circle × ℝ≥0 => ((e k).symm q.1, (1 + q.2)⁻¹) :=
      ((e k).symm.continuous.comp continuous_fst).prodMk
        ((continuous_const.add continuous_snd).inv₀ fun q =>
          (add_pos_of_pos_of_nonneg one_pos zero_le).ne')
    exact (continuous_endPoint k.out).comp h
  · intro p q h
    have h1 : c₀ p = c₀ q := congrArg Subtype.val h
    have h2 : p.1 = q.1 := by
      have := onCycle_of_mem_endSet (hce p) (h1 ▸ hce q)
      rw [← p.1.out_eq, ← q.1.out_eq]
      exact Quotient.sound this
    rw [← hcg p, ← hcg q, h1, h2]
  · intro U hU
    have h : c '' U = Subtype.val ⁻¹' ⋃ k, (G.endSet k.out ∩ g k ⁻¹' U) := by
      ext z
      simp only [mem_image, mem_preimage, mem_iUnion, mem_inter_iff]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.1, hce p, ((hcg p).symm ▸ hp : g p.1 (c₀ p) ∈ U)⟩
      · rintro ⟨k, hk, hU⟩
        exact ⟨_, hU, Subtype.ext (hgc' k _ hk z.2)⟩
    rw [h]
    exact (isOpen_iUnion fun k => (hgc k).isOpen_inter_preimage (isOpen_endSet _) hU).preimage
      continuous_subtype_val
  · intro z
    constructor
    · rintro ⟨y, rfl⟩ k u h
      have h1 : (1 + (0 : ℝ≥0))⁻¹ = G.height y.1 := congrArg (fun z => G.height z.1) h
      rw [add_zero, inv_one] at h1
      exact absurd y.2 h1.symm.not_lt
    · intro h
      rcases z.2.lt_or_eq with hz | hz
      · exact ⟨⟨z.1, hz⟩, rfl⟩
      · obtain ⟨d, hd⟩ := exists_mem_endSet (z := z.1) (by rw [hz]; exact one_ne_zero)
        have hk : z.1 ∈ G.endSet (Quotient.mk r d).out :=
          mem_endSet_of_onCycle (Quotient.mk_out (s := r) d) hd
        refine absurd (Subtype.ext ?_)
          (h (Quotient.mk r d) (e _ (G.endCoord (Quotient.mk r d).out z.1)))
        refine Eq.trans ?_ (hgc' _ _ hk z.2)
        show c₀ _ = c₀ (_, _, (G.height z.1)⁻¹ - 1)
        rw [hz, inv_one, tsub_self]

end FatGraph

end Surface

end
