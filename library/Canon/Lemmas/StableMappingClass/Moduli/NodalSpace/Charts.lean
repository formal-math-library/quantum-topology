/-
The nodal curve of a stable curve is a complex curve with nodes.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Glued
import Canon.Lemmas.StableMappingClass.Moduli.NodalSpace.Axial

/-!
# Charts of the nodal curve

Identifying the two branches of every node of a stable curve gives a space which near every point
looks like an open part of the node `x y = 0`: holomorphic coordinates at the two branches of a
node are the coordinates on the two axes.

## Main results

* `StableMappingClass.NodalSpace.exists_discChart`: holomorphic coordinates onto a disc.
* `StableMappingClass.NodalSpace.exists_gluedChart`: charts of the nodal curve with values in the
  node.
* `StableMappingClass.NodalSpace.gluedChartedSpace`, `hasGroupoid_glued`: the nodal curve is a
  complex curve with nodes.
-/

open Filter Function Set Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.NodalSpace

/-- A map is continuous at a point of the node if its restrictions to the axes are. -/
theorem continuousAt_of_axis {Y : Type*} [TopologicalSpace Y] {f : Node → Y} {p : Node}
    (h : ∀ i, coord (!i) p = 0 → ContinuousAt (fun z => f (axis i z)) (coord i p)) :
    ContinuousAt f p := by
  have key : ∀ i, Tendsto f (𝓝[{q | coord (!i) q = 0}] p) (𝓝 (f p)) := fun i => by
    by_cases hp : coord (!i) p = 0
    · have h1 := ((h i hp).tendsto.comp (continuous_coord i).continuousAt.tendsto).mono_left
        (nhdsWithin_le_nhds (s := {q | coord (!i) q = 0}))
      rw [axis_coord hp] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      rw [comp_apply, axis_coord hq]
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 (by
        rwa [(isClosed_eq (continuous_coord _) continuous_const).closure_eq])]
      exact tendsto_bot
  have hU : {q | coord (!false) q = 0} ∪ {q | coord (!true) q = 0} = univ :=
    eq_univ_of_forall fun q => (exists_coord_eq_zero q).elim fun i hi => by
      cases i
      exacts [Or.inl hi, Or.inr hi]
  rw [ContinuousAt, ← nhdsWithin_univ, ← hU, nhdsWithin_union]
  exact (key false).sup (key true)

section Quotient

variable {X Q : Type*} [TopologicalSpace X] [TopologicalSpace Q] {π : X → Q}

/-- Two coordinates of `X` **describe** a quotient of `X` as the open part `B` of the node: their
values are the points of `B` on the two axes, and the quotient map identifies the points with the
same image in the node. -/
structure Describes (π : X → Q) (φ : Bool → OpenPartialHomeomorph X ℂ) (B : Set Node) : Prop where
  isOpen : IsOpen B
  mem_iff : ∀ i z, axis i z ∈ B ↔ z ∈ (φ i).target
  exists_mem : ∀ i, ∀ x ∈ (φ i).source, ∀ y, π x = π y → ∃ j, y ∈ (φ j).source
  eq_iff : ∀ i, ∀ x ∈ (φ i).source, ∀ j, ∀ y ∈ (φ j).source,
    π x = π y ↔ axis i (φ i x) = axis j (φ j y)

/-- Two coordinates that describe a quotient as a part of the node give a chart of it. -/
theorem Describes.exists_chart {φ : Bool → OpenPartialHomeomorph X ℂ} {B : Set Node}
    (h : Describes π φ B) (hπ : IsQuotientMap π) :
    ∃ c : OpenPartialHomeomorph Q Node, (∀ x, π x ∈ c.source ↔ ∃ i, x ∈ (φ i).source) ∧
      ∀ i, ∀ x ∈ (φ i).source, c (π x) = axis i (φ i x) := by
  obtain ⟨hB, hφ, hsat, heq⟩ := h
  choose s hs using exists_coord_eq_zero
  have hB' : ∀ p ∈ B, ∃ i, ∃ x ∈ (φ i).source, p = axis i (φ i x) ∧
      π ((φ (s p)).symm (coord (s p) p)) = π x := fun p hp => by
    have h1 : coord (s p) p ∈ (φ (s p)).target := by rwa [← hφ, axis_coord (hs p)]
    exact ⟨s p, _, (φ (s p)).map_target h1, by rw [(φ (s p)).right_inv h1, axis_coord (hs p)], rfl⟩
  let ψ : Node → Q := fun p => π ((φ (s p)).symm (coord (s p) p))
  have hψ : ∀ i, ∀ x ∈ (φ i).source, axis i (φ i x) ∈ B ∧ ψ (axis i (φ i x)) = π x := by
    intro i x hx
    have h1 : axis i (φ i x) ∈ B := (hφ _ _).2 ((φ i).map_source hx)
    obtain ⟨j, y, hy, hxy, h2⟩ := hB' _ h1
    exact ⟨h1, h2.trans ((heq i x hx j y hy).2 hxy).symm⟩
  have hinj : InjOn ψ B := by
    intro p hp q hq hpq
    obtain ⟨i, x, hx, rfl, h1⟩ := hB' p hp
    obtain ⟨j, y, hy, rfl, h2⟩ := hB' q hq
    exact (heq i x hx j y hy).1 (h1.symm.trans (hpq.trans h2))
  have hcont : ContinuousOn ψ B := by
    refine fun p hp => (continuousAt_of_axis fun i hi => ?_).continuousWithinAt
    have h1 : coord i p ∈ (φ i).target := by rwa [← hφ, axis_coord hi]
    have h2 : ContinuousAt (fun z => π ((φ i).symm z)) (coord i p) :=
      hπ.continuous.continuousAt.comp ((φ i).continuousAt_symm h1)
    refine h2.congr ?_
    filter_upwards [(φ i).open_target.mem_nhds h1] with z hz
    have h3 := (hψ i _ ((φ i).map_target hz)).2
    rw [(φ i).right_inv hz] at h3
    exact h3.symm
  have hopen : IsOpenMap (B.domRestrict ψ) := fun T hT => by
    obtain ⟨T', hT', rfl⟩ := isOpen_induced_iff.1 hT
    rw [image_domRestrict, ← hπ.isOpen_preimage]
    have h1 : π ⁻¹' (ψ '' (T' ∩ B)) =
        ⋃ i, (φ i).source ∩ φ i ⁻¹' (axis i ⁻¹' (T' ∩ B)) := by
      ext x
      simp only [mem_preimage, mem_image, mem_iUnion, mem_inter_iff]
      constructor
      · rintro ⟨p, ⟨hpT, hpB⟩, hpx⟩
        obtain ⟨i, y, hy, rfl, h1⟩ := hB' p hpB
        obtain ⟨j, hj⟩ := hsat i y hy x (h1.symm.trans hpx)
        have h2 := (heq i y hy j x hj).1 (h1.symm.trans hpx)
        exact ⟨j, hj, h2 ▸ hpT, h2 ▸ hpB⟩
      · rintro ⟨i, hx, h2⟩
        exact ⟨_, h2, (hψ i x hx).2⟩
    rw [h1]
    exact isOpen_iUnion fun i =>
      (φ i).isOpen_inter_preimage ((hT'.inter hB).preimage (continuous_axis i))
  have : Nonempty Node := ⟨axis true 0⟩
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict hinj.toPartialEquiv hcont hopen hB
  refine ⟨e.symm, fun x => ⟨?_, ?_⟩, fun i x hx => ?_⟩
  · rintro ⟨p, hp, hpx⟩
    obtain ⟨i, y, hy, -, h1⟩ := hB' p hp
    exact hsat i y hy x (h1.symm.trans hpx)
  · rintro ⟨i, hx⟩
    exact ⟨_, (hψ i x hx).1, (hψ i x hx).2⟩
  · rw [← (hψ i x hx).2]
    exact e.left_inv (hψ i x hx).1

end Quotient

/-- **Every point has a holomorphic coordinate onto a disc** of radius one around a given number,
inside a given neighbourhood. -/
theorem exists_discChart {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {x : X} {W : Set X} (hW : W ∈ 𝓝 x) (a : ℂ) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, x ∈ φ.source ∧ φ.source ⊆ W ∧ φ x = a ∧
      φ.target = ball a 1 := by
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have h1 : e.target ∩ e.symm ⁻¹' W ∈ 𝓝 (e x) := inter_mem
    (e.open_target.mem_nhds (e.map_source hx))
    ((e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds (by rwa [e.left_inv hx]))
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 h1
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  let U : Set X := e.source ∩ e ⁻¹' ball (e x) r
  have hU : IsOpen U := e.isOpen_inter_preimage isOpen_ball
  have hu : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y => a + (e y - e x) / r) U := by
    have h2 : Differentiable ℂ fun z : ℂ => a + (z - e x) / r := by fun_prop
    exact h2.mdifferentiable.comp_mdifferentiableOn
      ((mdifferentiableOn_atlas (chart_mem_atlas ℂ x)).mono inter_subset_left)
  obtain ⟨φ, hφ, hs, ht, hval⟩ := Moduli.Necks.exists_chart_of_injOn hU hu
    (fun y hy z hz hyz => e.injOn hy.1 hz.1 (by
      simpa [div_left_inj' hr0] using hyz)) ⟨x, hx, mem_ball_self hr⟩
  refine ⟨φ, hφ, hs ▸ ⟨hx, mem_ball_self hr⟩, ?_, by simp [hval], ?_⟩
  · rw [hs]
    rintro y ⟨hy, hyr⟩
    simpa [e.left_inv hy] using (hrW hyr).2
  · rw [ht]
    ext z
    constructor
    · rintro ⟨y, ⟨-, hy⟩, rfl⟩
      rw [mem_preimage, mem_ball, dist_eq_norm] at hy
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hr.le, div_lt_one hr]
      exact hy
    · intro hz
      rw [mem_ball, dist_eq_norm] at hz
      have h3 : e x + (z - a) * r ∈ ball (e x) r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.le]
        nlinarith
      refine ⟨e.symm (e x + (z - a) * r), ⟨e.map_target (hrW h3).1, ?_⟩, ?_⟩
      · rw [mem_preimage, e.right_inv (hrW h3).1]
        exact h3
      · simp only
        rw [e.right_inv (hrW h3).1]
        field_simp
        ring

variable {g n : ℕ} {C : StableNodalCurve g n}

/-- Coordinates at the two branches of a node describe a neighbourhood of the node. -/
theorem exists_nodeCoordinates {x : C.carrier} (hx : x ∈ C.branchSet) :
    ∃ (φ : Bool → OpenPartialHomeomorph C.carrier ℂ) (B : Set Node), Describes C.toGlued φ B ∧
      (∀ i, ∀ y ∈ (φ i).source, φ i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier) ∧
      ∃ i, x ∈ (φ i).source := by
  obtain ⟨b, rfl, hb⟩ : ∃ b : Bool → C.carrier, b false = x ∧
      ∀ i, s(b i, b (!i)) ∈ C.nodePairs := by
    obtain ⟨_, hz, y, rfl⟩ := Moduli.mem_branchSet_iff.1 hx
    refine ⟨fun i => bif i then y else x, rfl, fun i => ?_⟩
    cases i
    exacts [hz, Sym2.eq_swap ▸ hz]
  have hbr : ∀ i, b i ∈ C.branchSet := fun i =>
    Moduli.mem_branchSet_iff.2 ⟨_, hb i, Sym2.mem_mk_left _ _⟩
  obtain ⟨U, hU, hdis⟩ := (Moduli.finite_branchSet C).t2_separation
  have hUb : ∀ i, ∀ y ∈ U (b i), y ∈ C.branchSet → y = b i := fun i y hy hyb => by
    by_contra hne
    exact disjoint_left.1 (hdis hyb (hbr i) hne) (hU y).1 hy
  choose φ hφ hbφ hφU hφ0 hφt using fun i =>
    exists_discChart ((hU (b i)).2.mem_nhds (hU (b i)).1) 0
  have hpair : ∀ i, ∀ y ∈ (φ i).source, ∀ z, s(y, z) ∈ C.nodePairs → y = b i ∧ z = b (!i) := by
    intro i y hy z hyz
    obtain rfl := hUb i y (hφU i hy)
      (Moduli.mem_branchSet_iff.2 ⟨_, hyz, Sym2.mem_mk_left _ _⟩)
    exact ⟨rfl, Sym2.congr_right.1 (Moduli.eq_of_mem_nodePairs hyz (hb i)
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))⟩
  refine ⟨φ, {p | ∀ i, coord i p ∈ ball 0 1}, ⟨?_, ?_, ?_, ?_⟩, fun i _ _ => hφ i,
    false, hbφ false⟩
  · rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ball.preimage (continuous_coord i)
  · intro i z
    rw [hφt]
    refine ⟨fun h => by simpa using h i, fun h j => ?_⟩
    by_cases hij : j = i
    · subst hij
      simpa using h
    · rw [coord_axis_of_ne hij]
      exact mem_ball_self one_pos
  · intro i y hy z hyz
    rcases Moduli.toGlued_eq_iff.1 hyz with rfl | h
    exacts [⟨i, hy⟩, ⟨!i, (hpair i y hy z h).2 ▸ hbφ _⟩]
  · intro i y hy j z hz
    by_cases hij : i = j
    · subst hij
      constructor
      · intro h
        rcases Moduli.toGlued_eq_iff.1 h with rfl | h
        · rfl
        · rw [(hpair i y hy z h).1, (hpair i z hz y (Sym2.eq_swap ▸ h)).1]
      · intro h
        have h1 := congrArg (coord i) h
        rw [coord_axis, coord_axis] at h1
        rw [(φ i).injOn hy hz h1]
    · obtain rfl : j = !i := by cases i <;> cases j <;> simp_all
      constructor
      · intro h
        rcases Moduli.toGlued_eq_iff.1 h with rfl | h
        · have h2 : b i ≠ b (!i) := fun h =>
            Moduli.not_isDiag_of_mem_nodePairs (hb i) (Sym2.mk_isDiag_iff.2 h)
          exact (disjoint_left.1 (hdis (hbr _) (hbr _) h2) (hφU i hy) (hφU _ hz)).elim
        · obtain ⟨rfl, rfl⟩ := hpair i y hy z h
          rw [hφ0, hφ0]
          cases i <;> rfl
      · intro h
        have h1 := congrArg (coord i) h
        have h2 := congrArg (coord (!i)) h
        rw [coord_axis, coord_axis_of_ne hij] at h1
        rw [coord_axis, coord_axis_of_ne (Ne.symm hij)] at h2
        rw [(φ i).injOn hy (hbφ i) (h1.trans (hφ0 i).symm),
          (φ (!i)).injOn hz (hbφ _) (h2.symm.trans (hφ0 _).symm)]
        exact Moduli.toGlued_eq_of_mem_nodePairs (hb i)

/-- A coordinate at a smooth point describes a neighbourhood of the point. -/
theorem exists_smoothCoordinates {x : C.carrier} (hx : x ∉ C.branchSet) :
    ∃ (φ : Bool → OpenPartialHomeomorph C.carrier ℂ) (B : Set Node), Describes C.toGlued φ B ∧
      (∀ i, ∀ y ∈ (φ i).source, φ i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier) ∧
      ∃ i, x ∈ (φ i).source := by
  obtain ⟨φ, hφ, hxφ, hφU, -, hφt⟩ := exists_discChart
    ((Moduli.finite_branchSet C).isClosed.isOpen_compl.mem_nhds hx) 2
  have heq : ∀ y ∈ φ.source, ∀ z, C.toGlued y = C.toGlued z → y = z := fun y hy z h =>
    Moduli.eq_of_toGlued_eq (hφU hy) h
  refine ⟨fun i => bif i then φ.restrOpen ∅ isOpen_empty else φ, {p | coord false p ∈ ball 2 1},
    ⟨isOpen_ball.preimage (continuous_coord _), ?_, ?_, ?_⟩, ?_, false, hxφ⟩
  · rintro (_ | _) z
    · simp [hφt]
    · simp [coord_axis_of_ne]
  · rintro (_ | _) y hy z h
    · exact ⟨false, heq y hy z h ▸ hy⟩
    · simp at hy
  · rintro (_ | _) y hy (_ | _) z hz
    · refine ⟨fun h => by rw [heq y hy z h], fun h => ?_⟩
      have h1 := congrArg (coord false) h
      rw [coord_axis, coord_axis] at h1
      rw [φ.injOn hy hz h1]
    · simp at hz
    · simp at hy
    · simp at hy
  · rintro (_ | _) y hy
    · exact hφ
    · simp at hy

/-- **The nodal curve of a stable curve has charts with values in the node**, which are holomorphic
coordinates on the axes near the points of the normalisation. -/
theorem exists_gluedChart (q : C.Glued) : ∃ c : OpenPartialHomeomorph C.Glued Node,
    q ∈ c.source ∧ ∀ x, C.toGlued x ∈ c.source → ∃ i, IsAxialAt C.toGlued c i x := by
  obtain ⟨x, rfl⟩ := Moduli.surjective_toGlued C q
  obtain ⟨φ, B, h, hφ, hx⟩ :=
    (em (x ∈ C.branchSet)).elim exists_nodeCoordinates exists_smoothCoordinates
  obtain ⟨c, hc, hcφ⟩ := h.exists_chart isQuotientMap_quot_mk
  refine ⟨c, (hc x).2 hx, fun y hy => ?_⟩
  obtain ⟨i, hi⟩ := (hc y).1 hy
  exact ⟨i, φ i, hφ i y hi, hi, by
    filter_upwards [(φ i).open_source.mem_nhds hi] with z hz using hcφ i z hz⟩

variable (C) in
/-- The charts of the nodal curve: the ones which are holomorphic coordinates on the axes near the
points of the normalisation. -/
abbrev gluedChartedSpace : ChartedSpace Node C.Glued where
  atlas := {c | ∀ x, C.toGlued x ∈ c.source → ∃ i, IsAxialAt C.toGlued c i x}
  chartAt q := (exists_gluedChart q).choose
  mem_chart_source q := (exists_gluedChart q).choose_spec.1
  chart_mem_atlas q := (exists_gluedChart q).choose_spec.2

variable (C) in
/-- **The nodal curve of a stable curve is a complex curve with nodes.** -/
theorem hasGroupoid_glued : @HasGroupoid _ _ _ _ (gluedChartedSpace C) nodeGroupoid :=
  @HasGroupoid.mk _ _ _ _ (gluedChartedSpace C) _ (symm_trans_mem_nodeGroupoid
    (Moduli.continuous_toGlued C) (Moduli.isClosedMap_toGlued C) (Moduli.surjective_toGlued C))

end StableMappingClass.NodalSpace
