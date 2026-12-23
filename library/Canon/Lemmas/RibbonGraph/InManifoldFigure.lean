/-
The ribbons and coupons of a ribbon graph in an oriented manifold.
-/
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# The figure of a ribbon graph in a manifold

Facts on the ribbons `T.strands` and the coupons `T.coupons` of a ribbon graph `T` of an
oriented manifold, read off a drawing.

* `RibbonGraphB.InManifold.Drawing.mem_strands_graph_iff`: the coloured points of the graph of a
  drawing.
* `RibbonGraphB.InManifold.smul_tangent_mem_strands`,
  `RibbonGraphB.InManifold.add_framing_mem_strands`: with a tangent vector come its positive
  multiples, and with a framing vector its positive multiples and their sums with multiples of
  the tangent vector.
* `RibbonGraphB.InManifold.linearIndependent_of_mem_strands`: the framing vector is not tangent
  to the ribbon.
* `RibbonGraphB.InManifold.eq_of_mem_strands`: a point of a ribbon has one colour and one
  direction.
* `RibbonGraphB.InManifold.mem_coupons_of_isSameCoupon`,
  `RibbonGraphB.InManifold.injective_of_mem_coupons`: a coupon comes with all its
  parametrisations, and it is an embedded square.
* `RibbonGraphB.InManifold.eq_of_support_eq_empty`: there is one ribbon graph without points.
* `RibbonGraphB.InManifold.support_ne_singleton`: a point is not a ribbon graph.
-/

open CategoryTheory MonoidalCategory Set Module
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

namespace InManifold

/-- The coloured points of the graph of a drawing: the images of the points of the ribbons of
the diagram, each with the images under the differential of the embedding of a positive multiple
of the velocity of the ribbon in its direction and of a positive multiple of the framing vector
plus a multiple of the velocity, and with the colour of the ribbon. -/
theorem Drawing.mem_strands_graph_iff (P : Drawing C o)
    {z : Σ x : M, TangentSpace I x × TangentSpace I x × C} :
    z ∈ P.graph.strands ↔ ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = ⟨P.chart (P.diagram.strand r s),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (P.diagram.strand r s)
          ((a * outward (P.diagram.graph.dir r)) • deriv (P.diagram.strand r) s),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (P.diagram.strand r s)
          (b • P.diagram.framing r s + c • deriv (P.diagram.strand r) s),
        P.diagram.colouring.ribbon r⟩ := by
  constructor
  · rintro ⟨z₀, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩

/-- With a tangent vector of a ribbon come its positive multiples. -/
theorem smul_tangent_mem_strands (T : InManifold C o) {x : M} {τ n : TangentSpace I x} {X : C}
    (h : (⟨x, τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands) {t : ℝ}
    (ht : 0 < t) :
    (⟨x, t • τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact absurd h (notMem_empty _)
  obtain ⟨r, s, hs, a, ha, b, hb, c, hz⟩ := P.mem_strands_graph_iff.1 h
  clear h
  cases hz
  refine P.mem_strands_graph_iff.2 ⟨r, s, hs, t * a, mul_pos ht ha, b, hb, c, ?_⟩
  refine sigma_tangent_ext rfl (Prod.ext ?_ rfl)
  set L : (ℝ × ℝ × ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (P.diagram.strand r s)
  show t • L ((a * outward (P.diagram.graph.dir r)) • deriv (P.diagram.strand r) s) =
    L ((t * a * outward (P.diagram.graph.dir r)) • deriv (P.diagram.strand r) s)
  rw [← map_smul, smul_smul, mul_assoc]

/-- With a framing vector of a ribbon come its positive multiples and their sums with multiples
of the tangent vector. -/
theorem add_framing_mem_strands (T : InManifold C o) {x : M} {τ n : TangentSpace I x} {X : C}
    (h : (⟨x, τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands) {b : ℝ}
    (hb : 0 < b) (c : ℝ) :
    (⟨x, τ, b • n + c • τ, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈
      T.strands := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact absurd h (notMem_empty _)
  obtain ⟨r, s, hs, a, ha, b₀, hb₀, c₀, hz⟩ := P.mem_strands_graph_iff.1 h
  clear h
  cases hz
  refine P.mem_strands_graph_iff.2 ⟨r, s, hs, a, ha, b * b₀, mul_pos hb hb₀,
    b * c₀ + c * (a * outward (P.diagram.graph.dir r)), ?_⟩
  refine sigma_tangent_ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  set L : (ℝ × ℝ × ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (P.diagram.strand r s)
  show b • L (b₀ • P.diagram.framing r s + c₀ • deriv (P.diagram.strand r) s) +
      c • L ((a * outward (P.diagram.graph.dir r)) • deriv (P.diagram.strand r) s) =
    L ((b * b₀) • P.diagram.framing r s +
      (b * c₀ + c * (a * outward (P.diagram.graph.dir r))) • deriv (P.diagram.strand r) s)
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  module

/-- The tangent vector and the framing vector of a point of a ribbon are linearly independent:
the tangent vector does not vanish and the framing vector is not tangent to the ribbon. -/
theorem linearIndependent_of_mem_strands (T : InManifold C o) {x : M} {τ n : TangentSpace I x}
    {X : C}
    (h : (⟨x, τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands) :
    LinearIndependent ℝ ![τ, n] := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact absurd h (notMem_empty _)
  obtain ⟨r, s, hs, a, ha, b, hb, c, hz⟩ := P.mem_strands_graph_iff.1 h
  clear h
  cases hz
  obtain ⟨A, hA, -⟩ := P.preservesAt_chart _
    (P.support_subset_nhd (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩)))
  have hind := P.diagram.framing_independent r s hs
  rw [LinearIndependent.pair_iff] at hind ⊢
  intro u w huw
  set L : (ℝ × ℝ × ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (P.diagram.strand r s)
  have hLinj : Function.Injective L := fun v v' hvv' =>
    A.injective ((hA v).trans (hvv'.trans (hA v').symm))
  have huw' : L (u • ((a * outward (P.diagram.graph.dir r)) • deriv (P.diagram.strand r) s) +
      w • (b • P.diagram.framing r s + c • deriv (P.diagram.strand r) s)) = L 0 := by
    rw [map_add, L.map_smul u, L.map_smul w, map_zero]
    exact huw
  have h0 := hLinj huw'
  have h1 : (u * (a * outward (P.diagram.graph.dir r)) + w * c) • deriv (P.diagram.strand r) s +
      (w * b) • P.diagram.framing r s = 0 := by
    refine Eq.trans ?_ h0
    module
  obtain ⟨h2, h3⟩ := hind _ _ h1
  have hw : w = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact h
    · exact absurd h hb.ne'
  rw [hw, zero_mul, add_zero] at h2
  have hout : outward (P.diagram.graph.dir r) ≠ 0 := by
    cases P.diagram.graph.dir r <;> simp [outward]
  rcases mul_eq_zero.1 h2 with h | h
  · exact ⟨h, hw⟩
  · exact absurd h (mul_ne_zero ha.ne' hout)

/-- **A point of a ribbon has one colour and one direction.**  Two coloured points of a ribbon
graph at the same point of the manifold have the same colour, and the tangent vector of one is a
positive multiple of the tangent vector of the other. -/
theorem eq_of_mem_strands (T : InManifold C o) {x : M} {τ n τ' n' : TangentSpace I x}
    {X X' : C}
    (h : (⟨x, τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands)
    (h' : (⟨x, τ', n', X'⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands) :
    X = X' ∧ ∃ t : ℝ, 0 < t ∧ τ' = t • τ := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact absurd h (notMem_empty _)
  obtain ⟨r, s, hs, a, ha, b, hb, c, hz⟩ := P.mem_strands_graph_iff.1 h
  obtain ⟨r', s', hs', a', ha', b', hb', c', hz'⟩ := P.mem_strands_graph_iff.1 h'
  clear h h'
  have hmem : ∀ (r : Fin P.diagram.graph.ribbons) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      P.diagram.strand r s ∈ P.nhd := fun r s hs =>
    P.support_subset_nhd (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩))
  have hx : P.chart (P.diagram.strand r s) = P.chart (P.diagram.strand r' s') :=
    (congrArg Sigma.fst hz).symm.trans (congrArg Sigma.fst hz')
  have hp : P.diagram.strand r s = P.diagram.strand r' s' :=
    P.injOn_chart (hmem r s hs) (hmem r' s' hs') hx
  obtain ⟨rfl, hss⟩ := P.diagram.strand_injective r r' s s' hs hs' hp
  -- the velocities at the two parameters agree
  have hd : deriv (P.diagram.strand r) s' = deriv (P.diagram.strand r) s := by
    rcases hss with rfl | ⟨han, habs⟩
    · rfl
    · have hper := (P.diagram.annular_periodic r han).1
      have hstep : ∀ y : ℝ, deriv (P.diagram.strand r) (y + 1) = deriv (P.diagram.strand r) y := by
        intro y
        rw [← deriv_comp_add_const]
        congr 1
        funext y'
        exact hper y'
      rcases (abs_eq zero_le_one).1 habs with h1 | h1
      · have e : s = s' + 1 := by linarith
        rw [e, hstep]
      · have e : s' = s + 1 := by linarith
        rw [e, hstep]
  -- the tangent vectors, read in the model vector space
  set L : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) →L[ℝ] E := fun p => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart p
  have e1 : (τ : E) = L (P.diagram.strand r s)
      ((a * outward (P.diagram.graph.dir r)) • deriv (P.diagram.strand r) s) :=
    congrArg (fun z : Σ x : M, TangentSpace I x × TangentSpace I x × C => (z.2.1 : E)) hz
  have e2 : (τ' : E) = L (P.diagram.strand r s')
      ((a' * outward (P.diagram.graph.dir r)) • deriv (P.diagram.strand r) s') :=
    congrArg (fun z : Σ x : M, TangentSpace I x × TangentSpace I x × C => (z.2.1 : E)) hz'
  have e3 : X = P.diagram.colouring.ribbon r :=
    congrArg (fun z : Σ x : M, TangentSpace I x × TangentSpace I x × C => z.2.2.2) hz
  have e4 : X' = P.diagram.colouring.ribbon r :=
    congrArg (fun z : Σ x : M, TangentSpace I x × TangentSpace I x × C => z.2.2.2) hz'
  have key : ∀ u u' : E,
      u = L (P.diagram.strand r s)
        ((a * outward (P.diagram.graph.dir r)) • deriv (P.diagram.strand r) s) →
      u' = L (P.diagram.strand r s')
        ((a' * outward (P.diagram.graph.dir r)) • deriv (P.diagram.strand r) s') →
      u' = (a' / a) • u := by
    intro u u' hu hu'
    rw [hu', hu, ← hp, hd, ← map_smul, smul_smul]
    congr 2
    field_simp
  exact ⟨e3.trans e4.symm, a' / a, div_pos ha' ha, key τ τ' e1 e2⟩

/-- A coupon of a ribbon graph is an embedded square: it is continuous and injective. -/
theorem injective_of_mem_coupons (T : InManifold C o) {w : unitSquare → M} {f : Arrow C}
    (h : (w, f) ∈ T.coupons) : Function.Injective w ∧ Continuous w := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact absurd h (notMem_empty _)
  obtain ⟨w₀, ⟨c, rfl⟩, -, ρ, hρ, -, -⟩ := h
  have hmem : ∀ q : unitSquare, P.diagram.plaque c (q : ℝ × ℝ) ∈ P.nhd := fun q =>
    P.support_subset_nhd (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ q.2⟩))
  have hw : w = fun q : unitSquare => P.chart (P.diagram.plaque c (ρ q : ℝ × ℝ)) := funext hρ
  rw [hw]
  constructor
  · intro q q' hqq'
    have h1 := P.injOn_chart (hmem (ρ q)) (hmem (ρ q')) hqq'
    have h2 := (P.diagram.plaque_injective c c _ _ (ρ q).2 (ρ q').2 h1).2
    exact ρ.injective (Subtype.ext h2)
  · refine P.continuousOn_chart.comp_continuous ?_ fun q => hmem (ρ q)
    exact (P.diagram.plaque_contDiff c).continuous.comp
      (continuous_subtype_val.comp ρ.continuous)

/-- A ribbon graph without points has no ribbon and no coupon. -/
theorem figure_eq_empty_of_support_eq_empty (T : InManifold C o) (hT : T.support = ∅) :
    T.figure = (∅, ∅) := by
  rw [support_eq_figure] at hT
  obtain ⟨h1, h2⟩ := union_empty_iff.1 hT
  refine Prod.ext (image_eq_empty.1 h1) (eq_empty_iff_forall_notMem.2 fun w hw => ?_)
  have h3 : range w.1 ⊆ ⋃ w ∈ T.coupons, range w.1 :=
    subset_biUnion_of_mem (u := fun w : (unitSquare → M) × Arrow C => range w.1) hw
  rw [h2] at h3
  exact h3 (mem_range_self ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩)

/-- There is one ribbon graph without points: two ribbon graphs of a manifold whose sets of
points are empty are equal. -/
theorem eq_of_support_eq_empty {T T' : InManifold C o} (h : T.support = ∅)
    (h' : T'.support = ∅) : T = T' :=
  ext_figure ((T.figure_eq_empty_of_support_eq_empty h).trans
    (T'.figure_eq_empty_of_support_eq_empty h').symm)

/-- The set of points of a ribbon graph is not a single point: a ribbon and a coupon have more
than one point. -/
theorem support_ne_singleton (T : InManifold C o) (x : M) : T.support ≠ {x} := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · rw [void_support]
    exact fun h => singleton_ne_empty x h.symm
  rw [Drawing.support_graph]
  intro h
  have hx : x ∈ P.chart '' P.diagram.support := by
    rw [h]
    exact mem_singleton x
  obtain ⟨p, hp, -⟩ := hx
  have key : ∀ q q' : ℝ × ℝ × ℝ, q ∈ P.diagram.support → q' ∈ P.diagram.support → q = q' := by
    intro q q' hq hq'
    have h1 : P.chart q ∈ ({x} : Set M) := h ▸ mem_image_of_mem _ hq
    have h2 : P.chart q' ∈ ({x} : Set M) := h ▸ mem_image_of_mem _ hq'
    exact P.injOn_chart (P.support_subset_nhd hq) (P.support_subset_nhd hq')
      (h1.trans h2.symm)
  rcases hp with hp | hp
  · obtain ⟨r, -⟩ := mem_iUnion.1 hp
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h3 := key _ _ (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ h0⟩))
      (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ h2⟩))
    rcases (P.diagram.strand_injective r r 0 (1 / 2) h0 h2 h3).2 with h4 | ⟨-, h4⟩
    · norm_num at h4
    · norm_num at h4
  · obtain ⟨c, -⟩ := mem_iUnion.1 hp
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
    have h1 : ((1 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
    have h3 := key _ _ (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ h0⟩))
      (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ h1⟩))
    have h4 := (P.diagram.plaque_injective c c _ _ h0 h1 h3).2
    have h5 : (0 : ℝ) = 1 := congrArg Prod.fst h4
    norm_num at h5

end InManifold

end RibbonGraphB
