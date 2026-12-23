/-
The circle-valued map by which a framing is turned near a Y-graph.
-/
import Canon.Lemmas.Clasper.IncidenceGraph
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.NodeLoop
import Canon.Lemmas.Manifold3.KKT.Universality.Node.NodePeriods
import Canon.Manifold3.FiniteType

/-!
# The turn of a framing near a Y-graph

The product of the winding functions of some slots of the node has odd degree on the parallel of
a leaf component exactly if the partner slot is among them, and even degree on the parallels of
the components of the node.  So it can be chosen for a framing in such a way that on every
component the loop of the framing is null-homotopic exactly if the degree is odd.

## Main results

* `Manifold3.KKT.exists_memberTurn`.
-/

open Set Module Function Filter Clasper
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Manifold3.KKT

open Node

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

private abbrev V₃ : Type := ℝ × ℂ

section

variable {nl nd nn ne : ℕ} (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)

/-- The place at the other end of the edge at a place. -/
def partnerPlace (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 :=
  ends.symm ((ends x).1, !(ends x).2)

/-- The partner of the partner is the place. -/
theorem partnerPlace_partnerPlace (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    partnerPlace ends (partnerPlace ends x) = x := by
  simp [partnerPlace]

/-- The other place of an edge is the partner. -/
theorem ne_and_edge_eq_iff {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} :
    x ≠ y ∧ (ends x).1 = (ends y).1 ↔ x = partnerPlace ends y := by
  constructor
  · rintro ⟨hne, he⟩
    refine ends.injective ?_
    simp only [partnerPlace, Equiv.apply_symm_apply]
    refine Prod.ext he ?_
    by_contra h
    refine hne (ends.injective (Prod.ext he ?_))
    revert h
    cases (ends x).2 <;> cases (ends y).2 <;> simp
  · rintro rfl
    refine ⟨fun h => ?_, by simp [partnerPlace]⟩
    have := congrArg (fun z => (ends z).2) h
    simp [partnerPlace] at this

/-- In a connected graph with a node and without disk-leaves the partner of a leaf is a slot of a
node. -/
theorem exists_partnerPlace_leaf (hnd : nd = 0) (hc : (incidenceGraph ends).Connected)
    (v₀ : Fin nn) (l : Fin nl) :
    ∃ q : Fin nn × Fin 3, partnerPlace ends (Sum.inl l) = Sum.inr (Sum.inr q) := by
  rcases hp : partnerPlace ends (Sum.inl l) with l' | d | q
  · exfalso
    have hclosed : ∀ c, Relation.ReflTransGen (incidenceGraph ends).Adj (Sum.inl l) c →
        c = Sum.inl l ∨ c = Sum.inl l' := by
      intro c hr
      induction hr with
      | refl => exact Or.inl rfl
      | tail _ hadj ih =>
        obtain ⟨hne, x, y, hx, hy, hxy⟩ := hadj
        have hx' : x = Sum.inl l ∨ x = Sum.inl l' := by
          rcases x with m | d | q <;> rcases ih with rfl | rfl <;>
            simp_all [endConstituent]
        have hyx : y = partnerPlace ends x :=
          (ne_and_edge_eq_iff ends).1 ⟨fun e => hne (hx.symm.trans ((e ▸ rfl :
            endConstituent x = endConstituent y).trans hy)), hxy.symm⟩
        rcases hx' with rfl | rfl
        · rw [hyx, hp] at hy
          exact Or.inr hy.symm
        · rw [hyx, ← hp, partnerPlace_partnerPlace] at hy
          exact Or.inl hy.symm
    have := hclosed (Sum.inr (Sum.inr v₀))
      ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (hc.preconnected _ _))
    simp at this
  · exact (Fin.cast hnd d).elim0
  · exact ⟨q, rfl⟩

end

/-- The support of the turn in an atlas of star charts: the closed solid tori of the components
and the cylinders of the domes at the slots of the nodes. -/
def atlasSupport {M : Type*} {nl nd nn : ℕ} (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) : Set M :=
  (⋃ x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3,
      (fun a : V₃ => χ (endConstituent x) (slotRot (endSlot x) (stdTube a))) ''
        (Icc (-π) π ×ˢ Metric.closedBall (0 : ℂ) 1)) ∪
    ⋃ q : Fin nn × Fin 3, (fun a => χ (Sum.inr (Sum.inr q.1)) (slotRot q.2 a)) '' domeSupport

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E₃ M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
  (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
include h

/-- The winding function of a slot on a circle parallel to a component, and its degree. -/
theorem exists_nodeWindingLoop (v : Fin nn) (k : Fin 3)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ g : C(Circle, Circle), (∀ z : Circle, (g z : ℂ) = nodeWinding χ v k
        (χ (endConstituent x) (slotRot (endSlot x) (stdTube ((z : ℂ).arg, (r : ℂ)))))) ∧
      Circle.degree g =
        if x ≠ Sum.inr (Sum.inr (v, k)) ∧ (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1 then
          (if twist (ends x).1 then 1 else -1) else 0 := by
  let p : ℝ × Circle → V₃ := fun a =>
    slotRot (endSlot x) (stdTube ((a.2 : ℂ).arg, (a.1 : ℂ)))
  have hp : Continuous p := (contDiff_slotRot _).continuous.comp
    (continuous_stdTube_arg continuous_snd (Complex.continuous_ofReal.comp continuous_fst))
  have hnorm : ∀ s ∈ Icc r 1, ‖((s : ℝ) : ℂ)‖ ≤ 1 := fun s hs => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hr0.le.trans hs.1)]
    exact hs.2
  have hne : ∀ s ∈ Icc r 1, ∀ t t' : ℝ, stdTube (t, (s : ℂ)) ≠ stdTube (t', 0) := fun s hs t t' e => by
    have hs0 : 0 < s := hr0.trans_le hs.1
    have h1 := congrArg (fun q : V₃ => ‖q.2 - 1‖) e
    simp only [norm_stdTube_snd_sub_one _ (show (-40 : ℝ) < ((s : ℝ) : ℂ).re by
      simp; linarith), norm_stdTube_snd_sub_one _ (show (-40 : ℝ) < (0 : ℂ).re by norm_num)] at h1
    simp at h1
    linarith
  have hoff : ∀ s ∈ Icc r 1, ∀ t : ℝ,
      χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, (s : ℂ)))) ∉ nodeCore χ v k :=
    fun s hs t => tube_notMem_nodeCore h v k x t (hnorm s hs) (hne s hs t)
  have hdom : MapsTo p (Icc r 1 ×ˢ univ) (chartDomain (endConstituent x)) := fun a ha =>
    slotRot_stdTube_mem_chartDomain_of_norm_le_two x _ ((hnorm a.1 ha.1).trans one_le_two)
  have hc : ContinuousOn (fun a => nodeWinding χ v k (χ (endConstituent x) (p a)))
      (Icc r 1 ×ˢ univ) := fun a ha =>
    ((contMDiffAt_nodeWinding h v k (hoff a.1 ha.1 ((a.2 : ℂ).arg))).continuousAt
      ).comp_continuousWithinAt (f := fun a => χ (endConstituent x) (p a))
      (((h.1 _).continuousOn.comp hp.continuousOn hdom) a ha)
  have hu : ∀ u : unitInterval, r + (u : ℝ) * (1 - r) ∈ Icc r 1 := fun u =>
    ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
  let H : C(unitInterval × Circle, Circle) :=
    ⟨fun a => ⟨nodeWinding χ v k (χ (endConstituent x) (p (r + (a.1 : ℝ) * (1 - r), a.2))),
        mem_sphere_zero_iff_norm.2 (norm_nodeWinding _ _ _)⟩,
      (hc.comp_continuous
        (by fun_prop : Continuous fun a : unitInterval × Circle =>
          ((r + (a.1 : ℝ) * (1 - r), a.2) : ℝ × Circle))
        fun a => ⟨hu a.1, mem_univ _⟩).subtype_mk _⟩
  let g₀ : C(Circle, Circle) := H.comp ((ContinuousMap.const Circle 0).prodMk (ContinuousMap.id _))
  let g₁ : C(Circle, Circle) := H.comp ((ContinuousMap.const Circle 1).prodMk (ContinuousMap.id _))
  refine ⟨g₀, fun z => ?_, ?_⟩
  · show nodeWinding χ v k (χ (endConstituent x)
      (p (r + ((0 : unitInterval) : ℝ) * (1 - r), z))) = _
    simp [p]
  rw [Circle.degree_eq_of_homotopic (g := g₁) ⟨{
    toFun := H
    continuous_toFun := H.continuous
    map_zero_left := fun z => rfl
    map_one_left := fun z => rfl }⟩]
  have hγ : ContMDiff 𝓘(ℝ) (𝓡 3) ∞
      (fun s : ℝ => χ (endConstituent x) (slotRot (endSlot x) (stdTube (s, 1)))) := fun s =>
    ((h.1 _).contMDiffAt ((isOpen_chartDomain _).mem_nhds
      (slotRot_stdTube_mem_chartDomain_of_norm_le_two x s (by simp)))).comp s
      (((contDiff_slotRot _).comp (contDiff_stdTube.comp
        (contDiff_id.prodMk contDiff_const))).contMDiff.contMDiffAt)
  have hF : ∀ s : ℝ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (nodeWinding χ v k)
      (χ (endConstituent x) (slotRot (endSlot x) (stdTube (s, 1)))) := fun s => by
    refine contMDiffAt_nodeWinding h v k ?_
    simpa using hoff 1 ⟨hr1, le_rfl⟩ s
  have hval : ∀ s, (g₁ (Circle.exp s) : ℂ) =
      nodeWinding χ v k (χ (endConstituent x) (slotRot (endSlot x) (stdTube (s, 1)))) := fun s => by
    have hs : stdTube (((Circle.exp s : Circle) : ℂ).arg, 1) = stdTube (s, 1) := by
      refine stdTube_eq_of_exp_eq ?_ 1
      have e := congrArg (fun z : Circle => (z : ℂ)) (Circle.exp_arg (Circle.exp s))
      simp only [Circle.coe_exp] at e ⊢
      exact e
    show nodeWinding χ v k (χ (endConstituent x)
      (p (r + ((1 : unitInterval) : ℝ) * (1 - r), Circle.exp s))) = _
    simp only [p, Set.Icc.coe_one, one_mul, add_sub_cancel, Complex.ofReal_one, hs]
  have e := (loopIntegral_angularForm (norm_nodeWinding v k) hγ hF g₁ hval).symm.trans
    (loopIntegral_parallel h v k x)
  split_ifs at e ⊢ <;> exact_mod_cast e

/-- The product of the winding functions of some slots on a circle parallel to a component, and
the parity of its degree. -/
theorem exists_turnLoop (S : Finset (Fin nn × Fin 3)) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ g : C(Circle, Circle), (∀ z : Circle, (g z : ℂ) = ∏ q ∈ S, nodeWinding χ q.1 q.2
        (χ (endConstituent x) (slotRot (endSlot x) (stdTube ((z : ℂ).arg, (r : ℂ)))))) ∧
      (Even (Circle.degree g) ↔ ∀ q ∈ S, x ≠ partnerPlace ends (Sum.inr (Sum.inr q))) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, fun z => by simp, ?_⟩
    rw [show (1 : C(Circle, Circle)) = ContinuousMap.const Circle 1 from rfl, Circle.degree_const]
    simp
  | insert q S hq ih =>
    obtain ⟨g, hg, hgd⟩ := ih
    obtain ⟨v, k⟩ := q
    obtain ⟨f, hf, hfd⟩ := exists_nodeWindingLoop h v k x hr0 hr1
    refine ⟨f * g, fun z => ?_, ?_⟩
    · rw [Finset.prod_insert hq, ← hf z, ← hg z]
      rfl
    rw [degree_mul_eq, hfd, Finset.forall_mem_insert, Int.even_add, hgd]
    by_cases hx : x = partnerPlace ends (Sum.inr (Sum.inr (v, k)))
    · rw [if_pos ((ne_and_edge_eq_iff ends).2 hx)]
      have hall : ∀ q ∈ S, x ≠ partnerPlace ends (Sum.inr (Sum.inr q)) := fun q' hq' e => by
        refine hq ?_
        have := congrArg (partnerPlace ends) (hx.symm.trans e)
        simp only [partnerPlace_partnerPlace, Sum.inr.injEq] at this
        rwa [this]
      simp only [hx, ne_eq, not_true, false_and, iff_false]
      intro hev
      have := hev.2 (fun q hq' => hx ▸ hall q hq')
      split_ifs at this <;> simp at this
    · rw [if_neg fun e => hx ((ne_and_edge_eq_iff ends).1 e)]
      simp [hx]

omit [T2Space M] in
/-- The support is a compact subset of the charts containing the closed solid tori, outside which
all winding functions are one. -/
theorem atlasSupport_spec :
    IsCompact (atlasSupport χ) ∧ atlasSupport χ ⊆ (⋃ c, χ c '' chartDomain c) ∧
      (∀ x t, ∀ w : ℂ, ‖w‖ ≤ 1 →
        χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) ∈ atlasSupport χ) ∧
      ∀ v k, ∀ p ∉ atlasSupport χ, nodeWinding χ v k p = 1 := by
  have hT : ∀ x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3, ∀ a ∈ Icc (-π) π ×ˢ Metric.closedBall (0 : ℂ) 1,
      slotRot (endSlot x) (stdTube a) ∈ chartDomain (endConstituent x) := fun x a ha =>
    slotRot_stdTube_mem_chartDomain_of_norm_le_two x a.1
      ((mem_closedBall_zero_iff.1 ha.2).trans one_le_two)
  refine ⟨IsCompact.union (isCompact_iUnion fun x => ?_)
    (isCompact_iUnion fun q => ?_), union_subset (iUnion_subset fun x => ?_)
    (iUnion_subset fun q => ?_), fun (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) t w hw => Or.inl (mem_iUnion.2 ⟨x, ?_⟩),
    fun v k p hp => nodeWinding_eq_one h v k fun e => hp (Or.inr (mem_iUnion.2 ⟨(v, k), e⟩))⟩
  · exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
      ((h.1 _).continuousOn.comp
        ((contDiff_slotRot _).comp contDiff_stdTube).continuous.continuousOn (hT x))
  · exact isCompact_domeSupport.image_of_continuousOn ((h.1 _).continuousOn.comp
      (contDiff_slotRot _).continuous.continuousOn fun a ha =>
        slotRot_mem_nodeDomain_of_mem_windingBox q.2 (domeSupport_subset_windingBox ha))
  · rintro _ ⟨a, ha, rfl⟩
    exact mem_iUnion.2 ⟨_, mem_image_of_mem _ (hT x a ha)⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact mem_iUnion.2 ⟨_, mem_image_of_mem _
      (slotRot_mem_nodeDomain_of_mem_windingBox q.2 (domeSupport_subset_windingBox ha))⟩
  · refine ⟨((Complex.exp ((t : ℂ) * Complex.I)).arg, w),
      ⟨⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, mem_closedBall_zero_iff.2 hw⟩, ?_⟩
    show χ (endConstituent x) (slotRot (endSlot x) (stdTube _)) = _
    rw [stdTube_eq_of_exp_eq ?_ w]
    have e := Complex.norm_mul_exp_arg_mul_I (Complex.exp ((t : ℂ) * Complex.I))
    rwa [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at e

end Manifold3.KKT

namespace Manifold3.KKT

open Node

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E₃ M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}
  {G : GraphClasper o γ} {U V : Set M} {κ : Fin G.numEdges × Bool → V₃ → M}

omit [T2Space M] in
/-- The set `K` is the support of an atlas which gives the neighbourhood and the solid tori of the
Y-graph. -/
def IsMemberSupport (G : GraphClasper o γ) (U : Set M) (κ : Fin G.numEdges × Bool → V₃ → M)
    (K : Set M) : Prop :=
  ∃ (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool) (twist : Fin G.numEdges → Bool)
    (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M),
    IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ ∧
      U = (⋃ c, χ c '' chartDomain c) ∧
      (∀ x t w, ‖w‖ ≤ 1 →
        κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) ∧
      K = atlasSupport χ

omit [T2Space M] in
/-- A support is compact, lies in the open neighbourhood and contains the closed solid tori. -/
theorem IsMemberSupport.spec {K : Set M} (hK : IsMemberSupport G U κ K) :
    IsOpen U ∧ IsCompact K ∧ K ⊆ U ∧ ∀ c t, ∀ w : ℂ, ‖w‖ ≤ 1 → κ c (t, w) ∈ K := by
  obtain ⟨ends, twist, χ, h, rfl, hκ, rfl⟩ := hK
  obtain ⟨h1, h2, h3, -⟩ := atlasSupport_spec h
  refine ⟨h.isOpen_iUnion_image, h1, h2, fun c t w hw => ?_⟩
  obtain ⟨x, rfl⟩ := ends.surjective c
  rw [hκ x t w hw]
  exact h3 x t w hw

/-- **The turn of a framing near a Y-graph.** For every framing of the neighbourhood a map to the
circle is one outside the support, is smooth off the cores and has on every parallel a degree of
the parity for which the turned framing extends over the new solid torus. -/
theorem exists_memberTurn (hY : G.IsYGraph) {K : Set M} (hS : IsMemberSupport G U κ K)
    {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (hV : IsOpen V) (hUV : U ⊆ V)
    (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) V)
    (hpos : ∀ x ∈ V, _root_.Orientation.map (Fin (finrank ℝ E₃)) (τ x)
      ((Manifold.Orientation.euclidean 3).toFun 0) = o.toFun x)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ Φ : M → ℂ, (∀ x, ‖Φ x‖ = 1) ∧ (∀ x ∉ K, Φ x = 1) ∧
      (∀ x, (∀ c t, κ c (t, 0) ≠ x) → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ x) ∧
      ∀ c (A : C(Circle, posEndo)), (∀ z : Circle, (A z : V₃ →L[ℝ] V₃) =
          frameCoefficient (κ c) τ ((z : ℂ).arg, (r : ℂ))) →
        ∃ v : C(Circle, Circle), (∀ z : Circle, (v z : ℂ) = Φ (κ c ((z : ℂ).arg, (r : ℂ)))) ∧
          (A.Nullhomotopic ↔ ¬ Even (Circle.degree v)) := by
  classical
  obtain ⟨hn, hl, hd, hconn⟩ := hY
  obtain ⟨ends, twist, χ, h, rfl, hκ, rfl⟩ := hS
  have hg := h.connected_incidenceGraph hconn
  obtain ⟨-, -, -, hK1⟩ := atlasSupport_spec h
  let P : Fin G.numNodes × Fin 3 → Prop := fun q =>
    ∃ l, partnerPlace ends (Sum.inr (Sum.inr q)) = Sum.inl l ∧
      ∀ A : C(Circle, posEndo), (∀ z : Circle, (A z : V₃ →L[ℝ] V₃) =
        frameCoefficient (κ (ends (Sum.inl l))) τ ((z : ℂ).arg, (r : ℂ))) → A.Nullhomotopic
  let S : Finset (Fin G.numNodes × Fin 3) := Finset.univ.filter P
  refine ⟨fun p => ∏ q ∈ S, nodeWinding χ q.1 q.2 p, fun p => ?_,
    fun p hp => Finset.prod_eq_one fun q _ => hK1 q.1 q.2 p hp, fun p hp => ?_,
    fun c A hA => ?_⟩
  · rw [norm_prod]
    exact Finset.prod_eq_one fun q _ => norm_nodeWinding q.1 q.2 p
  · have hone : ∀ q : Fin G.numNodes × Fin 3, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (nodeWinding χ q.1 q.2) p := fun q => by
      refine contMDiffAt_nodeWinding h q.1 q.2 ?_
      rintro ⟨t, ht⟩
      exact hp (ends (Sum.inr (Sum.inr q))) t ((hκ _ t 0 (by simp)).trans ht)
    induction S using Finset.induction_on with
    | empty => simpa using contMDiffAt_const
    | insert q S hq ih =>
      simp only [Finset.prod_insert hq]
      exact contDiff_mul.contMDiff.contMDiffAt.comp p ((hone q).prodMk_space ih)
  obtain ⟨x, rfl⟩ := ends.surjective c
  obtain ⟨v, hv, hvd⟩ := exists_turnLoop h S x hr0 hr1.le
  have hr : ‖(r : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact hr1.le
  refine ⟨v, fun z => by rw [hv z, hκ x _ _ hr], ?_⟩
  rw [hvd]
  rcases x with l | d | ⟨v₀, k⟩
  · obtain ⟨q, hq⟩ := exists_partnerPlace_leaf ends hd hg ⟨0, by omega⟩ l
    have hq' : partnerPlace ends (Sum.inr (Sum.inr q)) = Sum.inl l := by
      rw [← hq, partnerPlace_partnerPlace]
    simp only [not_forall, not_not, exists_prop]
    constructor
    · intro hnull
      refine ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, l, hq', fun B hB => ?_⟩, hq'.symm⟩
      rwa [show B = A from ContinuousMap.ext fun z => Subtype.ext ((hB z).trans (hA z).symm)]
    · rintro ⟨q', hq'S, he⟩
      obtain ⟨-, l', hl', hA'⟩ := Finset.mem_filter.1 hq'S
      obtain rfl : l = l' := Sum.inl_injective (he.trans hl')
      exact hA' A hA
  · exact (Fin.cast hd d).elim0
  · refine iff_of_false (not_nullhomotopic_nodeLoop h v₀ k hV hτ hpos
      (fun p hp => hUV (mem_iUnion.2 ⟨Sum.inr (Sum.inr v₀), mem_image_of_mem _ hp⟩))
      (fun t w hw => hκ _ t w hw) hr0 hr1 A hA) ?_
    rw [not_not]
    intro q hq e
    obtain ⟨-, l, hl', -⟩ := Finset.mem_filter.1 hq
    rw [hl'] at e
    cases e

omit [T2Space M] in
/-- Some point lies in none of the neighbourhoods of a disjoint family of Y-graphs in a compact
manifold, as the neighbourhood of a leaf does not contain the rim of its hole. -/
theorem exists_notMem_neighbourhoods [CompactSpace M] [Nonempty M] {d : ℕ}
    {S : Fin d → GraphClasper o γ} {U : Fin d → Set M}
    {κ : ∀ i, Fin (S i).numEdges × Bool → V₃ → M}
    (hS : ∀ i, (S i).IsYGraph ∧ (S i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) : ∃ x, ∀ i, x ∉ U i := by
  by_contra hall
  simp only [not_exists, not_forall, not_not] at hall
  obtain ⟨i, -⟩ := hall (Classical.arbitrary M)
  obtain ⟨⟨-, hl, -, -⟩, ends, twist, χ, h, hUi, -⟩ := hS i
  let l : Fin (S i).numLeaves := ⟨0, by omega⟩
  set f : ℝ → M := fun t => χ (Sum.inl l) (0, (t : ℂ)) with hf
  have hdom : ∀ t ∈ Ioo (2 / 5 : ℝ) 1, ((0, (t : ℂ)) : V₃) ∈
      chartDomain (Sum.inl l : Fin (S i).numLeaves ⊕ Fin (S i).numDiskLeaves ⊕
        Fin (S i).numNodes) := fun t ht => by
    refine ⟨Or.inl ⟨by simp, ?_⟩, ?_⟩ <;>
      simp only [Complex.norm_real, Real.norm_of_nonneg (show (0 : ℝ) ≤ t by linarith [ht.1])] <;>
      linarith [ht.1, ht.2]
  obtain ⟨x, hx⟩ := exists_clusterPt_of_compactSpace
    (Filter.map f (𝓝[Ioi (2 / 5 : ℝ)] (2 / 5)))
  have hfreq : ∀ W : Set M, IsOpen W → x ∈ W → ∀ a : ℝ, 2 / 5 < a →
      ∃ t ∈ Ioo (2 / 5 : ℝ) a, f t ∈ W := fun W hW hxW a ha => by
    obtain ⟨t, ht1, ht2⟩ := ((Filter.frequently_map.1
      (clusterPt_iff_frequently.1 hx W (hW.mem_nhds hxW))).and_eventually
        (Ioo_mem_nhdsGT ha)).exists
    exact ⟨t, ht2, ht1⟩
  obtain ⟨j, hj⟩ := hall x
  have hjopen : IsOpen (U j) := by
    obtain ⟨-, ends', twist', χ', h', hUj, -⟩ := hS j
    rw [hUj]
    exact h'.isOpen_iUnion_image
  obtain ⟨t, ht, htU⟩ := hfreq _ hjopen hj 1 (by norm_num)
  obtain rfl : i = j := by
    by_contra hne
    exact Set.disjoint_left.1 (hU hne)
      (hUi ▸ mem_iUnion.2 ⟨_, mem_image_of_mem _ (hdom t ht)⟩) htU
  rw [hUi] at hj
  obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hj
  obtain ⟨a, ha, ha'⟩ : ∃ a : ℝ, 2 / 5 < a ∧ (c = Sum.inl l → a < ‖q.2‖) := by
    by_cases hc : c = Sum.inl l
    · subst hc
      exact ⟨(2 / 5 + ‖q.2‖) / 2, by linarith [hq.2], fun _ => by linarith [hq.2]⟩
    · exact ⟨1, by norm_num, fun e => absurd e hc⟩
  let W : Set V₃ := {p | p ∈ chartDomain c ∧ (c = Sum.inl l → a < ‖p.2‖)}
  have hW : IsOpen W := isOpen_iff_mem_nhds.2 fun p hp => by
    by_cases hc : c = Sum.inl l
    · filter_upwards [(isOpen_chartDomain c).mem_nhds hp.1,
        (isOpen_lt continuous_const continuous_snd.norm).mem_nhds (hp.2 hc)] with z hz hz'
        using ⟨hz, fun _ => hz'⟩
    · filter_upwards [(isOpen_chartDomain c).mem_nhds hp.1] with z hz
        using ⟨hz, fun e => absurd e hc⟩
  obtain ⟨t, ht, p, hp, hpt⟩ := hfreq _ (h.isOpen_image c hW fun p hp => hp.1)
    ⟨q, ⟨hq, ha'⟩, rfl⟩ (min a 1) (lt_min ha (by norm_num))
  have ht' : t ∈ Ioo (2 / 5 : ℝ) 1 := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have hnorm : ‖((0, (t : ℂ)) : V₃).2‖ = t := by
    simp [abs_of_pos (show (0 : ℝ) < t by linarith [ht'.1])]
  rcases (h.2.2.2.2.2.2.1 _ _ _ _ hp.1 (hdom t ht')).1 hpt with
    ⟨hc, e⟩ | ⟨y, y', -, -, -, hy', b, hb, -, e⟩
  · have := hp.2 hc
    rw [e, hnorm] at this
    linarith [ht.2, min_le_left a 1]
  · rcases y' with l' | d' | ⟨v, k⟩ <;> simp [endConstituent] at hy'
    have hb' : stdFlip (twist (ends y).1) b = (0, (t : ℂ)) := by
      simpa [endSlot, slotRot_zero_apply] using e.symm
    have hre : (stdFlip (twist (ends y).1) b).2.re = t := by rw [hb']; simp
    linarith [(stdOverlap_stdFlip_mem (twist (ends y).1) hb).2.1, ht'.2]

end Manifold3.KKT

end
