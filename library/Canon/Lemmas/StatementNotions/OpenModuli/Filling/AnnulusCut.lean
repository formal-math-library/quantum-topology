/-
Arcs that cut an annulus into discs.
-/
import Canon.Lemmas.ContinuousLog.CircleLift
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.StripPoint
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Corner

/-!
# Arcs in an annulus

In an annulus the class of an arc depends on the boundary circles of its ends. If disjoint arcs cut
the annulus into discs, one of them joins the two boundary circles: otherwise the angle would have a
continuous choice on a level set that separates the circles. So these arcs and the constant paths
give all classes.

## Main results

* `StatementNotions.OpenModuli.IsCutSystem.union_eq_univ_of_annulus`.
-/

open Set Filter Function Topology Manifold
open scoped unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- A map to the circle has a real logarithm on an open set with simply connected components. -/
theorem exists_angle_of_simplyConnected {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] (u : C(X, Circle)) {W : Set X} (hW : IsOpen W)
    (h : ∀ x ∈ W, SimplyConnectedSpace (connectedComponentIn W x)) :
    ∃ l : X → ℝ, ContinuousOn l W ∧ ∀ x ∈ W, Circle.exp (l x) = u x := by
  have h1 : ∀ C : Set X, IsOpen C → SimplyConnectedSpace C →
      ∃ l : X → ℝ, ContinuousOn l C ∧ ∀ x ∈ C, Circle.exp (l x) = u x := fun C hC hs => by
    classical
    have := hC.locallyPathConnectedSpace
    obtain ⟨a⟩ := PathConnectedSpace.nonempty (X := C)
    obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      (u.comp ⟨((↑) : C → X), continuous_subtype_val⟩) a _ (Circle.exp_arg (u a))
    refine ⟨fun x => if hx : x ∈ C then F ⟨x, hx⟩ else 0, ?_, fun x hx => ?_⟩
    · refine continuousOn_iff_continuous_domRestrict.2 (F.continuous.congr fun x => ?_)
      simp
    · simpa [hx] using congrFun hF ⟨x, hx⟩
  choose! l hl using h1
  refine ⟨fun x => l (connectedComponentIn W x) x, fun x hx => ?_, fun x hx => ?_⟩
  · have h2 := (hl _ hW.connectedComponentIn (h x hx)).1.continuousAt
      (hW.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx))
    refine (h2.congr ?_).continuousWithinAt
    filter_upwards [hW.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx)] with y hy
    rw [connectedComponentIn_eq hy]
  · exact (hl _ hW.connectedComponentIn (h x hx)).2 x (mem_connectedComponentIn hx)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {ι : Type*}

/-- The middle arc of a strip meets the boundary at its ends. -/
theorem Strip.arc_mem_boundary_iff (κ : Strip S) (t : I) :
    κ.arc.1 t ∈ (𝓡∂ 2).boundary S ↔ t = 0 ∨ t = 1 := by
  have h1 := stripPoint_mem_boundary_iff 0 (z := (0, t)) t.2
  rw [stripPoint_zero, projIcc_val, ← κ.isLocalDiffeomorph.preimage_boundary (by simp)] at h1
  refine h1.trans (or_congr ?_ ?_) <;> rw [Subtype.ext_iff] <;> rfl

/-- The boundary circles of an annulus. -/
theorem mem_boundary_annulus_iff (e : S ≃ₜ Circle × I) (x : S) :
    x ∈ (𝓡∂ 2).boundary S ↔ (e x).2 = 0 ∨ (e x).2 = 1 := by
  rw [← TopManifold.boundary_eq_modelBoundary,
    ← TopManifold.mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding,
    TopManifold.boundary_circle_prod_unitInterval]
  rfl

/-- One of the arcs that cut an annulus into discs joins its two boundary circles. -/
theorem IsCutSystem.exists_ne_of_annulus [Finite ι] {κ : ι → Strip S} (h : IsCutSystem κ)
    (e : S ≃ₜ Circle × I) : ∃ i, (e ((κ i).arc.1 0)).2 ≠ (e ((κ i).arc.1 1)).2 := by
  by_contra! hκ
  have : CompactSpace S := e.symm.compactSpace
  have : T2Space S := e.symm.t2Space
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  have hK : ∀ i, IsClosed (range (κ i).arc.1) := fun i =>
    (isCompact_range (κ i).arc.1.continuous).isClosed
  have hend : ∀ i, (e ((κ i).arc.1 0)).2 = 0 ∨ (e ((κ i).arc.1 0)).2 = 1 := fun i =>
    (mem_boundary_annulus_iff e _).1 (κ i).arc.2.1
  -- the arcs at each of the two circles, with the circle
  let K : I → Set S := fun s =>
    {x | (e x).2 = s} ∪ ⋃ i : {i // (e ((κ i).arc.1 0)).2 = s}, range (κ i).arc.1
  have hKc : ∀ s, IsClosed (K s) := fun s =>
    (isClosed_singleton.preimage (by fun_prop : Continuous fun x => (e x).2)).union
      (isClosed_iUnion_of_finite fun i => hK i)
  have hmem : ∀ s : I, s = 0 ∨ s = 1 → ∀ i x, x ∈ range (κ i).arc.1 → (e x).2 = s →
      (e ((κ i).arc.1 0)).2 = s := by
    rintro s hs i _ ⟨t, rfl⟩ rfl
    rcases ((κ i).arc_mem_boundary_iff t).1 ((mem_boundary_annulus_iff e _).2 hs) with rfl | rfl
    · rfl
    · exact hκ i
  have hdisj : Disjoint (K 0) (K 1) := by
    refine disjoint_left.2 ?_
    rintro x (h0 | h0) (h1 | h1)
    · exact zero_ne_one (h0.symm.trans h1)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      exact zero_ne_one ((hmem 0 (.inl rfl) i x hi h0).symm.trans i.2)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h0
      exact zero_ne_one (i.2.symm.trans (hmem 1 (.inr rfl) i x hi h1))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h0
      obtain ⟨j, hj⟩ := mem_iUnion.1 h1
      have hij : (i : ι) ≠ j := fun h => zero_ne_one (i.2.symm.trans (h ▸ j.2))
      exact disjoint_left.1 (h.disjoint hij) hi hj
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed (hKc 0) (hKc 1) hdisj
  obtain ⟨l, hl, hlu⟩ := exists_angle_of_simplyConnected (X := S)
    ⟨fun x => (e x).1, by fun_prop⟩ (isClosed_iUnion_of_finite hK).isOpen_compl h.simplyConnected
  have hW : ∀ x, f x = 1 / 2 → x ∈ (⋃ i, range (κ i).arc.1)ᶜ := fun x hx hx' => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
    rcases hend i with h2 | h2
    · have h3 : f x = 0 := hf0 (.inr (mem_iUnion.2 ⟨⟨i, h2⟩, hi⟩))
      norm_num [h3] at hx
    · have h3 : f x = 1 := hf1 (.inr (mem_iUnion.2 ⟨⟨i, h2⟩, hi⟩))
      norm_num [h3] at hx
  -- the level `1 / 2` separates the circles and has an angle
  let p : C(ℝ × Circle, S) := ⟨fun q => e.symm (q.2, projIcc 0 1 zero_le_one q.1), by fun_prop⟩
  have hp0 : ∀ y, f (p (0, y)) = 0 := fun y => hf0 (.inl (by simp [p]))
  have hp1 : ∀ y, f (p (1, y)) = 1 := fun y => hf1 (.inl (by simp [p]))
  let G : C(ℝ × Circle, ℝ) := ⟨fun q => f (p q) - 1 / 2, by fun_prop⟩
  have hG : ∀ a : G ⁻¹' {0}, p a ∈ (⋃ i, range (κ i).arc.1)ᶜ := fun a => hW _ (sub_eq_zero.1 a.2)
  obtain ⟨w, hw⟩ := Circle.exists_lift_of_separating G (s₁ := 0) (s₂ := 1)
    (fun y => by simp [G, hp0]) (fun y => by norm_num [G, hp1]) (.id Circle)
    ⟨fun a => l (p a), hl.comp_continuous (by fun_prop) hG⟩
    fun a => (hlu _ (hG a)).trans (by simp [p])
  have h1 := Circle.apply_eq_apply_of_exp_eq ⟨fun t : ℝ => w (Circle.exp t) - t, by fun_prop⟩
    (fun s t => by simp [Circle.exp_sub, hw]) 0 (2 * Real.pi)
  have h2 : w 1 = w 1 - 2 * Real.pi := by simpa using h1
  linarith [Real.pi_pos]

/-- In an annulus the class of an arc depends on the boundary circles of its ends. -/
theorem mk_eq_mk_of_annulus (e : S ≃ₜ Circle × I) {γ γ' : Arcs ((𝓡∂ 2).boundary S)}
    (h0 : (e (γ.1 0)).2 = (e (γ'.1 0)).2) (h1 : (e (γ.1 1)).2 = (e (γ'.1 1)).2) :
    (.mk γ : ArcClass ((𝓡∂ 2).boundary S)) = .mk γ' := by
  have key : ∀ γ : C(I, S), ∃ θ : C(I, ℝ), ∀ t, Circle.exp (θ t) = (e (γ t)).1 := fun γ => by
    obtain ⟨θ, hθ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts
      ⟨fun t => (e (γ t)).1, by fun_prop⟩ _ (Circle.exp_arg _).symm
    exact ⟨θ, congrFun hθ⟩
  obtain ⟨θ, hθ⟩ := key γ.1
  obtain ⟨θ', hθ'⟩ := key γ'.1
  let c : I → I → I → I := fun s a b => ⟨(1 - s) * a + s * b,
    (convex_Icc 0 1) a.2 b.2 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)⟩
  have hc : ∀ s a, c s a a = a := fun s a => Subtype.ext (by simp only [c]; ring)
  refine ArcClass.mk_eq_mk_of_homotopy ⟨fun q => e.symm
    (Circle.exp ((1 - q.1) * θ q.2 + q.1 * θ' q.2), c q.1 (e (γ.1 q.2)).2 (e (γ'.1 q.2)).2), ?_⟩
    (fun s => ?_) (fun s => ?_) fun t => ?_
  · fun_prop
  · simp [c, hθ]
  · simp [c, hθ']
  · simp only [ContinuousMap.coe_mk, mem_boundary_annulus_iff e, e.apply_symm_apply, h0, h1, hc]
    exact ⟨(mem_boundary_annulus_iff e _).1 γ'.2.1, (mem_boundary_annulus_iff e _).1 γ'.2.2⟩

/-- The arcs that cut an annulus into discs and the constant paths give all classes of arcs. -/
theorem IsCutSystem.union_eq_univ_of_annulus [Finite ι] {κ : ι → Strip S} (h : IsCutSystem κ)
    (e : S ≃ₜ Circle × I) : constantArcs ((𝓡∂ 2).boundary S) ∪ arcClasses κ = univ := by
  refine eq_univ_of_forall fun A => ?_
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective A
  by_cases hγ : (e (γ.1 0)).2 = (e (γ.1 1)).2
  · exact .inl ⟨⟨γ.1 0, γ.2.1⟩, mk_eq_mk_of_annulus e rfl hγ⟩
  obtain ⟨i, hi⟩ := h.exists_ne_of_annulus e
  have hb : ∀ x ∈ (𝓡∂ 2).boundary S, (e x).2 = 0 ∨ (e x).2 = 1 := fun x =>
    (mem_boundary_annulus_iff e x).1
  have h0 := hb _ γ.2.1
  have h1 := hb _ γ.2.2
  have h2 := hb _ (κ i).arc.2.1
  have h3 := hb _ (κ i).arc.2.2
  have h4 : (e (γ.1 0)).2 = (e ((κ i).arc.1 0)).2 ∧ (e (γ.1 1)).2 = (e ((κ i).arc.1 1)).2 ∨
      (e (γ.1 0)).2 = (e ((κ i).arc.1 1)).2 ∧ (e (γ.1 1)).2 = (e ((κ i).arc.1 0)).2 := by
    grind
  refine .inr (mem_iUnion.2 ⟨i, h4.imp (fun h => mk_eq_mk_of_annulus e h.1 h.2) fun h =>
    mk_eq_mk_of_annulus (γ' := ArcClass.reversePath (κ i).arc) e (h.1.trans ?_) (h.2.trans ?_)⟩)
  all_goals simp [ArcClass.reversePath]

end StatementNotions.OpenModuli
