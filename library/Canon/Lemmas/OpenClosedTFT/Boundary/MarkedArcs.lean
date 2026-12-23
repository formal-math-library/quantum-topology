/-
The boundary circles of a marked surface.
-/
import Canon.Lemmas.OpenClosedTFT.Boundary.Opened
import Canon.Lemmas.OpenClosedTFT.Boundary.Surface
import Canon.Lemmas.OpenClosedTFT.Boundary.ClopenPart
import Canon.Lemmas.Bordism.CompactSurface

/-!
# The boundary circles of a marked surface

The free boundary of a marked surface with finitely many circles and intervals is an arc system
which leads from the last point of an interval to the first point of its successor, and every
boundary circle is exactly one of: a marked circle, a cycle of the successor, a window.

## Main results

* `OpenClosedTFT.MarkedSurface.isClopen_circleEnd`: a marked circle is open and closed in the
  boundary.
* `OpenClosedTFT.MarkedSurface.exists_freeArcs`: the arc system and the boundary circles.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace OpenClosedTFT.MarkedSurface

variable {γ α : Type} (M : MarkedSurface γ α)

/-- The boundary of a marked surface. -/
abbrev edge : Set M.carrier := Manifold.quarterPlane.boundary M.carrier

/-- A point of the half line has coordinate zero exactly on the boundary. -/
theorem isBoundaryPoint_halfLine_iff (t : EuclideanHalfSpace 1) :
    (𝓡∂ 1).IsBoundaryPoint t ↔ t = Manifold.halfLineMk 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp only [extChartAt, mfld_simps, Set.mem_ofPred_eq]
  refine ⟨fun h => Manifold.halfLine_ext
    ((show Manifold.halfLineCoord t = 0 from h.symm).trans
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm), fun h => ?_⟩
  subst h
  exact (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm

/-- A collar point of a marked circle is a boundary point exactly at the bottom. -/
theorem circleCollar_mem_edge_iff (c : γ)
    (p : EuclideanHalfSpace 1 × Manifold.OverHalfSpace 1 Circle) :
    M.circleCollar c p ∈ M.edge ↔ p.1 = Manifold.halfLineMk 0 := by
  refine ((M.isLocalDiffeomorph_circleCollar c p).isBoundaryPoint_iff (by simp)).symm.trans ?_
  show p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary _ ↔ _
  rw [ModelWithCorners.boundary_prod, ModelWithCorners.Boundaryless.boundary_eq_empty]
  exact ⟨fun h => h.elim (fun h => h.2.elim) fun h => (isBoundaryPoint_halfLine_iff p.1).1 h.1,
    fun h => Or.inr ⟨(isBoundaryPoint_halfLine_iff p.1).2 h, mem_univ _⟩⟩

/-- The marked circles lie in the boundary. -/
theorem circleEnd_mem_edge (c : γ) (z : Manifold.OverHalfSpace 1 Circle) :
    M.circleEnd c z ∈ M.edge := (M.circleCollar_mem_edge_iff c _).2 rfl

/-- The marked intervals lie in the boundary. -/
theorem intervalEnd_mem_edge (a : α) (s : Icc (0 : ℝ) 1) : M.intervalEnd a s ∈ M.edge := by
  refine ((M.isLocalDiffeomorph_intervalCollar a _).isBoundaryPoint_iff (by simp)).1 ?_
  show (Manifold.halfLineMk 0, s) ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary _
  rw [ModelWithCorners.boundary_prod]
  exact Or.inr ⟨(isBoundaryPoint_halfLine_iff _).2 rfl, mem_univ _⟩

/-- The marked circle `c` is continuous. -/
theorem continuous_circleEnd (c : γ) : Continuous (M.circleEnd c) :=
  (M.isLocalDiffeomorph_circleCollar c).contMDiff.continuous.comp (Continuous.prodMk_right _)

/-- The marked interval `a` is continuous. -/
theorem continuous_intervalEnd (a : α) : Continuous (M.intervalEnd a) :=
  (M.isLocalDiffeomorph_intervalCollar a).contMDiff.continuous.comp (Continuous.prodMk_right _)

/-- **A marked circle is open and closed in the boundary.** -/
theorem isClopen_circleEnd (c : γ) :
    IsClopen ((↑) ⁻¹' range (M.circleEnd c) : Set M.edge) := by
  have : CompactSpace (Manifold.OverHalfSpace 1 Circle) :=
    (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).toHomeomorph.compactSpace
  refine ⟨(isCompact_range (M.continuous_circleEnd c)).isClosed.preimage continuous_subtype_val,
    ?_⟩
  have h : ((↑) ⁻¹' range (M.circleEnd c) : Set M.edge) = (↑) ⁻¹' range (M.circleCollar c) := by
    ext ⟨x, hx⟩
    refine ⟨fun ⟨z, hz⟩ => ⟨_, hz⟩, fun ⟨p, hp⟩ => ⟨p.2, ?_⟩⟩
    change M.circleCollar c p = x at hp
    subst hp
    show M.circleCollar c (Manifold.halfLineMk 0, p.2) = _
    rw [← (M.circleCollar_mem_edge_iff c p).1 hx]
  rw [h]
  exact (M.isLocalDiffeomorph_circleCollar c).isLocalHomeomorph.isOpenMap.isOpen_range.preimage
    continuous_subtype_val

/-- The free boundary lies in the boundary. -/
theorem free_subset_edge : M.free ⊆ M.edge := sdiff_subset

/-- The free boundary, as the boundary points outside the circles and open intervals. -/
theorem mem_free_iff {x : M.carrier} :
    x ∈ M.free ↔ x ∈ M.edge ∧ (∀ c z, M.circleEnd c z ≠ x) ∧
      ∀ a (s : Icc (0 : ℝ) 1), (s : ℝ) ∈ Ioo (0 : ℝ) 1 → M.intervalEnd a s ≠ x := by
  simp only [free, Set.mem_sdiff, mem_union, mem_iUnion, mem_range, mem_image, mem_ofPred_eq,
    not_or,
    not_exists, not_and, edge, ne_eq]

/-- Two values of a map from a connected space lie in one component. -/
theorem mk_eq_mk_of_preconnectedSpace {Z X : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    [TopologicalSpace X] {f : Z → X} (hf : Continuous f) (x y : Z) :
    ConnectedComponents.mk (f x) = ConnectedComponents.mk (f y) :=
  congrArg hf.connectedComponentsMap
    (Subsingleton.elim (ConnectedComponents.mk x) (ConnectedComponents.mk y))

/-- **The boundary circles of a marked surface.**  The free boundary is an arc system from the
last point of each interval to the first point of its successor, and the components of the
boundary are the marked circles, the cycles of the successor and the windows. -/
theorem exists_freeArcs [Finite γ] [Finite α] :
    ∃ A : BoundaryArcs M.free α,
      (∀ a, (A.start a : M.carrier) = M.intervalEnd a 0) ∧
      (∀ a, (A.finish a : M.carrier) = M.intervalEnd a 1) ∧
      ∃ Φ : γ ⊕ (Quotient (Equiv.Perm.SameCycle.setoid A.succ) ⊕ A.Window) ≃
          ConnectedComponents M.edge,
        (∀ c z, Φ (.inl c) =
          ConnectedComponents.mk ⟨M.circleEnd c z, M.circleEnd_mem_edge c z⟩) ∧
        (∀ a s, Φ (.inr (.inl (Quotient.mk _ a))) =
          ConnectedComponents.mk ⟨M.intervalEnd a s, M.intervalEnd_mem_edge a s⟩) ∧
        ∀ w, Φ (.inr (.inr w)) =
          (continuous_inclusion M.free_subset_edge).connectedComponentsMap w.1 := by
  set C := M.openings with hC
  obtain ⟨o', -, ho'⟩ := M.exists_orientation_opened
  obtain ⟨N, c, hc, hci, hco, hb⟩ := BordismB.exists_collar_of_compact (F := C.Opened) o'
  obtain ⟨A', comp, hst, hfi, hmid, hcyc, w, hw⟩ := exists_boundaryArcs o' hc hci hco hb
    C.isLocalDiffeomorph_opened C.injective_opened ho' C.disjoint_range_opened
  -- the free boundary of the opened surface
  have hpar : ∀ u ∈ Ioo (-1 : ℝ) 1, ∃ s : Icc (0 : ℝ) 1,
      (s : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ -Real.cos (Real.pi * s) = u := by
    intro u hu
    have h0 : 0 < Real.arccos (-u) := Real.arccos_pos.2 (by linarith [hu.1])
    have h1 : Real.arccos (-u) < Real.pi := lt_of_le_of_ne (Real.arccos_le_pi _) fun e => by
      linarith [Real.arccos_eq_pi.1 e, hu.2]
    have h2 : Real.arccos (-u) / Real.pi ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one Real.pi_pos).2 h1⟩
    refine ⟨⟨_, Ioo_subset_Icc_self h2⟩, h2, ?_⟩
    show -Real.cos (Real.pi * (Real.arccos (-u) / Real.pi)) = u
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos (by linarith [hu.2])
      (by linarith [hu.1]), neg_neg]
  have hcosmem : ∀ s : ℝ, s ∈ Ioo (0 : ℝ) 1 → -Real.cos (Real.pi * s) ∈ Ioo (-1 : ℝ) 1 := by
    intro s hs
    have h1 := Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_pos.le)
      ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos, hs.2]⟩
      (show 0 < Real.pi * s by nlinarith [Real.pi_pos, hs.1])
    have h2 := Real.strictAntiOn_cos
      ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos, hs.2]⟩
      (right_mem_Icc.2 Real.pi_pos.le)
      (show Real.pi * s < Real.pi by nlinarith [Real.pi_pos, hs.2])
    simp only [Real.cos_zero, Real.cos_pi] at h1 h2
    constructor <;> linarith
  have hfree : ∀ x : M.carrier, C.toOpened x ∈ freeBoundary C.opened ↔
      x ∈ M.edge ∧ ∀ a (s : Icc (0 : ℝ) 1), (s : ℝ) ∈ Ioo (0 : ℝ) 1 → M.intervalEnd a s ≠ x := by
    intro x
    refine and_congr (M.toOpened_mem_boundary_iff x) ⟨fun h a s hs e => ?_, fun h a u hu e => ?_⟩
    · exact h a _ (hcosmem s hs) ((M.opened_edgePoint a s).trans e)
    · obtain ⟨s, hs, rfl⟩ := hpar u hu
      exact h a s hs ((M.opened_edgePoint a s).symm.trans e)
  have h0e : ∀ a, C.opened a (edgePoint (-1)) = C.toOpened (M.intervalEnd a 0) := fun a => by
    simpa using M.opened_edgePoint a 0
  have h1e : ∀ a, C.opened a (edgePoint 1) = C.toOpened (M.intervalEnd a 1) := fun a => by
    simpa using M.opened_edgePoint a 1
  have hends : ∀ a (s : Icc (0 : ℝ) 1), ((s : ℝ) = 0 ∨ (s : ℝ) = 1) →
      M.intervalEnd a s ∈ M.free := by
    refine fun a s hs => M.mem_free_iff.2 ⟨M.intervalEnd_mem_edge a s, fun k z e => ?_,
      fun b t ht e => ?_⟩
    · exact Set.disjoint_left.1 (M.disjoint_circle_interval k a) ⟨_, e⟩ ⟨_, rfl⟩
    · rcases eq_or_ne b a with rfl | hne
      · have := congrArg (fun p => (p.2 : ℝ)) (M.injective_intervalCollar b e)
        simp only at this
        rcases hs with h | h <;> linarith [ht.1, ht.2]
      · exact Set.disjoint_left.1 (M.disjoint_interval hne) ⟨_, e⟩ ⟨_, rfl⟩
  -- the part without marked circles
  let j : freeBoundary C.opened → M.edge := fun x =>
    ⟨C.ofOpened x.1, ((hfree (C.ofOpened x.1)).1 x.2).1⟩
  have hj : Continuous j :=
    Continuous.subtype_mk (continuous_subtype_val : Continuous fun x : freeBoundary C.opened => x.1)
      _
  let U : Set (freeBoundary C.opened) := {x | C.ofOpened x.1 ∈ M.free}
  have hU : IsClopen U := by
    have e : U = (⋃ k, j ⁻¹' ((↑) ⁻¹' range (M.circleEnd k)))ᶜ := by
      ext x
      have hx := (hfree (C.ofOpened x.1)).1 x.2
      simp only [U, mem_ofPred_eq, M.mem_free_iff, mem_compl_iff, mem_iUnion, mem_preimage,
        mem_range, not_exists]
      exact ⟨fun h k z => h.2.1 k z, fun h => ⟨hx.1, h, hx.2⟩⟩
    rw [e]
    exact (isClopen_iUnion_of_finite fun k => (M.isClopen_circleEnd k).preimage hj).compl
  let φ : U ≃ₜ M.free :=
    { toFun := fun x => ⟨C.ofOpened x.1.1, x.2⟩
      invFun := fun x => ⟨⟨C.toOpened x.1,
        (hfree x.1).2 ⟨(M.mem_free_iff.1 x.2).1, (M.mem_free_iff.1 x.2).2.2⟩⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_subtype_val : Continuous fun x : U => x.1.1)) _
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
        (continuous_subtype_val : Continuous fun x : M.free => x.1) _) _ }
  have hsU : ∀ a, A'.finish a ∈ U := fun a => by
    show C.ofOpened (A'.finish a).1 ∈ M.free
    rw [hfi, h0e]
    exact hends a 0 (Or.inl rfl)
  have hfU : ∀ a, A'.start a ∈ U := fun a => by
    show C.ofOpened (A'.start a).1 ∈ M.free
    rw [hst, h1e]
    exact hends a 1 (Or.inr rfl)
  let A := (A'.reverse.restrict hU hsU hfU).map φ (Equiv.refl α)
  have hsucc : A.succ = A'.succ⁻¹ := by
    refine (BoundaryArcs.map_succ _ φ _).trans ?_
    refine Equiv.ext fun a => ?_
    exact congrArg (fun σ : Equiv.Perm α => σ a)
      ((A'.reverse.restrict_succ hU hsU hfU).trans A'.reverse_succ)
  have hAs : ∀ a, (A.start a : M.carrier) = M.intervalEnd a 0 := fun a => (hfi a).trans (h0e a)
  have hAf : ∀ a, (A.finish a : M.carrier) = M.intervalEnd a 1 := fun a => (hst a).trans (h1e a)
  -- the circles of the collar
  set z : EuclideanHalfSpace 1 := ⟨0, le_rfl⟩ with hz
  have hzmem : ∀ q : N.carrier, C.ofOpened (c (z, q)) ∈ M.edge := fun q =>
    (M.toOpened_mem_boundary_iff _).1 (hb ▸ ⟨(z, q), rfl, rfl⟩)
  have hκc : Continuous fun q : N.carrier =>
      (⟨C.ofOpened (c (z, q)), hzmem q⟩ : M.edge) :=
    Continuous.subtype_mk (hc.contMDiff.continuous.comp (Continuous.prodMk_right z) :
      Continuous fun q : N.carrier => c (z, q)) _
  let κ : N.carrier ≃ₜ M.edge := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨fun q q' e => (Prod.ext_iff.1
      (hci (congrArg Subtype.val e))).2, fun ⟨x, hx⟩ => by
        have h : C.toOpened x ∈ (𝓡∂ 2).boundary C.Opened := (M.toOpened_mem_boundary_iff x).2 hx
        rw [hb] at h
        obtain ⟨⟨p, q⟩, hp, e⟩ := h
        refine ⟨q, Subtype.ext ?_⟩
        have : p = z := by
          apply Subtype.ext
          ext k
          fin_cases k
          exact hp
        subst this
        exact e⟩) hκc
  let K := κ.connectedComponentsEquiv
  let P : α → Icc (0 : ℝ) 1 → M.edge := fun a s => ⟨M.intervalEnd a s, M.intervalEnd_mem_edge a s⟩
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hP : ∀ a s, ConnectedComponents.mk (P a s) = K (comp a) := by
    intro a s
    obtain ⟨q, hq, e⟩ := hmid a
    let h : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    have e2 : κ q = P a h := by
      refine Subtype.ext ?_
      refine e.trans (Eq.trans ?_ (M.opened_edgePoint a h))
      congr 2
      simp [h, show Real.pi * (2 : ℝ)⁻¹ = Real.pi / 2 by ring]
    rw [← hq]
    refine (mk_eq_mk_of_preconnectedSpace
      ((M.continuous_intervalEnd a).subtype_mk _) s h).trans ?_
    exact (congrArg ConnectedComponents.mk e2.symm).trans (κ.connectedComponentsEquiv_mk q).symm
  -- the component of a point of a window
  have hwin : ∀ x : M.free,
      ConnectedComponents.mk x ∉ range (fun a => ConnectedComponents.mk (A.finish a)) →
      (∀ a, K (comp a) ≠ ConnectedComponents.mk (inclusion M.free_subset_edge x)) ∧
      ∀ y : M.edge, ConnectedComponents.mk y =
          ConnectedComponents.mk (inclusion M.free_subset_edge x) →
        ∃ hy : (y : M.carrier) ∈ M.free,
          ConnectedComponents.mk (⟨y, hy⟩ : M.free) = ConnectedComponents.mk x := by
    intro x hx
    set x' := φ.symm x with hx'
    have hx'' : ConnectedComponents.mk x'.1 ∉
        range fun a => ConnectedComponents.mk (A'.finish a) := by
      intro hmem
      rw [← A'.range_mk_start] at hmem
      obtain ⟨a, ha⟩ := hmem
      refine hx ⟨a, ?_⟩
      have h2 : ConnectedComponents.mk (⟨A'.start a, hfU a⟩ : U) = ConnectedComponents.mk x' :=
        (mk_eq_mk_iff_of_isClopen hU).2 ha
      have h3 := congrArg φ.continuous.connectedComponentsMap h2
      simpa [A, BoundaryArcs.map, BoundaryArcs.restrict, BoundaryArcs.reverse, hx'] using h3
    obtain ⟨x₀, hx₀, y₀, hy₀, hxy⟩ := hw (w.symm ⟨_, hx''⟩)
    replace hx₀ : ConnectedComponents.mk x₀ = ConnectedComponents.mk x'.1 :=
      hx₀.trans (congrArg Subtype.val (w.apply_symm_apply _))
    set k := w.symm ⟨_, hx''⟩ with hk
    have hkx : K k.1 = ConnectedComponents.mk (inclusion M.free_subset_edge x) := by
      have e0 : j x₀ = κ y₀ := Subtype.ext hxy.symm
      have e1 := congrArg hj.connectedComponentsMap hx₀
      rw [← hy₀]
      refine (κ.connectedComponentsEquiv_mk y₀).trans ?_
      exact (congrArg _ e0.symm).trans e1
    refine ⟨fun a ha => k.2 a (K.injective (ha.trans hkx.symm)), fun y hy => ?_⟩
    obtain ⟨q, rfl⟩ := κ.surjective y
    have hq : ConnectedComponents.mk q = ConnectedComponents.mk y₀ := by
      rw [hy₀]
      refine K.injective ?_
      rw [κ.connectedComponentsEquiv_mk, hkx]
      exact hy
    have hS : ∀ r ∈ connectedComponent y₀,
        C.toOpened (κ r : M.carrier) ∈ freeBoundary C.opened := by
      refine fun r hr => (hfree _).2 ⟨(κ r).2, fun a s hs e => k.2 a (K.injective ?_)⟩
      have e' : P a s = κ r := Subtype.ext e
      rw [← hP a s, e', ← κ.connectedComponentsEquiv_mk]
      exact congrArg K ((ConnectedComponents.coe_eq_coe'.2 hr).trans hy₀)
    have : PreconnectedSpace (connectedComponent y₀) :=
      Subtype.preconnectedSpace isPreconnected_connectedComponent
    have hψc : Continuous fun r : connectedComponent y₀ =>
        (⟨C.toOpened (κ r.1 : M.carrier), hS r.1 r.2⟩ : freeBoundary C.opened) :=
      Continuous.subtype_mk
        (continuous_subtype_val.comp (κ.continuous.comp continuous_subtype_val) :
        Continuous fun r : connectedComponent y₀ => (κ r.1 : M.carrier)) _
    have hqy : q ∈ connectedComponent y₀ := ConnectedComponents.coe_eq_coe'.1 hq
    set yF : freeBoundary C.opened := ⟨C.toOpened (κ q : M.carrier), hS q hqy⟩ with hyF
    have h1 : ConnectedComponents.mk yF = ConnectedComponents.mk x'.1 := by
      refine (mk_eq_mk_of_preconnectedSpace hψc ⟨q, hqy⟩ ⟨y₀, mem_connectedComponent⟩).trans ?_
      rw [← hx₀]
      exact congrArg _ (Subtype.ext hxy)
    have hyU : yF ∈ U := hU.connectedComponent_subset x'.2 (ConnectedComponents.coe_eq_coe'.1 h1)
    refine ⟨hyU, ?_⟩
    have h2 : ConnectedComponents.mk (⟨yF, hyU⟩ : U) = ConnectedComponents.mk x' :=
      (mk_eq_mk_iff_of_isClopen hU).2 h1
    exact (congrArg φ.continuous.connectedComponentsMap h2).trans
      (congrArg ConnectedComponents.mk (φ.apply_symm_apply x))
  -- the three kinds
  have hcyc' : ∀ a b, A.succ.SameCycle a b ↔ comp a = comp b := fun a b => by
    rw [hsucc, Equiv.Perm.sameCycle_inv]
    exact hcyc a b
  let Q : γ → Manifold.OverHalfSpace 1 Circle → M.edge := fun k u =>
    ⟨M.circleEnd k u, M.circleEnd_mem_edge k u⟩
  have : PreconnectedSpace (Manifold.OverHalfSpace 1 Circle) :=
    (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).surjective.denseRange.preconnectedSpace
      (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).continuous
  obtain ⟨u₀⟩ : Nonempty (Manifold.OverHalfSpace 1 Circle) :=
    ⟨Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1⟩
  have hQ : ∀ k u, ConnectedComponents.mk (Q k u) = ConnectedComponents.mk (Q k u₀) := fun k u =>
    mk_eq_mk_of_preconnectedSpace ((M.continuous_circleEnd k).subtype_mk _) u u₀
  have hQonly : ∀ k (y : M.edge), ConnectedComponents.mk y = ConnectedComponents.mk (Q k u₀) →
      (y : M.carrier) ∈ range (M.circleEnd k) := fun k y hy =>
    (M.isClopen_circleEnd k).connectedComponent_subset (x := Q k u₀) ⟨u₀, rfl⟩
      (ConnectedComponents.coe_eq_coe'.1 hy)
  let incl := (continuous_inclusion M.free_subset_edge).connectedComponentsMap
  let Φf : γ ⊕ (Quotient (Equiv.Perm.SameCycle.setoid A.succ) ⊕ A.Window) →
      ConnectedComponents M.edge :=
    Sum.elim (fun k => ConnectedComponents.mk (Q k u₀))
      (Sum.elim (Quotient.lift (fun a => K (comp a)) fun a b h => congrArg K ((hcyc' a b).1 h))
        fun v => incl v.1)
  have hΦ : Bijective Φf := by
    constructor
    · have hQP : ∀ k a, ConnectedComponents.mk (Q k u₀) ≠ K (comp a) := fun k a h => by
        rw [← hP a 0] at h
        obtain ⟨u, hu⟩ := hQonly k _ h.symm
        exact Set.disjoint_left.1 (M.disjoint_circle_interval k a) ⟨_, hu⟩ ⟨_, rfl⟩
      have hQW : ∀ k (v : A.Window), ConnectedComponents.mk (Q k u₀) ≠ incl v.1 := by
        rintro k ⟨v, hv⟩ h
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe v
        obtain ⟨u, hu⟩ := hQonly k (inclusion M.free_subset_edge x) h.symm
        exact (M.mem_free_iff.1 x.2).2.1 k u hu
      have hPW : ∀ a (v : A.Window), K (comp a) ≠ incl v.1 := by
        rintro a ⟨v, hv⟩
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe v
        exact (hwin x hv).1 a
      rintro (k | ⟨⟨a⟩⟩ | v) (k' | ⟨⟨b⟩⟩ | v') h
      · obtain ⟨u, hu⟩ := hQonly k' (Q k u₀) h
        by_contra hne
        exact Set.disjoint_left.1 (M.disjoint_circle fun e => hne (congrArg _ e))
          ⟨_, rfl⟩ ⟨_, hu⟩
      · exact absurd h (hQP k b)
      · exact absurd h (hQW k v')
      · exact absurd h.symm (hQP k' a)
      · exact congrArg (Sum.inr ∘ Sum.inl) (Quotient.sound ((hcyc' a b).2 (K.injective h)))
      · exact absurd h (hPW a v')
      · exact absurd h.symm (hQW k' v)
      · exact absurd h.symm (hPW b v)
      · obtain ⟨v, hv⟩ := v
        obtain ⟨v', hv'⟩ := v'
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe v
        obtain ⟨x', rfl⟩ := ConnectedComponents.surjective_coe v'
        obtain ⟨hy, hy'⟩ := (hwin x hv).2 (inclusion M.free_subset_edge x') h.symm
        exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext hy'.symm)
    · intro v
      obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe v
      by_cases h1 : ∃ k u, M.circleEnd k u = x
      · obtain ⟨k, u, rfl⟩ := h1
        exact ⟨.inl k, (hQ k u).symm⟩
      push Not at h1
      by_cases h2 : ∃ a s, M.intervalEnd a s = x
      · obtain ⟨a, s, rfl⟩ := h2
        exact ⟨.inr (.inl ⟦a⟧), (hP a s).symm⟩
      push Not at h2
      have hxf : x ∈ M.free := M.mem_free_iff.2 ⟨hx, h1, fun a s _ => h2 a s⟩
      by_cases h3 : ConnectedComponents.mk (⟨x, hxf⟩ : M.free) ∈
          range fun a => ConnectedComponents.mk (A.finish a)
      · obtain ⟨a, ha⟩ := h3
        refine ⟨.inr (.inl ⟦a⟧), ?_⟩
        have e := congrArg incl ha
        refine ((hP a 1).symm.trans ?_).trans e
        exact congrArg _ (Subtype.ext (hAf a).symm)
      · exact ⟨.inr (.inr ⟨_, h3⟩), rfl⟩
  exact ⟨A, hAs, hAf, Equiv.ofBijective Φf hΦ, fun k u => (hQ k u).symm,
    fun a s => (hP a s).symm, fun _ => rfl⟩

end OpenClosedTFT.MarkedSurface
