/-
Gluing two manifolds with boundary along their boundaries.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Corner

/-!
# Gluing two manifolds with boundary along their boundaries

A space covered by two closed sets, each a manifold with boundary whose boundary consists of its
points in the other set, is a manifold without boundary. Away from the common boundary a chart
of one of the sets is a chart of the space. Near a point of the common boundary a chart of the
first set fills the upper half of a box of `ℝⁿ`, and a chart of the second set, reflected and
corrected by the transition between the two charts along the bounding hyperplane, fills the
lower half.

Charts of a subspace are handled in an ambient form (`TopManifold.IsHalfSpaceChartOn`): maps
between the whole space and `ℝⁿ` that are mutually inverse and continuous on the relevant pieces.

## Main results

* `TopManifold.exists_chart_of_isClosed_union`: two manifolds with boundary glued along their
  whole boundaries form a manifold without boundary.
* `TopManifold.secondCountableTopology_of_forall_exists_chart`: a compact space in which every
  point has a chart has a countable basis.
-/

open Set Metric Topology

namespace TopManifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

/-- The ambient form of a chart of a subspace `A` into the closed half-space: maps `f` and `g`
between the ambient space and `ℝⁿ` that are mutually inverse between the part of `A` in the open
set `O` and the part of the closed half-space in the open set `V`, are continuous there, and send
to the bounding hyperplane exactly the points of `B`. -/
structure IsHalfSpaceChartOn (A B : Set M) (f : M → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → M) (O : Set M) (V : Set (EuclideanSpace ℝ (Fin n))) :
    Prop where
  /-- The domain is cut out of `A` by an open set. -/
  isOpen_source : IsOpen O
  /-- The range is cut out of the closed half-space by an open set. -/
  isOpen_target : IsOpen V
  /-- The chart maps its domain into its range. -/
  map_source : ∀ y ∈ A, y ∈ O → f y ∈ V ∧ 0 ≤ f y 0
  /-- The inverse undoes the chart. -/
  left_inv : ∀ y ∈ A, y ∈ O → g (f y) = y
  /-- The inverse maps the range into the domain. -/
  map_target : ∀ v ∈ V, 0 ≤ v 0 → g v ∈ A ∧ g v ∈ O
  /-- The chart undoes the inverse. -/
  right_inv : ∀ v ∈ V, 0 ≤ v 0 → f (g v) = v
  /-- The chart is continuous on its domain. -/
  continuousOn_toFun : ContinuousOn f (A ∩ O)
  /-- The inverse is continuous on the range. -/
  continuousOn_invFun : ContinuousOn g ({v | 0 ≤ v 0} ∩ V)
  /-- The points sent to the bounding hyperplane are those of `B`. -/
  apply_zero_eq_zero_iff : ∀ y ∈ A, y ∈ O → (f y 0 = 0 ↔ y ∈ B)

/-- A chart of the subspace `A` into the closed half-space has an ambient form, in which the
points sent to the bounding hyperplane are the boundary points of `A`. -/
theorem exists_isHalfSpaceChartOn {A B : Set M} (hbd : boundary n A = {a : A | (a : M) ∈ B})
    (Φ : OpenPartialHomeomorph A (EuclideanHalfSpace n)) (x₀ : M) :
    ∃ f g O V, IsHalfSpaceChartOn (n := n) A B f g O V ∧
      ∀ y (hy : y ∈ A), (⟨y, hy⟩ : A) ∈ Φ.source → y ∈ O := by
  classical
  obtain ⟨O, hO, hOs⟩ := isOpen_induced_iff.1 Φ.open_source
  obtain ⟨V, hV, hVt⟩ := isOpen_induced_iff.1 Φ.open_target
  have hsrc : ∀ y (hy : y ∈ A), (⟨y, hy⟩ : A) ∈ Φ.source ↔ y ∈ O := fun y hy => by
    rw [← hOs]; rfl
  have htgt : ∀ v (hv : 0 ≤ v 0), (⟨v, hv⟩ : EuclideanHalfSpace n) ∈ Φ.target ↔ v ∈ V :=
    fun v hv => by rw [← hVt]; rfl
  refine ⟨fun y => if h : y ∈ A then (Φ ⟨y, h⟩).1 else 0,
    fun v => if h : 0 ≤ v 0 then ((Φ.symm ⟨v, h⟩ : A) : M) else x₀, O, V,
    ⟨hO, hV, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun y hy h => (hsrc y hy).1 h⟩
  · intro y hy hyO
    simp only [dif_pos hy]
    exact ⟨(htgt _ _).1 (Φ.map_source ((hsrc y hy).2 hyO)), (Φ ⟨y, hy⟩).2⟩
  · intro y hy hyO
    simp only [dif_pos hy, dif_pos (Φ ⟨y, hy⟩).2]
    rw [Subtype.coe_eta, Φ.left_inv ((hsrc y hy).2 hyO)]
  · intro v hv h0
    simp only [dif_pos h0]
    exact ⟨(Φ.symm ⟨v, h0⟩).2, (hsrc _ _).1 (Φ.map_target ((htgt v h0).2 hv))⟩
  · intro v hv h0
    simp only [dif_pos h0, dif_pos (Φ.symm ⟨v, h0⟩).2]
    rw [Subtype.coe_eta, Φ.right_inv ((htgt v h0).2 hv)]
  · have h1 : ContinuousOn (fun a : A => (Φ a).1) Φ.source :=
      continuous_subtype_val.comp_continuousOn Φ.continuousOn
    have h2 : A ∩ O = Subtype.val '' Φ.source := by
      rw [← hOs, Subtype.image_preimage_coe]
    rw [h2, Topology.IsInducing.subtypeVal.continuousOn_image_iff]
    refine h1.congr (fun a _ => ?_)
    simp
  · have h1 : ContinuousOn
        (fun u : EuclideanHalfSpace n => ((Φ.symm u : A) : M)) Φ.target :=
      continuous_subtype_val.comp_continuousOn Φ.continuousOn_symm
    have h2 : {v : EuclideanSpace ℝ (Fin n) | 0 ≤ v 0} ∩ V =
        (Subtype.val : EuclideanHalfSpace n → EuclideanSpace ℝ (Fin n)) '' Φ.target := by
      rw [← hVt]
      exact (Subtype.image_preimage_coe {v : EuclideanSpace ℝ (Fin n) | 0 ≤ v 0} V).symm
    rw [h2]
    refine (Topology.IsInducing.subtypeVal
      (t := {v : EuclideanSpace ℝ (Fin n) | 0 ≤ v 0})).continuousOn_image_iff.2 ?_
    refine h1.congr (fun u _ => ?_)
    have hu : 0 ≤ u.1 0 := u.2
    simp [dif_pos hu]
  · intro y hy hyO
    simp only [dif_pos hy]
    rw [← mem_boundary_iff_of_mem_source Φ ((hsrc y hy).2 hyO), hbd]
    rfl

/-- Around a point of the bounding hyperplane, an open set of `ℝⁿ` contains a box: the points
whose projection to the hyperplane lies in an open set and whose height is small. -/
theorem exists_setZeroth_box_subset {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ V) (hp0 : p 0 = 0) :
    ∃ P : Set (EuclideanSpace ℝ (Fin n)), IsOpen P ∧ p ∈ P ∧
      ∃ ε > 0, ∀ v, setZeroth v 0 ∈ P → |v 0| < ε → v ∈ V := by
  have hpp : setZeroth p 0 = p := by
    have := setZeroth_self p
    rwa [hp0] at this
  have hmem : (p, (0 : ℝ)) ∈
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ => setZeroth q.1 q.2) ⁻¹' V := by
    change setZeroth p 0 ∈ V
    rwa [hpp]
  obtain ⟨u, w, hu, hw, hpu, h0w, huw⟩ :=
    isOpen_prod_iff.1 (hV.preimage continuous_setZeroth) p 0 hmem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hw 0 h0w
  refine ⟨u, hu, hpu, ε, hε, fun v hv hlt => ?_⟩
  have h : (setZeroth v 0, v 0) ∈ u ×ˢ w :=
    ⟨hv, hball (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero])⟩
  have h' := huw h
  change setZeroth (setZeroth v 0) (v 0) ∈ V at h'
  rwa [setZeroth_setZeroth, setZeroth_self] at h'

namespace IsHalfSpaceChartOn

variable {A B : Set M} {fA fB : M → EuclideanSpace ℝ (Fin n)}
  {gA gB : EuclideanSpace ℝ (Fin n) → M} {OA OB : Set M}
  {VA VB : Set (EuclideanSpace ℝ (Fin n))}

/-- A chart of `A` at a point outside `B` gives a chart of the ambient space. -/
theorem exists_chart_of_notMem (hB : IsClosed B) (hAB : A ∪ B = univ)
    (cA : IsHalfSpaceChartOn A B fA gA OA VA) {x : M} (hxB : x ∉ B) (hxO : x ∈ OA) :
    ∃ Ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ Ψ.source := by
  have hmem : ∀ y, y ∉ B → y ∈ A := fun y hy =>
    (hAB ▸ mem_univ y : y ∈ A ∪ B).resolve_right hy
  refine ⟨
    { toFun := fA
      invFun := gA
      source := Bᶜ ∩ OA
      target := VA ∩ {v | 0 < v 0}
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := hB.isOpen_compl.inter cA.isOpen_source
      open_target := cA.isOpen_target.inter (isOpen_lt continuous_const (by fun_prop))
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }, hxB, hxO⟩
  · rintro y ⟨hyB, hyO⟩
    have h := cA.map_source y (hmem y hyB) hyO
    exact ⟨h.1, lt_of_le_of_ne h.2
      (fun h0 => hyB ((cA.apply_zero_eq_zero_iff y (hmem y hyB) hyO).1 h0.symm))⟩
  · rintro v ⟨hv, h0⟩
    have h0' : 0 < v 0 := h0
    have h := cA.map_target v hv h0'.le
    refine ⟨fun hB' => ?_, h.2⟩
    have h1 := (cA.apply_zero_eq_zero_iff _ h.1 h.2).2 hB'
    rw [cA.right_inv v hv h0'.le] at h1
    exact h0'.ne' h1
  · rintro y ⟨hyB, hyO⟩
    exact cA.left_inv y (hmem y hyB) hyO
  · rintro v ⟨hv, h0⟩
    exact cA.right_inv v hv (le_of_lt h0)
  · exact cA.continuousOn_toFun.mono (fun y hy => ⟨hmem y hy.1, hy.2⟩)
  · exact cA.continuousOn_invFun.mono
      (fun v hv => ⟨LT.lt.le (show (0 : ℝ) < v 0 from hv.2), hv.1⟩)

/-- Passing from a chart of `A` to a chart of `B` through a point of the common boundary. -/
theorem transition (cA : IsHalfSpaceChartOn A B fA gA OA VA)
    (cB : IsHalfSpaceChartOn B A fB gB OB VB) {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ VA)
    (h0 : v 0 = 0) (hO : gA v ∈ OB) :
    gA v ∈ B ∧ fB (gA v) ∈ VB ∧ fB (gA v) 0 = 0 ∧ gB (fB (gA v)) = gA v := by
  obtain ⟨hgA, hgO⟩ := cA.map_target v hv h0.ge
  have hB : gA v ∈ B :=
    (cA.apply_zero_eq_zero_iff _ hgA hgO).1 (by rw [cA.right_inv v hv h0.ge, h0])
  exact ⟨hB, (cB.map_source _ hB hO).1, (cB.apply_zero_eq_zero_iff _ hB hO).2 hgA,
    cB.left_inv _ hB hO⟩

/-- The set of the points whose projection to the bounding hyperplane lies in an open set `P`,
in the range of the chart of `A`, and is carried by the transition into an open set `Q`, is
open. -/
theorem isOpen_transition (cA : IsHalfSpaceChartOn A B fA gA OA VA)
    (cB : IsHalfSpaceChartOn B A fB gB OB VB) {P Q : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsOpen P) (hQ : IsOpen Q) :
    IsOpen {v | setZeroth v 0 ∈ P ∧ setZeroth v 0 ∈ VA ∧ gA (setZeroth v 0) ∈ OB ∧
      fB (gA (setZeroth v 0)) ∈ Q} := by
  have hπ : Continuous fun v : EuclideanSpace ℝ (Fin n) => setZeroth v 0 :=
    continuous_setZeroth.comp (continuous_id.prodMk continuous_const)
  have hS₁ : IsOpen {v : EuclideanSpace ℝ (Fin n) | setZeroth v 0 ∈ P ∧ setZeroth v 0 ∈ VA} :=
    (hP.inter cA.isOpen_target).preimage hπ
  have h₁ : ContinuousOn (fun v => gA (setZeroth v 0))
      {v | setZeroth v 0 ∈ P ∧ setZeroth v 0 ∈ VA} :=
    cA.continuousOn_invFun.comp hπ.continuousOn
      (fun v hv => ⟨(setZeroth_apply_zero v 0).ge, hv.2⟩)
  have hS₂ := h₁.isOpen_inter_preimage hS₁ cB.isOpen_source
  have h₂ : ContinuousOn (fun v => fB (gA (setZeroth v 0)))
      ({v | setZeroth v 0 ∈ P ∧ setZeroth v 0 ∈ VA} ∩
        (fun v => gA (setZeroth v 0)) ⁻¹' OB) :=
    cB.continuousOn_toFun.comp (h₁.mono inter_subset_left) (fun v hv =>
      ⟨(cA.transition cB hv.1.2 (setZeroth_apply_zero v 0) hv.2).1, hv.2⟩)
  have hS₃ := h₂.isOpen_inter_preimage hS₂ hQ
  convert hS₃ using 1
  ext v
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
  tauto

/-- The part of the domain of a chart of `A` that is sent into an open set is cut out of `A` by
an open set. -/
theorem exists_isOpen_inter (cA : IsHalfSpaceChartOn A B fA gA OA VA)
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT : IsOpen T) :
    ∃ U, IsOpen U ∧ ∀ y ∈ A, y ∈ U ↔ y ∈ OA ∧ fA y ∈ T := by
  obtain ⟨u, hu, hueq⟩ := continuousOn_iff'.1 cA.continuousOn_toFun T hT
  refine ⟨u ∩ OA, hu.inter cA.isOpen_source, fun y hy => ?_⟩
  have h := Set.ext_iff.1 hueq y
  simp only [mem_inter_iff, mem_preimage] at h
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, (h.2 ⟨h1, hy, h2⟩).1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(h.1 ⟨h2, hy, h1⟩).1, h1⟩

/-- Around a common point of `A` and `B`, charts of `A` and of `B` have matched boxes: open sets
`P` and `Q` of `ℝⁿ`, saturated for the projection to the bounding hyperplane, whose parts of
small height lie in the ranges of the charts and whose parts in the hyperplane correspond under
the transition between the charts. -/
theorem exists_matched_boxes (cA : IsHalfSpaceChartOn A B fA gA OA VA)
    (cB : IsHalfSpaceChartOn B A fB gB OB VB) {x : M} (hxA : x ∈ A) (hxB : x ∈ B)
    (hxOA : x ∈ OA) (hxOB : x ∈ OB) :
    ∃ (P Q : Set (EuclideanSpace ℝ (Fin n))) (ε ε' : ℝ), IsOpen P ∧ IsOpen Q ∧ 0 < ε ∧ 0 < ε' ∧
      fA x ∈ P ∧ (∀ v, setZeroth v 0 ∈ P ↔ v ∈ P) ∧ (∀ u, setZeroth u 0 ∈ Q ↔ u ∈ Q) ∧
      (∀ v ∈ P, |v 0| < ε → v ∈ VA) ∧ (∀ u ∈ Q, |u 0| < ε' → u ∈ VB) ∧
      (∀ v ∈ P, v 0 = 0 → gA v ∈ OB ∧ fB (gA v) ∈ Q) ∧
      (∀ u ∈ Q, u 0 = 0 → gB u ∈ OA ∧ fA (gB u) ∈ P) := by
  have hp0 : fA x 0 = 0 := (cA.apply_zero_eq_zero_iff x hxA hxOA).2 hxB
  have hq0 : fB x 0 = 0 := (cB.apply_zero_eq_zero_iff x hxB hxOB).2 hxA
  have hπ0 : ∀ v : EuclideanSpace ℝ (Fin n), v 0 = 0 → setZeroth v 0 = v := fun v h => by
    have := setZeroth_self v
    rwa [h] at this
  obtain ⟨P₁, hP₁, hpP₁, ε, hε, hboxA⟩ :=
    exists_setZeroth_box_subset cA.isOpen_target (cA.map_source x hxA hxOA).1 hp0
  obtain ⟨Q₁, hQ₁, hqQ₁, ε', hε', hboxB⟩ :=
    exists_setZeroth_box_subset cB.isOpen_target (cB.map_source x hxB hxOB).1 hq0
  obtain ⟨P, hPo, hPdef⟩ : ∃ P : Set (EuclideanSpace ℝ (Fin n)), IsOpen P ∧ ∀ v, v ∈ P ↔
      (setZeroth v 0 ∈ P₁ ∧ setZeroth v 0 ∈ VA ∧ gA (setZeroth v 0) ∈ OB ∧
        fB (gA (setZeroth v 0)) ∈ Q₁) :=
    ⟨_, cA.isOpen_transition cB hP₁ hQ₁, fun v => Iff.rfl⟩
  obtain ⟨Q, hQo, hQdef⟩ : ∃ Q : Set (EuclideanSpace ℝ (Fin n)), IsOpen Q ∧ ∀ u, u ∈ Q ↔
      (setZeroth u 0 ∈ Q₁ ∧ setZeroth u 0 ∈ VB ∧ gB (setZeroth u 0) ∈ OA ∧
        fA (gB (setZeroth u 0)) ∈ P) :=
    ⟨_, cB.isOpen_transition cA hQ₁ hPo, fun u => Iff.rfl⟩
  refine ⟨P, Q, ε, ε', hPo, hQo, hε, hε', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPdef, hπ0 _ hp0, cA.left_inv x hxA hxOA]
    exact ⟨hpP₁, (cA.map_source x hxA hxOA).1, hxOB, hqQ₁⟩
  · intro v
    rw [hPdef, hPdef, setZeroth_setZeroth]
  · intro u
    rw [hQdef, hQdef, setZeroth_setZeroth]
  · intro v hv hlt
    exact hboxA v ((hPdef v).1 hv).1 hlt
  · intro u hu hlt
    exact hboxB u ((hQdef u).1 hu).1 hlt
  · intro v hv h0
    have hv' := (hPdef v).1 hv
    rw [hπ0 v h0] at hv'
    obtain ⟨-, hvV, hvO, hvQ⟩ := hv'
    obtain ⟨-, hVB, hτ0, hgτ⟩ := cA.transition cB hvV h0 hvO
    refine ⟨hvO, ?_⟩
    rw [hQdef, hπ0 _ hτ0, hgτ, cA.right_inv v hvV h0.ge]
    exact ⟨hvQ, hVB, (cA.map_target v hvV h0.ge).2, hv⟩
  · intro u hu h0
    have hu' := (hQdef u).1 hu
    rw [hπ0 u h0] at hu'
    exact ⟨hu'.2.2.1, hu'.2.2.2⟩

/-- **Gluing along the boundary.** If two closed sets `A` and `B` cover the space and have
charts into the closed half-space at a common point `x`, in each of which the points sent to the
bounding hyperplane are the points of the other set, then `x` has a neighbourhood in the whole
space homeomorphic to an open subset of `ℝⁿ`: the chart of `A` fills the upper half of a box,
and the chart of `B`, reflected and corrected by the transition along the hyperplane, fills the
lower half. -/
theorem exists_chart (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (cA : IsHalfSpaceChartOn A B fA gA OA VA) (cB : IsHalfSpaceChartOn B A fB gB OB VB)
    {x : M} (hxA : x ∈ A) (hxB : x ∈ B) (hxOA : x ∈ OA) (hxOB : x ∈ OB) :
    ∃ Ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ Ψ.source := by
  classical
  obtain ⟨P, Q, ε, ε', hPo, hQo, hε, hε', hxP, hPπ, hQπ, hPV, hQV, hPQ, hQP⟩ :=
    cA.exists_matched_boxes cB hxA hxB hxOA hxOB
  have hmemAB : ∀ y : M, y ∈ A ∪ B := fun y => hAB ▸ mem_univ y
  have hπ0 : ∀ v : EuclideanSpace ℝ (Fin n), v 0 = 0 → setZeroth v 0 = v := fun v h => by
    have := setZeroth_self v
    rwa [h] at this
  have hπ : Continuous fun v : EuclideanSpace ℝ (Fin n) => setZeroth v 0 :=
    continuous_setZeroth.comp (continuous_id.prodMk continuous_const)
  have hcoord : Continuous fun v : EuclideanSpace ℝ (Fin n) => v 0 := by fun_prop
  -- the transitions along the bounding hyperplane, from each side
  have hTA : ∀ v ∈ P, v 0 = 0 → v ∈ VA ∧ gA v ∈ OB ∧ fB (gA v) ∈ Q ∧ gA v ∈ B ∧
      fB (gA v) ∈ VB ∧ fB (gA v) 0 = 0 ∧ gB (fB (gA v)) = gA v := fun v hv h0 => by
    have hV : v ∈ VA := hPV v hv (by rw [h0, abs_zero]; exact hε)
    obtain ⟨hO, hQ'⟩ := hPQ v hv h0
    exact ⟨hV, hO, hQ', cA.transition cB hV h0 hO⟩
  have hTB : ∀ u ∈ Q, u 0 = 0 → u ∈ VB ∧ gB u ∈ OA ∧ fA (gB u) ∈ P ∧ gB u ∈ A ∧
      fA (gB u) ∈ VA ∧ fA (gB u) 0 = 0 ∧ gA (fA (gB u)) = gB u := fun u hu h0 => by
    have hV : u ∈ VB := hQV u hu (by rw [h0, abs_zero]; exact hε')
    obtain ⟨hO, hP'⟩ := hQP u hu h0
    exact ⟨hV, hO, hP', cB.transition cA hV h0 hO⟩
  -- the domain of the chart: a relatively open piece of `A` and one of `B`
  obtain ⟨U₁, hU₁o, hU₁'⟩ := cA.exists_isOpen_inter (hPo.inter (isOpen_lt hcoord continuous_const))
  have hU₁ : ∀ y ∈ A, y ∈ U₁ ↔ y ∈ OA ∧ fA y ∈ P ∧ fA y 0 < ε := hU₁'
  obtain ⟨U₂, hU₂o, hU₂'⟩ := cB.exists_isOpen_inter (hQo.inter (isOpen_lt hcoord continuous_const))
  have hU₂ : ∀ y ∈ B, y ∈ U₂ ↔ y ∈ OB ∧ fB y ∈ Q ∧ fB y 0 < ε' := hU₂'
  have hcons : ∀ y ∈ A, y ∈ B → (y ∈ U₁ ↔ y ∈ U₂) := by
    intro y hyA hyB
    constructor
    · intro h
      obtain ⟨hO, hP, -⟩ := (hU₁ y hyA).1 h
      have h0 : fA y 0 = 0 := (cA.apply_zero_eq_zero_iff y hyA hO).2 hyB
      obtain ⟨-, hO', hQ', -, -, hτ0, -⟩ := hTA (fA y) hP h0
      rw [cA.left_inv y hyA hO] at hO' hQ' hτ0
      exact (hU₂ y hyB).2 ⟨hO', hQ', by rw [hτ0]; exact hε'⟩
    · intro h
      obtain ⟨hO, hQ, -⟩ := (hU₂ y hyB).1 h
      have h0 : fB y 0 = 0 := (cB.apply_zero_eq_zero_iff y hyB hO).2 hyA
      obtain ⟨-, hO', hP', -, -, hσ0, -⟩ := hTB (fB y) hQ h0
      rw [cB.left_inv y hyB hO] at hO' hP' hσ0
      exact (hU₁ y hyA).2 ⟨hO', hP', by rw [hσ0]; exact hε⟩
  obtain ⟨W, hWdef⟩ : ∃ W : Set M, ∀ y, y ∈ W ↔ (y ∈ A ∧ y ∈ U₁) ∨ (y ∈ B ∧ y ∈ U₂) :=
    ⟨(A ∩ U₁) ∪ (B ∩ U₂), fun y => Iff.rfl⟩
  have hWA : ∀ y ∈ W, y ∈ A → y ∈ U₁ := by
    intro y hy hyA
    rcases (hWdef y).1 hy with ⟨-, h⟩ | ⟨hyB, h⟩
    · exact h
    · exact (hcons y hyA hyB).2 h
  have hWB : ∀ y ∈ W, y ∈ B → y ∈ U₂ := by
    intro y hy hyB
    rcases (hWdef y).1 hy with ⟨hyA, h⟩ | ⟨-, h⟩
    · exact (hcons y hyA hyB).1 h
    · exact h
  have hWo : IsOpen W := by
    have hcompl : Wᶜ = (A ∩ U₁ᶜ) ∪ (B ∩ U₂ᶜ) := by
      ext y
      simp only [mem_compl_iff, hWdef, mem_union, mem_inter_iff, not_or, not_and]
      constructor
      · rintro ⟨h1, h2⟩
        rcases hmemAB y with hy | hy
        · exact Or.inl ⟨hy, h1 hy⟩
        · exact Or.inr ⟨hy, h2 hy⟩
      · rintro (⟨hy, h⟩ | ⟨hy, h⟩)
        · exact ⟨fun _ => h, fun hyB h2 => h ((hcons y hy hyB).2 h2)⟩
        · exact ⟨fun hyA h1 => h ((hcons y hyA hy).1 h1), fun _ => h⟩
    rw [← isClosed_compl_iff, hcompl]
    exact (hA.inter hU₁o.isClosed_compl).union (hB.inter hU₂o.isClosed_compl)
  -- the range of the chart: a box around the image of `x`
  obtain ⟨Ω, hΩo, hΩdef⟩ : ∃ Ω : Set (EuclideanSpace ℝ (Fin n)), IsOpen Ω ∧
      ∀ v, v ∈ Ω ↔ v ∈ P ∧ -ε' < v 0 ∧ v 0 < ε :=
    ⟨P ∩ ({v | -ε' < v 0} ∩ {v | v 0 < ε}), hPo.inter ((isOpen_lt continuous_const hcoord).inter
      (isOpen_lt hcoord continuous_const)), fun v => Iff.rfl⟩
  -- the chart and its inverse
  let F : M → EuclideanSpace ℝ (Fin n) := fun y =>
    if y ∈ A then fA y else setZeroth (fA (gB (setZeroth (fB y) 0))) (-(fB y 0))
  let G : EuclideanSpace ℝ (Fin n) → M := fun v =>
    if 0 ≤ v 0 then gA v else gB (setZeroth (fB (gA (setZeroth v 0))) (-v 0))
  have hFpos : ∀ y, y ∈ A → F y = fA y := fun y h => if_pos h
  have hFneg : ∀ y, y ∉ A →
      F y = setZeroth (fA (gB (setZeroth (fB y) 0))) (-(fB y 0)) := fun y h => if_neg h
  have hGpos : ∀ v : EuclideanSpace ℝ (Fin n), 0 ≤ v 0 → G v = gA v := fun v h => if_pos h
  have hGneg : ∀ v : EuclideanSpace ℝ (Fin n), ¬ 0 ≤ v 0 →
      G v = gB (setZeroth (fB (gA (setZeroth v 0))) (-v 0)) := fun v h => if_neg h
  have hFW : ∀ y ∈ W, F y ∈ Ω ∧ G (F y) = y := by
    intro y hy
    by_cases hyA : y ∈ A
    · obtain ⟨hO, hP, hlt⟩ := (hU₁ y hyA).1 (hWA y hy hyA)
      have h0 := (cA.map_source y hyA hO).2
      rw [hFpos y hyA, hGpos _ h0, cA.left_inv y hyA hO]
      exact ⟨(hΩdef _).2 ⟨hP, by linarith, hlt⟩, rfl⟩
    · have hyB : y ∈ B := (hmemAB y).resolve_left hyA
      obtain ⟨hO, hQ, hlt⟩ := (hU₂ y hyB).1 (hWB y hy hyB)
      have hu0 : 0 < fB y 0 := lt_of_le_of_ne (cB.map_source y hyB hO).2
        (fun h => hyA ((cB.apply_zero_eq_zero_iff y hyB hO).1 h.symm))
      obtain ⟨hV', -, hP', -, -, hσ0, hgσ⟩ :=
        hTB (setZeroth (fB y) 0) ((hQπ _).2 hQ) (setZeroth_apply_zero _ _)
      have hv0 : setZeroth (fA (gB (setZeroth (fB y) 0))) (-(fB y 0)) 0 = -(fB y 0) :=
        setZeroth_apply_zero _ _
      have hneg : ¬ 0 ≤ setZeroth (fA (gB (setZeroth (fB y) 0))) (-(fB y 0)) 0 := by
        rw [hv0]
        linarith
      rw [hFneg y hyA]
      refine ⟨(hΩdef _).2 ⟨(hPπ _).1 ?_, by rw [hv0]; linarith, by rw [hv0]; linarith⟩, ?_⟩
      · rw [setZeroth_setZeroth, hπ0 _ hσ0]
        exact hP'
      · rw [hGneg _ hneg, setZeroth_setZeroth, hπ0 _ hσ0, hgσ,
          cB.right_inv _ hV' (setZeroth_apply_zero _ _).ge, hv0, neg_neg, setZeroth_setZeroth,
          setZeroth_self, cB.left_inv y hyB hO]
  have hGΩ : ∀ v ∈ Ω, G v ∈ W ∧ F (G v) = v := by
    intro v hv
    obtain ⟨hvP, h1, h2⟩ := (hΩdef v).1 hv
    by_cases h0 : 0 ≤ v 0
    · have hV : v ∈ VA := hPV v hvP (by rw [abs_of_nonneg h0]; exact h2)
      obtain ⟨hgA, hgO⟩ := cA.map_target v hV h0
      have hfg := cA.right_inv v hV h0
      rw [hGpos v h0, hFpos _ hgA, hfg]
      exact ⟨(hWdef _).2 (Or.inl ⟨hgA, (hU₁ _ hgA).2
        ⟨hgO, by rw [hfg]; exact hvP, by rw [hfg]; exact h2⟩⟩), rfl⟩
    · have h0' : v 0 < 0 := not_le.1 h0
      obtain ⟨hV', -, hQ', -, -, hτ0, hgτ⟩ :=
        hTA (setZeroth v 0) ((hPπ v).2 hvP) (setZeroth_apply_zero _ _)
      have hu0 : setZeroth (fB (gA (setZeroth v 0))) (-v 0) 0 = -v 0 :=
        setZeroth_apply_zero _ _
      have huQ : setZeroth (fB (gA (setZeroth v 0))) (-v 0) ∈ Q := by
        refine (hQπ _).1 ?_
        rw [setZeroth_setZeroth, hπ0 _ hτ0]
        exact hQ'
      have hu0' : 0 ≤ setZeroth (fB (gA (setZeroth v 0))) (-v 0) 0 := by
        rw [hu0]
        linarith
      have huV : setZeroth (fB (gA (setZeroth v 0))) (-v 0) ∈ VB :=
        hQV _ huQ (by rw [abs_of_nonneg hu0', hu0]; linarith)
      obtain ⟨hgB, hgO⟩ := cB.map_target _ huV hu0'
      have hfg := cB.right_inv _ huV hu0'
      have hnA : gB (setZeroth (fB (gA (setZeroth v 0))) (-v 0)) ∉ A := fun hA' => by
        have h3 := (cB.apply_zero_eq_zero_iff _ hgB hgO).2 hA'
        rw [hfg, hu0] at h3
        linarith
      rw [hGneg v h0]
      refine ⟨(hWdef _).2 (Or.inr ⟨hgB, (hU₂ _ hgB).2
        ⟨hgO, by rw [hfg]; exact huQ, by rw [hfg, hu0]; linarith⟩⟩), ?_⟩
      rw [hFneg _ hnA, hfg, setZeroth_setZeroth, hπ0 _ hτ0, hgτ,
        cA.right_inv _ hV' (setZeroth_apply_zero _ _).ge, hu0, neg_neg, setZeroth_setZeroth,
        setZeroth_self]
  have hGc : ContinuousOn G Ω := by
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro v ⟨hv, hvf⟩
      have h0 : v 0 = 0 := (frontier_le_subset_eq continuous_const hcoord hvf).symm
      obtain ⟨-, -, -, -, -, hτ0, hgτ⟩ := hTA v ((hΩdef v).1 hv).1 h0
      rw [hπ0 v h0, h0, neg_zero, hπ0 _ hτ0, hgτ]
    · rw [(isClosed_le continuous_const hcoord).closure_eq]
      exact cA.continuousOn_invFun.mono (fun v hv => ⟨hv.2, hPV v ((hΩdef v).1 hv.1).1
        (by rw [abs_of_nonneg hv.2]; exact ((hΩdef v).1 hv.1).2.2)⟩)
    · have hsub : Ω ∩ closure {v : EuclideanSpace ℝ (Fin n) | ¬ 0 ≤ v 0} ⊆ Ω ∩ {v | v 0 ≤ 0} :=
        inter_subset_inter_right _ (closure_minimal (fun v hv => le_of_lt (not_le.1 hv))
          (isClosed_le hcoord continuous_const))
      have hT : ∀ v ∈ Ω, _ := fun v hv =>
        hTA (setZeroth v 0) ((hPπ v).2 ((hΩdef v).1 hv).1) (setZeroth_apply_zero _ _)
      have c1 : ContinuousOn (fun v => gA (setZeroth v 0)) Ω :=
        cA.continuousOn_invFun.comp hπ.continuousOn
          (fun v hv => ⟨(setZeroth_apply_zero v 0).ge, (hT v hv).1⟩)
      have c2 : ContinuousOn (fun v => fB (gA (setZeroth v 0))) Ω :=
        cB.continuousOn_toFun.comp c1 (fun v hv => ⟨(hT v hv).2.2.2.1, (hT v hv).2.1⟩)
      have c3 : ContinuousOn (fun v => setZeroth (fB (gA (setZeroth v 0))) (-v 0)) Ω :=
        continuous_setZeroth.comp_continuousOn (c2.prodMk hcoord.neg.continuousOn)
      refine (cB.continuousOn_invFun.comp (c3.mono inter_subset_left) (fun v hv => ?_)).mono hsub
      obtain ⟨-, h1, -⟩ := (hΩdef v).1 hv.1
      have hv0 : v 0 ≤ 0 := hv.2
      have hu0 : setZeroth (fB (gA (setZeroth v 0))) (-v 0) 0 = -v 0 :=
        setZeroth_apply_zero _ _
      have hu0' : 0 ≤ setZeroth (fB (gA (setZeroth v 0))) (-v 0) 0 := by
        rw [hu0]
        linarith
      refine ⟨hu0', hQV _ ((hQπ _).1 ?_) (by rw [abs_of_nonneg hu0', hu0]; linarith)⟩
      rw [setZeroth_setZeroth, hπ0 _ (hT v hv.1).2.2.2.2.2.1]
      exact (hT v hv.1).2.2.1
  have hFc : ContinuousOn F W := by
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro y ⟨hy, hyf⟩
      have hyA : y ∈ A := hA.frontier_subset hyf
      have hyB : y ∈ B := by
        by_contra hyB
        exact hyf.2 (mem_interior.2 ⟨Bᶜ, fun z hz => (hmemAB z).resolve_right hz,
          hB.isOpen_compl, hyB⟩)
      obtain ⟨hOA', -, -⟩ := (hU₁ y hyA).1 (hWA y hy hyA)
      obtain ⟨hOB', -, -⟩ := (hU₂ y hyB).1 (hWB y hy hyB)
      have hu0 : fB y 0 = 0 := (cB.apply_zero_eq_zero_iff y hyB hOB').2 hyA
      have hv0 : fA y 0 = 0 := (cA.apply_zero_eq_zero_iff y hyA hOA').2 hyB
      rw [hπ0 _ hu0, cB.left_inv y hyB hOB', hu0, neg_zero, hπ0 _ hv0]
    · exact cA.continuousOn_toFun.mono (fun y hy =>
        ⟨hA.closure_subset hy.2, ((hU₁ y (hA.closure_subset hy.2)).1
          (hWA y hy.1 (hA.closure_subset hy.2))).1⟩)
    · have hsub : W ∩ closure {y | y ∉ A} ⊆ W ∩ B :=
        inter_subset_inter_right _ (closure_minimal
          (fun y hy => (hmemAB y).resolve_left hy) hB)
      have hWB' : ∀ y ∈ W ∩ B, y ∈ OB ∧ fB y ∈ Q ∧ fB y 0 < ε' :=
        fun y hy => (hU₂ y hy.2).1 (hWB y hy.1 hy.2)
      have hT : ∀ y ∈ W ∩ B, _ := fun y hy =>
        hTB (setZeroth (fB y) 0) ((hQπ _).2 (hWB' y hy).2.1) (setZeroth_apply_zero _ _)
      have d1 : ContinuousOn fB (W ∩ B) :=
        cB.continuousOn_toFun.mono (fun y hy => ⟨hy.2, (hWB' y hy).1⟩)
      have d2 : ContinuousOn (fun y => setZeroth (fB y) 0) (W ∩ B) := hπ.comp_continuousOn d1
      have d3 : ContinuousOn (fun y => gB (setZeroth (fB y) 0)) (W ∩ B) :=
        cB.continuousOn_invFun.comp d2
          (fun y hy => ⟨(setZeroth_apply_zero _ _).ge, (hT y hy).1⟩)
      have d4 : ContinuousOn (fun y => fA (gB (setZeroth (fB y) 0))) (W ∩ B) :=
        cA.continuousOn_toFun.comp d3 (fun y hy => ⟨(hT y hy).2.2.2.1, (hT y hy).2.1⟩)
      exact (continuous_setZeroth.comp_continuousOn
        (d4.prodMk (hcoord.comp_continuousOn d1).neg)).mono hsub
  have hp0 : fA x 0 = 0 := (cA.apply_zero_eq_zero_iff x hxA hxOA).2 hxB
  exact ⟨
    { toFun := F
      invFun := G
      source := W
      target := Ω
      map_source' := fun y hy => (hFW y hy).1
      map_target' := fun v hv => (hGΩ v hv).1
      left_inv' := fun y hy => (hFW y hy).2
      right_inv' := fun v hv => (hGΩ v hv).2
      open_source := hWo
      open_target := hΩo
      continuousOn_toFun := hFc
      continuousOn_invFun := hGc },
    (hWdef x).2 (Or.inl ⟨hxA, (hU₁ x hxA).2 ⟨hxOA, hxP, by rw [hp0]; exact hε⟩⟩)⟩

end IsHalfSpaceChartOn

/-- **A space glued from two manifolds with boundary along their whole boundaries is a manifold
without boundary.** If two closed sets cover a space, each is a manifold with boundary, and the
boundary of each consists of its points that lie in the other, then every point of the space has
a neighbourhood homeomorphic to an open subset of `ℝⁿ`. -/
theorem exists_chart_of_isClosed_union {A B : Set M} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = univ)
    (cA : ∀ a : A, ∃ Φ : OpenPartialHomeomorph A (EuclideanHalfSpace n), a ∈ Φ.source)
    (cB : ∀ b : B, ∃ Φ : OpenPartialHomeomorph B (EuclideanHalfSpace n), b ∈ Φ.source)
    (bA : boundary n A = {a : A | (a : M) ∈ B}) (bB : boundary n B = {b : B | (b : M) ∈ A})
    (x : M) : ∃ Ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ Ψ.source := by
  by_cases hxA : x ∈ A
  · obtain ⟨Φ, hΦ⟩ := cA ⟨x, hxA⟩
    obtain ⟨fA, gA, OA, VA, hcA, hOA⟩ := exists_isHalfSpaceChartOn bA Φ x
    by_cases hxB : x ∈ B
    · obtain ⟨Φ', hΦ'⟩ := cB ⟨x, hxB⟩
      obtain ⟨fB, gB, OB, VB, hcB, hOB⟩ := exists_isHalfSpaceChartOn bB Φ' x
      exact hcA.exists_chart hA hB hAB hcB hxA hxB (hOA x hxA hΦ) (hOB x hxB hΦ')
    · exact hcA.exists_chart_of_notMem hB hAB hxB (hOA x hxA hΦ)
  · have hxB : x ∈ B := (hAB ▸ mem_univ x : x ∈ A ∪ B).resolve_left hxA
    obtain ⟨Φ', hΦ'⟩ := cB ⟨x, hxB⟩
    obtain ⟨fB, gB, OB, VB, hcB, hOB⟩ := exists_isHalfSpaceChartOn bB Φ' x
    exact hcB.exists_chart_of_notMem hA (by rwa [union_comm]) hxA (hOB x hxB hΦ')

omit [NeZero n] in
/-- A compact space in which every point has a neighbourhood homeomorphic to an open subset of
`ℝⁿ` has a countable basis of open sets. -/
theorem secondCountableTopology_of_forall_exists_chart [CompactSpace M]
    (h : ∀ x : M, ∃ Ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ Ψ.source) :
    SecondCountableTopology M := by
  choose Ψ hΨ using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (Ψ x).source)
    (fun x => (Ψ x).open_source) (fun x _ => mem_iUnion.2 ⟨x, hΨ x⟩)
  have : ∀ i : t, SecondCountableTopology (Ψ i).source :=
    fun i => (Ψ i).toHomeomorphSourceTarget.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun i : t => (Ψ i).source) (fun i => (Ψ i).open_source) ?_
  refine eq_univ_of_forall (fun x => ?_)
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  exact mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩

end TopManifold
