import Canon.Lemmas.SingularHomology.ContractibleSheets
import Canon.StatementNotions.TriangulatedSpace
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Contractible

/-!
# Sheets in the space of a triangulation

An open subset of the space of a triangulation is often the image of disjoint convex open pieces of
the tetrahedra, each with a centre, which the gluings carry to each other with their centres.  Then
the straight lines to the centres contract the connected parts of the subset.

## Main definitions

* `TriangulatedSpace.Sheets`: convex pieces of the tetrahedra with labels.
* `TriangulatedSpace.Sheets.carrier`: the open set that they cover.
* `TriangulatedSpace.Sheets.contract`: the contraction to the centres.

## Main results

* `TriangulatedSpace.Sheets.contractibleSpace_sheet`: the points with one label form a
  contractible space.
-/

noncomputable section

open QuantumTeichmuller Topology

namespace StatementNotions

namespace TriangulatedSpace

variable (X : OrderedTriangulation)

/-- A point of one of the tetrahedra. -/
abbrev Point : Type :=
  Σ _ : X.Tet, stdSimplex ℝ (Fin 4)

/-- The gluing of the side opposite to `i` carries the point `p` to the point `q`. -/
def GluesAlong (i : Fin 4) (p q : Point X) : Prop :=
  q.1 = (X.partner (p.1, i)).1 ∧ p.2 i = 0 ∧ q.2 (X.partner (p.1, i)).2 = 0 ∧
    ∀ k : Fin 3, q.2 ((X.partner (p.1, i)).2.succAbove k) = p.2 (i.succAbove k)

variable {X}

/-- The gluing of the partner of a side is the inverse. -/
theorem GluesAlong.symm {i : Fin 4} {p q : Point X} (h : GluesAlong X i p q) :
    GluesAlong X (X.partner (p.1, i)).2 q p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : X.partner (q.1, (X.partner (p.1, i)).2) = (p.1, i) := by
    rw [h1]
    exact X.partner_involutive (p.1, i)
  refine ⟨?_, h3, ?_, fun k => ?_⟩
  · rw [e]
  · rw [e]
    exact h2
  · rw [e]
    exact (h4 k).symm

/-- The point of the space that a point of a tetrahedron gives. -/
def ofPoint (p : Point X) : TriangulatedSpace X :=
  Quot.mk _ p

theorem ofPoint_eq_ofPoint {i : Fin 4} {p q : Point X} (h : GluesAlong X i p q) :
    ofPoint p = ofPoint q :=
  Quot.sound ⟨i, h⟩

theorem isQuotientMap_ofPoint : IsQuotientMap (ofPoint : Point X → TriangulatedSpace X) :=
  isQuotientMap_quot_mk

/-- The point at the time `s` of the segment from `x` to `y`. -/
def segment (s : unitInterval) (x y : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨(1 - s : ℝ) • (x : Fin 4 → ℝ) + (s : ℝ) • (y : Fin 4 → ℝ),
    convex_stdSimplex ℝ (Fin 4) x.2 y.2 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)⟩

theorem segment_apply (s : unitInterval) (x y : stdSimplex ℝ (Fin 4)) (i : Fin 4) :
    segment s x y i = (1 - s : ℝ) * x i + (s : ℝ) * y i :=
  rfl

/-- The gluings are affine. -/
theorem GluesAlong.segment {i : Fin 4} {p q : Point X} (h : GluesAlong X i p q)
    {x y : stdSimplex ℝ (Fin 4)} (h' : GluesAlong X i ⟨p.1, x⟩ ⟨q.1, y⟩) (s : unitInterval) :
    GluesAlong X i ⟨p.1, segment s p.2 x⟩ ⟨q.1, segment s q.2 y⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨-, h2', h3', h4'⟩ := h'
  refine ⟨h1, ?_, ?_, fun k => ?_⟩
  · simp only [segment_apply, h2, h2', mul_zero, add_zero]
  · simp only [segment_apply, h3, h3', mul_zero, add_zero]
  · simp only [segment_apply, h4, h4']

variable (X) in
/-- Disjoint convex open pieces of the tetrahedra, with centres and with labels in `J`, which the
gluings carry to each other. -/
structure Sheets (J : Type) where
  /-- The pieces. -/
  Piece : Type
  /-- The tetrahedron of a piece. -/
  tet : Piece → X.Tet
  /-- The coordinates of the points of a piece. -/
  region : Piece → Set (Fin 4 → ℝ)
  /-- The centre of a piece. -/
  centre : Piece → stdSimplex ℝ (Fin 4)
  /-- The label of a piece. -/
  label : Piece → J
  isOpen_region : ∀ k, IsOpen (region k)
  convex_region : ∀ k, Convex ℝ (region k)
  centre_mem : ∀ k, (centre k : Fin 4 → ℝ) ∈ region k
  eq_of_mem : ∀ {k k' : Piece} {x : Fin 4 → ℝ}, tet k = tet k' → x ∈ region k → x ∈ region k' →
    k = k'
  glue : ∀ {i : Fin 4} {p q : Point X} {k : Piece}, GluesAlong X i p q → tet k = p.1 →
    (p.2 : Fin 4 → ℝ) ∈ region k → ∃ k', tet k' = q.1 ∧ (q.2 : Fin 4 → ℝ) ∈ region k' ∧
      label k' = label k ∧ GluesAlong X i ⟨tet k, centre k⟩ ⟨tet k', centre k'⟩
  /-- The centre of the pieces with a label. -/
  base : J → TriangulatedSpace X
  base_label : ∀ k, base (label k) = ofPoint ⟨tet k, centre k⟩
  exists_label_eq : ∀ j, ∃ k, label k = j

namespace Sheets

variable {J : Type} (D : Sheets X J)

/-- The point `p` lies in the piece `k`. -/
def Mem (k : D.Piece) (p : Point X) : Prop :=
  D.tet k = p.1 ∧ (p.2 : Fin 4 → ℝ) ∈ D.region k

variable {D}

theorem Mem.eq {k k' : D.Piece} {p : Point X} (h : D.Mem k p) (h' : D.Mem k' p) : k = k' :=
  D.eq_of_mem (h.1.trans h'.1.symm) h.2 h'.2

theorem Mem.exists_of_glues {k : D.Piece} {p q : Point X} (h : D.Mem k p)
    (hpq : GluesPoints X p q) : ∃ k', D.Mem k' q ∧ D.label k' = D.label k := by
  obtain ⟨i, hi⟩ := hpq
  obtain ⟨k', h1, h2, h3, -⟩ := D.glue hi h.1 h.2
  exact ⟨k', ⟨h1, h2⟩, h3⟩

theorem glues_symm {p q : Point X} (h : GluesPoints X p q) : GluesPoints X q p := by
  obtain ⟨i, hi⟩ := h
  exact ⟨_, GluesAlong.symm hi⟩

variable (D)

/-- The points of the space in the pieces with the label `j`. -/
def sheet (j : J) : Set (TriangulatedSpace X) :=
  {y | Quot.lift (fun p => ∃ k, D.Mem k p ∧ D.label k = j) (fun _ _ hpq => propext
    ⟨fun ⟨_, hk, hj⟩ => (hk.exists_of_glues hpq).imp fun _ h => ⟨h.1, h.2.trans hj⟩,
      fun ⟨_, hk, hj⟩ => (hk.exists_of_glues (glues_symm hpq)).imp
        fun _ h => ⟨h.1, h.2.trans hj⟩⟩) y}

theorem ofPoint_mem_sheet {j : J} {p : Point X} :
    ofPoint p ∈ D.sheet j ↔ ∃ k, D.Mem k p ∧ D.label k = j :=
  Iff.rfl

theorem isOpen_sheet (j : J) : IsOpen (D.sheet j) := by
  refine isQuotientMap_ofPoint.isOpen_preimage.1 (isOpen_sigma_iff.2 fun t => ?_)
  have e : Sigma.mk t ⁻¹' (ofPoint ⁻¹' D.sheet j) =
      ⋃ k : {k : D.Piece // D.tet k = t ∧ D.label k = j},
        {x : stdSimplex ℝ (Fin 4) | (x : Fin 4 → ℝ) ∈ D.region k} := by
    ext x
    simp only [Set.mem_preimage, ofPoint_mem_sheet, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨k, hk, hj⟩ => ⟨⟨k, hk.1, hj⟩, hk.2⟩, fun ⟨k, hk⟩ => ⟨k, ⟨k.2.1, hk⟩, k.2.2⟩⟩
  rw [e]
  exact isOpen_iUnion fun k => (D.isOpen_region k).preimage continuous_subtype_val

/-- The points of the space in the pieces. -/
def carrier : Set (TriangulatedSpace X) :=
  ⋃ j, D.sheet j

theorem isOpen_carrier : IsOpen D.carrier :=
  isOpen_iUnion D.isOpen_sheet

theorem eq_of_mem_sheet {j j' : J} {y : TriangulatedSpace X} (h : y ∈ D.sheet j)
    (h' : y ∈ D.sheet j') : j = j' := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep y
  obtain ⟨k, hk, rfl⟩ := (D.ofPoint_mem_sheet (p := p)).1 h
  obtain ⟨k', hk', rfl⟩ := (D.ofPoint_mem_sheet (p := p)).1 h'
  rw [hk.eq hk']

/-- The label of a point of the carrier. -/
def labelOf (y : D.carrier) : J :=
  (Set.mem_iUnion.1 y.2).choose

theorem mem_sheet_labelOf (y : D.carrier) : (y : TriangulatedSpace X) ∈ D.sheet (D.labelOf y) :=
  (Set.mem_iUnion.1 y.2).choose_spec

theorem labelOf_eq_iff {y : D.carrier} {j : J} :
    D.labelOf y = j ↔ (y : TriangulatedSpace X) ∈ D.sheet j :=
  ⟨fun h => h ▸ D.mem_sheet_labelOf y, fun h => D.eq_of_mem_sheet (D.mem_sheet_labelOf y) h⟩

theorem continuous_labelOf [TopologicalSpace J] [DiscreteTopology J] : Continuous D.labelOf := by
  refine continuous_discrete_rng.2 fun j => ?_
  have e : D.labelOf ⁻¹' {j} = Subtype.val ⁻¹' D.sheet j := by
    ext y
    exact D.labelOf_eq_iff
  rw [e]
  exact (D.isOpen_sheet j).preimage continuous_subtype_val

theorem continuous_segment (c : stdSimplex ℝ (Fin 4)) : Continuous
    fun a : Point X × unitInterval => (⟨a.1.1, segment a.2 a.1.2 c⟩ : Point X) := by
  have h : Continuous fun a : Σ _ : X.Tet, stdSimplex ℝ (Fin 4) × unitInterval =>
      (⟨a.1, segment a.2.2 a.2.1 c⟩ : Point X) := by
    refine continuous_sigma fun t => continuous_sigmaMk.comp (Continuous.subtype_mk ?_ _)
    fun_prop
  exact h.comp (Homeomorph.sigmaProdDistrib (X := fun _ : X.Tet => stdSimplex ℝ (Fin 4))
    (Y := unitInterval)).continuous

open Classical in
/-- The point at the time `s` of the segment from `p` to the centre of its piece. -/
def toCentre (s : unitInterval) (p : Point X) : Point X :=
  if h : ∃ k, D.Mem k p then ⟨p.1, segment s p.2 (D.centre h.choose)⟩ else p

variable {D} in
theorem Mem.toCentre_eq {k : D.Piece} {p : Point X} (h : D.Mem k p) (s : unitInterval) :
    D.toCentre s p = ⟨p.1, segment s p.2 (D.centre k)⟩ := by
  have h' : ∃ k, D.Mem k p := ⟨k, h⟩
  rw [toCentre, dif_pos h', h'.choose_spec.eq h]

variable {D} in
theorem Mem.toCentre {k : D.Piece} {p : Point X} (h : D.Mem k p) (s : unitInterval) :
    D.Mem k (D.toCentre s p) := by
  rw [h.toCentre_eq]
  exact ⟨h.1, D.convex_region k h.2 (D.centre_mem k) (sub_nonneg.2 s.2.2) s.2.1
    (sub_add_cancel _ _)⟩

/-- The point at the time `s` of the straight line from a point of the space to the centre of its
piece. -/
def contract (s : unitInterval) : TriangulatedSpace X → TriangulatedSpace X :=
  Quot.lift (fun p => ofPoint (D.toCentre s p)) fun p q hpq => by
    by_cases h : ∃ k, D.Mem k p
    · obtain ⟨k, hk⟩ := h
      obtain ⟨i, hi⟩ := hpq
      obtain ⟨k', h1, h2, -, h4⟩ := D.glue hi hk.1 hk.2
      have hk' : D.Mem k' q := ⟨h1, h2⟩
      simp only [hk.toCentre_eq, hk'.toCentre_eq]
      refine ofPoint_eq_ofPoint (GluesAlong.segment hi ?_ s)
      rw [hk.1, hk'.1] at h4
      exact h4
    · have h' : ¬ ∃ k, D.Mem k q := fun ⟨k, hk⟩ =>
        h ((hk.exists_of_glues (glues_symm hpq)).imp fun _ h => h.1)
      simp only [toCentre, dif_neg h, dif_neg h']
      exact Quot.sound hpq

theorem contract_ofPoint (s : unitInterval) (p : Point X) :
    D.contract s (ofPoint p) = ofPoint (D.toCentre s p) :=
  rfl

theorem contract_mem {j : J} {y : TriangulatedSpace X} (hy : y ∈ D.sheet j) (s : unitInterval) :
    D.contract s y ∈ D.sheet j := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep y
  obtain ⟨k, hk, hj⟩ := (D.ofPoint_mem_sheet (p := p)).1 hy
  exact D.ofPoint_mem_sheet.2 ⟨k, hk.toCentre s, hj⟩

theorem continuous_contract (j : J) :
    Continuous fun a : D.sheet j × unitInterval => D.contract a.2 a.1 := by
  refine (isQuotientMap_ofPoint.restrictPreimage_isOpen
    (D.isOpen_sheet j)).continuous_lift_prod_left ?_
  refine continuous_iff_continuousAt.2 fun a => ?_
  obtain ⟨k, hk, hj⟩ := D.ofPoint_mem_sheet.1 a.1.2
  have ho : IsOpen {p : Point X | D.Mem k p} := by
    refine isOpen_sigma_iff.2 fun t => ?_
    by_cases ht : D.tet k = t
    · subst ht
      have e : Sigma.mk (D.tet k) ⁻¹' {p : Point X | D.Mem k p} = Subtype.val ⁻¹' D.region k := by
        ext x
        exact and_iff_right rfl
      exact e ▸ (D.isOpen_region k).preimage continuous_subtype_val
    · simp [Mem, ht]
  have hn : ∀ᶠ b in 𝓝 a, D.Mem k (b.1 : Point X) :=
    (ho.preimage (continuous_subtype_val.comp continuous_fst)).mem_nhds hk
  refine ContinuousAt.congr (f := fun b => ofPoint
    (⟨(b.1 : Point X).1, segment b.2 (b.1 : Point X).2 (D.centre k)⟩ : Point X)) ?_
    (hn.mono fun b hb => ?_)
  · exact (isQuotientMap_ofPoint.continuous.comp ((continuous_segment (D.centre k)).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))).continuousAt
  · change _ = ofPoint (D.toCentre b.2 b.1)
    rw [hb.toCentre_eq]

/-- The points with one label form a contractible space. -/
theorem contractibleSpace_sheet (j : J) : ContractibleSpace (D.sheet j) := by
  obtain ⟨k, rfl⟩ := D.exists_label_eq j
  have hk : D.Mem k (⟨D.tet k, D.centre k⟩ : Point X) := ⟨rfl, D.centre_mem k⟩
  let c : D.sheet (D.label k) := ⟨ofPoint ⟨D.tet k, D.centre k⟩, D.ofPoint_mem_sheet.2 ⟨k, hk, rfl⟩⟩
  refine (contractible_iff_id_nullhomotopic _).2 ⟨c, ⟨{
    toFun := fun a => ⟨D.contract a.1 a.2, D.contract_mem a.2.2 a.1⟩
    continuous_toFun := ((D.continuous_contract (D.label k)).comp continuous_swap).subtype_mk _
    map_zero_left := fun y => ?_
    map_one_left := fun y => ?_ }⟩⟩
  · obtain ⟨y, hy⟩ := y
    obtain ⟨p, rfl⟩ := Quot.exists_rep y
    obtain ⟨k', hk', -⟩ := (D.ofPoint_mem_sheet (p := p)).1 hy
    refine Subtype.ext ?_
    change ofPoint (D.toCentre 0 p) = ofPoint p
    rw [hk'.toCentre_eq]
    congr 2
    ext i
    simp [segment_apply]
  · obtain ⟨y, hy⟩ := y
    obtain ⟨p, rfl⟩ := Quot.exists_rep y
    obtain ⟨k', hk', hj⟩ := (D.ofPoint_mem_sheet (p := p)).1 hy
    refine Subtype.ext ?_
    change ofPoint (D.toCentre 1 p) = ofPoint ⟨D.tet k, D.centre k⟩
    rw [hk'.toCentre_eq, ← D.base_label, ← hj, D.base_label, hk'.1]
    congr 2
    ext i
    simp [segment_apply]

/-- The fibres of the label are contractible. -/
theorem contractibleSpace_preimage (j : J) : ContractibleSpace (D.labelOf ⁻¹' {j}) := by
  have := D.contractibleSpace_sheet j
  let e : (D.labelOf ⁻¹' {j}) ≃ₜ D.sheet j :=
    { toFun := fun y => ⟨y.1, D.labelOf_eq_iff.1 y.2⟩
      invFun := fun y => ⟨⟨y, Set.mem_iUnion.2 ⟨j, y.2⟩⟩, D.labelOf_eq_iff.2 y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact e.contractibleSpace

end Sheets

end TriangulatedSpace

end StatementNotions

end
