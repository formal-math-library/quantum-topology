/-
Calculations in the group presented by the edges and triangles of a simplicial complex.
-/
import Canon.Lemmas.Links2.SimplicialPath.Presentation
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Calculations in the group of edges and triangles

In the group that `Published2.SimplicialPath.relators` presents every two vertices have an element:
that of the edge between them, or the trivial one if there is no edge.  The group of the boundary of
a triangle is infinite cyclic.
-/

open SimpleGraph Published2.SimplicialPath

namespace Published3.SimplicialComplex

variable {V : Type*} {K : PreAbstractSimplicialComplex V} {T : SimpleGraph V}

open Classical in
variable (K T) in
/-- The element of two vertices: that of the edge between them, or the trivial one. -/
noncomputable def edgeValue (v w : V) : PresentedGroup (relators K T) :=
  if h : ∃ s ∈ K, v ∈ s ∧ w ∈ s then .of ⟨v, w, h⟩ else 1

/-- The element of the ends of an edge. -/
theorem of_eq_edgeValue (e : OrientedEdge K) :
    PresentedGroup.of e = edgeValue K T e.source e.target := by
  rw [edgeValue, dif_pos e.exists_mem]

/-- Two sides of a triangle multiply to the third. -/
theorem edgeValue_mul {s : Finset V} (hs : s ∈ K) {u v w : V} (hu : u ∈ s) (hv : v ∈ s)
    (hw : w ∈ s) : edgeValue K T u v * edgeValue K T v w = edgeValue K T u w := by
  rw [edgeValue, edgeValue, edgeValue, dif_pos ⟨s, hs, hu, hv⟩, dif_pos ⟨s, hs, hv, hw⟩,
    dif_pos ⟨s, hs, hu, hw⟩, of_mul_of hs hu hv hw]

/-- The element of a vertex and itself is trivial. -/
theorem edgeValue_self (v : V) : edgeValue K T v v = 1 := by
  rw [edgeValue]
  split_ifs with h
  exacts [of_self h, rfl]

/-- The edges of the tree are trivial. -/
theorem edgeValue_of_adj {v w : V} (h : T.Adj v w) : edgeValue K T v w = 1 := by
  rw [edgeValue]
  split_ifs with h'
  exacts [of_tree _ h, rfl]

/-- The two directions of an edge are inverse to each other. -/
theorem edgeValue_swap (v w : V) : edgeValue K T w v = (edgeValue K T v w)⁻¹ := by
  by_cases h : ∃ s ∈ K, v ∈ s ∧ w ∈ s
  · obtain ⟨s, hs, hv, hw⟩ := h
    exact eq_inv_of_mul_eq_one_left ((edgeValue_mul hs hw hv hw).trans (edgeValue_self w))
  · rw [edgeValue, edgeValue, dif_neg h, dif_neg fun ⟨s, hs, hw, hv⟩ => h ⟨s, hs, hv, hw⟩, inv_one]

section Triangle

variable [DecidableEq V] {a b c : V}

/-- The boundary of a triangle is a finite complex. -/
theorem finite_faces_triangle (hK : K.faces = {s | s.Nonempty ∧ s ⊂ {a, b, c}}) :
    K.faces.Finite :=
  ({a, b, c} : Finset V).powerset.finite_toSet.subset fun s hs => by
    rw [hK] at hs
    exact Finset.mem_coe.2 (Finset.mem_powerset.2 hs.2.1)

/-- In the boundary of a triangle one vertex is joined to all. -/
theorem exists_mem_triangle (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hK : K.faces = {s | s.Nonempty ∧ s ⊂ {a, b, c}}) {v : V} (hv : v ∈ ({a, b, c} : Finset V)) :
    ∃ s ∈ K, a ∈ s ∧ v ∈ s := by
  refine ⟨{a, v}, ?_, by simp, by simp⟩
  change _ ∈ K.faces
  rw [hK]
  refine ⟨Finset.insert_nonempty _ _, Finset.ssubset_iff_subset_ne.2 ⟨?_, fun h => ?_⟩⟩
  · exact Finset.insert_subset (Finset.mem_insert_self _ _) (Finset.singleton_subset_iff.2 hv)
  · have h3 := congrArg Finset.card h
    rw [Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩] at h3
    exact absurd (Finset.card_le_two (a := a) (b := v)) (by omega)

/-- The vertices of the boundary of a triangle. -/
theorem mem_of_singleton_mem_triangle (hK : K.faces = {s | s.Nonempty ∧ s ⊂ {a, b, c}}) {v : V}
    (hv : {v} ∈ K.faces) : v ∈ ({a, b, c} : Finset V) := by
  rw [hK] at hv
  exact hv.2.1 (Finset.mem_singleton_self _)

/-- The group of the boundary of a triangle is infinite cyclic. -/
theorem exists_mulEquiv_int (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hK : K.faces = {s | s.Nonempty ∧ s ⊂ {a, b, c}}) :
    ∃ φ : PresentedGroup (relators K (starGraph a)) ≃* Multiplicative ℤ,
      φ (edgeValue K _ b c) = Multiplicative.ofAdd 1 := by
  let wt : V × V → Multiplicative ℤ := fun e =>
    if e = (b, c) then .ofAdd 1 else if e = (c, b) then .ofAdd (-1) else 1
  have hbc' : ∃ s ∈ K, b ∈ s ∧ c ∈ s := by
    refine ⟨{b, c}, ?_, by simp, by simp⟩
    change _ ∈ K.faces
    rw [hK]
    refine ⟨Finset.insert_nonempty _ _, Finset.ssubset_insert ?_⟩
    simp [hab, hac]
  have hrel : ∀ r ∈ relators K (starGraph a),
      FreeGroup.lift (fun e : OrientedEdge K => wt (e.source, e.target)) r = 1 := by
    rintro _ (⟨⟨v, w, he⟩, h, rfl⟩ | ⟨s, hs, u, v, w, hu, hv, hw, rfl⟩)
    · rw [FreeGroup.lift_apply_of]
      have h1 := (starGraph_adj.1 h).2
      simp only at h1 ⊢
      have h2 : (v, w) ≠ (b, c) := by
        rintro ⟨⟩
        exact h1.elim hab.symm hac.symm
      have h3 : (v, w) ≠ (c, b) := by
        rintro ⟨⟩
        exact h1.elim hac.symm hab.symm
      simp only [wt, if_neg h2, if_neg h3]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      change s ∈ K.faces at hs
      rw [hK] at hs
      have hno : ¬ (a ∈ s ∧ b ∈ s ∧ c ∈ s) := fun ⟨ha, hb, hc⟩ => hs.2.2 fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        obtain rfl | rfl | rfl := hx <;> assumption
      have hu' := hs.2.1 hu
      have hv' := hs.2.1 hv
      have hw' := hs.2.1 hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv' hw'
      obtain rfl | rfl | rfl := hu' <;> obtain rfl | rfl | rfl := hv' <;>
        obtain rfl | rfl | rfl := hw' <;>
          first
          | exact absurd ⟨by assumption, by assumption, by assumption⟩ hno
          | simp [wt, hab, hac, hbc, hbc.symm]
  let φ := PresentedGroup.toGroup hrel
  let ψ := zpowersHom (PresentedGroup (relators K (starGraph a))) (edgeValue K _ b c)
  have hψ (n : ℤ) : ψ (.ofAdd n) = edgeValue K _ b c ^ n := rfl
  have hφ : φ (edgeValue K _ b c) = .ofAdd 1 := by
    rw [edgeValue, dif_pos hbc']
    exact (PresentedGroup.toGroup.of hrel).trans (if_pos rfl)
  refine ⟨φ.toMulEquiv ψ (PresentedGroup.ext fun ⟨v, w, h⟩ => ?_) (MonoidHom.ext_mint ?_), hφ⟩
  · show ψ (φ (PresentedGroup.of ⟨v, w, h⟩)) = PresentedGroup.of ⟨v, w, h⟩
    rw [show φ (PresentedGroup.of ⟨v, w, h⟩) = wt (v, w) from PresentedGroup.toGroup.of hrel,
      of_eq_edgeValue]
    simp only
    by_cases h1 : (v, w) = (b, c)
    · cases h1
      rw [show wt (b, c) = .ofAdd 1 from if_pos rfl, hψ, zpow_one]
    by_cases h2 : (v, w) = (c, b)
    · cases h2
      rw [edgeValue_swap b c, show wt (c, b) = .ofAdd (-1) from (if_neg h1).trans (if_pos rfl), hψ,
        zpow_neg_one]
    rw [show wt (v, w) = 1 from (if_neg h1).trans (if_neg h2), map_one]
    by_cases hvw : v = w
    · rw [hvw, edgeValue_self]
    by_cases ha : v = a ∨ w = a
    · exact (edgeValue_of_adj (starGraph_adj.2 ⟨hvw, ha⟩)).symm
    obtain ⟨s, hs, hv, hw⟩ := h
    change s ∈ K.faces at hs
    rw [hK] at hs
    have hv' := hs.2.1 hv
    have hw' := hs.2.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv' hw'
    rw [not_or] at ha
    obtain rfl | rfl := hv'.resolve_left ha.1 <;> obtain rfl | rfl := hw'.resolve_left ha.2
    exacts [absurd rfl hvw, absurd rfl h1, absurd rfl h2, absurd rfl hvw]
  · show φ (ψ (.ofAdd 1)) = .ofAdd 1
    rw [hψ, zpow_one, hφ]

end Triangle

end Published3.SimplicialComplex
