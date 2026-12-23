/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.SimplicialComplex.Ordered
import Canon.SimplicialComplex.SingularManifold
import Canon.Lemmas.TensorNetwork.Network
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Dedup
import Mathlib.GroupTheory.Perm.Fin

/-!
# Faces of ordered tetrahedra in an oriented singular manifold

In a singular 3-manifold whose simplices are ordered, compatibly with passing to faces, and with
an orientation `P`, every ordered triangle is a face of exactly two ordered tetrahedra, and the
orientation makes it a face with sign `-` of one of them and a face with sign `+` of the other.
The orders of the simplices are given by a relation `<` on the vertices that is a strict total
order on every simplex (`PreAbstractSimplicialComplex.IsOrdered`); a total order of all the
vertices is one case.  In the language of
`TensorNetwork`: with the positive tetrahedra those whose ordering lies in `P`, every triangle is
a vector slot of exactly one tetrahedron and a covector slot of exactly one
(`PreAbstractSimplicialComplex.existsUnique_vectorSlot`, `existsUnique_covectorSlot`).  This is
what makes the state sum of a closed oriented complex a trace.
-/

open Classical

namespace PreAbstractSimplicialComplex

variable {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
  {P : Set (Fin 4 → V)}

/-! ### Increasing tuples are determined by their sets of entries -/

/-- Two increasing lists with the same set of entries, a simplex of a complex whose simplices
are ordered, are equal. -/
theorem list_eq_of_pairwise_lt {l l' : List V} (hl : l.toFinset ∈ K.faces)
    (h : l.Pairwise (· < ·)) (h' : l'.Pairwise (· < ·)) (heq : l.toFinset = l'.toFinset) :
    l = l' := by
  have hm : ∀ a ∈ l, a ∈ l.toFinset := fun a ha => List.mem_toFinset.2 ha
  have hm' : ∀ a ∈ l', a ∈ l.toFinset := fun a ha => heq ▸ List.mem_toFinset.2 ha
  exact List.Perm.eq_of_pairwise
    (fun a b ha hb hab hba => (IsOrdered.not_lt_of_lt hl (hm a ha) (hm' b hb) hab hba).elim) h h'
    (List.perm_of_nodup_nodup_toFinset_eq
      (h.imp_of_mem fun ha _ hab => IsOrdered.ne_of_lt hl (hm _ ha) hab)
      (h'.imp_of_mem fun ha _ hab => IsOrdered.ne_of_lt hl (hm' _ ha) hab) heq)

namespace OrdEdge

omit [K.IsOrdered] in
/-- The set of the two vertices of an ordered edge. -/
def verts (e : K.OrdEdge) : Finset V := {e.1.1, e.1.2}

omit [K.IsOrdered] in
theorem verts_mem (e : K.OrdEdge) : e.verts ∈ K.faces := e.2.2

theorem verts_injective : Function.Injective (verts : K.OrdEdge → Finset V) := by
  rintro ⟨⟨a, b⟩, hab, hf⟩ ⟨⟨a', b'⟩, hab', hf'⟩ h
  have hl : [a, b] = [a', b'] :=
    list_eq_of_pairwise_lt (by simpa using hf) (by simpa using hab) (by simpa using hab')
      (by simpa [verts] using h)
  simp only [List.cons.injEq, and_true] at hl
  exact Subtype.ext (Prod.ext hl.1 hl.2)

/-- An ordered edge has two vertices. -/
theorem card_verts (e : K.OrdEdge) : e.verts.card = 2 :=
  Finset.card_pair (IsOrdered.ne_of_lt e.2.2 (by simp) e.2.1)

end OrdEdge

namespace OrdTriangle

omit [K.IsOrdered] in
/-- The set of the three vertices of an ordered triangle. -/
def verts (t : K.OrdTriangle) : Finset V := {t.1.1, t.1.2.1, t.1.2.2}

omit [K.IsOrdered] in
theorem verts_mem (t : K.OrdTriangle) : t.verts ∈ K.faces := t.2.2.2

/-- The first vertex of an ordered triangle is below the last one. -/
theorem lt02 (t : K.OrdTriangle) : t.1.1 < t.1.2.2 :=
  IsOrdered.lt_trans_of_mem t.2.2.2 (by simp) (by simp) (by simp) t.2.1 t.2.2.1

theorem verts_injective : Function.Injective (verts : K.OrdTriangle → Finset V) := by
  intro t t' h
  have h02 := t.lt02
  have h02' := t'.lt02
  obtain ⟨⟨a, b, c⟩, hab, hbc, hf⟩ := t
  obtain ⟨⟨a', b', c'⟩, hab', hbc', hf'⟩ := t'
  have hl : [a, b, c] = [a', b', c'] :=
    list_eq_of_pairwise_lt (by simpa using hf) (by simpa using ⟨⟨hab, h02⟩, hbc⟩)
      (by simpa using ⟨⟨hab', h02'⟩, hbc'⟩) (by simpa [verts] using h)
  simp only [List.cons.injEq, and_true] at hl
  exact Subtype.ext (Prod.ext hl.1 (Prod.ext hl.2.1 hl.2.2))

theorem card_verts (t : K.OrdTriangle) : t.verts.card = 3 := by
  have h02 := t.lt02
  obtain ⟨⟨a, b, c⟩, hab, hbc, hf⟩ := t
  have h1 : a ≠ b := IsOrdered.ne_of_lt hf (by simp) hab
  have h2 : a ≠ c := IsOrdered.ne_of_lt hf (by simp) h02
  have h3 : b ≠ c := IsOrdered.ne_of_lt hf (by simp) hbc
  simp [verts, h1, h2, h3]

end OrdTriangle

namespace OrdTetrahedron

omit [K.IsOrdered] in
/-- The set of the four vertices of an ordered tetrahedron. -/
def verts (σ : K.OrdTetrahedron) : Finset V := {σ.1.1, σ.1.2.1, σ.1.2.2.1, σ.1.2.2.2}

omit [K.IsOrdered] in
theorem verts_mem (σ : K.OrdTetrahedron) : σ.verts ∈ K.faces := σ.2.2.2.2

/-- The first vertex of an ordered tetrahedron is below the third one. -/
theorem lt02 (σ : K.OrdTetrahedron) : σ.1.1 < σ.1.2.2.1 :=
  IsOrdered.lt_trans_of_mem σ.2.2.2.2 (by simp) (by simp) (by simp) σ.2.1 σ.2.2.1

/-- The second vertex of an ordered tetrahedron is below the last one. -/
theorem lt13 (σ : K.OrdTetrahedron) : σ.1.2.1 < σ.1.2.2.2 :=
  IsOrdered.lt_trans_of_mem σ.2.2.2.2 (by simp) (by simp) (by simp) σ.2.2.1 σ.2.2.2.1

/-- The first vertex of an ordered tetrahedron is below the last one. -/
theorem lt03 (σ : K.OrdTetrahedron) : σ.1.1 < σ.1.2.2.2 :=
  IsOrdered.lt_trans_of_mem σ.2.2.2.2 (by simp) (by simp) (by simp) σ.2.1 σ.lt13

theorem verts_injective : Function.Injective (verts : K.OrdTetrahedron → Finset V) := by
  intro σ σ' h
  have h02 := σ.lt02
  have h13 := σ.lt13
  have h03 := σ.lt03
  have h02' := σ'.lt02
  have h13' := σ'.lt13
  have h03' := σ'.lt03
  obtain ⟨⟨a, b, c, d⟩, hab, hbc, hcd, hf⟩ := σ
  obtain ⟨⟨a', b', c', d'⟩, hab', hbc', hcd', hf'⟩ := σ'
  have hl : [a, b, c, d] = [a', b', c', d'] :=
    list_eq_of_pairwise_lt (by simpa using hf)
      (by simpa using ⟨⟨hab, h02, h03⟩, ⟨hbc, h13⟩, hcd⟩)
      (by simpa using ⟨⟨hab', h02', h03'⟩, ⟨hbc', h13'⟩, hcd'⟩)
      (by simpa [verts] using h)
  simp only [List.cons.injEq, and_true] at hl
  exact Subtype.ext (Prod.ext hl.1 (Prod.ext hl.2.1 (Prod.ext hl.2.2.1 hl.2.2.2)))

/-- The six pairs of vertices of an ordered tetrahedron are pairs of distinct vertices. -/
theorem ne_of_verts (σ : K.OrdTetrahedron) :
    σ.1.1 ≠ σ.1.2.1 ∧ σ.1.1 ≠ σ.1.2.2.1 ∧ σ.1.1 ≠ σ.1.2.2.2 ∧ σ.1.2.1 ≠ σ.1.2.2.1 ∧
      σ.1.2.1 ≠ σ.1.2.2.2 ∧ σ.1.2.2.1 ≠ σ.1.2.2.2 :=
  ⟨IsOrdered.ne_of_lt σ.2.2.2.2 (by simp) σ.2.1, IsOrdered.ne_of_lt σ.2.2.2.2 (by simp) σ.lt02,
    IsOrdered.ne_of_lt σ.2.2.2.2 (by simp) σ.lt03,
    IsOrdered.ne_of_lt σ.2.2.2.2 (by simp) σ.2.2.1,
    IsOrdered.ne_of_lt σ.2.2.2.2 (by simp) σ.lt13,
    IsOrdered.ne_of_lt σ.2.2.2.2 (by simp) σ.2.2.2.1⟩

theorem toFun_injective (σ : K.OrdTetrahedron) : Function.Injective σ.toFun := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := σ.ne_of_verts
  obtain ⟨⟨a, b, c, d⟩, hab, hbc, hcd, hf⟩ := σ
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [toFun]

omit [K.IsOrdered] in
theorem image_toFun (σ : K.OrdTetrahedron) : Finset.univ.image σ.toFun = σ.verts := by
  ext v
  simp [toFun, verts, Fin.exists_fin_succ, eq_comm]

/-- An ordered tetrahedron has four vertices. -/
theorem card_verts (σ : K.OrdTetrahedron) : σ.verts.card = 4 := by
  rw [← σ.image_toFun, Finset.card_image_of_injective _ σ.toFun_injective]
  rfl

theorem face0_ne_face2 (σ : K.OrdTetrahedron) : σ.face0 ≠ σ.face2 := by
  intro h
  have := congrArg (fun t : K.OrdTriangle => t.1.1) h
  exact absurd this σ.ne_of_verts.1.symm

theorem face1_ne_face3 (σ : K.OrdTetrahedron) : σ.face1 ≠ σ.face3 := by
  intro h
  have := congrArg (fun t : K.OrdTriangle => t.1.2.1) h
  exact absurd this σ.ne_of_verts.2.2.2.1.symm

theorem face0_ne_face1 (σ : K.OrdTetrahedron) : σ.face0 ≠ σ.face1 := by
  intro h
  have := congrArg (fun t : K.OrdTriangle => t.1.1) h
  exact absurd this σ.ne_of_verts.1.symm

theorem face0_ne_face3 (σ : K.OrdTetrahedron) : σ.face0 ≠ σ.face3 := by
  intro h
  have := congrArg (fun t : K.OrdTriangle => t.1.1) h
  exact absurd this σ.ne_of_verts.1.symm

theorem face1_ne_face2 (σ : K.OrdTetrahedron) : σ.face1 ≠ σ.face2 := by
  intro h
  have := congrArg (fun t : K.OrdTriangle => t.1.2.1) h
  exact absurd this σ.ne_of_verts.2.2.2.1.symm

theorem face2_ne_face3 (σ : K.OrdTetrahedron) : σ.face2 ≠ σ.face3 := by
  intro h
  have := congrArg (fun t : K.OrdTriangle => t.1.2.2) h
  exact absurd this σ.ne_of_verts.2.2.2.2.2.symm

end OrdTetrahedron

/-! ### Finiteness -/

theorem finite_ordEdge (h : K.faces.Finite) : Finite K.OrdEdge :=
  haveI := h.to_subtype
  Finite.of_injective (fun e : K.OrdEdge => (⟨e.verts, e.verts_mem⟩ : K.faces))
    fun _ _ he => OrdEdge.verts_injective (congrArg Subtype.val he)

theorem finite_ordTriangle (h : K.faces.Finite) : Finite K.OrdTriangle :=
  haveI := h.to_subtype
  Finite.of_injective (fun t : K.OrdTriangle => (⟨t.verts, t.verts_mem⟩ : K.faces))
    fun _ _ he => OrdTriangle.verts_injective (congrArg Subtype.val he)

theorem finite_ordTetrahedron (h : K.faces.Finite) : Finite K.OrdTetrahedron :=
  haveI := h.to_subtype
  Finite.of_injective (fun σ : K.OrdTetrahedron => (⟨σ.verts, σ.verts_mem⟩ : K.faces))
    fun _ _ he => OrdTetrahedron.verts_injective (congrArg Subtype.val he)

/-! ### Three permutations of four letters -/

/-- The transposition of `0` and `1` in `Fin 4`. -/
def swap01 : Equiv.Perm (Fin 4) where
  toFun := ![1, 0, 2, 3]
  invFun := ![1, 0, 2, 3]
  left_inv := by decide
  right_inv := by decide

/-- The cyclic permutation `0 ↦ 2 ↦ 1 ↦ 0` of `Fin 4`. -/
def cycle3 : Equiv.Perm (Fin 4) where
  toFun := ![2, 0, 1, 3]
  invFun := ![1, 2, 0, 3]
  left_inv := by decide
  right_inv := by decide

/-- The cyclic permutation `0 ↦ 3 ↦ 2 ↦ 1 ↦ 0` of `Fin 4`. -/
def cycle4 : Equiv.Perm (Fin 4) where
  toFun := ![3, 0, 1, 2]
  invFun := ![1, 2, 3, 0]
  left_inv := by decide
  right_inv := by decide

theorem sign_swap01 : Equiv.Perm.sign swap01 = -1 := by decide

theorem sign_cycle3 : Equiv.Perm.sign cycle3 = 1 := by decide

theorem sign_cycle4 : Equiv.Perm.sign cycle4 = -1 := by decide

/-! ### The two tetrahedra at a triangle -/

omit [K.IsOrdered] in
/-- The ordering `(w, x, y, z)` of the tetrahedron spanned by a vertex `w` and an ordered
triangle `(x, y, z)`. -/
def coneTuple (w : V) (t : K.OrdTriangle) : Fin 4 → V :=
  ![w, t.1.1, t.1.2.1, t.1.2.2]

theorem coneTuple_injective {w : V} {t : K.OrdTriangle} (hw : w ∉ t.verts) :
    Function.Injective (coneTuple w t) := by
  have h02 := t.lt02
  obtain ⟨⟨a, b, c⟩, hab, hbc, hf⟩ := t
  have h1 : a ≠ b := IsOrdered.ne_of_lt hf (by simp) hab
  have h2 : a ≠ c := IsOrdered.ne_of_lt hf (by simp) h02
  have h3 : b ≠ c := IsOrdered.ne_of_lt hf (by simp) hbc
  simp only [OrdTriangle.verts, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  obtain ⟨h4, h5, h6⟩ := hw
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [coneTuple]

omit [K.IsOrdered] in
theorem image_coneTuple (w : V) (t : K.OrdTriangle) :
    Finset.univ.image (coneTuple w t) = insert w t.verts := by
  ext v
  simp [coneTuple, OrdTriangle.verts, Fin.exists_fin_succ, eq_comm]

/-- A triangle `t` is a face of the tetrahedron `σ`. -/
def IsFaceOf (t : K.OrdTriangle) (σ : K.OrdTetrahedron) : Prop :=
  t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3

/-- For a face `t` of an ordered tetrahedron `σ`, with `w` the vertex of `σ` opposite to `t`:
whether `σ` takes a vector or a covector from `t` is decided by the orientation of the ordering
`(w, t)`. -/
theorem exists_opposite_vertex (hP : K.IsOrientation P) (σ : K.OrdTetrahedron)
    (t : K.OrdTriangle) (ht : IsFaceOf t σ) :
    ∃ w, w ∉ t.verts ∧ σ.verts = insert w t.verts ∧
      (TensorNetwork.IsVectorSlot (fun σ : K.OrdTetrahedron => σ.toFun ∈ P)
          OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3
          σ t ↔ coneTuple w t ∉ P) ∧
      (TensorNetwork.IsCovectorSlot (fun σ : K.OrdTetrahedron => σ.toFun ∈ P)
          OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3
          σ t ↔ coneTuple w t ∈ P) := by
  have hor := hP.2.1 σ.toFun σ.toFun_injective (by rw [σ.image_toFun]; exact σ.verts_mem)
  have f01 := σ.face0_ne_face1
  have f02 := σ.face0_ne_face2
  have f03 := σ.face0_ne_face3
  have f12 := σ.face1_ne_face2
  have f13 := σ.face1_ne_face3
  have f23 := σ.face2_ne_face3
  have hneg : ¬ ((-1 : ℤˣ) = 1) := by decide
  obtain ⟨n01, n02, n03, n12, n13, n23⟩ := σ.ne_of_verts
  obtain ⟨⟨x0, x1, x2, x3⟩, h01, h12, h23, hf⟩ := σ
  unfold TensorNetwork.IsVectorSlot TensorNetwork.IsCovectorSlot
  rcases ht with rfl | rfl | rfl | rfl
  · have hc : coneTuple x0 (OrdTetrahedron.face0 ⟨(x0, x1, x2, x3), h01, h12, h23, hf⟩) =
        OrdTetrahedron.toFun ⟨(x0, x1, x2, x3), h01, h12, h23, hf⟩ := rfl
    refine ⟨x0, by simp [OrdTriangle.verts, OrdTetrahedron.face0, n01, n02, n03], rfl, ?_, ?_⟩
    · rw [hc]
      by_cases hσ : OrdTetrahedron.toFun ⟨(x0, x1, x2, x3), h01, h12, h23, hf⟩ ∈ P
      · simp [hσ, f01, f03]
      · simp [hσ]
    · rw [hc]
      by_cases hσ : OrdTetrahedron.toFun ⟨(x0, x1, x2, x3), h01, h12, h23, hf⟩ ∈ P
      · simp [hσ]
      · simp [hσ, f01, f03]
  · have hc : coneTuple x1 (OrdTetrahedron.face1 ⟨(x0, x1, x2, x3), h01, h12, h23, hf⟩) =
        OrdTetrahedron.toFun ⟨(x0, x1, x2, x3), h01, h12, h23, hf⟩ ∘ swap01 := by
      funext j; fin_cases j <;> rfl
    have hor' := hor swap01
    rw [← hc, sign_swap01] at hor'
    refine ⟨x1, by simp [OrdTriangle.verts, OrdTetrahedron.face1, n01.symm, n12, n13], ?_, ?_, ?_⟩
    · ext v
      simp only [OrdTetrahedron.verts, OrdTriangle.verts, OrdTetrahedron.face1, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
    · rw [hor']
      by_cases hσ : OrdTetrahedron.toFun ⟨(x0, x1, x2, x3), h01, h12, h23, hf⟩ ∈ P
      · simp [hσ, hneg]
      · simp [hσ, hneg, f01.symm, f12]
    · rw [hor']
      by_cases hσ : OrdTetrahedron.toFun ⟨(x0, x1, x2, x3), h01, h12, h23, hf⟩ ∈ P
      · simp [hσ, hneg, f01.symm, f12]
      · simp [hσ, hneg]
  · have hc : coneTuple x2 (OrdTetrahedron.face2 ⟨(x0, x1, x2, x3), h01, h12, h23, hf⟩) =
        OrdTetrahedron.toFun ⟨(x0, x1, x2, x3), h01, h12, h23, hf⟩ ∘ cycle3 := by
      funext j; fin_cases j <;> rfl
    have hor' := hor cycle3
    rw [← hc, sign_cycle3] at hor'
    refine ⟨x2, by simp [OrdTriangle.verts, OrdTetrahedron.face2, n02.symm, n12.symm, n23],
      ?_, ?_, ?_⟩
    · ext v
      simp only [OrdTetrahedron.verts, OrdTriangle.verts, OrdTetrahedron.face2, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
    · rw [hor']
      by_cases hσ : OrdTetrahedron.toFun ⟨(x0, x1, x2, x3), h01, h12, h23, hf⟩ ∈ P
      · simp [hσ, f12.symm, f23]
      · simp [hσ]
    · rw [hor']
      by_cases hσ : OrdTetrahedron.toFun ⟨(x0, x1, x2, x3), h01, h12, h23, hf⟩ ∈ P
      · simp [hσ]
      · simp [hσ, f12.symm, f23]
  · have hc : coneTuple x3 (OrdTetrahedron.face3 ⟨(x0, x1, x2, x3), h01, h12, h23, hf⟩) =
        OrdTetrahedron.toFun ⟨(x0, x1, x2, x3), h01, h12, h23, hf⟩ ∘ cycle4 := by
      funext j; fin_cases j <;> rfl
    have hor' := hor cycle4
    rw [← hc, sign_cycle4] at hor'
    refine ⟨x3, by simp [OrdTriangle.verts, OrdTetrahedron.face3, n03.symm, n13.symm, n23.symm],
      ?_, ?_, ?_⟩
    · ext v
      simp only [OrdTetrahedron.verts, OrdTriangle.verts, OrdTetrahedron.face3, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
    · rw [hor']
      by_cases hσ : OrdTetrahedron.toFun ⟨(x0, x1, x2, x3), h01, h12, h23, hf⟩ ∈ P
      · simp [hσ, hneg]
      · simp [hσ, hneg, f03.symm, f23.symm]
    · rw [hor']
      by_cases hσ : OrdTetrahedron.toFun ⟨(x0, x1, x2, x3), h01, h12, h23, hf⟩ ∈ P
      · simp [hσ, hneg, f03.symm, f23.symm]
      · simp [hσ, hneg]

/-- A vertex `w` that spans a face together with the triangle `t` is the opposite vertex of an
ordered tetrahedron with face `t`. -/
theorem exists_tetrahedron_of_insert (t : K.OrdTriangle) {w : V} (hw : w ∉ t.verts)
    (hf : insert w t.verts ∈ K.faces) :
    ∃ σ : K.OrdTetrahedron, σ.verts = insert w t.verts ∧ IsFaceOf t σ := by
  obtain ⟨⟨x, y, z⟩, hxy, hyz, ht⟩ := t
  simp only [OrdTriangle.verts, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  obtain ⟨hwx, hwy, hwz⟩ := hw
  change insert w {x, y, z} ∈ K.faces at hf
  rcases IsOrdered.lt_or_gt_of_ne hf (by simp) (by simp) hwx with h1 | h1
  · exact ⟨⟨(w, x, y, z), h1, hxy, hyz, hf⟩, rfl, Or.inl rfl⟩
  · rcases IsOrdered.lt_or_gt_of_ne hf (by simp) (by simp) hwy with h2 | h2
    · have hv : ({x, w, y, z} : Finset V) = insert w {x, y, z} := Finset.insert_comm x w _
      exact ⟨⟨(x, w, y, z), h1, h2, hyz, hv ▸ hf⟩, hv, Or.inr (Or.inl rfl)⟩
    · rcases IsOrdered.lt_or_gt_of_ne hf (by simp) (by simp) hwz with h3 | h3
      · have hv : ({x, y, w, z} : Finset V) = insert w {x, y, z} := by
          ext v
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        exact ⟨⟨(x, y, w, z), hxy, h2, h3, hv ▸ hf⟩, hv, Or.inr (Or.inr (Or.inl rfl))⟩
      · have hv : ({x, y, z, w} : Finset V) = insert w {x, y, z} := by
          ext v
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        exact ⟨⟨(x, y, z, w), hxy, hyz, h3, hv ▸ hf⟩, hv, Or.inr (Or.inr (Or.inr rfl))⟩

omit [LT V] in
theorem eq_of_insert_eq_insert {s : Finset V} {w w' : V} (hw : w ∉ s)
    (h : insert w s = insert w' s) : w = w' := by
  have : w ∈ insert w' s := h ▸ Finset.mem_insert_self w s
  rcases Finset.mem_insert.1 this with h1 | h1
  · exact h1
  · exact absurd h1 hw

/-- In an oriented singular manifold, a property of the tetrahedra at a triangle `t` that is
decided by the opposite vertex `w` through a condition `c w`, where `c` holds for exactly one of
the two vertices of the link of `t`, holds for exactly one tetrahedron. -/
theorem existsUnique_tetrahedron_of_link (hK : K.IsSingularManifold) (t : K.OrdTriangle)
    (R : K.OrdTetrahedron → Prop) (c : V → Prop) (hR : ∀ σ, R σ → IsFaceOf t σ)
    (hRc : ∀ σ, IsFaceOf t σ → ∃ w, w ∉ t.verts ∧ σ.verts = insert w t.verts ∧ (R σ ↔ c w))
    (hc : ∀ a b, a ≠ b → a ∉ t.verts → insert a t.verts ∈ K.faces → b ∉ t.verts →
      insert b t.verts ∈ K.faces → (c a ↔ ¬ c b)) :
    ∃! σ, R σ := by
  obtain ⟨a, b, hab, hlink⟩ := hK.2.2.2 t.verts t.verts_mem t.card_verts
  have hmem : ∀ w, (w ∉ t.verts ∧ insert w t.verts ∈ K.faces) ↔ (w = a ∨ w = b) := by
    intro w
    have h1 : ({w} : Finset V) ∈ (K.link t.verts).faces ↔ w = a ∨ w = b := by
      rw [hlink]
      simp
    rw [← h1]
    show _ ↔ ({w} : Finset V).Nonempty ∧ Disjoint {w} t.verts ∧ {w} ∪ t.verts ∈ K.faces
    simp
  have ha := (hmem a).2 (Or.inl rfl)
  have hb := (hmem b).2 (Or.inr rfl)
  have hcab := hc a b hab ha.1 ha.2 hb.1 hb.2
  obtain ⟨w, hw, hcw, huniq⟩ : ∃ w, (w ∉ t.verts ∧ insert w t.verts ∈ K.faces) ∧ c w ∧
      ∀ w', (w' ∉ t.verts ∧ insert w' t.verts ∈ K.faces) → c w' → w' = w := by
    by_cases h : c a
    · refine ⟨a, ha, h, fun w' hw' hcw' => ?_⟩
      rcases (hmem w').1 hw' with rfl | rfl
      · rfl
      · exact absurd hcw' (hcab.1 h)
    · refine ⟨b, hb, by_contra fun hb' => h (hcab.2 hb'), fun w' hw' hcw' => ?_⟩
      rcases (hmem w').1 hw' with rfl | rfl
      · exact absurd hcw' h
      · rfl
  obtain ⟨σ, hσv, hσf⟩ := exists_tetrahedron_of_insert t hw.1 hw.2
  have hσR : R σ := by
    obtain ⟨w₀, hw₀, hσv₀, hiff⟩ := hRc σ hσf
    have : w₀ = w := eq_of_insert_eq_insert hw₀ (hσv₀.symm.trans hσv)
    exact hiff.2 (this ▸ hcw)
  refine ⟨σ, hσR, fun σ' hσ' => ?_⟩
  obtain ⟨w', hw', hσ'v, hiff⟩ := hRc σ' (hR σ' hσ')
  have : w' = w := huniq w' ⟨hw', hσ'v ▸ σ'.verts_mem⟩ (hiff.1 hσ')
  subst this
  exact OrdTetrahedron.verts_injective (hσ'v.trans hσv.symm)

/-- The orderings `(a, t)` and `(b, t)` of the two tetrahedra at a triangle `t` have opposite
orientations. -/
theorem coneTuple_mem_iff_not (hP : K.IsOrientation P) (t : K.OrdTriangle) {a b : V} (hab : a ≠ b)
    (ha : a ∉ t.verts) (hfa : insert a t.verts ∈ K.faces) (hb : b ∉ t.verts)
    (hfb : insert b t.verts ∈ K.faces) : coneTuple a t ∈ P ↔ coneTuple b t ∉ P := by
  refine hP.2.2.1 (coneTuple a t) (coneTuple b t) (coneTuple_injective ha)
    (by rw [image_coneTuple]; exact hfa) (coneTuple_injective hb)
    (by rw [image_coneTuple]; exact hfb) hab fun i hi => ?_
  fin_cases i
  · exact absurd rfl hi
  · rfl
  · rfl
  · rfl

/-- In an oriented singular manifold whose simplices are ordered, every ordered triangle is a
face with sign `-` (a vector slot) of exactly one ordered tetrahedron. -/
theorem existsUnique_vectorSlot (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (t : K.OrdTriangle) :
    ∃! σ : K.OrdTetrahedron, TensorNetwork.IsVectorSlot (fun σ : K.OrdTetrahedron => σ.toFun ∈ P)
      OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3 σ t := by
  refine existsUnique_tetrahedron_of_link hK t _ (fun w => coneTuple w t ∉ P) (fun σ hσ => ?_)
    (fun σ hσ => ?_) fun a b hab ha hfa hb hfb => ?_
  · unfold TensorNetwork.IsVectorSlot at hσ
    unfold IsFaceOf
    split_ifs at hσ <;> tauto
  · obtain ⟨w, hw, hv, h1, -⟩ := exists_opposite_vertex hP σ t hσ
    exact ⟨w, hw, hv, h1⟩
  · have := coneTuple_mem_iff_not hP t hab ha hfa hb hfb
    tauto

/-- In an oriented singular manifold whose simplices are ordered, every ordered triangle is a
face with sign `+` (a covector slot) of exactly one ordered tetrahedron. -/
theorem existsUnique_covectorSlot (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (t : K.OrdTriangle) :
    ∃! σ : K.OrdTetrahedron,
      TensorNetwork.IsCovectorSlot (fun σ : K.OrdTetrahedron => σ.toFun ∈ P)
        OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3
        σ t := by
  refine existsUnique_tetrahedron_of_link hK t _ (fun w => coneTuple w t ∈ P) (fun σ hσ => ?_)
    (fun σ hσ => ?_) fun a b hab ha hfa hb hfb => ?_
  · unfold TensorNetwork.IsCovectorSlot at hσ
    unfold IsFaceOf
    split_ifs at hσ <;> tauto
  · obtain ⟨w, hw, hv, -, h2⟩ := exists_opposite_vertex hP σ t hσ
    exact ⟨w, hw, hv, h2⟩
  · exact coneTuple_mem_iff_not hP t hab ha hfa hb hfb

end PreAbstractSimplicialComplex
