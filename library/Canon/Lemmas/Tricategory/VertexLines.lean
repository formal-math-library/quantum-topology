/-
The lines that end at a vertex of a progressive 3d diagram.
-/
import Canon.CategoryTheory.Tricategory.VertexSource
import Canon.Lemmas.Tricategory.LineHeight

/-!
# Lines at a vertex

The points of the source of a vertex are the places where the lines that end at the vertex from
below enter the box around it, one for each such line; those of the target belong to the lines from
above. So the numbers of points do not depend on the box.

* `CategoryTheory.Progressive3dDiagram.exists_equiv_vertexSource`,
  `CategoryTheory.Progressive3dDiagram.exists_equiv_vertexTarget`.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace CategoryTheory.Progressive3dDiagram

variable {Γ : Progressive3dDiagram} {ν : Γ.Vertex} {r : Fin 3 → ℝ}

/-- The points of a horizontal face of the box around a vertex belong to the lines that end at the
vertex on the side of the face. -/
theorem IsVertexBox.exists_equiv_face (h : Γ.IsVertexBox ν r) (w : ℝ) (hw : |w| = 1) :
    ∃ e : {q // (h.face w hw).dimAt q = 0} ≃ {j // Γ.dim j = 1 ∧ ν.1 ∈ closure (Γ.stratum j) ∧
        ∃ p ∈ Γ.stratum j, 0 < w * ((p 2 : ℝ) - ν.1 2)},
      ∀ q, Γ.boxPoint ν r w q ∈ Γ.stratum (e q) := by
  have H := Γ.isGraphStratification
  have hw' : w ∈ Icc (-1 : ℝ) 1 := abs_le.1 hw.le
  have hww : w * w = 1 := by rw [← abs_mul_abs_self, hw, one_mul]
  have hb : ∀ q i, |(Γ.boxPoint ν r w q i : ℝ) - ν.1 i| ≤ r i := fun q i => by
    rw [h.coe_boxPoint hw', add_sub_cancel_left, abs_mul, abs_of_pos (h.pos i)]
    refine mul_le_of_le_one_right (h.pos i).le ?_
    fin_cases i
    · exact abs_le.2 ⟨by simp; linarith [(q 0).2.1], by simp; linarith [(q 0).2.2]⟩
    · exact abs_le.2 ⟨by simp; linarith [(q 1).2.1], by simp; linarith [(q 1).2.2]⟩
    · exact hw.le
  have h2 : ∀ q, (Γ.boxPoint ν r w q 2 : ℝ) - ν.1 2 = r 2 * w := fun q => by
    rw [h.coe_boxPoint hw', add_sub_cancel_left]
    rfl
  have hpos : ∀ q, 0 < w * ((Γ.boxPoint ν r w q 2 : ℝ) - ν.1 2) := fun q => by
    rw [h2, mul_left_comm, hww, mul_one]
    exact h.pos 2
  have hdim : ∀ q, (h.face w hw).dimAt q = 0 → Γ.dimAt (Γ.boxPoint ν r w q) = 1 := fun q hq => by
    rw [h.dimAt_face] at hq
    have h0 : Γ.dimAt (Γ.boxPoint ν r w q) ≠ 0 := fun h0 => by
      have := hpos q
      rw [h.eq_of_dim_eq_zero _ (hb q) h0, sub_self, mul_zero] at this
      exact this.false
    omega
  choose j hj using fun q => Γ.exists_mem (Γ.boxPoint ν r w q)
  let f : {q // (h.face w hw).dimAt q = 0} → {j // Γ.dim j = 1 ∧ ν.1 ∈ closure (Γ.stratum j) ∧
      ∃ p ∈ Γ.stratum j, 0 < w * ((p 2 : ℝ) - ν.1 2)} := fun q =>
    ⟨j q, (CubeStratification.dimAt_eq (hj q)).symm.trans (hdim q q.2),
      h.mem_closure _ (hb q) _ (hj q), _, hj q, hpos q⟩
  refine ⟨Equiv.ofBijective f ⟨fun q q' e => ?_, fun ⟨i, hi, hν, p, hp, hlt⟩ => ?_⟩, fun q => hj q⟩
  · have e' : j q = j q' := congrArg Subtype.val e
    have hq' : Γ.boxPoint ν r w q' ∈ dimStratum Γ.dimAt (Γ.boxPoint ν r w q) := by
      rw [CubeStratification.dimStratum_dimAt (hj q), e']
      exact hj q'
    have hbox := H.injOn_height (hdim q q.2) (IsGraphStratification.mem_dimStratum _) hq'
      (sub_left_injective ((h2 q).trans (h2 q').symm))
    refine Subtype.ext (funext fun i => Subtype.ext ?_)
    have hi := congrArg Subtype.val (congrFun hbox i.castSucc)
    rw [h.coe_boxPoint hw', h.coe_boxPoint hw'] at hi
    have hi' := mul_left_cancel₀ (h.pos _).ne' (add_left_cancel hi)
    fin_cases i <;> simpa using hi'
  · have hp1 : Γ.dimAt p = 1 := (CubeStratification.dimAt_eq hp).trans hi
    rw [← CubeStratification.dimStratum_dimAt hp] at hν
    have h0 := h2 fun _ => 0
    have h0' := hpos fun _ => 0
    obtain ⟨x, hx, hxb, hxt⟩ := H.exists_mem_dimStratum_of_box h.pos (Γ.dimAt_vertex ν)
      h.eq_of_dim_eq_zero h.lt_of_mem hp1 hν (t := Γ.boxPoint ν r w (fun _ => 0) 2) (hb _ 2)
      (fun e => by rw [e, sub_self, mul_zero] at h0'; exact h0'.false) (by
        rw [← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe]
        rcases eq_or_eq_neg_of_abs_eq hw with rfl | rfl
        · constructor <;> intro h <;> linarith
        · constructor <;> intro h <;> linarith)
    have hq : ∀ i, ((x i : ℝ) - ν.1 i + r i) / (2 * r i) ∈ Icc (0 : ℝ) 1 := fun i => by
      have := h.pos i
      have := abs_le.1 (hxb i)
      rw [mem_Icc, div_le_one (by linarith)]
      exact ⟨div_nonneg (by linarith) (by linarith), by linarith⟩
    let q : Fin 2 → I := fun i => ⟨_, hq i.castSucc⟩
    have hqx : Γ.boxPoint ν r w q = x := funext fun i => Subtype.ext <| by
      have := h.pos 0
      have := h.pos 1
      fin_cases i
      · rw [h.coe_boxPoint hw']
        simp [q]
        field_simp
        ring
      · rw [h.coe_boxPoint hw']
        simp [q]
        field_simp
        ring
      · exact congrArg Subtype.val hxt.symm
    rw [CubeStratification.dimStratum_dimAt hp] at hx
    refine ⟨⟨q, ?_⟩, Subtype.ext (CubeStratification.eq_of_mem (hj q) (hqx ▸ hx))⟩
    rw [h.dimAt_face, hqx, CubeStratification.dimAt_eq hx, hi]

/-- **The points of the source of a vertex** are one for each line that ends at the vertex from
below: the place where the line enters the box. -/
theorem exists_equiv_vertexSource (h : Γ.IsVertexBox ν r) :
    ∃ e : {q // (vertexSource h).dimAt q = 0} ≃ {j // Γ.dim j = 1 ∧ ν.1 ∈ closure (Γ.stratum j) ∧
        ∃ p ∈ Γ.stratum j, p 2 < ν.1 2},
      ∀ q, Γ.boxPoint ν r (-1) q ∈ Γ.stratum (e q) := by
  obtain ⟨e, he⟩ := h.exists_equiv_face (-1) (by norm_num)
  refine ⟨e.trans (Equiv.subtypeEquivRight fun j => ?_), he⟩
  simp only [neg_one_mul, neg_sub, sub_pos, Subtype.coe_lt_coe]

/-- **The points of the target of a vertex** are one for each line that ends at the vertex from
above. -/
theorem exists_equiv_vertexTarget (h : Γ.IsVertexBox ν r) :
    ∃ e : {q // (vertexTarget h).dimAt q = 0} ≃ {j // Γ.dim j = 1 ∧ ν.1 ∈ closure (Γ.stratum j) ∧
        ∃ p ∈ Γ.stratum j, ν.1 2 < p 2},
      ∀ q, Γ.boxPoint ν r 1 q ∈ Γ.stratum (e q) := by
  obtain ⟨e, he⟩ := h.exists_equiv_face 1 abs_one
  refine ⟨e.trans (Equiv.subtypeEquivRight fun j => ?_), he⟩
  simp only [one_mul, sub_pos, Subtype.coe_lt_coe]

end CategoryTheory.Progressive3dDiagram

end
