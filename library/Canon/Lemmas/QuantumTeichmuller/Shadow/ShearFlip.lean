/-
Shear-bend parameters of a cusp map under diagonal exchanges on a Farey set.
-/
import Canon.Hyperbolic.ShearBend
import Canon.Lemmas.Hyperbolic.ShapeParameter
import Canon.Lemmas.Hyperbolic.CrossRatioExchange
import Canon.Lemmas.Hyperbolic.ShearBend
import Canon.Lemmas.FareySet.FlipAdjacency
import Canon.Lemmas.QuantumTeichmuller.InnerEdges

/-!
# Shear-bend parameters of a cusp map under diagonal exchanges

Let a map `z` send the cusps of a Farey set to points of `ℂ ∪ {∞}`, with cross-ratios invariant
under the group, as the fixed points of the peripheral subgroups of a holonomy do. A lifted
square `v₁ v₂ v₃ v₄` with diagonal `v₂ v₄` gives the edge of the diagonal the parameter
`shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃)`.

If `z` separates the ends of the edges before and after a diagonal exchange in the edge `i`, in
particular if it is injective, these parameters change by the coordinate change at `q = 1`: with
`u = x i`, one has `x' i = u⁻¹` and, for another edge `h`,
`x' h (1 + u⁻¹) ^ c(i, h) = x h (1 + u) ^ c(h, i)`, where `c` counts the corners
(Bonahon–Liu, proof of Lemma 32). The sum `1 + u` does not vanish.

## Main results

* `FareySet.IdealTriangulation.existsUnique_squareRatio`: the parameters are well defined.
* `FareySet.IdealTriangulation.IsFlip.squareRatio_of_ne`: the change of the parameters.
-/

open Hyperbolic

namespace Hyperbolic

/-- The factor `1 + u` as the change of one half of a cross-ratio. -/
theorem bracket_div_mul_one_add {v₁ v₂ v₃ v₄ : OnePoint ℂ} (h12 : v₁ ≠ v₂) (h24 : v₂ ≠ v₄)
    (h34 : v₃ ≠ v₄) :
    idealBracket v₄ v₃ / idealBracket v₄ v₂ * (1 + shearBendRatio v₂ v₄ v₁ v₃) =
      idealBracket v₁ v₃ / idealBracket v₁ v₂ := by
  have := idealBracket_ne_zero h12
  have := idealBracket_ne_zero h24
  have := idealBracket_ne_zero h34
  rw [one_add_shearBendRatio h34 h12, idealBracket_comm v₃ v₄, idealBracket_comm v₂ v₄,
    idealBracket_comm v₁ v₃]
  field_simp

/-- The factor `1 + u⁻¹` as the change of one half of a cross-ratio. -/
theorem bracket_div_mul_one_add_inv {v₁ v₂ v₃ v₄ : OnePoint ℂ} (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h32 : v₃ ≠ v₂) :
    idealBracket v₃ v₂ / idealBracket v₃ v₁ * (1 + (shearBendRatio v₂ v₄ v₁ v₃)⁻¹) =
      idealBracket v₄ v₂ / idealBracket v₄ v₁ := by
  have := idealBracket_ne_zero h13
  have := idealBracket_ne_zero h14
  have := idealBracket_ne_zero h32.symm
  rw [← shearBendRatio_exchange_diagonal, one_add_shearBendRatio h14.symm h32.symm,
    idealBracket_comm v₂ v₃, idealBracket_comm v₁ v₃, idealBracket_comm v₁ v₄,
    idealBracket_comm v₂ v₄]
  field_simp

/-- A cross-ratio is minus the product of the two halves seen from the two directions of the
edge. -/
theorem shearBendRatio_eq_mul (zm zp zl zr : OnePoint ℂ) :
    shearBendRatio zm zp zl zr =
      -(idealBracket zl zp / idealBracket zl zm * (idealBracket zr zm / idealBracket zr zp)) := by
  rw [shearBendRatio, neg_div, div_mul_div_comm]

end Hyperbolic

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}
  {T T' : IdealTriangulation G p cusp ι} {i : ι} {z : C → OnePoint ℂ}

/-- An inner edge is the diagonal of a lifted square over each of its lifts. -/
theorem IsInnerEdge.exists_isLiftedSquare {h : ι} (hh : T.IsInnerEdge h) {v₂ v₄ : C}
    (hs : T.label s(v₂, v₄) = some h) : ∃ v₁ v₃, T.IsLiftedSquare v₁ v₂ v₃ v₄ := by
  have e24 := T.isEdge_of_label_eq_some hs
  have hs' : T.label s(v₄, v₂) = some h := by rwa [Sym2.eq_swap]
  obtain ⟨c, hc⟩ := hh v₂ v₄ hs
  obtain ⟨c', hc'⟩ := hh v₄ v₂ hs'
  obtain ⟨v₃, h3, e23, e34⟩ := T.exists_face e24 hc
  obtain ⟨v₁, h1, e41, e12⟩ := T.exists_face (T.isEdge_comm.1 e24) hc'
  refine ⟨v₁, v₃, ?_, ?_, e12, e23, e34, e41, e24⟩
  · obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v₁
    have b2 := hbot v₂
    have b3 := hbot v₃
    have b4 := hbot v₄
    simp only [hL] at *
    grind
  · obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v₁
    have b2 := hbot v₂
    have b3 := hbot v₃
    have b4 := hbot v₄
    simp only [hL] at *
    grind

/-- **The parameters of a cusp map are well defined**: if cross-ratios of the cusp map are
invariant under the group, every inner edge has one parameter, read on any of its squares. -/
theorem existsUnique_squareRatio
    (hz : ∀ (g : G) (a b c d : C), shearBendRatio (z (g • a)) (z (g • b)) (z (g • c)) (z (g • d)) =
      shearBendRatio (z a) (z b) (z c) (z d))
    {h : ι} (hh : T.IsInnerEdge h) :
    ∃! x : ℂ, ∀ v₁ v₂ v₃ v₄ : C, T.IsLiftedSquare v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some h →
      x = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃) := by
  obtain ⟨s, hs⟩ := T.exists_label_eq h
  induction s using Sym2.ind with
  | _ a c =>
    obtain ⟨d, b, hq⟩ := hh.exists_isLiftedSquare hs
    refine ⟨shearBendRatio (z a) (z c) (z d) (z b), fun w₁ w₂ w₃ w₄ hw hl => ?_,
      fun x hx => hx _ _ _ _ hq hs⟩
    obtain ⟨g, ⟨g1, g2⟩ | ⟨g1, g2⟩⟩ := T.exists_smul_eq_mk hs hl
    · have hgq : T.IsLiftedSquare (g • d) w₂ (g • b) w₄ := by
        have := T.isFareyAction
        obtain ⟨q1, q2, e12, e23, e34, e41, e24⟩ := hq
        rw [← g1, ← g2]
        exact ⟨(sbtw_smul_iff g).mpr q1, (sbtw_smul_iff g).mpr q2, (T.isEdge_smul_iff g).mpr e12,
          (T.isEdge_smul_iff g).mpr e23, (T.isEdge_smul_iff g).mpr e34,
          (T.isEdge_smul_iff g).mpr e41, (T.isEdge_smul_iff g).mpr e24⟩
      obtain ⟨u1, u3⟩ := hgq.unique hw
      rw [← u1, ← u3, ← g1, ← g2, hz]
    · have hgq : T.IsLiftedSquare (g • d) w₄ (g • b) w₂ := by
        have := T.isFareyAction
        obtain ⟨q1, q2, e12, e23, e34, e41, e24⟩ := hq
        rw [← g1, ← g2]
        exact ⟨(sbtw_smul_iff g).mpr q1, (sbtw_smul_iff g).mpr q2, (T.isEdge_smul_iff g).mpr e12,
          (T.isEdge_smul_iff g).mpr e23, (T.isEdge_smul_iff g).mpr e34,
          (T.isEdge_smul_iff g).mpr e41, (T.isEdge_smul_iff g).mpr e24⟩
      obtain ⟨u3, u1⟩ := hgq.rotate.unique hw
      rw [← u1, ← u3, ← g1, ← g2, hz]
      exact (crossRatio_swap _ _ _ _).symm

/-- The corners between two edges, read on one lift of the first edge: each of the two directions
of the lift contributes one corner when the next side of its face is a lift of the second edge. -/
theorem cornerCount_eq_ite [IsFareyAction G C] {h k : ι} {a b y y' : C}
    (hab : T.label s(a, b) = some h) (hs : sbtw a b y) (eby : T.IsEdge s(b, y))
    (eya : T.IsEdge s(y, a)) (hs' : sbtw b a y') (eay' : T.IsEdge s(a, y'))
    (ey'b : T.IsEdge s(y', b)) [DecidableEq ι] :
    T.cornerCount h k = (if T.label s(a, y) = some k then 1 else 0) +
      (if T.label s(b, y') = some k then 1 else 0) := by
  classical
  have hba : T.label s(b, a) = some h := by rwa [Sym2.eq_swap]
  have hne : tripleOrbit G (a, b, y) ≠ tripleOrbit G (b, a, y') := by
    intro he
    obtain ⟨g, g1, g2, -⟩ := tripleOrbit_eq_iff.1 he
    exact (T.isEdge_of_label_eq_some hab).ne (eq_of_smul_eq_of_smul_eq g1 g2)
  rw [cornerCount_eq, ← ncard_setOf_and_or hne]
  congr 1
  ext o
  constructor
  · intro ho
    rcases T.image_cornerSet_subset k hab ho with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · rw [mem_cornerSet_iff] at hw
      obtain ⟨hw1, -, hw3, hw4⟩ := hw
      have := T.corner_unique hs hw1 eby eya hw4
        (T.isEdge_comm.1 (T.isEdge_of_label_eq_some hw3))
      subst this
      exact Or.inl ⟨hw3, rfl⟩
    · rw [mem_cornerSet_iff] at hw
      obtain ⟨hw1, -, hw3, hw4⟩ := hw
      have := T.corner_unique hs' hw1 eay' ey'b hw4
        (T.isEdge_comm.1 (T.isEdge_of_label_eq_some hw3))
      subst this
      exact Or.inr ⟨hw3, rfl⟩
  · rintro (⟨hk, rfl⟩ | ⟨hk, rfl⟩)
    · exact ⟨_, ⟨hs, hab, hk, eby⟩, rfl⟩
    · exact ⟨_, ⟨hs', hba, hk, eay'⟩, rfl⟩

/-- The corners between two edges, read on one lift of the second edge. -/
theorem cornerCount_eq_ite' [IsFareyAction G C] {h k : ι} {a b y y' : C}
    (hab : T.label s(a, b) = some h) (hs : sbtw a b y) (eby : T.IsEdge s(b, y))
    (eya : T.IsEdge s(y, a)) (hs' : sbtw b a y') (eay' : T.IsEdge s(a, y'))
    (ey'b : T.IsEdge s(y', b)) [DecidableEq ι] :
    T.cornerCount k h = (if T.label s(b, y) = some k then 1 else 0) +
      (if T.label s(a, y') = some k then 1 else 0) := by
  classical
  have hba : T.label s(b, a) = some h := by rwa [Sym2.eq_swap]
  have hne : tripleOrbit G (b, y, a) ≠ tripleOrbit G (a, y', b) := by
    intro he
    obtain ⟨g, g1, -, g3⟩ := tripleOrbit_eq_iff.1 he
    exact (T.isEdge_of_label_eq_some hba).ne (eq_of_smul_eq_of_smul_eq g1 g3)
  rw [cornerCount_eq, ← ncard_setOf_and_or hne]
  congr 1
  ext o
  constructor
  · rintro ⟨⟨v, x, w⟩, hp, rfl⟩
    rw [mem_cornerSet_iff] at hp
    obtain ⟨hvxw, hvx, hvw, exw⟩ := hp
    have evx := T.isEdge_of_label_eq_some hvx
    obtain ⟨g, ⟨g1, g2⟩ | ⟨g1, g2⟩⟩ := T.exists_smul_eq_mk hab hvw
    · have hy : g • y' = x := by
        refine (T.corner_unique hvxw.cyclic_right ?_ evx exw ?_ ?_).symm
        · rw [← g1, ← g2]; exact (sbtw_smul_iff g).2 hs'
        · rw [← g1]; exact (T.isEdge_smul_iff g).2 eay'
        · rw [← g2]; exact (T.isEdge_smul_iff g).2 ey'b
      refine Or.inr ⟨?_, ?_⟩
      · rw [← T.label_smul_mk g, g1, hy, hvx]
      · exact (tripleOrbit_eq_iff.2 ⟨g, g1, hy, g2⟩).symm
    · have hy : g • y = x := by
        refine (T.corner_unique hvxw.cyclic_right ?_ evx exw ?_ ?_).symm
        · rw [← g1, ← g2]; exact (sbtw_smul_iff g).2 hs
        · rw [← g2]; exact (T.isEdge_smul_iff g).2 eby
        · rw [← g1]; exact (T.isEdge_smul_iff g).2 eya
      refine Or.inl ⟨?_, ?_⟩
      · rw [← T.label_smul_mk g, g2, hy, hvx]
      · exact (tripleOrbit_eq_iff.2 ⟨g, g2, hy, g1⟩).symm
  · rintro (⟨hk, rfl⟩ | ⟨hk, rfl⟩)
    · exact ⟨_, ⟨hs.cyclic_left, hk, hba, eya⟩, rfl⟩
    · exact ⟨_, ⟨hs'.cyclic_left, hk, hab, ey'b⟩, rfl⟩

section Flip

variable (hf : T.IsFlip T' i) (hz : ∀ a b, T.IsEdge s(a, b) → z a ≠ z b)
  (hz' : ∀ a b, T'.IsEdge s(a, b) → z a ≠ z b) {x x' : ι → ℂ}
  (hx : ∀ (h : ι) (v₁ v₂ v₃ v₄ : C), T.IsLiftedSquare v₁ v₂ v₃ v₄ →
    T.label s(v₂, v₄) = some h → x h = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃))
  (hx' : ∀ (h : ι) (v₁ v₂ v₃ v₄ : C), T'.IsLiftedSquare v₁ v₂ v₃ v₄ →
    T'.label s(v₂, v₄) = some h → x' h = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃))
include hf hz hz' hx

/-- The sum `1 + u` for the parameter `u` of an edge that can be exchanged does not vanish. -/
theorem IsFlip.one_add_squareRatio_ne_zero : 1 + x i ≠ 0 := by
  have := T.isFareyAction
  obtain ⟨s, hs⟩ := T.exists_label_eq i
  induction s using Sym2.ind with
  | _ a c =>
    obtain ⟨d, b, hq, -, hdb⟩ := hf.exists_isLiftedSquare hs
    obtain ⟨-, -, eda, -, ebc, -, eac⟩ := id hq
    rw [hx i _ _ _ _ hq hs]
    exact one_add_shearBendRatio_ne_zero (hz _ _ eac)
      (hz' _ _ (T'.isEdge_of_label_eq_some hdb)).symm (hz _ _ ebc) (hz _ _ eda)

/-- The half of a cross-ratio seen from one direction of an edge changes under a diagonal
exchange by the factor read on the face on that side. -/
theorem IsFlip.halfRatio [DecidableEq ι] {a b y y' : C} (eab : T.IsEdge s(a, b)) (hs : sbtw a b y)
    (eby : T.IsEdge s(b, y)) (eya : T.IsEdge s(y, a)) (hs' : sbtw a b y')
    (eby' : T'.IsEdge s(b, y')) (ey'a : T'.IsEdge s(y', a)) :
    idealBracket (z y') (z b) / idealBracket (z y') (z a) *
        (1 + (x i)⁻¹) ^ (if T.label s(b, y) = some i then 1 else 0 : ℕ) =
      idealBracket (z y) (z b) / idealBracket (z y) (z a) *
        (1 + x i) ^ (if T.label s(a, y) = some i then 1 else 0 : ℕ) := by
  have := T.isFareyAction
  by_cases hay : T.label s(a, y) = some i
  · have hby : T.label s(b, y) ≠ some i := fun hby =>
      hf.not_label_two_sides hs.cyclic_right
        (show T.label s(y, b) = some i by rwa [Sym2.eq_swap])
        (show T.label s(y, a) = some i by rwa [Sym2.eq_swap]) eab
    obtain ⟨w, v, hq, hq', -⟩ := hf.exists_isLiftedSquare hay
    obtain ⟨-, -, ewa, eav, evy, -⟩ := id hq
    obtain rfl : b = v := T.face_unique hs hq.sbtw_faces.1 eab eby eav evy
    obtain ⟨-, -, -, -, e1', e2', e3'⟩ := id hq'
    obtain rfl : y' = w :=
      T'.face_unique hs'.cyclic_left hq'.sbtw_faces.2.cyclic_right eby' ey'a e3' e2'
    rw [if_pos hay, if_neg hby, pow_one, pow_zero, mul_one, hx i _ _ _ _ hq hay]
    exact (bracket_div_mul_one_add (hz _ _ ewa) (hz _ _ (T.isEdge_of_label_eq_some hay))
      (hz _ _ eby)).symm
  · by_cases hby : T.label s(b, y) = some i
    · obtain ⟨w, v, hq, hq', hwv⟩ := hf.exists_isLiftedSquare hby
      obtain ⟨-, -, ewb, ebv, -, eyw, -⟩ := id hq
      obtain rfl : a = w := T.face_unique hs.cyclic_right hq.sbtw_faces.2 eya eab eyw ewb
      obtain ⟨-, -, e1', -, -, e2', e3'⟩ := id hq'
      obtain rfl : y' = v :=
        T'.face_unique hs'.cyclic_left hq'.sbtw_faces.2.cyclic_left eby' ey'a e1' e3'
      rw [if_pos hby, if_neg hay, pow_one, pow_zero, mul_one, hx i _ _ _ _ hq hby]
      exact bracket_div_mul_one_add_inv (hz' _ _ (T'.isEdge_of_label_eq_some hwv))
        (hz _ _ eya).symm (hz _ _ ebv).symm
    · have hya : T.label s(y, a) ≠ some i := by rwa [Sym2.eq_swap]
      obtain rfl : y = y' := T'.corner_unique hs hs' (hf.isEdge_of_label_ne eby hby)
        (hf.isEdge_of_label_ne eya hya) eby' ey'a
      rw [if_neg hay, if_neg hby, pow_zero, pow_zero]

include hx'

omit hz hz' in
/-- The parameter of the exchanged edge is inverted. -/
theorem IsFlip.squareRatio_self : x' i = (x i)⁻¹ := by
  have := T.isFareyAction
  obtain ⟨s, hs⟩ := T.exists_label_eq i
  induction s using Sym2.ind with
  | _ a c =>
    obtain ⟨d, b, hq, hq', hdb⟩ := hf.exists_isLiftedSquare hs
    rw [hx i _ _ _ _ hq hs, hx' i _ _ _ _ hq' (by rwa [Sym2.eq_swap])]
    unfold shearBendRatio
    rw [inv_div, neg_div, div_neg, neg_inj, idealBracket_comm (z d) (z a),
      idealBracket_comm (z b) (z c), idealBracket_comm (z d) (z c), idealBracket_comm (z b) (z a)]
    ring

/-- **The change of the parameters** under a diagonal exchange in the edge `i`: for another
inner edge `h`, with `u = x i`, one has `x' h (1 + u⁻¹) ^ c(i, h) = x h (1 + u) ^ c(h, i)`. -/
theorem IsFlip.squareRatio_of_ne {h : ι} (hne : h ≠ i) (hh : T.IsInnerEdge h) :
    x' h * (1 + (x i)⁻¹) ^ T.cornerCount i h = x h * (1 + x i) ^ T.cornerCount h i := by
  classical
  have := T.isFareyAction
  obtain ⟨s, hs⟩ := T.exists_label_eq h
  induction s using Sym2.ind with
  | _ a b =>
    have hs' : T'.label s(a, b) = some h := (hf.2 _ h hne).mp hs
    have eab := T.isEdge_of_label_eq_some hs
    obtain ⟨y, y₂, hq⟩ := hh.exists_isLiftedSquare hs
    obtain ⟨w, w₂, hw⟩ := ((hf.isInnerEdge_iff h).1 hh).exists_isLiftedSquare hs'
    obtain ⟨f1, f2⟩ := hq.sbtw_faces
    obtain ⟨g1, g2⟩ := hw.sbtw_faces
    obtain ⟨-, -, eya, ea2, e2b, eby, -⟩ := id hq
    obtain ⟨-, -, eya', ea2', e2b', eby', -⟩ := id hw
    have l1 := hf.halfRatio hz hz' hx eab f2.cyclic_right eby eya g2.cyclic_right eby' eya'
    have l2 := hf.halfRatio hz hz' hx (T.isEdge_comm.1 eab) f1.cyclic_right ea2 e2b
      g1.cyclic_right ea2' e2b'
    rw [cornerCount_eq_ite hs f2.cyclic_right eby eya f1.cyclic_right ea2 e2b,
      cornerCount_eq_ite' hs f2.cyclic_right eby eya f1.cyclic_right ea2 e2b,
      hx h _ _ _ _ hq hs, hx' h _ _ _ _ hw hs', shearBendRatio_eq_mul, shearBendRatio_eq_mul,
      pow_add, pow_add]
    linear_combination (norm := ring)
      -(idealBracket (z w₂) (z a) / idealBracket (z w₂) (z b) *
          (1 + (x i)⁻¹) ^ (if T.label s(a, y₂) = some i then 1 else 0 : ℕ)) * l1 -
        (idealBracket (z y) (z b) / idealBracket (z y) (z a) *
          (1 + x i) ^ (if T.label s(a, y) = some i then 1 else 0 : ℕ)) * l2

end Flip

end IdealTriangulation

end FareySet
