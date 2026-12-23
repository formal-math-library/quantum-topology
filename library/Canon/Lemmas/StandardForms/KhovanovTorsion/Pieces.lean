/-
The pieces of a diagram split the link, and each is a connected diagram of a sublink.
-/
import Canon.Diagram.Reduced
import Canon.Lemmas.Diagram.AlternatingFaces
import Canon.Lemmas.Diagram.ComponentEquiv
import Canon.Lemmas.Diagram.PresentsConnected
import Canon.Lemmas.Knot.SplitDiagram
import Canon.Lemmas.StandardForms.KhovanovTorsion.PartCode
import Canon.Lemmas.StandardForms.KhovanovTorsion.Transfer
import Canon.StandardForms.SplitAlong

/-!
# The pieces of a diagram

The curves of a diagram fall into classes, two curves being in one class when a chain of curves
that meet joins them.  Raised by different heights, the classes lie in disjoint balls, so the link
is split along them.  The code of a class is connected, is alternating if the diagram is, and has
no pairing modulo four if the diagram has none.

## Main result

* `StandardForms.KhovanovTorsion.exists_pieces`: the splitting and the codes of its classes.
-/

open scoped Manifold ContDiff
open Set Diagram

namespace StandardForms.KhovanovTorsion

variable {n : ℕ}

/-- Families of components with disjoint pictures can be raised into disjoint balls. -/
theorem isSplitAlong_of_projection (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (c : Fin n → Fin n)
    (h : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → c i = c j) : IsSplitAlong L c := by
  have hcomp : ∀ i, IsCompact (range (L i)) := fun i => by
    rw [← (L.periodic i).image_Icc (by positivity : (0 : ℝ) < 2 * Real.pi) 0]
    exact isCompact_Icc.image (L.contDiff i).continuous
  obtain ⟨M, hM⟩ := (isCompact_iUnion hcomp).isBounded.subset_closedBall 0
  have hbd : ∀ i t, ‖L i t‖ ≤ |M| := fun i t => le_trans
    (mem_closedBall_zero_iff.1 (hM (mem_iUnion.2 ⟨i, mem_range_self t⟩))) (le_abs_self M)
  obtain ⟨L', hiso, hL'⟩ := Knot.Link.exists_isotopicB_add_vertical L
    (fun i => (2 * |M| + 1) * ((c i : ℕ) : ℝ)) fun i j s t e => by rw [h i j s t e]
  refine ⟨L', fun a => EuclideanSpace.single 2 ((2 * |M| + 1) * ((a : ℕ) : ℝ)), fun _ => |M|, hiso,
    fun a _ b _ hab => Metric.closedBall_disjoint_closedBall ?_, fun i t => ?_⟩
  · rw [PiLp.dist_single_same, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * |M| + 1)]
    have hne : (1 : ℝ) ≤ |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.2 fun e => hab (Fin.ext (by exact_mod_cast e)))
      exact_mod_cast h1
    nlinarith [abs_nonneg M]
  · rw [Metric.mem_closedBall, hL', dist_eq_norm, add_sub_cancel_right]
    exact hbd i t

/-- A set of indices is the image of an injection from an initial segment. -/
theorem exists_embedding_range_eq (S : Set (Fin n)) :
    ∃ (m : ℕ) (f : Fin m ↪ Fin n), range f = S := by
  classical
  refine ⟨_, (Fintype.equivFin S).symm.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ((Fintype.equivFin S).symm z).2
  · exact fun hx => ⟨Fintype.equivFin S ⟨x, hx⟩, by simp⟩

/-- **The pieces of an alternating diagram.**  A link with an alternating diagram is split into
sublinks with connected alternating diagrams, and a pairing modulo four of the code of one of these
gives one of the code of the whole diagram. -/
theorem exists_connected_pieces {P : PD} {o : P.Orientation}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hP : P.IsDiagramOf o L) (ha : P.IsAlternating) :
    ∃ c : Fin n → Fin n, IsSplitAlong L c ∧ ∀ a ∈ range c, ∃ (m : ℕ) (f : Fin m ↪ Fin n)
      (Q : PD) (oQ : Q.Orientation), range f = c ⁻¹' {a} ∧ Q.IsDiagramOf oQ (L.sublink f) ∧
        Q.IsConnected ∧ Q.IsAlternating ∧ ((∃ i j, KhovanovB.HasTwoTorsionPairing Q i j) →
          ∃ i j, KhovanovB.HasTwoTorsionPairing P i j) := by
  classical
  obtain ⟨D, ⟨comp, par, hm⟩, L₀, hiso, hproj⟩ := hP
  set R : Fin n → Fin n → Prop := fun a b => (range (D a) ∩ range (D b)).Nonempty with hR
  have hRs : ∀ a b, R a b → R b a := fun a b ⟨z, hz₁, hz₂⟩ => ⟨z, hz₂, hz₁⟩
  let s : Setoid (Fin n) :=
    ⟨Relation.ReflTransGen R, fun _ => .refl,
      fun {x y} h => by
      induction h with
      | refl => exact .refl
      | tail _ hbc ih => exact Relation.ReflTransGen.head (hRs _ _ hbc) ih, fun h h' => h.trans h'⟩
  let c : Fin n → Fin n := fun i => (Quotient.mk s i).out
  have hc : ∀ i j, c i = c j ↔ Relation.ReflTransGen R i j := fun i j => by
    rw [Quotient.out_inj]
    exact ⟨Quotient.exact, fun h => Quotient.sound h⟩
  have hmeet : ∀ i j u v, D i u = D j v → c i = c j := fun i j u v e =>
    (hc i j).2 (.single ⟨D i u, mem_range_self u, v, e.symm⟩)
  refine ⟨c, ?_, fun a ha' => ?_⟩
  · obtain ⟨L', p, r, h', hd, hb⟩ := isSplitAlong_of_projection L₀ c fun i j u v e =>
      hmeet i j u v (by rw [hproj.1, hproj.1, e])
    exact ⟨L', p, r, Knot.Link.IsotopicB.trans hiso h', hd, hb⟩
  obtain ⟨m, f, hf⟩ := exists_embedding_range_eq (c ⁻¹' {a})
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  set g : P.Component → Fin 2 := fun z => if c (e z) = a then 0 else 1 with hg
  have hgc : ∀ q : P.Crossing, g (P.componentOf (q, 1)) = g (P.componentOf (q, 0)) := fun q => by
    obtain ⟨x, ⟨u, hu⟩, v, hv⟩ := hm.meets_of_fst_eq (d := (q, 1)) (d' := (q, 0)) rfl
    simp only [hg, he, hmeet _ _ u v (hu.trans hv.symm)]
  obtain ⟨E⟩ := nonempty_decomposition_partCode hgc
  have hw : ∀ z, (e z ∈ range f → partWeight g 0 z = 1) ∧
      (e z ∉ range f → partWeight g 0 z = 0) := fun z => by
    rw [hf]
    constructor <;> intro h
    · simp [partWeight, hg, show c (e z) = a from h]
    · simp [partWeight, hg, show ¬c (e z) = a from h]
  obtain ⟨oQ, hoQ⟩ := PD.exists_orientation_cable_of_le_one (partWeight_le_one g 0) o
  have hpres := hm.presents_cable_subdiagram he hw oQ hoQ
  refine ⟨m, f, partCode g 0, oQ, hf,
    ⟨D.subdiagram f, hpres, L₀.sublink f, hiso.sublink f, hproj.subdiagram f⟩, ?_,
    isAlternating_of_decomposition E ha 0,
    exists_hasTwoTorsionPairing_of_decomposition E 0⟩
  show (partCode g 0).IsConnected
  rw [(partCode g 0).isConnected_iff_numPieces_add_loops,
    show (partCode g 0).numPieces + (partCode g 0).loops = 1 ↔ _ from
      hpres.numPieces_add_loops_eq_one_iff]
  have hcl : ∀ i, IsClosed (range (D (f i))) := fun i => by
    rw [← (D.periodic (f i)).image_Icc (by positivity : (0 : ℝ) < 2 * Real.pi) 0]
    exact (isCompact_Icc.image (D.contDiff (f i)).continuous).isClosed
  show IsConnected (⋃ i, range (D (f i)))
  rw [isConnected_iUnion_iff_reflTransGen
    (fun i => isConnected_range (D.contDiff (f i)).continuous) hcl]
  have hclass : ∀ i, c i = a ↔ i ∈ range f := fun i => by rw [hf]; exact Iff.rfl
  refine ⟨?_, fun x y => ?_⟩
  · obtain ⟨i, hi⟩ := ha'
    exact ⟨((hclass i).1 hi).choose⟩
  · have hkey : ∀ b, Relation.ReflTransGen R (f x) b → ∃ u, f u = b ∧ Relation.ReflTransGen
        (fun p q => (range (D (f p)) ∩ range (D (f q))).Nonempty) x u := by
      intro b hb
      induction hb with
      | refl => exact ⟨x, rfl, .refl⟩
      | @tail b d hab hbd ih =>
        obtain ⟨u, rfl, hu⟩ := ih
        have hd : c d = a :=
          ((hc _ _).2 (hab.tail hbd)).symm.trans ((hclass _).2 ⟨x, rfl⟩)
        obtain ⟨w, rfl⟩ := (hclass d).1 hd
        exact ⟨w, rfl, hu.tail hbd⟩
    obtain ⟨u, hu, h⟩ := hkey (f y) ((hc _ _).1
      (((hclass _).2 ⟨x, rfl⟩).trans ((hclass _).2 ⟨y, rfl⟩).symm))
    rwa [f.injective hu] at h

/-- **The pieces of a diagram.**  A link with an alternating diagram whose code has no pairing
modulo four is split into sublinks with connected alternating diagrams with that property. -/
theorem exists_pieces {P : PD} {o : P.Orientation}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hP : P.IsDiagramOf o L) (ha : P.IsAlternating)
    (ht : ¬∃ i j, KhovanovB.HasTwoTorsionPairing P i j) :
    ∃ c : Fin n → Fin n, IsSplitAlong L c ∧ ∀ a ∈ range c, ∃ (m : ℕ) (f : Fin m ↪ Fin n)
      (Q : PD) (oQ : Q.Orientation), range f = c ⁻¹' {a} ∧ Q.IsDiagramOf oQ (L.sublink f) ∧
        Q.IsConnected ∧ Q.IsAlternating ∧ ¬∃ i j, KhovanovB.HasTwoTorsionPairing Q i j := by
  obtain ⟨c, hc, h⟩ := exists_connected_pieces hP ha
  refine ⟨c, hc, fun a ha' => ?_⟩
  obtain ⟨m, f, Q, oQ, hf, hQ, hQc, hQa, hQt⟩ := h a ha'
  exact ⟨m, f, Q, oQ, hf, hQ, hQc, hQa, fun hp => ht (hQt hp)⟩

end StandardForms.KhovanovTorsion
