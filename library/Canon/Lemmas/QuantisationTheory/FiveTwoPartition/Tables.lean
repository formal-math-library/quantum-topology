import Canon.QuantumTeichmuller.OrderedTriangulation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod

/-!
# Triangulations given by tables of gluings

When the gluings of a triangulation are given by a table, its faces and edges are the labels of
any labelling of sides and of edges of tetrahedra that is constant along gluings and separates the
classes, and the weight of an edge is a finite sum.

## Main results

* `QuantisationTheory.FiveTwo.exists_faceEquiv`
* `QuantisationTheory.FiveTwo.exists_edgeEquiv`
-/

noncomputable section

open QuantumTeichmuller TuraevViro

namespace QuantisationTheory.FiveTwo

/-- The six edges of a tetrahedron in the order `01`, `02`, `03`, `12`, `13`, `23`. -/
def tetEdge : Fin 6 → TetEdge :=
  ![⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩, ⟨{1, 2}, by decide⟩,
    ⟨{1, 3}, by decide⟩, ⟨{2, 3}, by decide⟩]

/-- The number of the edge between two vertices. -/
def pairIndex : Fin 4 → Fin 4 → Fin 6 :=
  ![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]]

/-- The number of the pair of opposite edges of an edge. -/
def pairNumber : Fin 6 → Fin 3 :=
  ![0, 1, 2, 2, 1, 0]

/-- The edge with the number of two vertices joins them. -/
theorem tetEdge_pairIndex : ∀ a b : Fin 4, a ≠ b → (tetEdge (pairIndex a b)).1 = {a, b} := by
  decide

/-- The numbering of the edges is a bijection. -/
theorem tetEdge_bijective : Function.Bijective tetEdge := by
  refine ⟨fun q q' h => ?_, fun s => ?_⟩
  · have key : ∀ q q' : Fin 6, (tetEdge q).1 = (tetEdge q').1 → q = q' := by decide
    exact key q q' (congrArg Subtype.val h)
  · obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 s.2
    exact ⟨pairIndex a b, Subtype.ext ((tetEdge_pairIndex a b hab).trans hs.symm)⟩

/-- The pair of an edge. -/
theorem parameterIndex_tetEdge : ∀ q, (tetEdge q).parameterIndex = pairNumber q := by
  decide

/-- One step of a table of gluings between numbered edges. -/
def TableStep {m : ℕ} (P : Fin m → Fin 4 → Fin m × Fin 4) (x y : Fin m × Fin 6) : Prop :=
  ∃ i : Fin 4, ∃ j l : Fin 3, j ≠ l ∧ (P x.1 i).1 = y.1 ∧
    pairIndex (i.succAbove j) (i.succAbove l) = x.2 ∧
    pairIndex ((P x.1 i).2.succAbove j) ((P x.1 i).2.succAbove l) = y.2

variable {X : OrderedTriangulation} {m n : ℕ} (τ : Fin m ≃ X.Tet)
  {P : Fin m → Fin 4 → Fin m × Fin 4}

/-- **The faces of a table** are the labels of its sides. -/
theorem exists_faceEquiv (hP : ∀ k i, X.partner (τ k, i) = (τ (P k i).1, (P k i).2))
    (lab : Fin m → Fin 4 → Fin n) (hinv : ∀ k i, lab (P k i).1 (P k i).2 = lab k i)
    (hsep : ∀ k i k' i', lab k i = lab k' i' → (k', i') = (k, i) ∨ P k i = (k', i'))
    (hsurj : ∀ c, ∃ k i, lab k i = c) :
    ∃ e : Fin n ≃ X.Face, ∀ k i, X.face (τ k) i = e (lab k i) := by
  let f : X.Face → Fin n := Quot.lift (fun s => lab (τ.symm s.1) s.2) fun s s' (h : X.partner s = s') => by
    obtain ⟨t, i⟩ := s
    obtain ⟨k, rfl⟩ := τ.surjective t
    rw [← h, hP]
    simp [hinv]
  have hf : ∀ k i, f (X.face (τ k) i) = lab k i := fun k i => by
    simp [f, OrderedTriangulation.face]
  have hbij : Function.Bijective f := by
    refine ⟨?_, fun c => ?_⟩
    · rintro ⟨⟨t, i⟩⟩ ⟨⟨t', i'⟩⟩ h
      obtain ⟨k, rfl⟩ := τ.surjective t
      obtain ⟨k', rfl⟩ := τ.surjective t'
      change f (X.face (τ k) i) = f (X.face (τ k') i') at h
      rw [hf, hf] at h
      rcases hsep k i k' i' h with h' | h'
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
        rfl
      · exact Quot.sound (by rw [hP, h'])
    · obtain ⟨k, i, rfl⟩ := hsurj c
      exact ⟨X.face (τ k) i, hf k i⟩
  refine ⟨(Equiv.ofBijective f hbij).symm, fun k i => ?_⟩
  rw [← hf]
  exact ((Equiv.ofBijective f hbij).symm_apply_apply _).symm

/-- **The edges of a table** are the labels of the numbered edges of its tetrahedra, connected by
steps that come closer to the representative of each label. -/
theorem exists_edgeEquiv (hP : ∀ k i, X.partner (τ k, i) = (τ (P k i).1, (P k i).2))
    (hfree : ∀ k i, P k i ≠ (k, i)) (lab : Fin m → Fin 6 → Fin n)
    (hinv : ∀ (k : Fin m) (i : Fin 4) (j l : Fin 3), j ≠ l →
      lab (P k i).1 (pairIndex ((P k i).2.succAbove j) ((P k i).2.succAbove l)) =
        lab k (pairIndex (i.succAbove j) (i.succAbove l)))
    (rep : Fin n → Fin m × Fin 6) (parent : Fin m × Fin 6 → Fin m × Fin 6)
    (rank : Fin m × Fin 6 → ℕ) (hrep : ∀ c, lab (rep c).1 (rep c).2 = c)
    (hconn : ∀ x, x = rep (lab x.1 x.2) ∨ rank (parent x) < rank x ∧ TableStep P (parent x) x) :
    ∃ E : Fin n ≃ X.Edge, ∀ k q, X.edge (τ k) (tetEdge q) = E (lab k q) := by
  classical
  set Q : Fin 6 ≃ TetEdge := Equiv.ofBijective tetEdge tetEdge_bijective
  let f : X.Edge → Fin n := Quot.lift (fun x => lab (τ.symm x.1) (Q.symm x.2)) fun x y h => by
    obtain ⟨i, j, l, hne, hy1, hx2, hy2⟩ := h
    obtain ⟨t, s⟩ := x
    obtain ⟨t', s'⟩ := y
    obtain ⟨k, rfl⟩ := τ.surjective t
    simp only [hP] at hy1 hy2
    subst hy1
    have hjl : j ≠ l := fun e => by
      have := s.2
      simp [show s.1 = _ from hx2, e] at this
    have hs : Q.symm s = pairIndex (i.succAbove j) (i.succAbove l) := Q.injective (by
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext (hx2.trans
        (tetEdge_pairIndex _ _ (Fin.succAbove_right_injective.ne hjl)).symm))
    have hs' : Q.symm s' = pairIndex ((P k i).2.succAbove j) ((P k i).2.succAbove l) :=
      Q.injective (by
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext (hy2.trans
          (tetEdge_pairIndex _ _ (Fin.succAbove_right_injective.ne hjl)).symm))
    simp [hs, hs', hinv k i j l hjl]
  have hf : ∀ k q, f (X.edge (τ k) (tetEdge q)) = lab k q := fun k q => by
    simp [f, OrderedTriangulation.edge, show Q.symm (tetEdge q) = q from Q.symm_apply_apply q]
  have hstep : ∀ x y, TableStep P x y →
      X.edge (τ x.1) (tetEdge x.2) = X.edge (τ y.1) (tetEdge y.2) := by
    rintro x y ⟨i, j, l, hjl, hy1, hx2, hy2⟩
    refine Quot.sound ⟨i, j, l, fun e => ?_, ?_, ?_, ?_⟩
    · rw [hP] at e
      exact hfree _ _ (Prod.ext (τ.injective (congrArg Prod.fst e)) (congrArg Prod.snd e :))
    · simp [hP, hy1]
    · rw [← hx2]
      exact tetEdge_pairIndex _ _ (Fin.succAbove_right_injective.ne hjl)
    · rw [hP, ← hy2]
      exact tetEdge_pairIndex _ _ (Fin.succAbove_right_injective.ne hjl)
  have hto : ∀ N x, rank x ≤ N → X.edge (τ x.1) (tetEdge x.2) =
      X.edge (τ (rep (lab x.1 x.2)).1) (tetEdge (rep (lab x.1 x.2)).2) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro x hx
      rcases hconn x with h | ⟨hlt, hst⟩
      · rw [← h]
      · have he := hstep _ _ hst
        have hl : lab (parent x).1 (parent x).2 = lab x.1 x.2 := by
          rw [← hf, ← hf, he]
        rw [← he, ih (rank (parent x)) (hlt.trans_le hx) (parent x) le_rfl, hl]
  have hbij : Function.Bijective f := by
    refine ⟨?_, fun c => ⟨X.edge (τ (rep c).1) (tetEdge (rep c).2), by rw [hf, hrep]⟩⟩
    rintro ⟨⟨t, s⟩⟩ ⟨⟨t', s'⟩⟩ h
    obtain ⟨k, rfl⟩ := τ.surjective t
    obtain ⟨k', rfl⟩ := τ.surjective t'
    obtain ⟨q, rfl⟩ := tetEdge_bijective.2 s
    obtain ⟨q', rfl⟩ := tetEdge_bijective.2 s'
    change f (X.edge (τ k) (tetEdge q)) = f (X.edge (τ k') (tetEdge q')) at h
    rw [hf, hf] at h
    exact (hto _ (k, q) le_rfl).trans (by rw [h]; exact (hto _ (k', q') le_rfl).symm)
  refine ⟨(Equiv.ofBijective f hbij).symm, fun k q => ?_⟩
  rw [← hf]
  exact ((Equiv.ofBijective f hbij).symm_apply_apply _).symm

/-- The weight of an edge as a sum over the numbered edges. -/
theorem weight_eq_sum {E : Fin n ≃ X.Edge} {lab : Fin m → Fin 6 → Fin n}
    (hE : ∀ k q, X.edge (τ k) (tetEdge q) = E (lab k q)) (α : X.Shape) (c : Fin n) :
    α.weight (E c) =
      ∑ k, ∑ q, if lab k q = c then α.angle (τ k) (pairNumber q) else 0 := by
  classical
  rw [OrderedTriangulation.Shape.weight, Fintype.sum_prod_type, ← τ.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← (Equiv.ofBijective tetEdge tetEdge_bijective).sum_comp]
  simp [hE, E.injective.eq_iff, parameterIndex_tetEdge]

end QuantisationTheory.FiveTwo

end
