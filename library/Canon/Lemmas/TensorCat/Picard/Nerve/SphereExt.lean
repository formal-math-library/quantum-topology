/-
A simplex of high dimension of the nerve is determined by its faces.
-/
import Canon.Lemmas.TensorCat.Picard.Nerve.SphereValues

/-!
# Simplices of dimension at least four

* `TensorCat.BimodClass.Simplex.ext_of_data`: a simplex is determined by its edges, triangles
  and tetrahedra.
* `TensorCat.BimodClass.Simplex.eq_of_face_eq`: from dimension four on it is determined by its
  faces.
* `TensorCat.BimodClass.Simplex.IsSphere.eq_const`: the only sphere of dimension at least four is
  the degenerate one.
-/

noncomputable section

namespace TensorCat.BimodClass

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  {S : BimodClass.{w, w, w + 1, t} k C}

namespace Simplex

/-- A simplex is determined by its edges, triangles and tetrahedra. -/
theorem ext_of_data {ι : Type} [Preorder ι] {x y : S.Simplex ι}
    (he : ∀ i j p, x.edge i j p = y.edge i j p)
    (ht : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l), HEq (x.triangle p q) (y.triangle p q))
    (ha : ∀ {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m),
      HEq (x.tetrahedron p q r) (y.tetrahedron p q r)) : x = y := by
  cases x with | mk e t tc a pg => ?_
  cases y with | mk e' t' tc' a' pg' => ?_
  obtain rfl : e = e' := funext fun i => funext fun j => funext fun p => he i j p
  obtain rfl : @t = @t' := by
    funext i j l p q
    exact eq_of_heq (ht p q)
  obtain rfl : @a = @a' := by
    funext i j l m p q r
    exact eq_of_heq (ha p q r)
  rfl

/-- Four vertices of a simplex with at least five vertices lie in a face. -/
theorem exists_lifts {n : ℕ} (i j l m : Fin (n + 5)) :
    ∃ (u : Fin (n + 5)) (i' j' l' m' : Fin (n + 4)), u.succAbove i' = i ∧ u.succAbove j' = j ∧
      u.succAbove l' = l ∧ u.succAbove m' = m := by
  obtain ⟨u, hu⟩ : ∃ u, u ∉ ({i, j, l, m} : Finset (Fin (n + 5))) := by
    by_contra! h
    have h4 : ({i, j, l, m} : Finset (Fin (n + 5))).card ≤ 4 := Finset.card_le_four
    rw [Finset.eq_univ_of_forall h, Finset.card_univ, Fintype.card_fin] at h4
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  obtain ⟨i', hi⟩ := Fin.exists_succAbove_eq (Ne.symm hu.1)
  obtain ⟨j', hj⟩ := Fin.exists_succAbove_eq (Ne.symm hu.2.1)
  obtain ⟨l', hl⟩ := Fin.exists_succAbove_eq (Ne.symm hu.2.2.1)
  obtain ⟨m', hm⟩ := Fin.exists_succAbove_eq (Ne.symm hu.2.2.2)
  exact ⟨u, i', j', l', m', hi, hj, hl, hm⟩

/-- From dimension four on a simplex is determined by its faces. -/
theorem eq_of_face_eq {n : ℕ} {x y : S.Simplex (Fin (n + 5))} (h : ∀ i, x.face i = y.face i) :
    x = y := by
  refine ext_of_data (fun i j p => ?_) (fun {i j l} p q => ?_) fun {i j l m} p q r => ?_
  · obtain ⟨u, i', j', -, -, rfl, rfl, -, -⟩ := exists_lifts i j j j
    exact edge_congr (h u) (Fin.succAbove_le_succAbove_iff.1 p)
  · obtain ⟨u, i', j', l', -, rfl, rfl, rfl, -⟩ := exists_lifts i j l l
    exact heq_triangle (h u) (Fin.succAbove_le_succAbove_iff.1 p)
      (Fin.succAbove_le_succAbove_iff.1 q)
  · obtain ⟨u, i', j', l', m', rfl, rfl, rfl, rfl⟩ := exists_lifts i j l m
    exact heq_tetrahedron (h u) (Fin.succAbove_le_succAbove_iff.1 p)
      (Fin.succAbove_le_succAbove_iff.1 q) (Fin.succAbove_le_succAbove_iff.1 r)

/-- The only sphere of dimension at least four is the degenerate simplex. -/
theorem IsSphere.eq_const {n : ℕ} {x : S.Simplex (Fin (n + 5))} {v : S.Simplex (Fin 1)}
    (hx : x.IsSphere v) : x = const v _ :=
  eq_of_face_eq fun i => (hx i).trans rfl

end Simplex

end TensorCat.BimodClass

end
