/-
A computable test of certificates for homeomorphisms of listed complexes of tetrahedra.
-/
import Canon.Lemmas.NormalSurface.Gluing.CoordinateList
import Canon.Lemmas.NormalSurfaces.Decide.Classes
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSearch
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.SimplexCover
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutCells
import Canon.Manifold3.SphereRecognition
import Canon.Triangulation.PLEncoding
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Certificates of homeomorphisms

A certificate that two lists of tetrahedra have homeomorphic spaces gives rational points in each
and one list of simplices on their numbers, with integer functions that separate any two simplices
away from their common points.  Each simplex must lie in a tetrahedron, be independent in one, and
in each tetrahedron the determinants of the simplices inside must add up to one.  The test of
these conditions is primitive recursive.

## Main definitions and results

* `NormalSurfaces.Haken.isSubdivisionCert`, `NormalSurfaces.Haken.homeoTest`.
* `NormalSurfaces.Haken.primrec_homeoTest`.
-/

open Set Function NormalSurface Manifold3

namespace NormalSurfaces.Haken

/-- A numerator of a coordinate of a point of a list. -/
def entryNat (P : List (List ℕ)) (j v : ℕ) : ℕ := (P.getD j []).getD v 0

/-- The denominator of a point of a list. -/
def totalNat (P : List (List ℕ)) (j : ℕ) : ℕ := (P.getD j []).sum

/-- The points of a simplex lie in the face of the labels of a member. -/
def liesIn (n : ℕ) (P : List (List ℕ)) (m l : List ℕ) : Bool :=
  l.all fun j => allBelow (n + 1) fun v =>
    decide (m.idxOf v < m.length) || decide (entryNat P j v = 0)

/-- The orders of four corners with an even number of inversions. -/
def evenOrders : List (List ℕ) :=
  [[0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2], [1, 0, 3, 2], [1, 2, 0, 3], [1, 3, 2, 0],
    [2, 0, 1, 3], [2, 1, 3, 0], [2, 3, 0, 1], [3, 0, 2, 1], [3, 1, 0, 2], [3, 2, 1, 0]]

/-- The orders of four corners with an odd number of inversions. -/
def oddOrders : List (List ℕ) :=
  [[0, 1, 3, 2], [0, 2, 1, 3], [0, 3, 2, 1], [1, 0, 2, 3], [1, 2, 3, 0], [1, 3, 0, 2],
    [2, 0, 3, 1], [2, 1, 0, 3], [2, 3, 1, 0], [3, 0, 1, 2], [3, 1, 2, 0], [3, 2, 0, 1]]

/-- One product of the determinant of a simplex in a member. -/
def orderTerm (P : List (List ℕ)) (m l π : List ℕ) : ℕ :=
  entryNat P (l.getD 0 0) (m.getD (π.getD 0 0) 0) *
    entryNat P (l.getD 1 0) (m.getD (π.getD 1 0) 0) *
    entryNat P (l.getD 2 0) (m.getD (π.getD 2 0) 0) *
    entryNat P (l.getD 3 0) (m.getD (π.getD 3 0) 0)

/-- The absolute determinant of the numerators of a simplex in a member. -/
def chartDet (P : List (List ℕ)) (m l : List ℕ) : ℕ :=
  ((evenOrders.map (orderTerm P m l)).sum - (oddOrders.map (orderTerm P m l)).sum) +
    ((oddOrders.map (orderTerm P m l)).sum - (evenOrders.map (orderTerm P m l)).sum)

/-- The product of the denominators of a simplex. -/
def totalProd (P : List (List ℕ)) (l : List ℕ) : ℕ :=
  totalNat P (l.getD 0 0) * totalNat P (l.getD 1 0) * totalNat P (l.getD 2 0) *
    totalNat P (l.getD 3 0)

/-- The determinants of the simplices in a member add up to one, as fractions. -/
def fillsMember (n : ℕ) (P L : List (List ℕ)) (m : List ℕ) : Bool :=
  let q := (L.filter (liesIn n P m)).foldr
    (fun l q => (chartDet P m l * q.2 + q.1 * totalProd P l, totalProd P l * q.2)) ((0, 1) : ℕ × ℕ)
  decide (q.1 = q.2)

/-- The value of a function with natural coefficients at the numerators of a point. -/
def sepValue (n : ℕ) (P : List (List ℕ)) (a : List ℕ) (j : ℕ) : ℕ :=
  sumBelow (n + 1) fun v => a.getD v 0 * entryNat P j v

/-- The difference of two functions is zero at the common points of two simplices, positive at
the others of the first, which are some, and negative at the others of the second. -/
def separates (n : ℕ) (P : List (List ℕ)) (l k : List ℕ) (h : List ℕ × List ℕ) : Bool :=
  (l.all fun j => bif decide (k.idxOf j < k.length)
    then decide (sepValue n P h.1 j = sepValue n P h.2 j)
    else decide (sepValue n P h.2 j < sepValue n P h.1 j)) &&
  ((k.all fun j => decide (l.idxOf j < l.length) ||
      decide (sepValue n P h.1 j < sepValue n P h.2 j)) &&
    l.any fun j => !decide (k.idxOf j < k.length))

/-- The functions listed in `W` separate any two simplices. -/
def isSeparated (n : ℕ) (P L : List (List ℕ)) (W : List (List ℕ × List ℕ)) : Bool :=
  allBelow L.length fun i => allBelow L.length fun k =>
    decide (i = k) || separates n P (L.getD i []) (L.getD k []) (W.getD (i * L.length + k) ([], []))

/-- The points and simplices subdivide a list of tetrahedra, as the functions witness. -/
def isSubdivisionCert (c : ℕ × List (List ℕ)) (P L : List (List ℕ))
    (W : List (List ℕ × List ℕ)) : Bool :=
  (P.all fun a => decide (a.length = c.1 + 1) && decide (0 < a.sum)) &&
  ((L.all fun l => decide (l.length = 4) && ((l.all fun j => decide (j < P.length)) &&
      c.2.any fun m => liesIn c.1 P m l && decide (0 < chartDet P m l))) &&
    (isSeparated c.1 P L W && c.2.all (fillsMember c.1 P L)))

/-- **The test of a certificate of a homeomorphism**: two lists of points, one list of simplices
and the functions for both. -/
def homeoTest (c d : ℕ × List (List ℕ))
    (e : List (List ℕ) × List (List ℕ) × List (List ℕ) ×
      List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) : Bool :=
  isSubdivisionCert c e.1 e.2.2.1 e.2.2.2.1 && isSubdivisionCert d e.2.1 e.2.2.1 e.2.2.2.2

section Computability

open Primrec

variable {α : Type*} [Primcodable α]

/-- A sum of a list is primitive recursive. -/
theorem primrec_sum {f : α → List ℕ} (hf : Primrec f) : Primrec fun x => (f x).sum :=
  (list_foldr hf (const 0)
    (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq fun x => by
      induction f x with
      | nil => rfl
      | cons a l ih => simp [ih]

/-- A numerator is primitive recursive. -/
theorem primrec_entryNat {P : α → List (List ℕ)} {j v : α → ℕ} (hP : Primrec P) (hj : Primrec j)
    (hv : Primrec v) : Primrec fun x => entryNat (P x) (j x) (v x) :=
  (list_getD 0).comp ((list_getD []).comp hP hj) hv

/-- Membership in a list is primitive recursive. -/
theorem primrec_decide_idxOf {v : α → ℕ} {l : α → List ℕ} (hv : Primrec v) (hl : Primrec l) :
    Primrec fun x => decide ((l x).idxOf (v x) < (l x).length) :=
  (nat_lt.comp (list_idxOf.comp hv hl) (list_length.comp hl)).decide

/-- Lying in a member is primitive recursive. -/
theorem primrec_liesIn {n : α → ℕ} {P : α → List (List ℕ)} {m l : α → List ℕ} (hn : Primrec n)
    (hP : Primrec P) (hm : Primrec m) (hl : Primrec l) :
    Primrec fun x => liesIn (n x) (P x) (m x) (l x) :=
  primrec_list_all hl (primrec_allBelow (succ.comp (hn.comp fst))
    (Primrec.or.comp (primrec_decide_idxOf snd (hm.comp (fst.comp fst)))
      (Primrec.eq.comp (primrec_entryNat (hP.comp (fst.comp fst)) (snd.comp fst) snd)
        (const 0)).decide).to₂).to₂

/-- The determinant of a simplex is primitive recursive. -/
theorem primrec_chartDet {P : α → List (List ℕ)} {m l : α → List ℕ} (hP : Primrec P)
    (hm : Primrec m) (hl : Primrec l) : Primrec fun x => chartDet (P x) (m x) (l x) := by
  have he : ∀ i : ℕ, Primrec fun q : α × List ℕ =>
      entryNat (P q.1) ((l q.1).getD i 0) ((m q.1).getD (q.2.getD i 0) 0) := fun i =>
    primrec_entryNat (hP.comp fst) ((list_getD 0).comp (hl.comp fst) (const i))
      ((list_getD 0).comp (hm.comp fst) ((list_getD 0).comp snd (const i)))
  have hterm : Primrec fun q : α × List ℕ => orderTerm (P q.1) (m q.1) (l q.1) q.2 :=
    nat_mul.comp (nat_mul.comp (nat_mul.comp (he 0) (he 1)) (he 2)) (he 3)
  have hsum : ∀ o : List (List ℕ), Primrec fun x =>
      (o.map (orderTerm (P x) (m x) (l x))).sum := fun o =>
    primrec_sum (list_map (const o) hterm.to₂)
  exact nat_add.comp (nat_sub.comp (hsum _) (hsum _)) (nat_sub.comp (hsum _) (hsum _))

/-- The product of the denominators is primitive recursive. -/
theorem primrec_totalProd {P : α → List (List ℕ)} {l : α → List ℕ} (hP : Primrec P)
    (hl : Primrec l) : Primrec fun x => totalProd (P x) (l x) := by
  have h : ∀ i : ℕ, Primrec fun x => totalNat (P x) ((l x).getD i 0) := fun i =>
    primrec_sum ((list_getD []).comp hP ((list_getD 0).comp hl (const i)))
  exact nat_mul.comp (nat_mul.comp (nat_mul.comp (h 0) (h 1)) (h 2)) (h 3)

/-- The filling test is primitive recursive. -/
theorem primrec_fillsMember {n : α → ℕ} {P L : α → List (List ℕ)} {m : α → List ℕ}
    (hn : Primrec n) (hP : Primrec P) (hL : Primrec L) (hm : Primrec m) :
    Primrec fun x => fillsMember (n x) (P x) (L x) (m x) := by
  have hD := primrec_totalProd (hP.comp fst) (fst.comp snd) (α := α × List ℕ × ℕ × ℕ)
  have hq := list_foldr (primrec_list_filter hL
      (primrec_liesIn (hn.comp fst) (hP.comp fst) (hm.comp fst) snd).to₂)
    (const ((0, 1) : ℕ × ℕ))
    (Primrec.pair (nat_add.comp
        (nat_mul.comp (primrec_chartDet (hP.comp fst) (hm.comp fst) (fst.comp snd))
          (snd.comp (snd.comp snd)))
        (nat_mul.comp (fst.comp (snd.comp snd)) hD))
      (nat_mul.comp hD (snd.comp (snd.comp snd)))).to₂
  exact (Primrec.eq.comp (fst.comp hq) (snd.comp hq)).decide

/-- Separation is primitive recursive. -/
theorem primrec_separates {n : α → ℕ} {P : α → List (List ℕ)} {l k : α → List ℕ}
    {h : α → List ℕ × List ℕ} (hn : Primrec n) (hP : Primrec P) (hl : Primrec l) (hk : Primrec k)
    (hh : Primrec h) : Primrec fun x => separates (n x) (P x) (l x) (k x) (h x) := by
  have hval : ∀ {f : α → List ℕ}, Primrec f →
      Primrec fun q : α × ℕ => sepValue (n q.1) (P q.1) (f q.1) q.2 := fun hf =>
    primrec_sumBelow (succ.comp (hn.comp fst)) (nat_mul.comp
      ((list_getD 0).comp (hf.comp (fst.comp fst)) snd)
      (primrec_entryNat (hP.comp (fst.comp fst)) (snd.comp fst) snd)).to₂
  have h1 := hval (fst.comp hh)
  have h2 := hval (snd.comp hh)
  exact Primrec.and.comp
    (primrec_list_all hl (Primrec.cond (primrec_decide_idxOf snd (hk.comp fst))
      (Primrec.eq.comp h1 h2).decide (nat_lt.comp h2 h1).decide).to₂)
    (Primrec.and.comp
      (primrec_list_all hk (Primrec.or.comp (primrec_decide_idxOf snd (hl.comp fst))
        (nat_lt.comp h1 h2).decide).to₂)
      (primrec_list_any hl (Primrec.not.comp (primrec_decide_idxOf snd (hk.comp fst))).to₂))

/-- The certificates of subdivisions are primitive recursive. -/
theorem primrec_isSubdivisionCert {c : α → ℕ × List (List ℕ)} {P L : α → List (List ℕ)}
    {W : α → List (List ℕ × List ℕ)} (hc : Primrec c) (hP : Primrec P) (hL : Primrec L)
    (hW : Primrec W) : Primrec fun x => isSubdivisionCert (c x) (P x) (L x) (W x) := by
  have hn : Primrec fun x => (c x).1 := fst.comp hc
  have hlen : Primrec fun q : (α × ℕ) × ℕ => (L q.1.1).length :=
    list_length.comp (hL.comp (fst.comp fst))
  exact Primrec.and.comp
    (primrec_list_all hP (Primrec.and.comp
      (Primrec.eq.comp (list_length.comp snd) (succ.comp (hn.comp fst))).decide
      (nat_lt.comp (const 0) (primrec_sum snd)).decide).to₂)
    (Primrec.and.comp
      (primrec_list_all hL (Primrec.and.comp
        (Primrec.eq.comp (list_length.comp snd) (const 4)).decide
        (Primrec.and.comp
          (primrec_list_all snd
            (nat_lt.comp snd (list_length.comp (hP.comp (fst.comp fst)))).decide.to₂)
          (primrec_list_any (snd.comp (hc.comp fst)) (Primrec.and.comp
            (primrec_liesIn (hn.comp (fst.comp fst)) (hP.comp (fst.comp fst)) snd (snd.comp fst))
            (nat_lt.comp (const 0) (primrec_chartDet (hP.comp (fst.comp fst)) snd
              (snd.comp fst))).decide).to₂))).to₂)
      (Primrec.and.comp
        (primrec_allBelow (list_length.comp hL) (primrec_allBelow (list_length.comp (hL.comp fst))
          (Primrec.or.comp (Primrec.eq.comp (snd.comp fst) snd).decide
            (primrec_separates (hn.comp (fst.comp fst)) (hP.comp (fst.comp fst))
              ((list_getD []).comp (hL.comp (fst.comp fst)) (snd.comp fst))
              ((list_getD []).comp (hL.comp (fst.comp fst)) snd)
              ((list_getD ([], [])).comp (hW.comp (fst.comp fst))
                (nat_add.comp (nat_mul.comp (snd.comp fst) hlen) snd)))).to₂).to₂)
        (primrec_list_all (snd.comp hc) (primrec_fillsMember (hn.comp fst) (hP.comp fst)
          (hL.comp fst) snd).to₂)))

/-- **The test of certificates is primitive recursive.** -/
theorem primrec_homeoTest :
    Primrec fun q : ((ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) × (List (List ℕ) ×
      List (List ℕ) × List (List ℕ) × List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) =>
      homeoTest q.1.1 q.1.2 q.2 :=
  Primrec.and.comp
    (primrec_isSubdivisionCert (fst.comp fst) (fst.comp snd) (fst.comp (snd.comp (snd.comp snd)))
      (fst.comp (snd.comp (snd.comp (snd.comp snd)))))
    (primrec_isSubdivisionCert (snd.comp fst) (fst.comp (snd.comp snd))
      (fst.comp (snd.comp (snd.comp snd))) (snd.comp (snd.comp (snd.comp (snd.comp snd)))))

end Computability

section Numbers

variable {P : List (List ℕ)} {m l : List ℕ}

/-- The two sums of products make the determinant. -/
theorem sum_orders_eq_det (E : Fin 4 → Fin 4 → ℕ)
    (hE : ∀ a b : Fin 4, E a b = entryNat P (l.getD a 0) (m.getD b 0)) :
    ((evenOrders.map (orderTerm P m l)).sum : ℝ) - (oddOrders.map (orderTerm P m l)).sum =
      Matrix.det (Matrix.of fun a b => (E a b : ℝ)) := by
  simp only [evenOrders, oddOrders, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    orderTerm, List.getD_cons_zero, List.getD_cons_succ]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.submatrix_apply,
    Matrix.of_apply, Fin.succAbove, hE]
  simp
  ring

/-- The determinant on numbers is the absolute value of the determinant. -/
theorem chartDet_eq (E : Fin 4 → Fin 4 → ℕ)
    (hE : ∀ a b : Fin 4, E a b = entryNat P (l.getD a 0) (m.getD b 0)) :
    (chartDet P m l : ℝ) = |Matrix.det (Matrix.of fun a b => (E a b : ℝ))| := by
  rw [← sum_orders_eq_det E hE, chartDet]
  rcases le_total (evenOrders.map (orderTerm P m l)).sum (oddOrders.map (orderTerm P m l)).sum with
    h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos, neg_sub]
    exact sub_nonpos.2 (Nat.cast_le.2 h)
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg]
    exact sub_nonneg.2 (Nat.cast_le.2 h)

/-- The fraction summed by the filling test. -/
theorem foldr_fraction_eq (f g : List ℕ → ℕ) : ∀ L : List (List ℕ), (∀ l ∈ L, 0 < g l) →
    0 < (L.foldr (fun l q => (f l * q.2 + q.1 * g l, g l * q.2)) ((0, 1) : ℕ × ℕ)).2 ∧
      ((L.foldr (fun l q => (f l * q.2 + q.1 * g l, g l * q.2)) ((0, 1) : ℕ × ℕ)).1 : ℝ) /
        (L.foldr (fun l q => (f l * q.2 + q.1 * g l, g l * q.2)) ((0, 1) : ℕ × ℕ)).2 =
      (L.map fun l => (f l : ℝ) / g l).sum
  | [], _ => by simp
  | l :: L, h => by
    obtain ⟨hpos, ih⟩ := foldr_fraction_eq f g L fun k hk => h k (List.mem_cons_of_mem _ hk)
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, ← ih]
    generalize L.foldr (fun l q => (f l * q.2 + q.1 * g l, g l * q.2)) ((0, 1) : ℕ × ℕ) = q at *
    have hg := h l List.mem_cons_self
    have hg' : (g l : ℝ) ≠ 0 := by positivity
    have hq' : (q.2 : ℝ) ≠ 0 := by positivity
    refine ⟨Nat.mul_pos hg hpos, ?_⟩
    push_cast
    field_simp

/-- The members of a list that pass a test, summed over their places. -/
theorem sum_subtype_eq_sum_filter (F : List ℕ → ℝ) (p : List ℕ → Bool) :
    ∀ L : List (List ℕ), ∑ i : {i : Fin L.length // p L[i] = true}, F L[i.1] =
      ((L.filter p).map F).sum := by
  intro L
  rw [← Finset.sum_subtype (Finset.univ.filter fun i : Fin L.length => p L[i] = true)
    (by simp) (fun i => F L[i]), Finset.sum_filter]
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.length_cons, Fin.sum_univ_succ]
    by_cases h : p l = true <;> simp [h, ← ih]

end Numbers

end NormalSurfaces.Haken
