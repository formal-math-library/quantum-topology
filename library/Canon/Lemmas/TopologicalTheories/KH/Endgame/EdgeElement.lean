/-
The edge elements of a cube of circle algebras over two elements, up to higher terms.
-/
import Canon.Khovanov.Reduced
import Canon.Lemmas.Dowlin.EdgeMap
import Canon.Lemmas.TopologicalTheories.KH.Unoriented.CircleField
import Canon.Lemmas.Khovanov.Incidence
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Edge elements over two elements up to higher terms

Along an edge let multiplication by `z` and, backwards, by `w` respect the relations of the
circles, with `z * w` the sum of the circles at two opposite slots at both ends.  Then, over two
elements and without any grading, `z` is `1` at a merge and this sum at a split, up to terms of
higher degree; so on square-free monomials it is Khovanov's edge map up to labels of lower
quantum degree.

## Main results

* `FarTopology.KH.IsEdgeStandard`, `FarTopology.KH.isEdgeStandard_of_mul`.
* `FarTopology.KH.IsEdgeStandard.coeff_monomial_mul`: the matrix entries.
* `FarTopology.KH.incidence_update_cast`, `FarTopology.KH.incidence_eq_zero`: those of Khovanov.
-/

open MvPolynomial KhovanovB KhovanovB.CubeCommutes

namespace FarTopology.KH

open Dowlin (squareIdeal edgeFactor labelExp labelExp_apply monomial_labelExp)

section Element

variable {Pt A B : Type*} {f : Pt → A} {g : Pt → B} {p q : Pt}

/-- The linear coefficients of a product. -/
theorem coeff_single_mul {C R : Type*} [CommSemiring R] (b : C) (P Q : MvPolynomial C R) :
    coeff (Finsupp.single b 1) (P * Q) = constantCoeff P * coeff (Finsupp.single b 1) Q +
      coeff (Finsupp.single b 1) P * constantCoeff Q := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map,
    show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide, Finset.sum_pair (by decide)]
  simp [constantCoeff_eq]

/-- The element agrees with the standard one below degree two at a split and below degree one at
a merge, in the circles after the edge. -/
def IsEdgeStandard [DecidableEq A] (f : Pt → A) (g : Pt → B) (p q : Pt)
    (z : MvPolynomial Pt (ZMod 2)) : Prop :=
  ∀ m : B →₀ ℕ, m.degree ≤ (if f p = f q then 1 else 0) →
    coeff m (rename g z) = coeff m (rename g (edgeFactor f p q))

/-- An element times a difference that dies at one end has no constant term. -/
theorem constantCoeff_eq_zero_of_mul {a b : Pt} (hab : f a ≠ f b) (hg : g a = g b)
    {w : MvPolynomial Pt (ZMod 2)}
    (hwd : ∀ r : MvPolynomial Pt (ZMod 2), rename g r ∈ squareIdeal (ZMod 2) B →
      rename f (r * w) ∈ squareIdeal (ZMod 2) A) :
    constantCoeff w = 0 := by
  classical
  have h := coeff_eq_zero_of_mem_squareIdeal
    (hwd (X a + X b) (by
      rw [map_add, rename_X, rename_X, hg, CharTwo.add_self_eq_zero]
      exact Submodule.zero_mem _))
    (m := Finsupp.single (f a) 1) fun x => by rw [Finsupp.single_apply]; split_ifs <;> omega
  rwa [map_mul, coeff_single_mul, map_add (rename f), rename_X, rename_X, map_add constantCoeff,
    constantCoeff_X, constantCoeff_X, add_zero, zero_mul, zero_add, coeff_add, coeff_X,
    coeff_X, if_pos rfl, if_neg (fun e => hab (Finsupp.single_left_inj one_ne_zero |>.1 e).symm),
    add_zero, one_mul, constantCoeff_rename] at h

/-- **An edge element with a backward partner is standard** up to higher terms. -/
theorem isEdgeStandard_of_mul [DecidableEq A] (hms : MergeOrSplit f g p q)
    {z w ρ : MvPolynomial Pt (ZMod 2)}
    (hρs : rename f ρ = X (f p) + X (f q)) (hρt : rename g ρ = X (g p) + X (g q))
    (hs : rename f (ρ - z * w) ∈ squareIdeal (ZMod 2) A)
    (ht : rename g (ρ - z * w) ∈ squareIdeal (ZMod 2) B)
    (hzwd : ∀ r : MvPolynomial Pt (ZMod 2), rename f r ∈ squareIdeal (ZMod 2) A →
      rename g (r * z) ∈ squareIdeal (ZMod 2) B)
    (hwwd : ∀ r : MvPolynomial Pt (ZMod 2), rename g r ∈ squareIdeal (ZMod 2) B →
      rename f (r * w) ∈ squareIdeal (ZMod 2) A) :
    IsEdgeStandard f g p q z := by
  classical
  have hbit : ∀ x y : ZMod 2, x * y = 1 → x = 1 ∧ y = 1 := by decide
  have hdegA : ∀ b x : A, (Finsupp.single b 1 : A →₀ ℕ) x ≤ 1 := fun b x => by
    rw [Finsupp.single_apply]; split_ifs <;> omega
  have hdegB : ∀ b x : B, (Finsupp.single b 1 : B →₀ ℕ) x ≤ 1 := fun b x => by
    rw [Finsupp.single_apply]; split_ifs <;> omega
  intro m hm
  by_cases he : f p = f q
  · have hne : g p ≠ g q := (hms.split he).1
    rw [if_pos he] at hm
    rw [edgeFactor, if_pos he, map_add, rename_X, rename_X]
    have hz0 : constantCoeff z = 0 := constantCoeff_eq_zero_of_mul hne he hzwd
    -- the linear coefficients of `z * w = ρ` after the edge
    have key : ∀ b, coeff (Finsupp.single b 1) (X (g p) + X (g q) : MvPolynomial B (ZMod 2)) =
        coeff (Finsupp.single b 1) (rename g z) * constantCoeff w := fun b => by
      have h := coeff_eq_zero_of_mem_squareIdeal ht (m := Finsupp.single b 1) (hdegB b)
      rwa [map_sub, map_mul, coeff_sub, coeff_single_mul, constantCoeff_rename, hz0, zero_mul,
        zero_add, constantCoeff_rename, sub_eq_zero, hρt] at h
    have hw : constantCoeff w = 1 := by
      have h := key (g p)
      rw [coeff_add, coeff_X, coeff_X, if_pos rfl,
        if_neg (fun e => hne (Finsupp.single_left_inj one_ne_zero |>.1 e).symm), add_zero] at h
      exact (hbit _ _ h.symm).2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with h0 | h1
    · obtain rfl : m = 0 := (Finsupp.degree_eq_zero_iff m).1 h0
      rw [← constantCoeff_eq, constantCoeff_rename, hz0]
      simp
    · obtain ⟨b, rfl⟩ : ∃ b, m = Finsupp.single b 1 := by
        obtain ⟨b, hb⟩ : m.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h => by
          simp [h] at h1
        obtain ⟨r, rfl⟩ := le_iff_exists_add.1 (Finsupp.single_le_iff.2
          (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hb)))
        rw [map_add, Finsupp.degree_single] at h1
        rw [(Finsupp.degree_eq_zero_iff r).1 (by omega), add_zero]
        exact ⟨b, rfl⟩
      rw [key b, hw, mul_one]
  · have hgpq : g p = g q := ((hms.merge he).coarse_eq_iff q).2 (Or.inr rfl) |>.symm
    rw [if_neg he, Nat.le_zero, Finsupp.degree_eq_zero_iff] at hm
    subst hm
    rw [edgeFactor, if_neg he, map_one, ← constantCoeff_eq, constantCoeff_rename, map_one]
    have hw0 : constantCoeff w = 0 := constantCoeff_eq_zero_of_mul he hgpq hwwd
    have h := coeff_eq_zero_of_mem_squareIdeal hs (m := Finsupp.single (f p) 1) (hdegA _)
    rw [map_sub, map_mul, coeff_sub, coeff_single_mul, constantCoeff_rename, constantCoeff_rename,
      hw0, mul_zero, add_zero, hρs, coeff_add, coeff_X, coeff_X, if_pos rfl,
      if_neg (fun e => he (Finsupp.single_left_inj one_ne_zero |>.1 e).symm), add_zero,
      sub_eq_zero] at h
    exact (hbit _ _ h.symm).1

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype Pt]

/-- **The matrix entries of a standard edge element** on square-free monomials: Khovanov's in the
degree of the edge and zero below it. -/
theorem IsEdgeStandard.coeff_monomial_mul {z : MvPolynomial Pt (ZMod 2)}
    (hz : IsEdgeStandard f g p q z) (hms : MergeOrSplit f g p q) (hg : Function.Surjective g)
    {e : A → Pt} (he : ∀ a, f (e a) = a) (hep : f p = f q → e (f p) = p) (ℓ : A → Bool)
    (ℓ' : B → Bool) :
    ((∑ b, (ℓ' b).toNat) < (∑ a, (ℓ a).toNat) + (if f p = f q then 1 else 0) →
      coeff (labelExp ℓ') (rename g ((∏ a, X (e a) ^ (ℓ a).toNat) * z)) = 0) ∧
    ((∑ b, (ℓ' b).toNat) = (∑ a, (ℓ a).toNat) + (if f p = f q then 1 else 0) →
      coeff (labelExp ℓ') (rename g ((∏ a, X (e a) ^ (ℓ a).toNat) * z)) =
        (edgeCoeff f g p q CubeCommutes.mulCoeff CubeCommutes.comulCoeff ℓ ℓ' : ZMod 2)) := by
  classical
  set μ : B →₀ ℕ := ∑ a, Finsupp.single (g (e a)) (ℓ a).toNat with hμ
  have hmon : rename g (∏ a, X (e a) ^ (ℓ a).toNat) =
      (monomial μ 1 : MvPolynomial B (ZMod 2)) := by
    rw [map_prod, hμ, monomial_sum_one]
    exact Finset.prod_congr rfl fun a _ => by rw [map_pow, rename_X, X_pow_eq_monomial]
  have hμd : μ.degree = ∑ a, (ℓ a).toNat := by simp [hμ, map_sum, Finsupp.degree_single]
  have hℓ'd : (labelExp ℓ').degree = ∑ b, (ℓ' b).toNat := by simp [Finsupp.degree_eq_sum]
  -- only the terms of `z` of the missing degree contribute
  have key : ∀ Z : MvPolynomial B (ZMod 2), coeff (labelExp ℓ') (monomial μ 1 * Z) =
      if μ ≤ labelExp ℓ' then coeff (labelExp ℓ' - μ) Z else 0 := fun Z => by
    rw [coeff_monomial_mul', one_mul]
  have hdiff : μ ≤ labelExp ℓ' →
      (labelExp ℓ' - μ).degree + (∑ a, (ℓ a).toNat) = ∑ b, (ℓ' b).toNat := fun h => by
    rw [← hμd, ← hℓ'd, ← map_add, tsub_add_cancel_of_le h]
  have hkh := Dowlin.coeff_rename_prod_mul_edgeFactor (K := ZMod 2) hms hg he hep ℓ ℓ'
  rw [map_mul, hmon, key] at hkh
  rw [map_mul, hmon, key]
  constructor
  · intro hlt
    split_ifs with h
    · have h' := hdiff h
      rw [hz _ (by omega)]
      unfold edgeFactor
      split_ifs with hpq
      · rw [if_pos hpq] at hlt
        have h0 : labelExp ℓ' - μ = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
        rw [h0, ← constantCoeff_eq, constantCoeff_rename]
        simp
      · rw [if_neg hpq] at hlt; omega
    · rfl
  · intro heq
    rw [← hkh]
    split_ifs with h
    · exact hz _ (by have := hdiff h; omega)
    · rfl

end Element

open Diagram Function

variable {D : PD}

/-- The signs of the cube disappear over two elements, so an incidence along one edge is its
coefficient. -/
theorem incidence_update_cast (s : D.State) (c : D.Crossing) (hc : s c = false)
    (ℓ : D.Circle s → Bool) (ℓ' : D.Circle (update s c true) → Bool) :
    (incidence D ⟨s, ℓ⟩ ⟨update s c true, ℓ'⟩ : ZMod 2) =
      (edgeCoeff (D.circleOf s) (D.circleOf (update s c true)) (D.edgeOf (c, 0)) (D.edgeOf (c, 2))
        CubeCommutes.mulCoeff CubeCommutes.comulCoeff ℓ ℓ' : ℤ) := by
  classical
  simp only [incidence_eq_planarCube D.isPlanar, PlanarCube.incidence, cubeIncidence_eq,
    Int.cast_sum]
  rw [Fintype.sum_eq_single c]
  · rw [Int.cast_mul, CubeCommutes.edgeSign, Int.cast_pow,
      show ((-1 : ℤ) : ZMod 2) = 1 by decide, one_pow,
      one_mul, CubeCommutes.edgeEntry, if_pos ⟨hc, rfl⟩]
    rfl
  · intro d hd
    rw [CubeCommutes.edgeEntry, if_neg, mul_zero, Int.cast_zero]
    rintro ⟨hsd, h⟩
    have := congrFun (show update s c true = update s d true from h) d
    rw [update_self, update_of_ne hd] at this
    exact Bool.false_ne_true (hsd.symm.trans this)

/-- States that are not comparable have no incidence. -/
theorem incidence_eq_zero {x y : EnhancedState D} (h : ¬ x.state ≤ y.state) :
    incidence D x y = 0 := by
  classical
  rw [incidence_eq_planarCube D.isPlanar, PlanarCube.incidence, cubeIncidence_eq]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [CubeCommutes.edgeEntry, if_neg, mul_zero]
  rintro ⟨hxc, hy⟩
  refine h fun d hd => ?_
  rcases eq_or_ne d c with rfl | hne
  · exact (congrFun hy d).trans (update_self ..)
  · exact (congrFun hy d).trans ((update_of_ne hne ..).trans hd)

end FarTopology.KH
