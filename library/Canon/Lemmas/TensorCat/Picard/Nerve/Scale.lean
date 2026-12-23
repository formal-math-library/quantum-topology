/-
Multiplying the associativity isomorphism of a 3-simplex of the nerve of a 2-group by a unit.
-/
import Canon.Lemmas.TensorCat.Picard.Nerve.SphereTwist

/-!
# Scaling 3-simplices

* `TensorCat.BimodClass.Simplex.scale`: a 3-simplex of the nerve of a 2-group with its associativity
  isomorphism multiplied by a unit.
* `TensorCat.BimodClass.Simplex.existsUnique_scale`: two 3-simplices with the same boundary differ
  by exactly one unit.
-/

noncomputable section

namespace TensorCat.BimodClass

open CategoryTheory CategoryTheory.Limits MonoidalCategory FinBimodCat

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- An associativity isomorphism determines the unit that multiplies it. -/
theorem AssocIso.smul_injective [Simple (𝟙_ C.carrier)] {M₁ M₂ M₃ M₁₂ M₂₃ X : FinBimodCat k C C}
    {cP : Composite M₁ M₂ M₁₂} {cX : Composite M₁₂ M₃ X} {cQ : Composite M₂ M₃ M₂₃}
    {cY : Composite M₁ M₂₃ X} (hX : X.IsInvertible) (e : AssocIso cP cX cQ cY) :
    Function.Injective e.smul := fun r r' h => by
  obtain ⟨p, hp⟩ := hX.exists_not_isZero
  obtain ⟨q, y, π, hπ⟩ := cX.exists_epi_pure p
  obtain ⟨m, n, π', hπ'⟩ := cP.exists_epi_pure q
  have := cX.epi_map_app π' y
  have hne : ¬ IsZero ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj y) :=
    fun h => hp (IsZero.of_epi ((cX.functor.functor.map π').app y ≫ π) h)
  refine Units.ext (smul_iso_hom_injective hne (e.iso m n y) ?_)
  have := congrArg (fun a : AssocIso cP cX cQ cY => (a.iso m n y).hom) h
  simpa using this

namespace Simplex

variable {S : BimodClass.{w, w, w + 1, t} k C}

/-- A 3-simplex with its associativity isomorphism multiplied by `z`. -/
def scale (x : S.Simplex (Fin 4)) (z : kˣ) : S.Simplex (Fin 4) where
  __ := x
  tetrahedron {i j l m} p q r :=
    (x.tetrahedron p q r).smul (if i < j ∧ j < l ∧ l < m then z else 1)
  pentagon p q r s a b c d := by
    simp only [AssocIso.smul_iso_hom, Composite.map_smul_left, Composite.map_smul_right,
      Linear.comp_smul, Linear.smul_comp, smul_smul, x.pentagon p q r s a b c d]
    have h := congrArg Units.val (topUnit_cocycle z p q r s)
    simp only [topUnit, Units.val_mul] at h
    exact congrArg (· • _) (by linear_combination h)

/-- Four vertices of a 3-simplex in increasing order, not all different, lie in a face. -/
theorem exists_lifts_four {i j l m : Fin 4} (h : ¬ (i < j ∧ j < l ∧ l < m)) (p : i ≤ j) (q : j ≤ l)
    (r : l ≤ m) :
    ∃ (u : Fin 4) (i' j' l' m' : Fin 3), u.succAbove i' = i ∧ u.succAbove j' = j ∧
      u.succAbove l' = l ∧ u.succAbove m' = m := by
  obtain ⟨u, hu⟩ : ∃ u, u ∉ ({i, j, l, m} : Finset (Fin 4)) := by
    revert i j l m
    decide
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  obtain ⟨i', hi⟩ := Fin.exists_succAbove_eq (Ne.symm hu.1)
  obtain ⟨j', hj⟩ := Fin.exists_succAbove_eq (Ne.symm hu.2.1)
  obtain ⟨l', hl⟩ := Fin.exists_succAbove_eq (Ne.symm hu.2.2.1)
  obtain ⟨m', hm⟩ := Fin.exists_succAbove_eq (Ne.symm hu.2.2.2)
  exact ⟨u, i', j', l', m', hi, hj, hl, hm⟩

variable [IsAlgClosed k] [Simple (𝟙_ C.carrier)]

/-- **A 3-simplex is determined by its boundary up to the unit that multiplies its associativity
isomorphism.** -/
theorem existsUnique_scale {x y : S.Simplex (Fin 4)} (h : ∀ i, x.face i = y.face i) :
    ∃! z, x.scale z = y := by
  have he : ∀ i j p, x.edge i j p = y.edge i j p := fun i j p => by
    obtain ⟨u, i', j', -, -, rfl, rfl, -, -⟩ := exists_lifts_four (i := i) (j := j) (l := j)
      (m := j) (by omega) p le_rfl le_rfl
    exact edge_congr (h u) (Fin.succAbove_le_succAbove_iff.1 p)
  have ht : ∀ {i j l : Fin 4} (p : i ≤ j) (q : j ≤ l), HEq (x.triangle p q) (y.triangle p q) :=
    fun {i j l} p q => by
      obtain ⟨u, i', j', l', -, rfl, rfl, rfl, -⟩ := exists_lifts_four (i := i) (j := j) (l := l)
        (m := l) (by omega) p q le_rfl
      exact heq_triangle (h u) (Fin.succAbove_le_succAbove_iff.1 p)
        (Fin.succAbove_le_succAbove_iff.1 q)
  have ha : ∀ {i j l m : Fin 4} (_ : ¬ (i < j ∧ j < l ∧ l < m)) (p : i ≤ j) (q : j ≤ l) (r : l ≤ m),
      HEq (x.tetrahedron p q r) (y.tetrahedron p q r) := fun {i j l m} hn p q r => by
    obtain ⟨u, i', j', l', m', rfl, rfl, rfl, rfl⟩ := exists_lifts_four hn p q r
    exact heq_tetrahedron (h u) (Fin.succAbove_le_succAbove_iff.1 p)
      (Fin.succAbove_le_succAbove_iff.1 q) (Fin.succAbove_le_succAbove_iff.1 r)
  clear h
  obtain ⟨e, t, hc, a, hu, hp⟩ := x
  obtain ⟨e', t', hc', a', hu', hp'⟩ := y
  obtain rfl : e = e' := funext fun i => funext fun j => funext fun p => he i j p
  obtain rfl : @t = @t' := by
    funext i j l p q
    exact eq_of_heq (ht p q)
  have p₁ : (0 : Fin 4) ≤ 1 := by decide
  have p₂ : (1 : Fin 4) ≤ 2 := by decide
  have p₃ : (2 : Fin 4) ≤ 3 := by decide
  obtain ⟨z, hz⟩ := AssocIso.exists_eq_smul (S.isInvertible _) (a p₁ p₂ p₃) (a' p₁ p₂ p₃)
  refine ⟨z, ext_of_data (fun _ _ _ => rfl) (fun _ _ => HEq.rfl)
    fun {i j l m} p q r => heq_of_eq ?_, fun z' hz' => ?_⟩
  · by_cases h : i < j ∧ j < l ∧ l < m
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ l = 2 ∧ m = 3 := by omega
      refine AssocIso.ext_of_hom fun u v w => ?_
      exact (hz u v w).symm
    · refine (AssocIso.ext_of_hom fun u v w => ?_).trans (eq_of_heq (ha h p q r))
      change ((if i < j ∧ j < l ∧ l < m then z else 1 : kˣ) : k) • ((a p q r).iso u v w).hom = _
      rw [if_neg h, Units.val_one, one_smul]
  · refine AssocIso.smul_injective (S.isInvertible _) (a p₁ p₂ p₃) ?_
    have h := eq_of_heq (heq_tetrahedron hz' p₁ p₂ p₃)
    refine Eq.trans h (AssocIso.ext_of_hom fun u v w => ?_)
    exact hz u v w

end Simplex

end TensorCat.BimodClass

end
