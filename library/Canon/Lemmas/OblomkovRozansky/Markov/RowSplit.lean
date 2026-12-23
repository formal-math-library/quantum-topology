/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.ScalarForms
import Canon.Lemmas.OblomkovRozansky.Markov.InflatePush
import Canon.Lemmas.OblomkovRozansky.Markov.ProjectionModule
import Canon.Lemmas.OblomkovRozansky.Markov.RowWeights

/-!
# Cochains on the row space in coordinates

For a factorisation on the row space and a basis of its carrier, a cochain is a finitely supported
family, over a set of roots off the first row and a basis vector, of polynomials in the free
entries, one for each set of roots of the first row.  If the representation is trivial on the roots
of the first row, their part of the total operator is the differential of the translations there.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.regularPolynomials`: regular maps as families of polynomials.
* `OblomkovRozansky.Markov.rowSplit`: cochains in coordinates.

## Main results

* `OblomkovRozansky.Markov.rowSplit_d₀`, `OblomkovRozansky.Markov.rowSplit_smul`,
  `OblomkovRozansky.Markov.rowSplit_π`, `OblomkovRozansky.Markov.rowSplit_degree`: the fields of a
  model.
-/

noncomputable section

open Finset MatrixFactorization MatrixFactorization.BorelSpace MvPolynomial
open LocalizedCech LocalizedCech.WeightedModule

namespace OblomkovRozansky.Markov

variable {n : ℕ}

/-! ### The roots -/

theorem rowRoot_injective : Function.Injective (rowRoot (n := n)) := fun _ _ h =>
  Fin.succ_injective _ (congrArg Root.col h)

/-- A root of the first row, as an embedding. -/
abbrev rowRootEmbedding : Fin (n + 1) ↪ Root (n + 2) 1 :=
  ⟨rowRoot, rowRoot_injective⟩

theorem succ_ne_rowRoot (a : Root (n + 1) 1) (j : Fin (n + 1)) : a.succ ≠ rowRoot j := fun h =>
  Fin.succ_ne_zero a.row (congrArg Root.row h)

theorem rowRoots_eq : rowRoots n = univ.map (rowRootEmbedding (n := n)) := by
  ext a
  simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
  refine ⟨exists_rowRoot_eq, ?_⟩
  rintro ⟨j, rfl⟩
  rfl

/-- The set of roots with the given parts off and in the first row. -/
def joinRoots (A : Finset (Root (n + 1) 1)) (R : Finset (Fin (n + 1))) :
    Finset (Root (n + 2) 1) :=
  A.map Root.succEmb ∪ R.map rowRootEmbedding

/-- The roots of the first row in a set. -/
def rowPart (T : Finset (Root (n + 2) 1)) : Finset (Fin (n + 1)) :=
  univ.filter fun j => rowRoot j ∈ T

/-- The other roots in a set. -/
def lowerPart (T : Finset (Root (n + 2) 1)) : Finset (Root (n + 1) 1) :=
  univ.filter fun a => a.succ ∈ T

theorem succ_mem_joinRoots {A : Finset (Root (n + 1) 1)} {R : Finset (Fin (n + 1))}
    {a : Root (n + 1) 1} : a.succ ∈ joinRoots A R ↔ a ∈ A := by
  simp only [joinRoots, mem_union, mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun h => h.elim (fun ⟨b, hb, e⟩ => Root.succ_injective e ▸ hb)
    fun ⟨j, _, e⟩ => absurd e.symm (succ_ne_rowRoot a j), fun h => Or.inl ⟨a, h, rfl⟩⟩

theorem rowRoot_mem_joinRoots {A : Finset (Root (n + 1) 1)} {R : Finset (Fin (n + 1))}
    {j : Fin (n + 1)} : rowRoot j ∈ joinRoots A R ↔ j ∈ R := by
  simp only [joinRoots, mem_union, mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun h => h.elim (fun ⟨b, _, e⟩ => absurd e (succ_ne_rowRoot b j))
    fun ⟨i, hi, e⟩ => rowRoot_injective e ▸ hi, fun h => Or.inr ⟨j, h, rfl⟩⟩

theorem lowerPart_joinRoots (A : Finset (Root (n + 1) 1)) (R : Finset (Fin (n + 1))) :
    lowerPart (joinRoots A R) = A := by
  ext a
  simp [lowerPart, succ_mem_joinRoots]

theorem rowPart_joinRoots (A : Finset (Root (n + 1) 1)) (R : Finset (Fin (n + 1))) :
    rowPart (joinRoots A R) = R := by
  ext j
  simp [rowPart, rowRoot_mem_joinRoots]

theorem joinRoots_parts (T : Finset (Root (n + 2) 1)) :
    joinRoots (lowerPart T) (rowPart T) = T := by
  ext r
  by_cases hr : r.row = 0
  · obtain ⟨j, rfl⟩ := exists_rowRoot_eq hr
    simp [rowPart, rowRoot_mem_joinRoots]
  · obtain ⟨a, rfl⟩ := Root.exists_succ_eq hr
    simp [lowerPart, succ_mem_joinRoots]

theorem joinRoots_erase (A : Finset (Root (n + 1) 1)) (R : Finset (Fin (n + 1)))
    (j : Fin (n + 1)) : (joinRoots A R).erase (rowRoot j) = joinRoots A (R.erase j) := by
  rw [joinRoots, joinRoots, Finset.erase_union_distrib, Finset.map_erase,
    Finset.erase_eq_of_notMem fun h => ?_]
  · rfl
  · obtain ⟨a, -, e⟩ := Finset.mem_map.1 h
    exact succ_ne_rowRoot a j e

theorem card_joinRoots_inter (A : Finset (Root (n + 1) 1)) (R : Finset (Fin (n + 1))) :
    (joinRoots A R ∩ rowRoots n).card = R.card := by
  rw [← Finset.card_map rowRootEmbedding (s := R)]
  congr 1
  ext r
  simp only [rowRoots, mem_inter, mem_filter, mem_univ, true_and, mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨h, hr⟩
    obtain ⟨j, rfl⟩ := exists_rowRoot_eq hr
    exact ⟨j, rowRoot_mem_joinRoots.1 h, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨rowRoot_mem_joinRoots.2 hj, rfl⟩

theorem rowRoot_lt_iff {i j : Fin (n + 1)} : rowRoot i < rowRoot j ↔ i < j := by
  change (rowRoot i).toLexTriple < (rowRoot j).toLexTriple ↔ _
  simp [Root.toLexTriple, rowRoot, Prod.Lex.toLex_lt_toLex]

theorem rowRoot_lt_succ (a : Root (n + 1) 1) (j : Fin (n + 1)) : rowRoot j < a.succ := by
  change (rowRoot j).toLexTriple < a.succ.toLexTriple
  simp [Root.toLexTriple, Prod.Lex.toLex_lt_toLex, rowRoot, Root.succ, Subsingleton.elim a.copy 0,
    Fin.succ_pos]

/-- The sign of a root of the first row before a set. -/
theorem shuffle_rowRoot (A : Finset (Root (n + 1) 1)) (R : Finset (Fin (n + 1)))
    (j : Fin (n + 1)) :
    Forms.shuffle {rowRoot j} (joinRoots A (R.erase j)) = (-1) ^ (R.filter (· < j)).card := by
  rw [Forms.shuffle]
  congr 1
  rw [← Finset.card_map (rowRootEmbedding (n := n)) (s := R.filter (· < j))]
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · rintro ⟨p, q⟩ hp
    simp only [mem_filter, mem_product, mem_singleton] at hp
    obtain ⟨⟨rfl, hq⟩, hlt⟩ := hp
    rcases Finset.mem_union.1 hq with h | h
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 h
      exact absurd hlt (rowRoot_lt_succ a j).asymm
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 h
      exact Finset.mem_map_of_mem _ (mem_filter.2 ⟨Finset.mem_of_mem_erase hi,
        rowRoot_lt_iff.1 hlt⟩)
  · rintro ⟨p, q⟩ hp ⟨p', q'⟩ hp' h
    simp only [mem_filter, mem_product, mem_singleton] at hp hp'
    exact Prod.ext (hp.1.1.trans hp'.1.1.symm) h
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hq
    rw [mem_filter] at hi
    exact ⟨(rowRoot j, rowRoot i), mem_filter.2 ⟨mem_product.2 ⟨mem_singleton_self _,
      rowRoot_mem_joinRoots.2 (mem_erase.2 ⟨hi.2.ne, hi.1⟩)⟩, rowRoot_lt_iff.2 hi.2⟩, rfl⟩

/-! ### Regular maps -/

section RegularMaps

variable {W : Type} [AddCommGroup W] [Module ℂ W] {κ₀ : Type} (b : Module.Basis κ₀ ℂ W)

set_option synthInstance.maxHeartbeats 80000 in
-- the instances of a tensor product with a subalgebra of functions are slow to find
open TensorProduct in
/-- Regular maps on the row space as families of polynomials in the free entries. -/
def regularPolynomials : regularMaps (rowRing n) W ≃+
    (κ₀ →₀ MvPolynomial (RowIndex n) (restrictedRing (n + 1))) :=
  letI := Classical.decEq κ₀
  ((regularMapsEquiv (rowRing n) W).symm.toAddEquiv.trans
    (TensorProduct.equivFinsuppOfBasisRight b).toAddEquiv).trans
    (Finsupp.mapRange.addEquiv (rowRingEquiv n).symm.toAddEquiv)

set_option synthInstance.maxHeartbeats 80000 in
-- the instances of a tensor product with a subalgebra of functions are slow to find
open TensorProduct in
theorem rowPolynomial_regularPolynomials (f : regularMaps (rowRing n) W) (i : κ₀)
    (z : RowPoint n) :
    (rowPolynomial n (regularPolynomials b f i)).1 z = b.coord i (f.1 z) := by
  classical
  obtain ⟨x, rfl⟩ := (regularMapsEquiv (rowRing n) W).surjective f
  rw [coe_regularMapsEquiv, ← coord_tensorToMaps b x i z]
  simp [regularPolynomials, ← rowRingEquiv_apply]

theorem regularPolynomials_eq {f : regularMaps (rowRing n) W} {i : κ₀}
    {p : MvPolynomial (RowIndex n) (restrictedRing (n + 1))}
    (h : ∀ z, (rowPolynomial n p).1 z = b.coord i (f.1 z)) : regularPolynomials b f i = p :=
  rowPolynomial_injective (Subtype.ext (funext fun z =>
    (rowPolynomial_regularPolynomials b f i z).trans (h z).symm))

/-- A regular map is the combination of its polynomials. -/
theorem eq_sum_regularPolynomials (f : regularMaps (rowRing n) W) :
    f.1 = ∑ i ∈ (regularPolynomials b f).support,
      fun z => (rowPolynomial n (regularPolynomials b f i)).1 z • b i := by
  funext z
  rw [Finset.sum_apply]
  conv_lhs => rw [← b.linearCombination_repr (f.1 z), Finsupp.linearCombination_apply,
    Finsupp.sum]
  simp only [rowPolynomial_regularPolynomials]
  classical
  refine Finset.sum_subset_zero_on_sdiff (fun i hi => ?_) (fun i hi => ?_) fun i _ => rfl
  · rw [Finsupp.mem_support_iff] at hi ⊢
    intro h
    refine hi ?_
    show b.coord i (f.1 z) = 0
    rw [← rowPolynomial_regularPolynomials, h, map_zero]
    rfl
  · have h : b.repr (f.1 z) i = 0 := by simpa using (Finset.mem_sdiff.1 hi).2
    show b.coord i (f.1 z) • b i = 0
    rw [Module.Basis.coord_apply, h, zero_smul]

theorem regularPolynomials_potentialMul {q : MvPolynomial (RowIndex n) (restrictedRing (n + 1))}
    {f g : regularMaps (rowRing n) W} (h : ∀ z, g.1 z = (rowPolynomial n q).1 z • f.1 z) (i : κ₀) :
    regularPolynomials b g i = q * regularPolynomials b f i :=
  regularPolynomials_eq b fun z => by
    rw [map_mul, Subalgebra.coe_mul, Pi.mul_apply, rowPolynomial_regularPolynomials, h, map_smul,
      smul_eq_mul]

variable {ρ : Representation ℂ (EquivGroup Unit (n + 2) 1) W}

/-- A root of the first row is minus the derivation along its translation. -/
theorem regularPolynomials_lie (hρ : IsRationalRep unitFunctions ρ) (j : Fin (n + 1))
    (hj : ∀ t, ρ (rootSubgroup (rowRoot j) t) = 1) (f : regularMaps (rowRing n) W) (i : κ₀) :
    regularPolynomials b ⟨(rowSpace n).lie ρ (rowRoot j) f.1,
        lie_mem_regularMaps (S := rowSpace n) hρ (rowRoot j) f.2⟩ i =
      -mkDerivation _ (fun o => C (σ := RowIndex n) (translationVector j o))
        (regularPolynomials b f i) := by
  refine regularPolynomials_eq b fun z => ?_
  show _ = b.coord i ((rowSpace n).lie ρ (rowRoot j) f.1 z)
  rw [eq_sum_regularPolynomials b f,
    BorelSpace.lie_sum hρ (rowRoot j) _ _ fun k _ =>
      smul_vec_mem_regularMaps (Subtype.coe_prop _) _,
    Finset.sum_apply, map_sum]
  classical
  simp only [lie_rowPolynomial_smul hρ j hj, map_smul, Module.Basis.coord_apply,
    Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', map_neg, Subalgebra.coe_neg, Pi.neg_apply]
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h]
    simp

theorem mem_fixedCochains_of_unit {m : Finset (Root (n + 2) 1) → RowPoint n → W}
    (hm : m ∈ (rowSpace n).cochains W) : m ∈ (rowSpace n).fixedCochains ρ :=
  ⟨hm, fun g => funext fun T => by
    show (monomialWeight Unit T ((g, 1, 1) : StrongGroup Unit (n + 2) 1) : ℂ) •
      (rowSpace n).mapRep ρ (strongIncl Unit (n + 2) 1 (g, 1, 1)) (m T) = m T
    rw [show ((g, 1, 1) : StrongGroup Unit (n + 2) 1) = 1 from rfl, map_one, map_one, map_one,
      Units.val_one, one_smul]
    rfl⟩

end RegularMaps

/-! ### Signs -/

private theorem neg_one_pow_mul_cancel {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    (-1) ^ k * ((-1) ^ k * x) = x := by
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

private theorem mkDerivation_neg_one_pow_mul {σ R : Type*} [CommRing R]
    (v : σ → MvPolynomial σ R) (k : ℕ) (p : MvPolynomial σ R) :
    mkDerivation R v ((-1) ^ k * p) = (-1) ^ k * mkDerivation R v p := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, mul_assoc, neg_one_mul, map_neg, ih, neg_one_mul]

/-! ### Cochains -/

variable {κ₀ : Type} {F : RowPoint n → ℂ} {P : MixedFactorization (rowSpace n) F}
  (φ : (rowSpace n).CoverFamily (JointIndex n)) (b : Module.Basis κ₀ ℂ P.carrier)

/-- The labels: a set of roots off the first row and a basis vector. -/
abbrev RowLabel (n : ℕ) (κ₀ : Type) : Type :=
  Finset (Root (n + 1) 1) × κ₀

/-- The coefficient of a set of roots of a cochain. -/
def cochainEntry (m : (rowSpace n).fixedCochains P.rep) (T : Finset (Root (n + 2) 1)) :
    regularMaps (rowRing n) P.carrier :=
  ⟨m.1 T, m.2.1 T⟩

/-- The coordinates of a cochain, as functions. -/
def splitFun (m : (rowSpace n).fixedCochains P.rep) (c : RowLabel n κ₀) (R : Finset (Fin (n + 1))) :
    MvPolynomial (RowIndex n) (restrictedRing (n + 1)) :=
  (-1) ^ R.card * regularPolynomials b (cochainEntry m (joinRoots c.1 R)) c.2

theorem finite_splitFun (m : (rowSpace n).fixedCochains P.rep) :
    (Function.support (splitFun b m)).Finite := by
  classical
  refine ((univ ×ˢ univ.biUnion fun T =>
    (regularPolynomials b (cochainEntry m T)).support).finite_toSet).subset fun c hc => ?_
  obtain ⟨R, hR⟩ := Function.ne_iff.1 hc
  simp only [coe_product, Set.mem_prod, coe_univ, Set.mem_univ, true_and, mem_coe, mem_biUnion,
    mem_univ, Finsupp.mem_support_iff]
  exact ⟨joinRoots c.1 R, fun h => hR (by rw [splitFun, h, mul_zero]; rfl)⟩

/-- The coordinates of a cochain. -/
def splitHom : (rowSpace n).fixedCochains P.rep →+
    (RowLabel n κ₀ →₀ (Finset (Fin (n + 1)) →
      MvPolynomial (RowIndex n) (restrictedRing (n + 1)))) :=
  { toFun := fun m => Finsupp.ofSupportFinite (splitFun b m) (finite_splitFun b m)
    map_zero' := Finsupp.ext fun c => funext fun R => by
      show splitFun b 0 c R = 0
      have h : ∀ T, cochainEntry (0 : (rowSpace n).fixedCochains P.rep) T = 0 := fun _ => rfl
      simp only [splitFun, h, map_zero, Finsupp.zero_apply, mul_zero]
    map_add' := fun m m' => Finsupp.ext fun c => funext fun R => by
      show splitFun b (m + m') c R = splitFun b m c R + splitFun b m' c R
      have h : ∀ T, cochainEntry (m + m') T = cochainEntry m T + cochainEntry m' T := fun _ => rfl
      simp only [splitFun, h, map_add, Finsupp.add_apply, mul_add] }

theorem splitHom_apply (m : (rowSpace n).fixedCochains P.rep) (c : RowLabel n κ₀)
    (R : Finset (Fin (n + 1))) :
    splitHom b m c R =
      (-1) ^ R.card * regularPolynomials b (cochainEntry m (joinRoots c.1 R)) c.2 :=
  rfl

set_option synthInstance.maxHeartbeats 80000 in
-- the ring of polynomials over a subalgebra of functions is slow to find
theorem splitHom_bijective : Function.Bijective (splitHom b) := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun m hm => Subtype.ext (funext fun T => ?_)
    refine congrArg Subtype.val (show cochainEntry m T = 0 from
      (regularPolynomials b).injective (Finsupp.ext fun i => ?_))
    have h := congrFun (congrArg (fun v => v (lowerPart T, i)) hm) (rowPart T)
    rw [splitHom_apply, joinRoots_parts] at h
    rw [map_zero, Finsupp.zero_apply]
    exact (neg_one_pow_mul_cancel (R := MvPolynomial (RowIndex n) (restrictedRing (n + 1))) _
      _).symm.trans ((congrArg ((-1) ^ (rowPart T).card * ·) h).trans (mul_zero _))
  · intro v
    set m : Finset (Root (n + 2) 1) → RowPoint n → P.carrier := fun T =>
      ((regularPolynomials b).symm (Finsupp.onFinset (v.support.image Prod.snd)
        (fun i => (-1) ^ (rowPart T).card * v (lowerPart T, i) (rowPart T)) fun i hi =>
          mem_image.2 ⟨(lowerPart T, i), Finsupp.mem_support_iff.2 fun h0 => hi (by
            rw [h0, Pi.zero_apply, mul_zero]), rfl⟩)).1
    refine ⟨⟨m, mem_fixedCochains_of_unit fun T => Subtype.coe_prop _⟩,
      Finsupp.ext fun c => funext fun R => ?_⟩
    rw [splitHom_apply]
    simp only [cochainEntry, m, Subtype.coe_eta, AddEquiv.apply_symm_apply,
      Finsupp.onFinset_apply, lowerPart_joinRoots, rowPart_joinRoots]
    exact neg_one_pow_mul_cancel (R := MvPolynomial (RowIndex n) (restrictedRing (n + 1))) _ _

/-- **Cochains in coordinates.** -/
def rowSplit : (P.cechModule φ).carrier ≃+
    (RowLabel n κ₀ →₀ (Finset (Fin (n + 1)) →
      MvPolynomial (RowIndex n) (restrictedRing (n + 1)))) :=
  AddEquiv.ofBijective (splitHom b) (splitHom_bijective b)

theorem rowSplit_apply (m : (P.cechModule φ).carrier) (c : RowLabel n κ₀)
    (R : Finset (Fin (n + 1))) :
    rowSplit φ b m c R =
      (-1) ^ R.card * regularPolynomials b (cochainEntry m (joinRoots c.1 R)) c.2 :=
  rfl

/-- The value of an element of a polynomial ring over the two covers. -/
theorem rowPolynomial_jointPolynomial (hφ : ∀ i, (φ.fn i).1 = (jointFn n i).1)
    (q : MvPolynomial (JointIndex n) ℂ) :
    (rowPolynomial n (jointPolynomial n q)).1 = (φ.eval q).1 := by
  rw [show rowPolynomial n (jointPolynomial n q) = aeval (jointFn n) q from
    (rowRingEquiv n).apply_symm_apply _]
  induction q using MvPolynomial.induction_on with
  | C c => simp [CoverFamily.eval]
  | add p q hp hq =>
    rw [map_add, map_add, Subalgebra.coe_add, hp, hq]
    rfl
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, Subalgebra.coe_mul, hp]
    simp [CoverFamily.eval, hφ]

theorem rowSplit_smul (hφ : ∀ i, (φ.fn i).1 = (jointFn n i).1)
    (q : MvPolynomial (JointIndex n) ℂ) (m : (P.cechModule φ).carrier) (c : RowLabel n κ₀)
    (R : Finset (Fin (n + 1))) :
    rowSplit φ b (q • m) c R = jointPolynomial n q * rowSplit φ b m c R := by
  rw [rowSplit_apply, rowSplit_apply, mul_left_comm]
  congr 1
  refine regularPolynomials_potentialMul b (fun z => ?_) c.2
  rw [rowPolynomial_jointPolynomial φ hφ]
  rfl

variable (hdiff : ∀ U : Finset (Root (n + 2) 1), (∃ a ∈ U, a ∈ rowRoots n) → P.diff U = 0)

theorem rowSplit_π (q : ℤ) (m : (P.cechModule φ).carrier) (c : RowLabel n κ₀)
    (R : Finset (Fin (n + 1))) :
    rowSplit φ b
        ((P.rootLevels φ (rowRoots n) (isBracketGraded_firstRow (n + 1)) hdiff).π q m) c R =
      if (R.card : ℤ) = q then rowSplit φ b m c R else 0 := by
  rw [rowSplit_apply, rowSplit_apply]
  have h := P.rootLevels_π_apply φ (isBracketGraded_firstRow (n + 1)) hdiff q m
    (joinRoots c.1 R)
  rw [card_joinRoots_inter] at h
  split_ifs with hq
  · rw [if_pos hq] at h
    congr 3
    exact Subtype.ext h
  · rw [if_neg hq] at h
    rw [show cochainEntry ((P.rootLevels φ (rowRoots n) (isBracketGraded_firstRow (n + 1)) hdiff).π
        q m) (joinRoots c.1 R) = (0 : regularMaps (rowRing n) P.carrier) from Subtype.ext h,
      map_zero, Finsupp.zero_apply, mul_zero]

/-- **The leading part is the differential of the translations.** -/
theorem rowSplit_d₀ (hroot : ∀ j t, P.rep (rootSubgroup (rowRoot j) t) = 1)
    (m : (P.cechModule φ).carrier) (c : RowLabel n κ₀) (R : Finset (Fin (n + 1))) :
    rowSplit φ b
        ((P.rootLevels φ (rowRoots n) (isBracketGraded_firstRow (n + 1)) hdiff).d₀ m) c R =
      ∑ i ∈ R, (LocalizedCech.sign i R : MvPolynomial (RowIndex n) (restrictedRing (n + 1))) *
        mkDerivation _ (fun o => C (σ := RowIndex n) (translationVector i o))
          (rowSplit φ b m c (R.erase i)) := by
  set T := joinRoots c.1 R
  let g : Fin (n + 1) → regularMaps (rowRing n) P.carrier := fun i =>
    ⟨(rowSpace n).lie P.rep (rowRoot i) (cochainEntry m (joinRoots c.1 (R.erase i))).1,
      lie_mem_regularMaps (S := rowSpace n) P.rational _ (Subtype.coe_prop _)⟩
  have key : regularPolynomials b (cochainEntry
      ((P.rootLevels φ (rowRoots n) (isBracketGraded_firstRow (n + 1)) hdiff).d₀ m) T) c.2 =
      ∑ i ∈ R, (LocalizedCech.sign i R : MvPolynomial (RowIndex n) (restrictedRing (n + 1))) *
        regularPolynomials b (g i) c.2 := by
    refine regularPolynomials_eq b fun z => ?_
    rw [map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    show _ = b.coord c.2
      (((P.rootLevels φ (rowRoots n) (isBracketGraded_firstRow (n + 1)) hdiff).d₀ m).1 T z)
    rw [P.rootLevels_d₀_apply, Finset.sum_apply, Finset.sum_apply, map_sum, rowRoots_eq,
      Finset.sum_map, ← Finset.sum_subset (Finset.subset_univ R) fun i _ hi => ?_]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.Embedding.coeFn_mk, Forms.ext_apply, if_pos (rowRoot_mem_joinRoots.2 hi),
        joinRoots_erase, shuffle_rowRoot, map_smul, smul_eq_mul, map_mul, Subalgebra.coe_mul,
        Pi.mul_apply, rowPolynomial_regularPolynomials]
      congr 1
      simp [LocalizedCech.sign]
    · rw [Function.Embedding.coeFn_mk, Forms.ext_apply,
        if_neg fun h => hi (rowRoot_mem_joinRoots.1 h), map_zero]
  rw [rowSplit_apply, key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [regularPolynomials_lie b P.rational i (hroot i), rowSplit_apply,
    ← Finset.card_erase_add_one hi, pow_succ]
  rw [mkDerivation_neg_one_pow_mul]
  ring

/-- **The degree of a part without roots of the first row is read off the weight.** -/
theorem rowSplit_degree (hentry : ∀ t, P.rep (torusIncl Unit (n + 2) 1 (entryTorus n t)) = 1)
    (e : ScaledTorus (n + 2) 1 × ℤˣ →* ℂˣ) {m : (P.cechModule φ).carrier}
    (hm : m ∈ (P.cechModule φ).weightSpace e) (c : RowLabel n κ₀)
    (d : RowIndex n →₀ ℕ) (hd : coeff d (rowSplit φ b m c ∅) ≠ 0) (t : ℂˣ) :
    e (entryTorus n t, 1) = (t ^ d.sum fun _ j => j)⁻¹ := by
  set p := regularPolynomials b (cochainEntry m (joinRoots c.1 ∅)) c.2 with hp
  have hd' : coeff d p ≠ 0 := by
    rwa [rowSplit_apply, Finset.card_empty, pow_zero, one_mul] at hd
  set s := entryTorus n t
  set T := joinRoots c.1 (∅ : Finset (Fin (n + 1)))
  have hmono : monomialWeight Unit T ((1 : Unit), s) = 1 := by
    rw [monomialWeight, MonoidHom.finsetProd_apply]
    refine Finset.prod_eq_one fun a ha => ?_
    obtain ⟨a, -, rfl⟩ : ∃ a', a' ∈ c.1 ∧ Root.succ a' = a := by
      simpa [T, joinRoots] using ha
    simp [rootWeight, s, entryTorus, Root.succ, Fin.succ_ne_zero]
  have hact := ((P.cechModule φ).mem_weightSpace.1 hm) (s, 1)
  have hval : ∀ z, ((e (s, 1) : ℂˣ) : ℂ) * (rowPolynomial n p).1 z =
      (rowPolynomial n p).1 (torusIncl Unit (n + 2) 1 s⁻¹ • z) := fun z => by
    rw [hp, rowPolynomial_regularPolynomials, rowPolynomial_regularPolynomials]
    show _ = b.coord c.2 (m.1 T _)
    have h := (congrFun (congrFun (P.fixedAction_one_right s m).symm T) z).trans
      (congrArg (fun x : (rowSpace n).fixedCochains P.rep => x.1 T z) hact)
    rw [formsAction_apply, hmono] at h
    have h' : P.rep (torusIncl Unit (n + 2) 1 s) (m.1 T ((torusIncl Unit (n + 2) 1 s)⁻¹ • z)) =
        ((e (s, 1) : ℂˣ) : ℂ) • m.1 T z := by
      rw [Units.val_one, one_smul] at h
      exact h
    rw [hentry, Module.End.one_apply] at h'
    rw [map_inv]
    show _ = b.coord c.2 (m.1 T _)
    rw [h', map_smul, smul_eq_mul]
    rfl
  have hscale : ∀ o, entryWeight o s⁻¹ = t⁻¹ := fun o => by
    rcases o with _ | ⟨a, k⟩
    · simp [entryWeight, s, entryTorus]
    · fin_cases a <;> simp [entryWeight, entryScale, s, entryTorus, Fin.succ_ne_zero]
  have hdrop : torusTranslate (n := n) s⁻¹ = AlgHom.id ℂ _ := by
    refine AlgHom.ext fun a => Subtype.ext (funext fun x => ?_)
    show a.1 (torusIncl Unit (n + 1) 1 (dropScaled n s⁻¹) • x) = a.1 x
    rw [show dropScaled n s⁻¹ = 1 from Prod.ext (funext fun k => funext fun i => by
      simp [dropScaled, s, entryTorus, Fin.succ_ne_zero]) rfl, map_one, one_smul]
  have key : C (algebraMap ℂ (restrictedRing (n + 1)) (e (s, 1) : ℂ)) * p =
      eval₂ (C.comp (torusTranslate s⁻¹).toRingHom)
        (fun o => C (algebraMap ℂ _ (entryWeight o s⁻¹ : ℂ)) * X o) p := by
    refine rowPolynomial_injective (Subtype.ext (funext fun z => ?_))
    rw [← rowPolynomial_torus, ← hval, map_mul, Subalgebra.coe_mul, Pi.mul_apply,
      rowPolynomial_C]
    rfl
  simp only [hscale, hdrop] at key
  have hc := congrArg (coeff d) key
  rw [coeff_C_mul] at hc
  have hev : ∀ q : MvPolynomial (RowIndex n) (restrictedRing (n + 1)),
      coeff d (eval₂ (C.comp (AlgHom.id ℂ (restrictedRing (n + 1))).toRingHom)
        (fun o => C (algebraMap ℂ _ ((t⁻¹ : ℂˣ) : ℂ)) * X o) q) =
        algebraMap ℂ _ (((t ^ d.sum fun _ j => j)⁻¹ : ℂˣ) : ℂ) * coeff d q := by
    intro q
    induction q using MvPolynomial.induction_on' with
    | monomial u a =>
      rw [eval₂_monomial]
      have : (C.comp (AlgHom.id ℂ (restrictedRing (n + 1))).toRingHom) a *
          u.prod (fun o k => (C (algebraMap ℂ _ ((t⁻¹ : ℂˣ) : ℂ)) * X o) ^ k) =
          monomial u (algebraMap ℂ _ (((t ^ u.sum fun _ j => j)⁻¹ : ℂˣ) : ℂ) * a) := by
        rw [monomial_eq, map_mul, ← inv_pow, Units.val_pow_eq_pow_val, map_pow, map_pow]
        simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
          Finsupp.sum]
        simp [mul_left_comm, mul_comm]
      rw [this, coeff_monomial, coeff_monomial]
      split_ifs with h
      · rw [h]
      · rw [mul_zero]
    | add x y hx hy => rw [eval₂_add, coeff_add, coeff_add, hx, hy, mul_add]
  rw [hev] at hc
  by_contra hne
  refine hd' (Subtype.ext (funext fun x => ?_))
  have hx := congrArg (fun a : restrictedRing (n + 1) => a.1 x) hc
  simp only [Subalgebra.coe_mul, Pi.mul_apply] at hx
  exact by_contra fun h0 => hne (Units.ext (mul_right_cancel₀ h0 hx))

end OblomkovRozansky.Markov
