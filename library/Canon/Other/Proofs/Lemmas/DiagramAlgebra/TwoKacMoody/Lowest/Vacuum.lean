import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.SmallWeights
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.Words

/-!
# The vacuum of the lowest representation

The cyclotomic quotient on no strands is the ground ring, so a space gives an object concentrated
there, the vacuum for the ground ring itself. A word of inductions of the vacuum maps to the regular
modules, its generator to the idempotent of the colours read from the right, and in a word of
restrictions of the regular modules every element fixed by the idempotent occurs.

## Main definitions

* `Canon.KLR.Cyclotomic.vacuum`, `Canon.KLR.Cyclotomic.regular`: the two objects.
* `Canon.KLR.Cyclotomic.toRegular`: the map from a word of inductions.

## Main statements

* `Canon.KLR.Cyclotomic.algebraMap_bijective_zeroStrands`: nothing but scalars on no strands.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.KLR

universe u v

open SizeAlgebra InductionPart SignedIndex

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type v} [CommRing k]
  {P : KLRParameters D k} {a : I → Polynomial k}

namespace Cyclotomic

open scoped Classical

omit [Fintype I] in
lemma SizeWeight.eq_zero (ν : SizeWeight I 0) : ν.1 = 0 :=
  (Finsupp.toMultiset_eq_iff.1 (Multiset.card_eq_zero.1 ν.2)).trans Multiset.toFinsupp_zero

instance : Unique (SizeWeight I 0) where
  default := ⟨0, by simp [size]⟩
  uniq ν := Subtype.ext (SizeWeight.eq_zero ν)

variable (P a) in
/-- The cyclotomic quotient on no strands consists of the scalars. -/
theorem algebraMap_bijective_zeroStrands :
    Function.Bijective (algebraMap k (CyclotomicAlgebra P 0 a)) := by
  have hbot : cyclotomicIdeal P 0 a = ⊥ := by
    refine eq_bot_iff.2 (Ideal.span_le.2 ?_)
    rintro _ ⟨s, rfl⟩
    have hc : ∀ i, colour (n := 0) P 0 i = 0 := fun i => funext fun ν => by
      refine Finset.sum_eq_zero fun s _ => if_neg ?_
      rw [List.getElem?_eq_none (by rw [s.length_eq, ν.2])]
      simp
    simp [bottom, hc]
  have h : Function.Bijective (algebraMap k (SizeAlgebra P 0)) := by
    have h0 := fun ν : SizeWeight I 0 =>
      algebraMap_bijective_of_weight_zero P (SizeWeight.eq_zero ν)
    exact ⟨fun r r' e => (h0 default).1 (congrFun e default), fun f => by
      obtain ⟨r, hr⟩ := (h0 default).2 (f default)
      exact ⟨r, funext fun ν => by rw [Subsingleton.elim ν default]; exact hr⟩⟩
  refine ⟨fun r r' e => h.1 (sub_eq_zero.1 ?_), fun q => ?_⟩
  · have e' : cyclotomicMk P 0 a (algebraMap k _ r - algebraMap k _ r') = 0 := by
      rw [map_sub, AlgHom.commutes, AlgHom.commutes, e, sub_self]
    rw [cyclotomicMk_eq_zero, hbot] at e'
    exact e'
  · obtain ⟨f, rfl⟩ := cyclotomicMk_surjective q
    obtain ⟨r, rfl⟩ := h.2 f
    exact ⟨r, (AlgHom.commutes _ r).symm⟩

/-- A module on no strands as an object. -/
def atZero (W : ModuleCat.{max u v} (CyclotomicAlgebra P 0 a)) : Modules P a
  | 0 => W
  | _ + 1 => ModuleCat.of _ PUnit.{max u v + 1}

/-- A map on no strands as a map of objects. -/
def atZeroMap {W W' : ModuleCat.{max u v} (CyclotomicAlgebra P 0 a)} (f : W ⟶ W') :
    atZero W ⟶ atZero W'
  | 0 => f
  | _ + 1 => 𝟙 _

instance (W : ModuleCat.{max u v} (CyclotomicAlgebra P 0 a)) (n : ℕ) :
    Subsingleton (atZero W (n + 1)) :=
  inferInstanceAs (Subsingleton PUnit)

/-- Maps out of a module on no strands are given on no strands. -/
lemma atZero_hom_ext {W : ModuleCat.{max u v} (CyclotomicAlgebra P 0 a)} {N : Modules P a}
    {f g : atZero W ⟶ N} (h : f 0 = g 0) : f = g :=
  funext fun n => match n with
    | 0 => h
    | n + 1 => ModuleCat.hom_ext (LinearMap.ext fun x => by
        rw [Subsingleton.elim x 0, map_zero, map_zero])

variable (P a) in
/-- The vacuum. -/
def vacuum : Modules P a := atZero (ModuleCat.of _ (CyclotomicAlgebra P 0 a))

variable (P a) in
/-- The regular modules on every number of strands. -/
def regular : Modules P a := fun n => ModuleCat.of _ (CyclotomicAlgebra P n a)

lemma lastColour_mul_lastColour_mul {n : ℕ} (i : I) (r : CyclotomicAlgebra P (n + 1) a) :
    lastColour n i * (lastColour n i * r) = lastColour n i * r := by
  rw [← mul_assoc, lastColour_mul_self]

lemma lastColour_mul_addStrandQuot_mul {n : ℕ} (i : I) (b r : CyclotomicAlgebra P n a) :
    lastColour n i * addStrandQuot P n a (b * r) =
      addStrandQuot P n a b * (lastColour n i * addStrandQuot P n a r) := by
  rw [map_mul, ← mul_assoc, ← mul_assoc, (commute_lastColour n i b).eq]

/-- The idempotent of the new colour times an old element. -/
def toRestrict (i : I) : regular P a ⟶ (restrict i).obj (regular P a) := fun n =>
  ModuleCat.ofHom (X := CyclotomicAlgebra P n a) (Y := (restrict i).obj (regular P a) n)
    { toFun := fun r => ⟨lastColour n i * addStrandQuot P n a r,
        lastColour_mul_lastColour_mul i _⟩
      map_add' := fun r s => Subtype.ext
        ((congrArg (lastColour n i * ·) (map_add (addStrandQuot P n a) r s)).trans (mul_add _ _ _))
      map_smul' := fun b r => Subtype.ext (lastColour_mul_addStrandQuot_mul i b r) }

variable (P a) in
/-- The inclusion of the vacuum in the regular modules. -/
def vacuumToRegular : vacuum P a ⟶ regular P a
  | 0 => 𝟙 _
  | _ + 1 => 0

variable (P a) in
/-- The map from a word of inductions of the vacuum to the regular modules. -/
def toRegular : ∀ l : List I, (lowestAction P a).pathObj (l.map pos) (vacuum P a) ⟶ regular P a
  | [] => vacuumToRegular P a
  | i :: l => (induce i).map (toRegular l ≫ toRestrict i) ≫ (counitNat i).app (regular P a)

omit [Fintype I] in
lemma colour_mul_E_append {n : ℕ} {l : List I} (hl : l.length = n) (i j : I) :
    colour P n i * E (n := n + 1) P (l ++ [j]) = if j = i then E P (l ++ [i]) else 0 := by
  funext ν
  rw [apply_ite (fun r : SizeAlgebra P (n + 1) => r ν), Pi.mul_apply]
  by_cases hν : ((l ++ [j] : List I) : Multiset I) = Finsupp.toMultiset ν.1
  · rw [show E (n := n + 1) P (l ++ [j]) ν = e P (⟨l ++ [j], hν⟩ : Seq ν.1) from
      E_apply ν ⟨l ++ [j], hν⟩, colour_mul_e, List.getElem?_append_right hl.le, hl, Nat.sub_self]
    simp only [List.getElem?_cons_zero, Option.some.injEq]
    split_ifs with h
    · subst h
      exact (E_apply ν ⟨l ++ [j], hν⟩).symm
    · rfl
  · rw [E_apply_of_ne ν hν, mul_zero]
    split_ifs with h
    · subst h
      exact (E_apply_of_ne ν hν).symm
    · rfl

lemma lastColour_mul_addStrandQuot_E {n : ℕ} {l : List I} (hl : l.length = n) (i : I) :
    lastColour n i * addStrandQuot P n a (cyclotomicMk P n a (E P l)) =
      cyclotomicMk P (n + 1) a (E P (l ++ [i])) := by
  rw [lastColour, addStrandQuot_mk, ← map_mul, addStrand_E, if_pos hl, Finset.mul_sum]
  simp [colour_mul_E_append hl]

omit [Fintype I] in
lemma E_nil : E (n := 0) P [] = 1 := funext fun ν => by
  rw [show E (n := 0) P [] ν = e P (⟨[], by rw [SizeWeight.eq_zero ν]; rfl⟩ : Seq ν.1) from
    E_apply ν ⟨[], _⟩, Pi.one_apply, ← sum_e]
  exact (Finset.sum_eq_single _ (fun s _ hs => absurd
    (Seq.eq_of_weight_zero (SizeWeight.eq_zero ν) _ _) hs) (by simp)).symm

/-- The generator goes to the idempotent of the colours read from the right. -/
theorem toRegular_genWord : ∀ l : List I,
    ((toRegular P a l) l.length).hom (genWord l (vacuum P a) l.length
        (1 : CyclotomicAlgebra P 0 a)) =
      cyclotomicMk P l.length a (E P l.reverse)
  | [] => by
    rw [List.reverse_nil, E_nil]
    exact (map_one (cyclotomicMk P 0 a)).symm
  | i :: l => by
    let x₀ : vacuum P a 0 := (1 : CyclotomicAlgebra P 0 a)
    have h₁ : (((induce i).map (toRegular P a l ≫ toRestrict i)) (l.length + 1)).hom
        (gen₁ i _ (genWord l (vacuum P a) l.length x₀)) =
          gen₁ i _ (((toRestrict i) l.length).hom
            (cyclotomicMk P l.length a (E P l.reverse) : regular P a l.length)) :=
      (induce_map_gen₁ i _ _).trans (congrArg (fun z => gen₁ i _ (((toRestrict i) l.length).hom z))
        (toRegular_genWord l))
    refine (congrArg (((counitNat i).app (regular P a)) (l.length + 1)).hom h₁).trans ?_
    refine (counit_gen₁ i (regular P a) _).trans ?_
    rw [List.reverse_cons]
    exact lastColour_mul_addStrandQuot_E (List.length_reverse) i

lemma smul_eq_of_mul_eq {A M : Type*} [Monoid A] [MulAction A M] {c e : A} {w : M}
    (he : c * e = e) (hw : e • w = w) : c • w = w := by
  rw [← hw, smul_smul, he]

lemma cyclotomicMk_E_mul_self {n : ℕ} (l : List I) :
    cyclotomicMk P n a (E P l) * cyclotomicMk P n a (E P l) = cyclotomicMk P n a (E P l) := by
  rw [← map_mul]
  congr 1
  exact funext fun ν => by
    by_cases hν : (l : Multiset I) = Finsupp.toMultiset ν.1
    · rw [Pi.mul_apply, show E (n := n) P l ν = e P (⟨l, hν⟩ : Seq ν.1) from
        E_apply ν ⟨l, hν⟩, e_mul_self]
    · rw [Pi.mul_apply, E_apply_of_ne ν hν, mul_zero]

lemma addStrandQuot_mul_lastColour_mul {n : ℕ} (i : I) {b : CyclotomicAlgebra P n a}
    (hb : b * b = b) :
    addStrandQuot P n a b * (lastColour n i * addStrandQuot P n a b) =
      lastColour n i * addStrandQuot P n a b := by
  rw [← lastColour_mul_addStrandQuot_mul, hb]

/-- An element fixed by the idempotent of the colours occurs in a word of restrictions. -/
theorem exists_readDown_eq : ∀ (q : List I) (Y : Modules P a) (w : Y q.length),
    cyclotomicMk P q.length a (E P q.reverse) • w = w →
      ∃ y, readDown q Y q.length y = w
  | [], _, w, _ => ⟨w, rfl⟩
  | i :: q, Y, w, hw => by
    have hE := lastColour_mul_addStrandQuot_E (P := P) (a := a) (List.length_reverse (as := q)) i
    have hw' : (lastColour q.length i *
        addStrandQuot P q.length a (cyclotomicMk P q.length a (E P q.reverse))) • w = w := by
      rw [hE]
      rw [List.reverse_cons] at hw
      exact hw
    have hc : lastColour (P := P) (a := a) q.length i • w = w :=
      smul_eq_of_mul_eq (lastColour_mul_lastColour_mul i _) hw'
    have hq : addStrandQuot P q.length a (cyclotomicMk P q.length a (E P q.reverse)) • w = w :=
      smul_eq_of_mul_eq (addStrandQuot_mul_lastColour_mul i (cyclotomicMk_E_mul_self q.reverse)) hw'
    let z : (restrict i).obj Y q.length := ⟨w, hc⟩
    obtain ⟨y, hy⟩ := exists_readDown_eq q ((restrict i).obj Y) z (Subtype.ext hq)
    exact ⟨y, congrArg (readStep i Y q.length) hy⟩

end Cyclotomic

end Canon.KLR

end
