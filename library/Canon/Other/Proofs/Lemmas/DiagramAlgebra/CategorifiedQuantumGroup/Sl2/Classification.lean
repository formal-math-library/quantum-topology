import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Sl2
import Canon.Other.Proofs.Lemmas.Category.RigidFamily
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.ShiftBy
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedSl2Basis
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Classifying the indecomposable 1-morphisms of the categorified quantum group of `sl₂`

The canonical element of a pair of exponents `(a, b)` has as counterpart the product of divided
powers in the same order. Once these products have the scalars as endomorphisms of degree zero
and all other morphisms between their shifts in positive degree, they give pairwise different
indecomposables, and every indecomposable that is a retract of a sum of their shifts is one of
them.

## Main definitions

* `Canon.CategorifiedQuantumGroup.canonicalMorphism`: the 1-morphism of a pair of exponents.

## Main results

* `Canon.CategorifiedQuantumGroup.isRigidFamily_shift`
-/

noncomputable section

open CategoryTheory Limits

namespace Canon.CategorifiedQuantumGroup

open TwoPresentation

/-- The exponents `(a, b)` of the products of divided powers from `n` to `m`. -/
abbrev Sl2Exponents (n m : ℤ) := {p : ℕ × ℕ // n + 2 * p.1 - 2 * p.2 = m}

variable {k : Type*} [CommRing k] {P : KLRParameters (CartanDatum.typeA 1) k} {n m : ℤ}

variable (P) in
/-- The 1-morphism `E^(a) F^(b) 1_n` for `n ≤ b - a`, and `F^(b) E^(a) 1_n` otherwise. -/
def canonicalMorphism (p : Sl2Exponents n m) : Completion (presentation sl2RootDatum P) n m :=
  if n ≤ (p.1.2 : ℤ) - p.1.1 then divEF P p.1.1 p.1.2 p.2 else divFE P p.1.1 p.1.2 p.2

lemma canonicalMorphism_of_le {a b : ℕ} (h : n + 2 * a - 2 * b = m) (hn : n ≤ (b : ℤ) - a) :
    canonicalMorphism P ⟨(a, b), h⟩ = divEF P a b h :=
  if_pos hn

lemma canonicalMorphism_of_lt {a b : ℕ} (h : n + 2 * a - 2 * b = m) (hn : (b : ℤ) - a < n) :
    canonicalMorphism P ⟨(a, b), h⟩ = divFE P a b h :=
  if_neg (not_le.2 hn)

/-- Homs between shifts: if multiples of the identity are all the endomorphisms of degree zero,
faithfully, and the other homs from `X p` to `(X q){t}` with `0 ≤ t` vanish, then the shifts
form a rigid family. -/
theorem isRigidFamily_shift {ι : Type*}
    (X : ι → Completion (presentation sl2RootDatum P) n m)
    (hend : ∀ p (f : X p ⟶ X p), ∃ c : k, f = c • 𝟙 (X p))
    (hfaith : ∀ p (c : k), c • 𝟙 (X p) = 0 → c = 0)
    (hzero : ∀ p q (t : ℤ), p ≠ q ∨ 0 < t → 0 ≤ t →
      ∀ f : X p ⟶ (X q).shiftBy t, f = 0) :
    IsRigidFamily k (fun p : ι × ℤ => (X p.1).shiftBy p.2) Prod.snd where
  end_eq_smul := fun ⟨p, t⟩ f => by
    obtain ⟨g, rfl⟩ := (Completion.shiftEquivalence t).functor.map_surjective f
    obtain ⟨c, rfl⟩ := hend p g
    exact ⟨c, Completion.shiftBy_map_smul_id t _ c⟩
  smul_id_eq_zero := fun ⟨p, t⟩ c hc => hfaith p c <|
    (Completion.shiftEquivalence t).functor.map_injective <| by
      rw [Completion.shiftBy_map_smul_id, Functor.map_zero]; exact hc
  eq_zero := by
    rintro ⟨p, t⟩ ⟨q, u⟩ hne hle f
    have hle' : t ≤ u := hle
    let e := Completion.shiftByShiftByIso (u - t) t u (sub_add_cancel u t) (X q)
    obtain ⟨g, hg⟩ := (Completion.shiftEquivalence t).functor.map_surjective (f ≫ e.inv)
    have hg0 : g = 0 := hzero p q (u - t) (by
      by_contra hcon
      push Not at hcon
      exact hne (Prod.ext hcon.1 (by simp; omega))) (by omega) g
    rw [hg0, Functor.map_zero] at hg
    exact (cancel_mono e.inv).1 (hg.symm.trans zero_comp.symm)

/-- An element of the canonical basis is the canonical element of some exponents. -/
lemma exists_canonicalElement_eq (x : sl2RootDatum.canonicalBasis n m) :
    ∃ p : Sl2Exponents n m, sl2RootDatum.canonicalElement p = x.1 :=
  Set.mem_range.1 (by rw [sl2RootDatum.range_canonicalElement]; exact x.2)

/-- The 1-morphism of an element of the canonical basis. -/
def morphismOfBasis (P : KLRParameters (CartanDatum.typeA 1) k)
    (x : sl2RootDatum.canonicalBasis n m) : Completion (presentation sl2RootDatum P) n m :=
  canonicalMorphism P (exists_canonicalElement_eq x).choose

/-- The exponents of an element of the canonical basis are unique. -/
lemma morphismOfBasis_eq (x : sl2RootDatum.canonicalBasis n m) (p : Sl2Exponents n m)
    (h : x.1 = sl2RootDatum.canonicalElement p) : morphismOfBasis P x = canonicalMorphism P p := by
  have hp : (exists_canonicalElement_eq x).choose = p :=
    (sl2RootDatum.linearIndependent_canonicalElement n m).injective
      ((exists_canonicalElement_eq x).choose_spec.trans h)
  rw [morphismOfBasis, hp]

lemma morphismOfBasis_divEF {a b : ℕ} (h : n + 2 * a - 2 * b = m) (hn : n ≤ (b : ℤ) - a)
    (x : sl2RootDatum.canonicalBasis n m) (hx : x.1 = sl2RootDatum.divEF a b h) :
    morphismOfBasis P x = divEF P a b h :=
  (morphismOfBasis_eq x ⟨(a, b), h⟩ (by rw [hx]; simp [sl2RootDatum.canonicalElement, hn])).trans
    (canonicalMorphism_of_le h hn)

lemma morphismOfBasis_divFE {a b : ℕ} (h : n + 2 * a - 2 * b = m) (hn : (b : ℤ) - a < n)
    (x : sl2RootDatum.canonicalBasis n m) (hx : x.1 = sl2RootDatum.divFE a b h) :
    morphismOfBasis P x = divFE P a b h :=
  (morphismOfBasis_eq x ⟨(a, b), h⟩ (by
    rw [hx]; simp [sl2RootDatum.canonicalElement, not_le.2 hn])).trans
    (canonicalMorphism_of_lt h hn)

/-- In a rigid family of shifted products every indecomposable retract is the shift of the
1-morphism of exactly one element of the canonical basis. -/
theorem existsUnique_shift_morphismOfBasis [IsDomain k] [IsPrincipalIdealRing k]
    (hX : IsRigidFamily k (fun p : Sl2Exponents n m × ℤ => (canonicalMorphism P p.1).shiftBy p.2)
      Prod.snd)
    {M : Completion (presentation sl2RootDatum P) n m} (hM : Indecomposable M)
    {ι : Type*} [Fintype ι] {s : ι → Sl2Exponents n m × ℤ}
    {u : ∀ i, M ⟶ (canonicalMorphism P (s i).1).shiftBy (s i).2}
    {v : ∀ i, (canonicalMorphism P (s i).1).shiftBy (s i).2 ⟶ M}
    (huv : ∑ i, u i ≫ v i = 𝟙 M) :
    ∃! x : sl2RootDatum.canonicalBasis n m,
      ∃ t : ℤ, Nonempty (M ≅ (morphismOfBasis P x).shiftBy t) := by
  obtain ⟨⟨p, t⟩, ⟨e⟩⟩ := hX.exists_iso_of_retract huv hM
  let x : sl2RootDatum.canonicalBasis n m := ⟨sl2RootDatum.canonicalElement p,
    sl2RootDatum.range_canonicalElement n m ▸ Set.mem_range_self p⟩
  refine ⟨x, ⟨t, ⟨e ≪≫ eqToIso (by rw [morphismOfBasis_eq x p rfl])⟩⟩, fun y ⟨t', ⟨e'⟩⟩ => ?_⟩
  obtain ⟨q, hq⟩ := exists_canonicalElement_eq y
  rw [morphismOfBasis_eq y q hq.symm] at e'
  have := hX.eq_of_iso (p := (q, t')) (q := (p, t)) (e'.symm ≪≫ e)
  exact Subtype.ext (hq.symm.trans (congrArg sl2RootDatum.canonicalElement (Prod.mk.inj this).1))

end Canon.CategorifiedQuantumGroup

end
