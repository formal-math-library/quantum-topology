/-
Elements that are the same in the direct limit of the Floer groups over the integers.
-/
import Canon.StatementNotions.SignedFloerLimit

/-!
# When two elements up to sign are the same

In the limit an element and its image under the isomorphism of a move are the same, and so are any
two elements that count as zero.  These are the only reasons: elements that are the same correspond
under a composite of such isomorphisms and their inverses, or both count as zero.

## Main definitions

* `StatementNotions.SignedFloerLimit.IsInCanonicalClass n o`: moves join the system `o` at the vertex
  `n` to a canonical one.

## Main results

* `StatementNotions.SignedFloerLimit.exists_or_of_model_eq`: modules and isomorphisms in general.
* `StatementNotions.SignedFloerLimit.isInCanonicalClass_iff`: moves keep the canonical class.
* `StatementNotions.SignedFloerLimit.exists_or_of_eq`: the Floer groups.
-/

open FloerAnalysis HeegaardFloer

open scoped Polynomial

namespace StatementNotions.SignedFloerLimit

section Model

variable {R ι : Type*} [Semiring R] {A : ι → Type*} [∀ i, AddCommMonoid (A i)]
  [∀ i, Module R (A i)]

/-- A family of isomorphisms that contains the identities, inverses and composites. -/
structure IsGroupoid (q : ∀ i j, (A i ≃ₗ[R] A j) → Prop) : Prop where
  refl : ∀ i, q i i (.refl R _)
  symm : ∀ {i j F}, q i j F → q j i F.symm
  trans : ∀ {i j k F G}, q i j F → q j k G → q i k (F.trans G)

variable {r q : ∀ i j, (A i ≃ₗ[R] A j) → Prop} {K : Set ι}

/-- If the isomorphisms in `r` can be reversed, an isomorphism leads from an index that counts
exactly to one that counts. -/
theorem mem_reached_iff (hr : ∀ {i j F}, r i j F → ∃ G, r j i G) {i j : ι} {F : A i ≃ₗ[R] A j}
    (hF : r i j F) : i ∈ reached r K ↔ j ∈ reached r K :=
  ⟨fun ⟨k, hk, h⟩ => ⟨k, hk, h.tail ⟨F, hF⟩⟩, fun ⟨k, hk, h⟩ => ⟨k, hk, h.tail (hr hF)⟩⟩

/-- Elements that are the same correspond under an isomorphism of each groupoid `q` that contains
those in `r`, or both count as zero. -/
theorem exists_or_of_model_eq (hq : IsGroupoid q) (hr : ∀ {i j F}, r i j F → q i j F)
    (hr' : ∀ {i j F}, r i j F → ∃ G, r j i G) {i j : ι} {x : A i} {y : A j}
    (h : (model.mk i x : model r K) = model.mk j y) :
    (∃ F, q i j F ∧ F x = y) ∨ (i ∈ reached r K → x = 0) ∧ (j ∈ reached r K → y = 0) := by
  have key : ∀ a b : Σ i, A i, Relation.EqvGen (fun a b => (∃ F, r a.1 b.1 F ∧ F a.2 = b.2) ∨
      (a.1 ∈ reached r K → a.2 = 0) ∧ (b.1 ∈ reached r K → b.2 = 0)) a b →
      ((a.1 ∈ reached r K ↔ b.1 ∈ reached r K) ∧ ∃ F, q a.1 b.1 F ∧ F a.2 = b.2) ∨
        (a.1 ∈ reached r K → a.2 = 0) ∧ (b.1 ∈ reached r K → b.2 = 0) := by
    intro a b h
    induction h with
    | rel a b h => exact h.imp_left fun ⟨F, hF, e⟩ => ⟨mem_reached_iff (r := r) hr' hF, F, hr hF, e⟩
    | refl a => exact .inl ⟨.rfl, _, hq.refl _, rfl⟩
    | symm a b _ h =>
      exact h.imp (fun ⟨hC, F, hF, e⟩ => ⟨hC.symm, _, hq.symm hF, F.symm_apply_eq.2 e.symm⟩) And.symm
    | trans a b c _ _ h h' =>
      rcases h with ⟨hab, F, hF, e⟩ | ⟨ha, hb⟩ <;> rcases h' with ⟨hbc, G, hG, e'⟩ | ⟨hb', hc⟩
      · exact .inl ⟨hab.trans hbc, _, hq.trans hF hG, (congrArg G e).trans e'⟩
      · exact .inr ⟨fun h => F.map_eq_zero_iff.1 (e.trans (hb' (hab.1 h))), hc⟩
      · exact .inr ⟨ha, fun h => e'.symm.trans ((congrArg G (hb (hbc.2 h))).trans (map_zero G))⟩
      · exact .inr ⟨ha, hc⟩
  exact (key ⟨i, x⟩ ⟨j, y⟩ (Quot.eqvGen_exact h)).imp_left And.right

end Model

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations} {h : integralGroup n o}
  {h' : integralGroup n' o'}

/-- The system of orientations `o` at the vertex `n` is in the *canonical class*: moves lead to it
from a strongly admissible pair whose system is canonical. -/
def IsInCanonicalClass (n : FloerVertex X .hat s) (o : n.diagram.Orientations) : Prop :=
  ⟨n, o⟩ ∈ reached
    (A := fun p : (n : FloerVertex X .hat s) × n.diagram.Orientations => integralGroup p.1 p.2)
    (fun p q => IsSignedStepMap p.1 q.1 p.2 q.2) {p | p.1.diagram.IsCanonicalOrientation p.2 s}

/-- A canonical system of orientations is in the canonical class. -/
theorem isInCanonicalClass (h : n.diagram.IsCanonicalOrientation o s) : IsInCanonicalClass n o :=
  ⟨_, h, .refl⟩

/-- Moves keep the canonical class. -/
theorem isInCanonicalClass_iff {F : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (hF : IsSignedStepMap n n' o o' F) : IsInCanonicalClass n o ↔ IsInCanonicalClass n' o' :=
  mem_reached_iff (fun hF => ⟨_, .symm _ hF⟩) hF

/-- An element and its image under the isomorphism of a move are the same. -/
theorem of_apply {F : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (hF : IsSignedStepMap n n' o o' F) : of n' o' (F h) = of n o h :=
  (Quot.sound (.inl ⟨F, hF, rfl⟩)).symm

/-- **Elements that are the same** correspond under an isomorphism of each groupoid that contains
those of moves, or both count as zero. -/
theorem exists_or_of_eq {q : ∀ i j : (n : FloerVertex X .hat s) × n.diagram.Orientations,
      (integralGroup i.1 i.2 ≃ₗ[ℤ[X]] integralGroup j.1 j.2) → Prop} (hq : IsGroupoid q)
    (hm : ∀ {i j F}, IsSignedStepMap i.1 j.1 i.2 j.2 F → q i j F) (e : of n o h = of n' o' h') :
    (∃ F, q ⟨n, o⟩ ⟨n', o'⟩ F ∧ F h = h') ∨
      (IsInCanonicalClass n o → h = 0) ∧ (IsInCanonicalClass n' o' → h' = 0) :=
  exists_or_of_model_eq hq hm (fun hF => ⟨_, .symm _ hF⟩) e

end StatementNotions.SignedFloerLimit
