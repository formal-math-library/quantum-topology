/-
Sums over orbits, and matrices on quotients.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Data.Finite.Prod
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Matrices on quotients

The generators of the instanton complex of a web are classes of critical connections under all
isomorphisms of marked bundles.  On one bundle there are finer classes, and a group permutes them.
A matrix that counts solutions with given fine limits is invariant under the automorphisms of the
bundle.  Its sums over the orbits of pairs are the matrix for the classes, and this is compatible
with products.

## Main definitions

* `WebFoams.orbitSum G f`: the sum of an invariant function over the orbits.
* `WebFoams.orbitMatrix G p q h`: the matrix on the quotients.

## Main results

* `WebFoams.card_eq_orbitMatrix`: classes counted by finer classes.
* `WebFoams.orbitMatrix_mul_left`, `WebFoams.orbitMatrix_mul_right`: products with a matrix at one
  end.
-/

noncomputable section

namespace WebFoams

open MulAction

section Sums

variable {G R Y Z : Type*} [Group G] [MulAction G Y] [MulAction G Z] [AddCommMonoid R]

variable (G) in
/-- The sum of an invariant function over the orbits. -/
def orbitSum (f : Z → R) : R := ∑ᶠ o : orbitRel.Quotient G Z, f o.out

omit [AddCommMonoid R] in
private theorem apply_out {f : Z → R} (hf : ∀ (g : G) z, f (g • z) = f z) (z : Z) :
    f (Quotient.mk (orbitRel G Z) z).out = f z := by
  obtain ⟨g, hg⟩ : (Quotient.mk (orbitRel G Z) z).out ∈ orbit G z :=
    Quotient.mk_out (s := orbitRel G Z) z
  rw [← hg, hf]

/-- **Sums over the orbits of pairs**, if the group acts freely on the second components. -/
theorem orbitSum_prod [Finite Y] [Finite Z] {f : Y × Z → R} (hf : ∀ (g : G) p, f (g • p) = f p)
    (hfree : ∀ (g : G) (z : Z), g • z = z → g = 1) :
    orbitSum G f = orbitSum G fun z => ∑ᶠ y, f (y, z) := by
  let e (p : orbitRel.Quotient G Z × Y) : orbitRel.Quotient G (Y × Z) :=
    Quotient.mk (orbitRel G (Y × Z)) (p.2, p.1.out)
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨o, y⟩ ⟨o', y'⟩ h
      obtain ⟨g, hg⟩ : (y, o.out) ∈ orbit G (y', o'.out) := Quotient.exact h
      obtain ⟨h1, h2⟩ : g • y' = y ∧ g • o'.out = o.out := Prod.ext_iff.1 hg
      have h3 : o = o' := by
        rw [← o.out_eq, ← o'.out_eq]
        exact Quotient.sound ⟨g, h2⟩
      subst h3
      obtain rfl := hfree g _ h2
      rw [one_smul] at h1
      rw [h1]
    · intro o
      obtain ⟨⟨y, z⟩, rfl⟩ := Quotient.exists_rep o
      obtain ⟨g, hg⟩ : (Quotient.mk (orbitRel G Z) z).out ∈ orbit G z :=
        Quotient.mk_out (s := orbitRel G Z) z
      exact ⟨⟨Quotient.mk (orbitRel G Z) z, g • y⟩, Quotient.sound ⟨g, Prod.ext rfl hg⟩⟩
  rw [orbitSum, ← finsum_comp_equiv (Equiv.ofBijective e he)]
  simp only [Equiv.ofBijective_apply, e, apply_out hf]
  rw [finsum_curry _ (Set.toFinite _)]
  rfl

/-- Sums over orbits that correspond. -/
theorem orbitSum_comp_equiv (e : Y ≃ Z) (he : ∀ (g : G) y, e (g • y) = g • e y) {f : Z → R}
    (hf : ∀ (g : G) z, f (g • z) = f z) : orbitSum G (fun y => f (e y)) = orbitSum G f := by
  let E : orbitRel.Quotient G Y ≃ orbitRel.Quotient G Z := Quotient.congr e fun y y' =>
    ⟨fun ⟨g, h⟩ => ⟨g, (he g y').symm.trans (congrArg e h)⟩,
      fun ⟨g, h⟩ => ⟨g, e.injective ((he g y').trans h)⟩⟩
  rw [orbitSum, orbitSum, ← finsum_comp_equiv E]
  refine finsum_congr fun o => ?_
  obtain ⟨y, rfl⟩ := Quotient.exists_rep o
  rw [show E (Quotient.mk _ y) = Quotient.mk _ (e y) from rfl, apply_out hf,
    apply_out (f := fun y => f (e y)) fun g y => by rw [he, hf]]

end Sums

variable {G R S T X Y : Type*} [Group G] [MulAction G S] [MulAction G T] [CommSemiring R]

open Classical in
variable (G) in
/-- The matrix on the quotients `X` of `S` and `Y` of `T` whose entries are the sums of an invariant
matrix over the orbits of pairs. -/
def orbitMatrix (p : S → X) (q : T → Y) (h : S → T → R) (x : X) (y : Y) : R :=
  orbitSum G fun z : S × T => if p z.1 = x ∧ q z.2 = y then h z.1 z.2 else 0

theorem orbitMatrix_add [Finite S] [Finite T] (p : S → X) (q : T → Y) (h k : S → T → R) (x : X)
    (y : Y) : orbitMatrix G p q (fun s t => h s t + k s t) x y =
      orbitMatrix G p q h x y + orbitMatrix G p q k x y := by
  simp only [orbitMatrix, orbitSum]
  rw [← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  exact finsum_congr fun o => by split_ifs <;> simp

open Classical in
/-- **Classes counted by fine classes.**  The elements of `Z` are solutions over `x` and `y`, with
the limits `l`, and `f` and `c` are their classes under two relations.  The finer one preserves the
limits, and the other one moves them by the group `G`. -/
theorem card_eq_orbitMatrix [Finite S] [Finite T] {p : S → X} {q : T → Y}
    {Z M : Type*} {N : S → T → Type*} [∀ s t, Finite (N s t)]
    {x : X} {y : Y} {l : Z → S × T} (hl : ∀ z, p (l z).1 = x ∧ q (l z).2 = y) {f : Z → M}
    (hf : Function.Surjective f) {c : ∀ s t, {z // l z = (s, t)} → N s t}
    (hc : ∀ s t, p s = x → q t = y → Function.Surjective (c s t))
    (h1 : ∀ z z', f z = f z' → ∃ g : G, g • l z = l z')
    (h2 : ∀ s t z z', c s t z = c s t z' ↔ f z = f z')
    (h3 : ∀ (g : G) z, ∃ z', f z' = f z ∧ l z' = g • l z) :
    (Nat.card M : R) = orbitMatrix G p q (fun s t => (Nat.card (N s t) : R)) x y := by
  have := Fintype.ofFinite (orbitRel.Quotient G (S × T))
  have h4 (a : Σ o : {o : orbitRel.Quotient G (S × T) // p o.out.1 = x ∧ q o.out.2 = y},
      N o.1.out.1 o.1.out.2) : ∃ z, c _ _ z = a.2 := hc _ _ a.1.2.1 a.1.2.2 a.2
  choose z hz using h4
  have h5 : Function.Bijective fun a => f (z a) := by
    constructor
    · rintro ⟨⟨o, ho⟩, n⟩ ⟨⟨o', ho'⟩, n'⟩ h
      obtain ⟨g, hg⟩ := h1 _ _ h
      have h6 : o = o' := by
        rw [← o.out_eq, ← o'.out_eq]
        refine (Quotient.sound (s := orbitRel G (S × T)) ⟨g, ?_⟩).symm
        exact (congrArg (g • ·) (z ⟨⟨o, ho⟩, n⟩).2).symm.trans (hg.trans (z ⟨⟨o', ho'⟩, n'⟩).2)
      subst h6
      exact congrArg _ ((hz ⟨⟨o, ho⟩, n⟩).symm.trans
        (((h2 _ _ _ _).2 h).trans (hz ⟨⟨o, ho'⟩, n'⟩)))
    · intro m
      obtain ⟨w, rfl⟩ := hf m
      obtain ⟨g, hg⟩ : (Quotient.mk (orbitRel G (S × T)) (l w)).out ∈ orbit G (l w) :=
        Quotient.mk_out (s := orbitRel G (S × T)) (l w)
      obtain ⟨w', h6, h7⟩ := h3 g w
      have h8 := h7.trans hg
      exact ⟨⟨⟨Quotient.mk (orbitRel G (S × T)) (l w), h8 ▸ hl w'⟩, c _ _ ⟨w', h8⟩⟩,
        ((h2 _ _ _ _).1 (hz _)).trans h6⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ h5), Nat.card_sigma, orbitMatrix, orbitSum,
    finsum_eq_sum_of_fintype, Nat.cast_sum, ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) fun o : orbitRel.Quotient G (S × T) =>
    (Nat.card (N o.out.1 o.out.2) : R)).symm

variable {p : S → X} {q : T → Y} (hp : ∀ (g : G) s, p (g • s) = p s)
  (hq : ∀ (g : G) t, q (g • t) = q t) {h : S → T → R}
  (hh : ∀ (g : G) s t, h (g • s) (g • t) = h s t)
include hp hq hh

open Classical in
private theorem orbitMatrix_swap (x : X) (y : Y) :
    orbitMatrix G q p (fun t s => h s t) y x = orbitMatrix G p q h x y := by
  let f (z : S × T) : R := if p z.1 = x ∧ q z.2 = y then h z.1 z.2 else 0
  have hf (g : G) (z) : f (g • z) = f z := by
    simp only [f, Prod.smul_fst, Prod.smul_snd, hp, hq, hh]
  exact (congrArg (orbitSum G) (funext fun z => if_congr and_comm rfl rfl)).trans
    (orbitSum_comp_equiv (Equiv.prodComm T S) (fun _ _ => rfl) hf)

variable [Finite S] [Finite T]
  (hfree : ∀ (g : G) (s : S) (t : T), g • s = s → g • t = t → g = 1)
include hfree

open Classical in
/-- **Products with a matrix on the left.** -/
theorem orbitMatrix_mul_left [Finite X] {m : S → S → R}
    (hm : ∀ (g : G) s s', m (g • s) (g • s') = m s s') {d : X → X → R}
    (hd : ∀ x s, d x (p s) = ∑ᶠ s', if p s' = x then m s' s else 0) (x : X) (y : Y) :
    ∑ᶠ x', d x x' * orbitMatrix G p q h x' y =
      orbitMatrix G p q (fun s t => ∑ᶠ s', m s s' * h s' t) x y := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite S
  have hfree' (g : G) (z : S × T) (hz : g • z = z) : g = 1 :=
    hfree g _ _ (congrArg Prod.fst hz) (congrArg Prod.snd hz)
  let f (z : S × (S × T)) : R :=
    if p z.1 = x ∧ q z.2.2 = y then m z.1 z.2.1 * h z.2.1 z.2.2 else 0
  have hf (g : G) (z) : f (g • z) = f z := by
    simp only [f, Prod.smul_fst, Prod.smul_snd, hp, hq, hm, hh]
  let e : S × (S × T) ≃ S × (S × T) :=
    ⟨fun z => (z.2.1, z.1, z.2.2), fun z => (z.2.1, z.1, z.2.2), fun _ => rfl, fun _ => rfl⟩
  have h1 : orbitMatrix G p q (fun s t => ∑ᶠ s', m s s' * h s' t) x y =
      orbitSum G fun z => f (e z) := by
    rw [orbitSum_prod (f := fun z => f (e z)) (fun g z => hf g (e z)) hfree']
    refine congrArg _ (funext fun z => ?_)
    by_cases hz : p z.1 = x ∧ q z.2 = y <;> simp [f, e, hz]
  have h2 : ∑ᶠ x', d x x' * orbitMatrix G p q h x' y = orbitSum G f := by
    rw [orbitSum_prod hf hfree', finsum_eq_sum_of_fintype]
    have := Fintype.ofFinite (orbitRel.Quotient G (S × T))
    simp only [orbitMatrix, orbitSum, finsum_eq_sum_of_fintype, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.sum_eq_single (p o.out.1)]
    · by_cases hz : q o.out.2 = y
      · simp [f, hz, hd, finsum_eq_sum_of_fintype, Finset.sum_mul, ite_mul]
      · simp [f, hz]
    · intro x' _ hx
      simp [Ne.symm hx]
    · simp
  rw [h1, h2, orbitSum_comp_equiv e (fun _ _ => rfl) hf]

open Classical in
/-- **Products with a matrix on the right.** -/
theorem orbitMatrix_mul_right [Finite Y] {m : T → T → R}
    (hm : ∀ (g : G) t t', m (g • t) (g • t') = m t t') {d : Y → Y → R}
    (hd : ∀ t y, d (q t) y = ∑ᶠ t', if q t' = y then m t t' else 0) (x : X) (y : Y) :
    ∑ᶠ y', orbitMatrix G p q h x y' * d y' y =
      orbitMatrix G p q (fun s t => ∑ᶠ t', h s t' * m t' t) x y := by
  have h1 := orbitMatrix_mul_left hq hp (h := fun t s => h s t) (fun g t s => hh g s t)
    (fun g t s ht hs => hfree g s t hs ht) (m := fun t t' => m t' t) (fun g t t' => hm g t' t)
    (d := fun y y' => d y' y) (fun y t => hd t y) y x
  simp only [orbitMatrix_swap hp hq hh] at h1
  refine (finsum_congr fun y' => mul_comm _ _).trans (h1.trans ?_)
  simp only [mul_comm (m _ _)]
  refine orbitMatrix_swap hp hq (h := fun s t => ∑ᶠ t', h s t' * m t' t) (fun g s t => ?_) x y
  rw [← finsum_comp_equiv (MulAction.toPerm g)]
  simp only [MulAction.toPerm_apply, hh, hm]

end WebFoams
