/-
Simple objects of the Temperley–Lieb category.
-/
import Canon.Lemmas.TemperleyLieb.Count
import Canon.Lemmas.TemperleyLieb.Pivotal
import Canon.Lemmas.TemperleyLieb.Rank
import Mathlib.CategoryTheory.Simple

/-!
# Simple objects of the Temperley–Lieb category

The Temperley–Lieb category over a field `k` with loop value `δ` has the natural numbers as
objects.  The empty object `0` and the strand `1` have only scalar endomorphisms, and they are
simple objects: a morphism to one of them from an object with more points is never a
monomorphism, unless it is zero.  When `δ ≠ 0` no other object is simple, because the cup beside
`p` strands is a split monomorphism from `p` to `p + 2` that is not invertible.  The circle, the
cup followed by the cap, is `δ` times the empty diagram.

## Main results

* `TemperleyLiebB.TLCat.exists_eq_smul_id`, `TemperleyLiebB.TLCat.id_ne_zero`: scalar
  endomorphisms, and non-zero identities.
* `TemperleyLiebB.TLCat.coevaluation_comp_evaluation_one`: the value of the circle.
* `TemperleyLiebB.compose_apply_id_eq_zero`: a morphism through an object with fewer points has
  no identity diagram.
* `TemperleyLiebB.TLCat.simple_zero`, `TemperleyLiebB.TLCat.simple_one`,
  `TemperleyLiebB.TLCat.simple_obj_iff`: the simple objects.
* `TemperleyLiebB.TLCat.natCard_simple_classes`: there are two isomorphism classes of simple
  objects.
-/

namespace TemperleyLiebB

open CategoryTheory MonoidalCategory

universe u

variable {k : Type u} [Field k] {δ : k}

/-- There is exactly one diagram without points: the empty one. -/
theorem card_diagram_zero : Fintype.card (Diagram 0 0) = 1 := by
  rw [card_diagram_self]
  exact catalan_zero

/-- There is exactly one diagram on one strand: the strand. -/
theorem card_diagram_one : Fintype.card (Diagram 1 1) = 1 := by
  rw [card_diagram_self]
  exact catalan_one

/-- There is no diagram with an odd number of boundary points. -/
theorem isEmpty_diagram_of_odd {m n : ℕ} (h : ¬ Even (m + n)) : IsEmpty (Diagram m n) :=
  Fintype.card_eq_zero_iff.1 (by rw [card_diagram, if_neg h])

/-- An object of the Temperley–Lieb category with a single diagram from it to itself has only
scalar endomorphisms. -/
theorem TLCat.exists_eq_smul_id {n : ℕ} (h : Fintype.card (Diagram n n) = 1)
    (φ : TLCat.obj k δ n ⟶ TLCat.obj k δ n) : ∃ c : k, φ = c • 𝟙 (TLCat.obj k δ n) := by
  have hs : ∀ D : Diagram n n, D = Diagram.id n := fun D =>
    (Fintype.card_le_one_iff.mp h.le) D (Diagram.id n)
  have key : ∀ ψ : Diagram n n →₀ k,
      ψ = ψ (Diagram.id n) • Finsupp.single (Diagram.id n) (1 : k) := fun ψ => by
    refine Finsupp.ext fun D => ?_
    rw [hs D]
    simp
  exact ⟨_, key φ⟩

/-- The identity of an object of the Temperley–Lieb category is not zero. -/
theorem TLCat.id_ne_zero (n : ℕ) : 𝟙 (TLCat.obj k δ n) ≠ 0 := by
  intro h
  have := congrArg (fun f : Diagram n n →₀ k => f (Diagram.id n)) h
  change (Finsupp.single (Diagram.id n) (1 : k)) (Diagram.id n) = 0 at this
  simp at this

/-- The circle: the cup followed by the cap is the loop value times the empty diagram. -/
theorem TLCat.coevaluation_comp_evaluation_one :
    @ExactPairing.coevaluation _ _ _ (TLCat.obj k δ 1) (TLCat.obj k δ 1)
        (TLCat.exactPairing 1) ≫
      @ExactPairing.evaluation _ _ _ (TLCat.obj k δ 1) (TLCat.obj k δ 1)
        (TLCat.exactPairing 1) =
      δ • 𝟙 (𝟙_ (TLCat k δ)) := by
  have hs : ∀ D : Diagram 0 0, D = Diagram.id 0 := fun D =>
    (Fintype.card_le_one_iff.mp card_diagram_zero.le) D (Diagram.id 0)
  change compose δ (Finsupp.single (Diagram.rainbowCup 1) (1 : k))
    (Finsupp.single (Diagram.rainbowCap 1) 1) = δ • Finsupp.single (Diagram.id 0) (1 : k)
  rw [compose_single_single, hs ((Diagram.rainbowCup 1).comp (Diagram.rainbowCap 1))]
  have hl : (Diagram.rainbowCup 1).loops (Diagram.rainbowCap 1) = 1 := rfl
  rw [hl, Finsupp.smul_single]
  simp

/-- A diagram from `m` points down to fewer points, followed by a diagram back, is not the
identity diagram: it keeps an arc between two of the `m` bottom points. -/
theorem Diagram.comp_ne_id {m n : ℕ} (h : n < m) (a : Diagram m n) (b : Diagram n m) :
    a.comp b ≠ Diagram.id m := by
  intro e
  obtain ⟨x, x', hx⟩ := exists_inl_inl_of_lt (f := a.1) a.2.1 h
  have h1 := stack_inl_of_inl a.1 b.1 hx
  have h2 : (a.comp b).1 (Sum.inl x) = Sum.inr x := by rw [e]; rfl
  change (stack a.1 b.1).1 (Sum.inl x) = Sum.inr x at h2
  rw [h1] at h2
  exact Sum.inl_ne_inr h2

/-- A morphism that factors through an object with fewer points has coefficient zero at the
identity diagram. -/
theorem compose_apply_id_eq_zero {m n : ℕ} (h : n < m) (δ : k) (f : Diagram m n →₀ k)
    (u : Diagram n m →₀ k) : compose δ f u (Diagram.id m) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => rw [LinearMap.map_add₂, Finsupp.add_apply, h₁, h₂, add_zero]
  | single a r =>
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ h₁ h₂ => rw [map_add, Finsupp.add_apply, h₁, h₂, add_zero]
    | single b s =>
      rw [compose_single_single, Finsupp.single_apply, if_neg (Diagram.comp_ne_id h a b)]

/-- A monomorphism of the Temperley–Lieb category into an object with only scalar endomorphisms,
from an object with more points, is zero. -/
theorem TLCat.eq_zero_of_mono {m n : ℕ} (hn : Fintype.card (Diagram n n) = 1) (h : n < m)
    (f : TLCat.obj k δ m ⟶ TLCat.obj k δ n) [Mono f] : f = 0 := by
  by_contra hf
  obtain ⟨D, hD⟩ : ∃ D : Diagram m n, (show Diagram m n →₀ k from f) D ≠ 0 := by
    by_contra hcon
    exact hf (Finsupp.ext fun D => not_not.1 fun hD => hcon ⟨D, hD⟩)
  let u : TLCat.obj k δ n ⟶ TLCat.obj k δ m :=
    (Finsupp.single D.flip (1 : k) : Diagram n m →₀ k)
  have hu : u ≠ 0 := by
    intro h0
    have := congrArg (fun g : Diagram n m →₀ k => g D.flip) h0
    change (Finsupp.single D.flip (1 : k)) D.flip = 0 at this
    simp at this
  obtain ⟨c, hc⟩ := TLCat.exists_eq_smul_id hn (u ≫ f)
  have hg : (f ≫ u) ≫ f = (c • 𝟙 (TLCat.obj k δ m)) ≫ f := by
    rw [Category.assoc, hc, Linear.comp_smul, Category.comp_id, Linear.smul_comp,
      Category.id_comp]
  have hg' := (cancel_mono f).1 hg
  have hc0 : c = 0 := by
    have := congrArg (fun g : Diagram m m →₀ k => g (Diagram.id m)) hg'
    change (compose δ f u : Diagram m m →₀ k) (Diagram.id m) =
      (c • Finsupp.single (Diagram.id m) (1 : k)) (Diagram.id m) at this
    have e := compose_apply_id_eq_zero h δ f u
    have e1 : (c • Finsupp.single (Diagram.id m) (1 : k)) (Diagram.id m) = c := by simp
    exact e1.symm.trans (this.symm.trans e)
  rw [hc0, zero_smul] at hc
  exact hu ((cancel_mono f).1 (hc.trans Limits.zero_comp.symm))

/-- A non-zero endomorphism of an object of the Temperley–Lieb category with only scalar
endomorphisms is invertible. -/
theorem TLCat.isIso_of_ne_zero {n : ℕ} (hn : Fintype.card (Diagram n n) = 1)
    (f : TLCat.obj k δ n ⟶ TLCat.obj k δ n) (hf : f ≠ 0) : IsIso f := by
  obtain ⟨c, hc⟩ := TLCat.exists_eq_smul_id hn f
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hf (hc.trans (zero_smul _ _))
  rw [hc]
  refine ⟨⟨c⁻¹ • 𝟙 _, ?_, ?_⟩⟩
  · rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_inv_cancel₀ hc0,
      one_smul]
  · rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, inv_mul_cancel₀ hc0,
      one_smul]

/-- An object of the Temperley–Lieb category with only scalar endomorphisms, such that every
other object with a non-zero morphism to it has more points, is simple. -/
theorem TLCat.simple_obj {n : ℕ} (hn : Fintype.card (Diagram n n) = 1)
    (hm : ∀ m : ℕ, IsEmpty (Diagram m n) ∨ n = m ∨ n < m) : Simple (TLCat.obj k δ n) := by
  refine ⟨fun {Y} f hmono => ⟨fun hiso hf => ?_, fun hf => ?_⟩⟩
  · refine TLCat.id_ne_zero (k := k) (δ := δ) n ?_
    calc 𝟙 (TLCat.obj k δ n) = inv f ≫ f := (IsIso.inv_hom_id f).symm
      _ = inv f ≫ 0 := congrArg (fun g => inv f ≫ g) hf
      _ = 0 := Limits.comp_zero
  · rcases hm Y with h | h | h
    · exact absurd (Finsupp.ext fun D => (h.false D).elim) hf
    · subst h
      exact TLCat.isIso_of_ne_zero hn f hf
    · exact absurd (@TLCat.eq_zero_of_mono _ _ _ Y n hn h f hmono) hf

/-- The empty object of the Temperley–Lieb category is simple. -/
theorem TLCat.simple_zero : Simple (TLCat.obj k δ 0) :=
  TLCat.simple_obj card_diagram_zero fun m => by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h)

/-- The strand of the Temperley–Lieb category is simple. -/
theorem TLCat.simple_one : Simple (TLCat.obj k δ 1) :=
  TLCat.simple_obj card_diagram_one fun m => by
    rcases Nat.lt_trichotomy m 1 with h | h | h
    · obtain rfl : m = 0 := by omega
      exact Or.inl (isEmpty_diagram_of_odd (by decide))
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h)

/-- For a non-zero loop value, an object of the Temperley–Lieb category with at least two points
is not simple: the cup beside the other strands is a monomorphism into it that is neither zero
nor invertible. -/
theorem TLCat.not_simple_obj (hδ : δ ≠ 0) (p : ℕ) :
    ¬ Simple (TLCat.obj k δ (1 + 1 + p)) := by
  intro hS
  let X : TLCat k δ := TLCat.obj k δ 1
  let Y : TLCat k δ := TLCat.obj k δ p
  let _ := TLCat.exactPairing (k := k) (δ := δ) 1
  let j : 𝟙_ (TLCat k δ) ⊗ Y ⟶ (X ⊗ X) ⊗ Y := η_ X X ▷ Y
  let r : (X ⊗ X) ⊗ Y ⟶ 𝟙_ (TLCat k δ) ⊗ Y := ε_ X X ▷ Y
  have hjr : j ≫ r = δ • 𝟙 _ := by
    rw [← comp_whiskerRight, TLCat.coevaluation_comp_evaluation_one,
      MonoidalLinear.smul_whiskerRight, id_whiskerRight]
  have hmono : Mono j := by
    refine ⟨fun {Z} g h hgh => ?_⟩
    have := congrArg (· ≫ r) hgh
    simp only [Category.assoc, hjr, Linear.comp_smul, Category.comp_id] at this
    exact smul_right_injective _ hδ this
  have hj0 : j ≠ 0 := by
    intro h0
    have : δ • 𝟙 (𝟙_ (TLCat k δ) ⊗ Y) = 0 := by rw [← hjr, h0, Limits.zero_comp]
    exact TLCat.id_ne_zero (0 + p) ((smul_eq_zero.1 this).resolve_left hδ)
  have hiso : IsIso j := (@Simple.mono_isIso_iff_nonzero _ _ _ _ hS _ j hmono).2 hj0
  have hrj : r ≫ j = δ • 𝟙 _ := by
    have : j ≫ (r ≫ j) = j ≫ (δ • 𝟙 _) := by
      rw [← Category.assoc, hjr, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
        Category.comp_id]
    exact (cancel_epi j).1 this
  have hval := congrArg
    (fun g : Diagram (1 + 1 + p) (1 + 1 + p) →₀ k => g (Diagram.id (1 + 1 + p))) hrj
  change compose δ r j (Diagram.id _) =
    (δ • Finsupp.single (Diagram.id (1 + 1 + p)) (1 : k)) (Diagram.id _) at hval
  have e := compose_apply_id_eq_zero (m := 1 + 1 + p) (n := 0 + p) (by omega) δ r j
  have e1 : (δ • Finsupp.single (Diagram.id (1 + 1 + p)) (1 : k)) (Diagram.id (1 + 1 + p)) =
      δ := by
    simp
  exact hδ (e1.symm.trans (hval.symm.trans e))

/-- For a non-zero loop value, the simple objects of the Temperley–Lieb category are the empty
object and the strand. -/
theorem TLCat.simple_obj_iff (hδ : δ ≠ 0) (n : ℕ) :
    Simple (TLCat.obj k δ n) ↔ n = 0 ∨ n = 1 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨p, rfl⟩ : ∃ p, n = 1 + 1 + p := ⟨n - 2, by omega⟩
    exact TLCat.not_simple_obj hδ p h
  · rintro (rfl | rfl)
    · exact TLCat.simple_zero
    · exact TLCat.simple_one

/-- Two objects of the Temperley–Lieb category whose numbers of points have different parities,
such as the empty object and the strand, are not isomorphic. -/
theorem TLCat.isEmpty_iso_of_odd {m n : ℕ} (h : ¬ Even (m + n)) :
    IsEmpty (TLCat.obj k δ m ≅ TLCat.obj k δ n) := by
  refine ⟨fun e => TLCat.id_ne_zero (k := k) (δ := δ) m ?_⟩
  have : e.hom = 0 := Finsupp.ext fun D => ((isEmpty_diagram_of_odd h).false D).elim
  rw [← e.hom_inv_id, this, Limits.zero_comp]

/-- For a non-zero loop value, the Temperley–Lieb category has exactly two isomorphism classes
of simple objects: those of the empty object and of the strand. -/
theorem TLCat.natCard_simple_classes (hδ : δ ≠ 0) :
    Nat.card {x : Quotient (isIsomorphicSetoid (TLCat k δ)) // Simple x.out} = 2 := by
  have hout : ∀ n : ℕ, Nonempty
      ((⟦TLCat.obj k δ n⟧ : Quotient (isIsomorphicSetoid (TLCat k δ))).out ≅ TLCat.obj k δ n) :=
    fun n => Quotient.exact (Quotient.out_eq (⟦TLCat.obj k δ n⟧ :
      Quotient (isIsomorphicSetoid (TLCat k δ))))
  have hsimple : ∀ b : Bool, Simple (TLCat.obj k δ (cond b 1 0)) := fun b => by
    cases b
    exacts [TLCat.simple_zero, TLCat.simple_one]
  let E : Bool → {x : Quotient (isIsomorphicSetoid (TLCat k δ)) // Simple x.out} := fun b =>
    ⟨⟦TLCat.obj k δ (cond b 1 0)⟧, have := hsimple b; Simple.of_iso (hout _).some⟩
  have hE : Function.Bijective E := by
    constructor
    · intro b c hbc
      obtain ⟨e⟩ : Nonempty (TLCat.obj k δ (cond b 1 0) ≅ TLCat.obj k δ (cond c 1 0)) :=
        Quotient.exact (congrArg Subtype.val hbc)
      cases b <;> cases c
      · rfl
      · exact ((TLCat.isEmpty_iso_of_odd (m := 0) (n := 1) (by decide)).false e).elim
      · exact ((TLCat.isEmpty_iso_of_odd (m := 1) (n := 0) (by decide)).false e).elim
      · rfl
    · rintro ⟨x, hx⟩
      have hb : ∃ b : Bool, x.out = TLCat.obj k δ (cond b 1 0) := by
        rcases (TLCat.simple_obj_iff hδ x.out).1 hx with h | h
        · exact ⟨false, h⟩
        · exact ⟨true, h⟩
      obtain ⟨b, hb⟩ := hb
      refine ⟨b, Subtype.ext ?_⟩
      change (⟦TLCat.obj k δ (cond b 1 0)⟧ : Quotient (isIsomorphicSetoid (TLCat k δ))) = x
      rw [← hb]
      exact Quotient.out_eq x
  rw [← Nat.card_congr (Equiv.ofBijective E hE), Nat.card_eq_fintype_card, Fintype.card_bool]

end TemperleyLiebB
