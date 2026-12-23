import Canon.Other.Proofs.DiagramAlgebra.KLR.Basic

/-!
# Webster's tensor product algebras

For a list `lam` of dominant weights, Stendhal diagrams have one red strand for each weight, in
that order, and black strands coloured by the vertices `i : I`, with dots on the latter. Modulo
local relations they form the algebra `T̃^lam`; dividing by the violated diagrams gives the tensor
product algebra `T^lam`. Both split by the number `ν i` of black strands of each colour.

A dominant weight enters only by its values on the simple coroots, so it is given by them.

## Main definitions

* `Canon.Stendhal.Triple ν ℓ`: the arrangements of black and red strands along a line.
* `Canon.Stendhal.Rel P lam ν`, `Canon.StendhalAlgebra P lam ν`: the algebra `T̃^lam`.
* `Canon.TensorProductAlgebra P lam ν`: its quotient `T^lam` by the violated diagrams.
-/

noncomputable section

namespace Canon

universe u v

variable {I : Type u}

namespace Stendhal

/-- A Stendhal triple with `ℓ` red strands and black strands of colour content `ν`, read across a
horizontal line from left to right: `some i` stands for a black strand of colour `i` and `none`
for a red one. The black colours are the sequence `i`, the `m`-th `none` is labelled by the
`m`-th weight, and `κ m` is the number of black strands before it.


-/
@[ext]
structure Triple (ν : I →₀ ℕ) (ℓ : ℕ) : Type u where
  /-- The strands, from left to right. -/
  val : List (Option I)
  coe_val : (val : Multiset (Option I)) =
    (Finsupp.toMultiset ν).map some + Multiset.replicate ℓ none

namespace Triple

variable {ν : I →₀ ℕ} {ℓ : ℕ}

instance : Finite (Triple ν ℓ) := by
  classical
  let S := ((Finsupp.toMultiset ν).map some + Multiset.replicate ℓ none).lists.toFinset
  refine Finite.of_injective (fun w : Triple ν ℓ => (⟨w.1, ?_⟩ : {l // l ∈ S})) fun w z h => ?_
  · rw [Multiset.mem_toFinset, Multiset.mem_lists_iff, ← w.2]; rfl
  · exact Triple.ext (congrArg Subtype.val h)

noncomputable instance : Fintype (Triple ν ℓ) := Fintype.ofFinite _

@[simp] lemma length_eq (w : Triple ν ℓ) : w.1.length = KLR.size ν + ℓ := by
  rw [← Multiset.coe_card, w.2, Multiset.card_add, Multiset.card_map, Multiset.card_replicate,
    KLR.size]

/-- The triple with the strands in positions `a` and `a + 1` interchanged. -/
def swap (w : Triple ν ℓ) (a : ℕ) : Triple ν ℓ :=
  ⟨KLR.swapAt w.1 a, by rw [← w.2, Multiset.coe_eq_coe]; exact KLR.swapAt_perm _ _⟩

lemma swap_val_append {w : Triple ν ℓ} {l₁ l₂ : List (Option I)} {p q : Option I} {a : ℕ}
    (hw : w.1 = l₁ ++ p :: q :: l₂) (ha : a = l₁.length) :
    (w.swap a).1 = l₁ ++ q :: p :: l₂ := by
  subst ha
  show KLR.swapAt w.1 l₁.length = _
  rw [hw, KLR.swapAt_append]

/-- A triple is violated when its leftmost strand is black. -/
def IsViolated (w : Triple ν ℓ) : Prop :=
  ∃ i l, w.1 = some i :: l

end Triple

/-- The number of red strands in a list of strands, which is the label of the next one. -/
def redCount : List (Option I) → ℕ
  | [] => 0
  | none :: l => redCount l + 1
  | some _ :: l => redCount l

variable {k : Type v} [CommRing k] {D : CartanDatum I} (P : KLRParameters D k) {ℓ : ℕ}
  (lam : Fin ℓ → I → ℕ) (ν : I →₀ ℕ)

/-- The type of generators: vertical strands, dots and crossings. -/
abbrev Gen (ν : I →₀ ℕ) (ℓ : ℕ) : Type u := Triple ν ℓ ⊕ ℕ ⊕ ℕ

/-- The generator of vertical strands. -/
@[match_pattern] abbrev Gen.e {ν : I →₀ ℕ} {ℓ : ℕ} (w : Triple ν ℓ) : Gen ν ℓ := Sum.inl w

/-- The generator of a dot on the strand in position `a`. -/
@[match_pattern] abbrev Gen.x {ν : I →₀ ℕ} {ℓ : ℕ} (a : ℕ) : Gen ν ℓ := Sum.inr (Sum.inl a)

/-- The generator of the crossing of the strands in positions `a` and `a + 1`. -/
@[match_pattern] abbrev Gen.tau {ν : I →₀ ℕ} {ℓ : ℕ} (a : ℕ) : Gen ν ℓ := Sum.inr (Sum.inr a)

open FreeAlgebra (ι)

open scoped Classical in
/-- The relations of `T̃^lam` in the colour content `ν`. Dots occur only on black strands and two
red strands never cross. Black strands satisfy the quiver Hecke relations; dots and black
crossings move through red strands, up to the correction for a red strand between two black
strands of one colour; a black strand of colour `i` and a red strand labelled `lam m` crossed
twice are `lam m i` dots on the black one. Patterns of neighbouring strands are read at the
bottom, the first standing in the position named in the generators.



-/
inductive Rel : FreeAlgebra k (Gen ν ℓ) → FreeAlgebra k (Gen ν ℓ) → Prop
  | e_mul_e (w z : Triple ν ℓ) :
      Rel (ι k (Gen.e w) * ι k (Gen.e z)) (if w = z then ι k (Gen.e w) else 0)
  | sum_e : Rel (∑ w : Triple ν ℓ, ι k (Gen.e w)) 1
  | x_out (a : ℕ) (h : KLR.size ν + ℓ ≤ a) : Rel (ι k (Gen.x a)) 0
  | tau_out (a : ℕ) (h : KLR.size ν + ℓ ≤ a + 1) : Rel (ι k (Gen.tau a)) 0
  | x_mul_e (a : ℕ) (w : Triple ν ℓ) :
      Rel (ι k (Gen.x a) * ι k (Gen.e w)) (ι k (Gen.e w) * ι k (Gen.x a))
  | tau_mul_e (a : ℕ) (w : Triple ν ℓ) :
      Rel (ι k (Gen.tau a) * ι k (Gen.e w)) (ι k (Gen.e (w.swap a)) * ι k (Gen.tau a))
  | x_red (w : Triple ν ℓ) (l₁ l₂ : List (Option I)) (hw : w.1 = l₁ ++ none :: l₂) :
      Rel (ι k (Gen.x l₁.length) * ι k (Gen.e w)) 0
  | tau_red (w : Triple ν ℓ) (l₁ l₂ : List (Option I)) (hw : w.1 = l₁ ++ none :: none :: l₂) :
      Rel (ι k (Gen.tau l₁.length) * ι k (Gen.e w)) 0
  | x_mul_x (a b : ℕ) : Rel (ι k (Gen.x a) * ι k (Gen.x b)) (ι k (Gen.x b) * ι k (Gen.x a))
  | tau_mul_tau (a b : ℕ) (h : a + 1 < b) :
      Rel (ι k (Gen.tau a) * ι k (Gen.tau b)) (ι k (Gen.tau b) * ι k (Gen.tau a))
  | tau_mul_x (a b : ℕ) (h : b ≠ a) (h' : b ≠ a + 1) :
      Rel (ι k (Gen.tau a) * ι k (Gen.x b)) (ι k (Gen.x b) * ι k (Gen.tau a))
  | tau_mul_x_left (w : Triple ν ℓ) (l₁ l₂ : List (Option I)) (p q : Option I)
      (hw : w.1 = l₁ ++ p :: q :: l₂) :
      Rel ((ι k (Gen.tau l₁.length) * ι k (Gen.x l₁.length) -
          ι k (Gen.x (l₁.length + 1)) * ι k (Gen.tau l₁.length)) * ι k (Gen.e w))
        (if p = q ∧ p ≠ none then ι k (Gen.e w) else 0)
  | x_mul_tau_left (w : Triple ν ℓ) (l₁ l₂ : List (Option I)) (p q : Option I)
      (hw : w.1 = l₁ ++ p :: q :: l₂) :
      Rel ((ι k (Gen.x l₁.length) * ι k (Gen.tau l₁.length) -
          ι k (Gen.tau l₁.length) * ι k (Gen.x (l₁.length + 1))) * ι k (Gen.e w))
        (if p = q ∧ p ≠ none then ι k (Gen.e w) else 0)
  | tau_sq_black (w : Triple ν ℓ) (l₁ l₂ : List (Option I)) (i j : I)
      (hw : w.1 = l₁ ++ some i :: some j :: l₂) :
      Rel (ι k (Gen.tau l₁.length) * ι k (Gen.tau l₁.length) * ι k (Gen.e w))
        (KLR.evalPair (P.Q i j) (ι k (Gen.x l₁.length)) (ι k (Gen.x (l₁.length + 1))) *
          ι k (Gen.e w))
  | tau_sq_black_red (w : Triple ν ℓ) (l₁ l₂ : List (Option I)) (i : I) (m : Fin ℓ)
      (hw : w.1 = l₁ ++ some i :: none :: l₂) (hm : redCount l₁ = m) :
      Rel (ι k (Gen.tau l₁.length) * ι k (Gen.tau l₁.length) * ι k (Gen.e w))
        (ι k (Gen.x l₁.length) ^ lam m i * ι k (Gen.e w))
  | tau_sq_red_black (w : Triple ν ℓ) (l₁ l₂ : List (Option I)) (i : I) (m : Fin ℓ)
      (hw : w.1 = l₁ ++ none :: some i :: l₂) (hm : redCount l₁ = m) :
      Rel (ι k (Gen.tau l₁.length) * ι k (Gen.tau l₁.length) * ι k (Gen.e w))
        (ι k (Gen.x (l₁.length + 1)) ^ lam m i * ι k (Gen.e w))
  | braid_black (w : Triple ν ℓ) (l₁ l₂ : List (Option I)) (i j l : I)
      (hw : w.1 = l₁ ++ some i :: some j :: some l :: l₂) :
      Rel ((ι k (Gen.tau l₁.length) * ι k (Gen.tau (l₁.length + 1)) *
            ι k (Gen.tau l₁.length) -
          ι k (Gen.tau (l₁.length + 1)) * ι k (Gen.tau l₁.length) *
            ι k (Gen.tau (l₁.length + 1))) * ι k (Gen.e w))
        (if i = l then KLR.dividedDiff (P.Q i j) (ι k (Gen.x l₁.length))
          (ι k (Gen.x (l₁.length + 1))) (ι k (Gen.x (l₁.length + 2))) * ι k (Gen.e w) else 0)
  | braid_red_middle (w : Triple ν ℓ) (l₁ l₂ : List (Option I)) (i l : I) (m : Fin ℓ)
      (hw : w.1 = l₁ ++ some i :: none :: some l :: l₂) (hm : redCount l₁ = m) :
      Rel ((ι k (Gen.tau l₁.length) * ι k (Gen.tau (l₁.length + 1)) *
            ι k (Gen.tau l₁.length) -
          ι k (Gen.tau (l₁.length + 1)) * ι k (Gen.tau l₁.length) *
            ι k (Gen.tau (l₁.length + 1))) * ι k (Gen.e w))
        (if i = l then (∑ c ∈ Finset.range (lam m i), ι k (Gen.x l₁.length) ^ c *
          ι k (Gen.x (l₁.length + 2)) ^ (lam m i - 1 - c)) * ι k (Gen.e w) else 0)
  | braid_red_outer (w : Triple ν ℓ) (l₁ l₂ : List (Option I)) (p q r : Option I)
      (hw : w.1 = l₁ ++ p :: q :: r :: l₂) (h : p = none ∨ r = none) :
      Rel ((ι k (Gen.tau l₁.length) * ι k (Gen.tau (l₁.length + 1)) *
            ι k (Gen.tau l₁.length) -
          ι k (Gen.tau (l₁.length + 1)) * ι k (Gen.tau l₁.length) *
            ι k (Gen.tau (l₁.length + 1))) * ι k (Gen.e w)) 0

end Stendhal

open Stendhal

variable {k : Type v} [CommRing k] {D : CartanDatum I} (P : KLRParameters D k) {ℓ : ℕ}
  (lam : Fin ℓ → I → ℕ) (ν : I →₀ ℕ)

/-- The algebra `T̃^lam` of Stendhal diagrams with red strands labelled by `lam`, from left to
right, and black strands of colour content `ν`, modulo the local relations. It is generated by
the vertical strands of each Stendhal triple, dots and crossings.



-/
def StendhalAlgebra : Type (max u v) := RingQuot (Stendhal.Rel P lam ν)

namespace StendhalAlgebra

instance : Ring (StendhalAlgebra P lam ν) := inferInstanceAs (Ring (RingQuot _))

instance : Algebra k (StendhalAlgebra P lam ν) := inferInstanceAs (Algebra k (RingQuot _))

/-- The quotient map from the free algebra. -/
def mk : FreeAlgebra k (Gen ν ℓ) →ₐ[k] StendhalAlgebra P lam ν :=
  RingQuot.mkAlgHom k _

lemma mk_rel {a b : FreeAlgebra k (Gen ν ℓ)} (h : Stendhal.Rel P lam ν a b) :
    mk P lam ν a = mk P lam ν b :=
  RingQuot.mkAlgHom_rel k h

variable {ν}

/-- The idempotent `e(i, κ)`: vertical strands. -/
def e (w : Triple ν ℓ) : StendhalAlgebra P lam ν := mk P lam ν (FreeAlgebra.ι k (Gen.e w))

variable (ν)

/-- A dot on the strand in position `a`. -/
def x (a : ℕ) : StendhalAlgebra P lam ν := mk P lam ν (FreeAlgebra.ι k (Gen.x a))

/-- The crossing of the strands in positions `a` and `a + 1`. -/
def tau (a : ℕ) : StendhalAlgebra P lam ν := mk P lam ν (FreeAlgebra.ι k (Gen.tau a))

variable {P lam ν}

/-- The algebra map given by values of the generators satisfying the relations. -/
def lift {A : Type*} [Semiring A] [Algebra k A] (f : Gen ν ℓ → A)
    (h : ∀ ⦃a b⦄, Stendhal.Rel P lam ν a b → FreeAlgebra.lift k f a = FreeAlgebra.lift k f b) :
    StendhalAlgebra P lam ν →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k f, h⟩

@[simp] lemma lift_mk {A : Type*} [Semiring A] [Algebra k A] (f : Gen ν ℓ → A)
    (h : ∀ ⦃a b⦄, Stendhal.Rel P lam ν a b → FreeAlgebra.lift k f a = FreeAlgebra.lift k f b)
    (g : Gen ν ℓ) : lift f h (mk P lam ν (FreeAlgebra.ι k g)) = f g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ h _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Two algebra maps that agree on the generators are equal. -/
lemma algHom_ext {A : Type*} [Semiring A] [Algebra k A] {f g : StendhalAlgebra P lam ν →ₐ[k] A}
    (he : ∀ w, f (e P lam w) = g (e P lam w)) (hx : ∀ a, f (x P lam ν a) = g (x P lam ν a))
    (ht : ∀ a, f (tau P lam ν a) = g (tau P lam ν a)) : f = g := by
  refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun c => ?_))
  match c with
  | .e w => exact he w
  | .x a => exact hx a
  | .tau a => exact ht a

variable (P lam ν) in
/-- The vertical diagrams of violated triples are to be equal to zero. -/
def violatedRel (a b : StendhalAlgebra P lam ν) : Prop :=
  ∃ w : Triple ν ℓ, w.IsViolated ∧ a = e P lam w ∧ b = 0

end StendhalAlgebra

/-- Webster's tensor product algebra `T^lam`, in the part where the black strands have colour
content `ν`: the quotient of `T̃^lam` by the two-sided ideal generated by the violated diagrams,
those in which at some height a black strand is leftmost.



-/
def TensorProductAlgebra : Type (max u v) :=
  RingQuot (StendhalAlgebra.violatedRel P lam ν)

namespace TensorProductAlgebra

instance : Ring (TensorProductAlgebra P lam ν) := inferInstanceAs (Ring (RingQuot _))

instance : Algebra k (TensorProductAlgebra P lam ν) := inferInstanceAs (Algebra k (RingQuot _))

/-- The quotient map from `T̃^lam`. -/
def ofStendhal : StendhalAlgebra P lam ν →ₐ[k] TensorProductAlgebra P lam ν :=
  RingQuot.mkAlgHom k (StendhalAlgebra.violatedRel P lam ν)

variable {ν}

/-- The idempotent `e(i, κ)` in `T^lam`. -/
def e (w : Triple ν ℓ) : TensorProductAlgebra P lam ν :=
  ofStendhal P lam ν (StendhalAlgebra.e P lam w)

lemma e_eq_zero_of_isViolated {w : Triple ν ℓ} (h : w.IsViolated) : e P lam w = 0 :=
  (RingQuot.mkAlgHom_rel k (s := StendhalAlgebra.violatedRel P lam ν)
    ⟨w, h, rfl, rfl⟩).trans (map_zero _)

end TensorProductAlgebra

end Canon
