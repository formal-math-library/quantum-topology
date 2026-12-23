/-
Strict monoidal linear categories on the natural numbers.
-/
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Linear categories of strands

A category of strands has the natural numbers as objects, addition as the tensor product of
objects, modules of morphisms and bilinear composition and tensor product. The full subcategory
on the tensor powers of one object of a linear monoidal category gives one.

* `LinearStrandCat`: the structure.
* `LinearStrandCat.cst`: a morphism moved along equalities of its source and target.
-/

universe u v

/-- A linear strict monoidal category whose objects are the natural numbers, with addition as the
tensor product. -/
structure LinearStrandCat (k : Type u) [CommRing k] where
  /-- the morphisms from `a` strands to `b` strands -/
  Hom : ℕ → ℕ → Type v
  [addCommGroup : ∀ a b, AddCommGroup (Hom a b)]
  [module : ∀ a b, Module k (Hom a b)]
  /-- the identity -/
  one : ∀ a, Hom a a
  /-- the composition: `comp g f` is `f` followed by `g` -/
  comp : ∀ {a b c}, Hom b c →ₗ[k] Hom a b →ₗ[k] Hom a c
  /-- the tensor product -/
  tens : ∀ {a b c d}, Hom a b →ₗ[k] Hom c d →ₗ[k] Hom (a + c) (b + d)
  /-- the identity of the target is neutral -/
  one_comp : ∀ {a b} (f : Hom a b), comp (one b) f = f
  /-- the identity of the source is neutral -/
  comp_one : ∀ {a b} (f : Hom a b), comp f (one a) = f
  /-- composition is associative -/
  comp_assoc : ∀ {a b c d} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    comp (comp h g) f = comp h (comp g f)
  /-- the tensor product of identities is an identity -/
  tens_one : ∀ a b, tens (one a) (one b) = one (a + b)
  /-- the interchange law -/
  comp_tens : ∀ {a b c a' b' c'} (g : Hom b c) (f : Hom a b) (g' : Hom b' c') (f' : Hom a' b'),
    tens (comp g f) (comp g' f') = comp (tens g g') (tens f f')
  /-- the empty strand is neutral on the left -/
  one_tens : ∀ {a b} (f : Hom a b), HEq (tens (one 0) f) f
  /-- the empty strand is neutral on the right -/
  tens_one_zero : ∀ {a b} (f : Hom a b), tens f (one 0) = f
  /-- the tensor product is associative -/
  tens_assoc : ∀ {a b c d e g} (f : Hom a b) (f' : Hom c d) (f'' : Hom e g),
    HEq (tens (tens f f') f'') (tens f (tens f' f''))

namespace LinearStrandCat

variable {k : Type u} [CommRing k] (S : LinearStrandCat.{u, v} k)

instance instAddCommGroupHom (a b : ℕ) : AddCommGroup (S.Hom a b) := S.addCommGroup a b

instance instModuleHom (a b : ℕ) : Module k (S.Hom a b) := S.module a b

/-- A morphism moved along equalities of its source and target. -/
def cst {a b a' b' : ℕ} (ha : a = a') (hb : b = b') : S.Hom a b →ₗ[k] S.Hom a' b' :=
  ha ▸ hb ▸ LinearMap.id

/-- A morphism moved along trivial equalities is itself. -/
@[simp]
theorem cst_rfl {a b : ℕ} (ha : a = a) (hb : b = b) (f : S.Hom a b) : S.cst ha hb f = f := rfl

/-- Two moves are one. -/
@[simp]
theorem cst_cst {a b a' b' a'' b'' : ℕ} (ha : a = a') (hb : b = b') (ha' : a' = a'')
    (hb' : b' = b'') (f : S.Hom a b) :
    S.cst ha' hb' (S.cst ha hb f) = S.cst (ha.trans ha') (hb.trans hb') f := by
  subst ha hb ha' hb'; rfl

/-- A heterogeneous equality of morphisms is an equality up to a move. -/
theorem eq_cst_of_heq {a b a' b' : ℕ} (ha : a = a') (hb : b = b') {f : S.Hom a b}
    {g : S.Hom a' b'} (h : HEq f g) : S.cst ha hb f = g := by
  subst ha hb; exact eq_of_heq h

/-- A move that is undone. -/
theorem cst_eq_iff {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (f : S.Hom a b)
    (g : S.Hom a' b') : S.cst ha hb f = g ↔ f = S.cst ha.symm hb.symm g := by
  subst ha hb; rfl

/-- A move of the source passes through a composition. -/
theorem comp_cst_right {a b c a' : ℕ} (ha : a = a') (g : S.Hom b c) (f : S.Hom a b) :
    S.comp g (S.cst ha rfl f) = S.cst ha rfl (S.comp g f) := by
  subst ha; rfl

/-- A move of the target passes through a composition. -/
theorem comp_cst_left {a b c c' : ℕ} (hc : c = c') (g : S.Hom b c) (f : S.Hom a b) :
    S.comp (S.cst rfl hc g) f = S.cst rfl hc (S.comp g f) := by
  subst hc; rfl

/-- A move of the first factor passes through a tensor product. -/
theorem tens_cst_left {a b c d a' b' : ℕ} (ha : a = a') (hb : b = b') (f : S.Hom a b)
    (g : S.Hom c d) :
    S.tens (S.cst ha hb f) g = S.cst (by rw [ha]) (by rw [hb]) (S.tens f g) := by
  subst ha hb; rfl

/-- A move of the second factor passes through a tensor product. -/
theorem tens_cst_right {a b c d c' d' : ℕ} (hc : c = c') (hd : d = d') (f : S.Hom a b)
    (g : S.Hom c d) :
    S.tens f (S.cst hc hd g) = S.cst (by rw [hc]) (by rw [hd]) (S.tens f g) := by
  subst hc hd; rfl

/-- The empty strand is neutral on the left, up to a move. -/
theorem one_tens' {a b : ℕ} (f : S.Hom a b) :
    S.tens (S.one 0) f = S.cst (Nat.zero_add a).symm (Nat.zero_add b).symm f :=
  ((S.eq_cst_of_heq _ _ (S.one_tens f).symm)).symm

/-- The tensor product is associative, up to a move. -/
theorem tens_assoc' {a b c d e g : ℕ} (f : S.Hom a b) (f' : S.Hom c d) (f'' : S.Hom e g) :
    S.tens (S.tens f f') f'' =
      S.cst (Nat.add_assoc a c e).symm (Nat.add_assoc b d g).symm (S.tens f (S.tens f' f'')) :=
  ((S.eq_cst_of_heq _ _ (S.tens_assoc f f' f'').symm)).symm

/-- An identity moved to an equal object is an identity. -/
theorem cst_one {a a' : ℕ} (h h' : a = a') : S.cst h h' (S.one a) = S.one a' := by
  subst h; rfl

/-- The identity on a sum of objects, on the left of a tensor product. -/
theorem one_add_tens {a b : ℕ} (c d : ℕ) (f : S.Hom a b) :
    S.tens (S.one (c + d)) f =
      S.cst (Nat.add_assoc c d a).symm (Nat.add_assoc c d b).symm
        (S.tens (S.one c) (S.tens (S.one d) f)) := by
  rw [← S.tens_one, S.tens_assoc']

end LinearStrandCat
