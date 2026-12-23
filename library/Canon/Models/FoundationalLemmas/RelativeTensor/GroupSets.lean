import Canon.Models.FoundationalLemmas.RelativeTensor.BalancedColimit
import Mathlib.Algebra.Group.Action.Opposite

/-!
# The relative tensor product of a right and a left action is the balanced product

In the types with the cartesian product a monoid `G` is an algebra, a set `M` with a right
action and a set `N` with a left action are a pair of modules over it, and their relative tensor
product is the balanced product: the quotient of `M × N` by `(m · g, n) ∼ (m, g · n)`.  Here `G`
need not be commutative, so the two sides of the bar construction are told apart.

## Main definitions and results

* `FoundationalLemmas.Collage`: the category with hom-types `M`, `G`, `N` and the balanced product.
* `FoundationalLemmas.Balanced`: the balanced product.
* `FoundationalLemmas.exists_isRelativeTensorProduct_balanced`: it is the relative tensor product.
* `FoundationalLemmas.balanced_mk_eq_iff_mul_eq`: over itself, acting on both sides, `G` has the
  product as the only invariant of a pair, so the order of the factors is seen.
* `FoundationalLemmas.balanced_eq_iff`: two pairs are identified exactly through the relation.
-/

open CategoryTheory SSet Simplicial Limits InfinityCat

noncomputable section

namespace FoundationalLemmas

variable (G M N : Type) [Monoid G] [MulAction Gᵐᵒᵖ M] [MulAction G N]

/-- The generating relation of the balanced product: `(m, g · n)` and `(m · g, n)`. -/
def BalancedRel (s s' : M × N) : Prop :=
  ∃ g : G, MulOpposite.op g • s.1 = s'.1 ∧ g • s'.2 = s.2

/-- The balanced product `M ×_G N`. -/
def Balanced : Type := Quot (BalancedRel G M N)

/-- The class of a pair in the balanced product. -/
def Balanced.mk (m : M) (n : N) : Balanced G M N := Quot.mk _ (m, n)

/-- Two pairs have the same class exactly when they are related by a chain of the relation. -/
theorem balanced_eq_iff (s s' : M × N) :
    Balanced.mk G M N s.1 s.2 = Balanced.mk G M N s'.1 s'.2 ↔
      Relation.EqvGen (BalancedRel G M N) s s' :=
  Quot.eq

/-- The category with three objects whose hom-types are `M`, `G`, `N` and their balanced
product. -/
inductive Collage : Type
  | left
  | middle
  | right

/-- The hom-types of the collage. -/
abbrev Collage.Hom : Collage → Collage → Type
  | .left, .left => PUnit
  | .left, .middle => M
  | .left, .right => Balanced G M N
  | .middle, .middle => G
  | .middle, .right => N
  | .right, .right => PUnit
  | _, _ => PEmpty

/-- The composition of the collage: the product of `G` and its two actions. -/
def Collage.comp : {a b c : Collage} → Collage.Hom G M N a b → Collage.Hom G M N b c →
    Collage.Hom G M N a c
  | .left, .left, _, _, f => f
  | .left, .middle, .left, _, f => f.elim
  | .left, .middle, .middle, m, g => MulOpposite.op g • m
  | .left, .middle, .right, m, n => Balanced.mk G M N m n
  | .left, .right, .left, _, f => f.elim
  | .left, .right, .middle, _, f => f.elim
  | .left, .right, .right, q, _ => q
  | .middle, .left, _, f, _ => f.elim
  | .middle, .middle, .left, _, f => f.elim
  | .middle, .middle, .middle, g, h => g * h
  | .middle, .middle, .right, g, n => g • n
  | .middle, .right, .left, _, f => f.elim
  | .middle, .right, .middle, _, f => f.elim
  | .middle, .right, .right, n, _ => n
  | .right, .left, _, f, _ => f.elim
  | .right, .middle, _, f, _ => f.elim
  | .right, .right, _, _, f => f

/-- The identities of the collage. -/
def Collage.id : (a : Collage) → Collage.Hom G M N a a
  | .left => PUnit.unit
  | .middle => (1 : G)
  | .right => PUnit.unit

/-- The collage of `M`, `G` and `N` is a category. -/
@[reducible] def collageCategory : Category.{0} Collage where
  Hom := Collage.Hom G M N
  id := Collage.id G M N
  comp f g := Collage.comp G M N f g
  id_comp {a b} f := by
    cases a <;> cases b <;> first
      | rfl
      | exact f.elim
      | exact one_mul _
      | exact one_smul G (show N from f)
  comp_id {a b} f := by
    cases a <;> cases b <;> first
      | rfl
      | exact f.elim
      | exact mul_one _
      | exact one_smul Gᵐᵒᵖ (show M from f)
  assoc {a b c d} f g h := by
    cases a <;> cases b <;> cases c <;> cases d <;> first
      | rfl
      | exact f.elim
      | exact g.elim
      | exact h.elim
      | exact mul_assoc _ _ _
      | exact mul_smul (show G from f) (show G from g) (show N from h)
      | exact (mul_smul (MulOpposite.op (show G from h)) (MulOpposite.op (show G from g))
          (show M from f)).symm
      | exact (Quot.sound (r := BalancedRel G M N) (a := (f, Collage.comp G M N g h))
          ⟨g, rfl, rfl⟩).symm

/-- **The balanced product is the relative tensor product.**  In the types with the cartesian
product there is an algebra over the cellular objects over `[2]` given by a right `G`-set `M`,
the monoid `G` and a left `G`-set `N`, and `M ×_G N` is a relative tensor product of it. -/
theorem exists_isRelativeTensorProduct_balanced :
    ∃ x : (deltaUnderlying 1 (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) : SSet.{1}) _⦋0⦌,
      IsRelativeTensorProduct (pullback.snd TypeProd.proj (NDelta.cut.{1} 1))
          (@Chain.alg Collage (collageCategory G M N) DeltaN.two
            ![Collage.left, Collage.middle, Collage.right]) x ∧
      nerveEquiv ((pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app (Opposite.op ⦋0⦌) x.1) =
        TypeProd.single.obj (Balanced G M N) := by
  let _ := collageCategory G M N
  let v : Fin 3 → Collage := ![Collage.left, Collage.middle, Collage.right]
  obtain ⟨hk⟩ := Chain.nonempty_isColimit_chainCocone (v := v)
    (fun q : Balanced G M N => by
      induction q using Quot.ind with
      | mk s => exact ⟨s.1, s.2, rfl⟩)
    (fun (a a' : M) (b b' : N) (h : Balanced.mk G M N a b = Balanced.mk G M N a' b') =>
      (balanced_eq_iff G M N (a, b) (a', b')).1 h)
  obtain ⟨x, hx, hval⟩ := Chain.exists_isRelativeTensorProduct (Chain.chainCocone v) hk
  exact ⟨x, hx, hval⟩

/-- In the balanced product an element of `G` moves from the right of the first factor to the
left of the second. -/
theorem balanced_mk_smul (g : G) (m : M) (n : N) :
    Balanced.mk G M N (MulOpposite.op g • m) n = Balanced.mk G M N m (g • n) :=
  (Quot.sound ⟨g, rfl, rfl⟩).symm

/-- For `M = N = G` with the multiplications as actions two pairs have the same class exactly
when they have the same product, in this order: `G ×_G G` is `G`. -/
theorem balanced_mk_eq_iff_mul_eq (H : Type) [Monoid H] (a a' b b' : H) :
    Balanced.mk H H H a b = Balanced.mk H H H a' b' ↔ a * b = a' * b' := by
  have key : ∀ c d : H, Balanced.mk H H H c d = Balanced.mk H H H 1 (c * d) := fun c d => by
    have h := balanced_mk_smul H H H c 1 d
    simpa using h
  refine ⟨fun h => congrArg (Quot.lift (fun s : H × H => s.1 * s.2) ?_) h,
    fun h => by rw [key a b, key a' b', h]⟩
  rintro s s' ⟨g, h₁, h₂⟩
  rw [← h₁, ← h₂]
  simp [mul_assoc]

end FoundationalLemmas
