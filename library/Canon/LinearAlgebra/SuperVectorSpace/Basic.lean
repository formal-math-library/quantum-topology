import Canon.CategoryTheory.Presentable.DGCategory.Conventions
import Canon.CategoryTheory.Monoidal.Symmetric.Super
import Canon.CategoryTheory.Monoidal.Braided.Reverse
import Canon.NumberTheory.FunctionField.EpsilonFactor
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.TensorProduct.Graded.External
import Mathlib.LinearAlgebra.Trace

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.SuperVect

variable {k : Type u} [Field k]

/-- The *supertrace* of an even endomorphism `f` of a super vector space `X = X₀ ⊕ X₁`:
`str f = tr(f|X₀) - tr(f|X₁)`, Mathlib's `LinearMap.trace` on each part (which is `0` on an
infinite-dimensional part). The categorical trace of `f` in the symmetric monoidal category
`SuperVect k` is this supertrace.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.5.3, unnumbered.
Catalogue: rt-def-supervector-space. -/
def supertrace {X : SuperVect k} (f : X ⟶ X) : k :=
  let g : ∀ i, (X : GradedObject (ZMod 2) (ModuleCat.{u} k)) i ⟶
      (X : GradedObject (ZMod 2) (ModuleCat.{u} k)) i := f
  LinearMap.trace k _ (g 0).hom - LinearMap.trace k _ (g 1).hom

variable (k) in
/-- The property of a super vector space `X = X₀ ⊕ X₁` of being finitely generated: both `X₀` and
`X₁` are finite-dimensional; equivalently, the total module `X₀ ⊕ X₁` is `Module.Finite` over `k`.
Only for `k` a field: the source's `k` is a commutative ring, but `SuperVect k` is built over
`[Field k]`; the general commutative-ring case of the source's §6 is not covered.
See more: Mirković–Vilonen, Geometric Langlands duality and representations of algebraic groups over
commutative rings, §6, p. 19, prose.
Catalogue: rt-not-category-super-vector-spaces-super-modules. -/
def isFinite : ObjectProperty (SuperVect k) := fun X =>
  ∀ i, Module.Finite k ((X : GradedObject (ZMod 2) (ModuleCat.{u} k)) i)

/-- Finitely generated super vector spaces contain the unit `k = k ⊕ 0` and are closed under
`(X ⊗ Y)ₙ = ⨁_{i + j = n} Xᵢ ⊗ Yⱼ`, so they form a full monoidal (and symmetric) subcategory.
Only for `k` a field: the source's `k` is a commutative ring, but `SuperVect k` is built over
`[Field k]`; the general commutative-ring case of the source's §6 is not covered.
See more: Mirković–Vilonen, Geometric Langlands duality and representations of algebraic groups over
commutative rings, §6, p. 19, prose.
Catalogue: rt-not-category-super-vector-spaces-super-modules. -/
instance : (isFinite k).IsMonoidal where
  prop_unit i := by
    by_cases hi : i = 0
    · subst hi
      have : Module.Finite k (𝟙_ (ModuleCat.{u} k)) := Module.Finite.self k
      exact Module.Finite.equiv
        (GradedObject.singleObjApplyIso (0 : ZMod 2) (𝟙_ (ModuleCat.{u} k))).toLinearEquiv.symm
    · have hs := ModuleCat.subsingleton_of_isZero
        (GradedObject.isInitialSingleObjApply (0 : ZMod 2) (𝟙_ (ModuleCat.{u} k)) i hi).isZero
      exact Module.Finite.of_surjective (0 : k →ₗ[k] _) fun _ => ⟨0, @Subsingleton.elim _ hs _ _⟩
  prop_tensor X Y hX hY n := by
    classical
    refine (Module.Finite.equiv_iff (ModuleCat.coprodIsoDirectSum _).toLinearEquiv).2 ?_
    refine @Module.Finite.instDirectSum _ _ _ _ _ _ _ fun p => ?_
    have := hX p.1.1
    have := hY p.1.2
    exact (inferInstance : Module.Finite k (TensorProduct k
      ((X : GradedObject (ZMod 2) (ModuleCat.{u} k)) p.1.1)
      ((Y : GradedObject (ZMod 2) (ModuleCat.{u} k)) p.1.2)))

variable (k) in
/-- `Mod_k^ε`: the symmetric monoidal category of finitely generated `ZMod 2`-graded (super)
`k`-modules, the full subcategory of `SuperVect k` on `isFinite`, with the tensor product and the
Koszul commutativity constraint `x ⊗ y ↦ (-1)^{|x||y|} y ⊗ x` of `SuperVect k`
(`SuperVect.koszulBraiding`, in `Canon.CategoryTheory.Monoidal.Braided.Reverse`).
Only for `k` a field; the source's `k` is a commutative ring. The general case of the
source's §6 (flat and free modules over `k`) is not covered.
See more: Mirković–Vilonen, Geometric Langlands duality and representations of algebraic groups over
commutative rings, §6, p. 19, prose.
Catalogue: rt-not-category-super-vector-spaces-super-modules. -/
abbrev FG : Type (u + 1) := (isFinite k).FullSubcategory

end CategoryTheory.SuperVect

/-- The group `ε(B)` attached to a set `B` (meant: with two elements): the functions `f : B → ℤ`
with `f b' = -f b` for `b ≠ b'`. For `B = {b, b'}` it is the anti-diagonal copy of `ℤ` in `ℤ^B`,
and `epsilonGroup.eval b`, `epsilonGroup.eval b'` are its two opposite isomorphisms with `ℤ`.
See more: Deligne, La conjecture de Weil II, §3.1.2, unnumbered notation before Cas (a).
Catalogue: rt-not-group-attached-two-element-set-b. -/
def epsilonGroup (B : Type*) : AddSubgroup (B → ℤ) where
  carrier := {f | ∀ b b', b ≠ b' → f b' = -f b}
  add_mem' := by
    intro f g hf hg b b' h
    show f b' + g b' = -(f b + g b)
    rw [hf b b' h, hg b b' h, neg_add]
  zero_mem' := by
    intro b b' _
    show (0 : ℤ) = -0
    rw [neg_zero]
  neg_mem' := by
    intro f hf b b' h
    show -f b' = - -f b
    rw [hf b b' h]

/-- The identification `ε(B) → ℤ` indexed by `b ∈ B`: evaluation at `b`. For `B` with two
elements it is an isomorphism, and the two of them are opposite.
See more: Deligne, La conjecture de Weil II, §3.1.2, unnumbered notation before Cas (a).
Catalogue: rt-not-group-attached-two-element-set-b. -/
def epsilonGroup.eval {B : Type*} (b : B) : epsilonGroup B →+ ℤ :=
  AddMonoidHom.mk' (fun f => f.1 b) fun _ _ => rfl

/-- `FDRep E G` has finite limits and zero morphisms, hence a zero object; complexes concentrated
in one degree (`HomologicalComplex.single`) need it.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, equation (13.2), p. 280.
Catalogue: rt-not-notation-q-b. -/
instance FDRep.hasZeroObject {E G : Type u} [Field E] [Monoid G] : HasZeroObject (FDRep E G) :=
  hasZeroObject_of_hasTerminal_object

/-- The notation `Qℓ(a,b] := Qℓ(a/2)[b]` over `Spec F_q`: the line `Qℓ(a/2) = E(χ^a)`, on which the
geometric Frobenius `F` acts by `χ(F)^a` (so by `q^{-a/2}`, as `χ(F)² = q⁻¹`), placed in degree `0`
and shifted by `b`, hence concentrated in degree `-b`. For `a = 2`, `F` acts by `q⁻¹`, as on the
integral twist `Qℓ(1)`. The parameter `χ` carries the choice of `√q` (as `χ(F)⁻¹`); the half in
`a/2` follows the display (13.2), not the gloss in the text right after it.
Not claimed: a half Tate character is pinned at `F` alone, with no continuity, so off the subgroup
generated by `F` its square need not be the character of `Qℓ(1)`, and `Qℓ(2,0] ≅ Qℓ(1)` is claimed
only at `F`. Not reached: `Qℓ(a,b]` on a variety `X` over `F_q` (the pullback of this complex along
`X → Spec F_q`, twists of sheaves being pullback and tensor); Mathlib has no `ℓ`-adic sheaves.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, equation (13.2), p. 280.
Catalogue: rt-not-notation-q-b. -/
def FiniteField.halfTwistShift {E K Ω : Type u} [Field E] [Field K] [Fintype K] [Field Ω]
    [Algebra K Ω] [Algebra.IsAlgebraic K Ω] (χ : FiniteField.HalfTateCharacter E K Ω) (a b : ℤ) :
    CochainComplex (FDRep E Gal(Ω/K)) ℤ :=
  ((HomologicalComplex.single (FDRep E Gal(Ω/K)) (ComplexShape.up ℤ) 0).obj
    (FDRep.ofCharacter (χ.toMonoidHom ^ a)))⟦b⟧
