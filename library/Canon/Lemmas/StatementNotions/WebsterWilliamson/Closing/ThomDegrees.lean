import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.Thom

/-!
# The Thom isomorphism in single degrees

The Thom isomorphism of a sum of line bundles consists of isomorphisms of extension groups. They
respect the restriction to the zeros of fewer coordinates, inverse images and Chern classes.

## Main definitions

* `WebsterWilliamson.QuotientStack.lineSum.thomAt`: the isomorphism of extension groups.

## Main results

* `WebsterWilliamson.QuotientStack.lineSum.bijective_thomAt`
* `WebsterWilliamson.QuotientStack.lineSum.zerosMap_comp_thomAt`: the restriction to the zeros of
  fewer coordinates.
* `WebsterWilliamson.QuotientStack.lineSum.thomAt_comp_chern`: products with Chern classes.
* `WebsterWilliamson.QuotientStack.lineSum.zerosHom_comp_thomAt`: smooth maps.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {S T : QuotientStack k}

omit [IsAlgClosed F] in
theorem Classes.surjective_component (P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (b : ℤ)
    (n : ℕ) : Function.Surjective (component b n : Classes P →ₗ[ℤ_[ℓ]] _) :=
  fun y ↦ ⟨Pi.single b (Pi.single n y), by simp [component]⟩

namespace lineSum

variable {ι : Type} [Finite ι] {χ : ι → Character S} (hπ : (projection χ).IsSmooth) (I : Finset ι)
  {P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} (d : SmoothGerbe χ) {b b' b₁ b₁' : ℤ}
  {n n' n₁ n₁' : ℕ}

variable (P) in
/-- The Thom isomorphism of the extension groups for one twist and of one degree. -/
def thomAt (_ : b + I.card = b') (_ : n + 2 * I.card = n') :
    Ext P (constantSheaf F ℓ ∅ b) n →ₗ[ℤ_[ℓ]] Ext (zeros @hπ P I) (constantSheaf F ℓ ∅ b') n' :=
  Classes.part (thom c @hπ I P d) b n b' n'

theorem thomAt_apply (hb : b + I.card = b') (hn : n + 2 * I.card = n') (x : Classes P) :
    thomAt c @hπ I P d hb hn (x b n) = thom c @hπ I P d x b' n' :=
  (raises_thom c @hπ d).part_apply hb hn x

theorem bijective_thomAt (hb : b + I.card = b') (hn : n + 2 * I.card = n') :
    Function.Bijective (thomAt c @hπ I P d hb hn) :=
  (raises_thom c @hπ d).bijective_part hb hn (bijective_thom c @hπ d)

include c d in
variable {I} in
/-- There are no classes of low degree on the zeros of some coordinates. -/
theorem eq_zero_of_lt (hn : n < 2 * I.card) (y : Ext (zeros @hπ P I) (constantSheaf F ℓ ∅ b) n) :
    y = 0 :=
  (raises_thom c @hπ d).eq_zero_of_lt (bijective_thom c @hπ d) hn y

/-- The restriction to the zeros of one coordinate less is the product with the Chern class. -/
theorem zerosMap_comp_thomAt [DecidableEq ι] {s : ι} (hs : s ∉ I) (u : I ⟶ insert s I)
    (hb : b + (insert s I).card = b') (hn : n + 2 * (insert s I).card = n') (hb₁ : b + 1 = b₁)
    (hn₁ : n + 2 = n₁) (hb₁' : b₁ + I.card = b') (hn₁' : n₁ + 2 * I.card = n')
    (y : Ext P (constantSheaf F ℓ ∅ b) n) :
    (Ext.mk₀ (zerosMap @hπ P u)).comp (thomAt c @hπ (insert s I) P d hb hn y) (zero_add n') =
      thomAt c @hπ I P d hb₁' hn₁' (y.comp (c.chern (χ s) hb₁) hn₁) := by
  obtain ⟨x, rfl⟩ := Classes.surjective_component P b n y
  refine (congrArg (fun z ↦ (Ext.mk₀ (zerosMap @hπ P u)).comp z (zero_add n'))
    (thomAt_apply c @hπ _ d hb hn x)).trans ?_
  refine (congrFun (congrFun (comap_zerosMap_thom c @hπ d u x) b') n').trans ?_
  rw [Finset.insert_sdiff_cancel hs, Finset.prod_singleton, c.eval_X,
    ← thomAt_apply c @hπ I d hb₁' hn₁', c.mul_apply _ hb₁ hn₁]
  rfl

theorem thomAt_comp_chern (θ : Character S) (hb : b + I.card = b') (hn : n + 2 * I.card = n')
    (hb₁ : b + 1 = b₁) (hn₁ : n + 2 = n₁) (hb₁' : b₁ + I.card = b₁') (hn₁' : n₁ + 2 * I.card = n₁')
    (hb' : b' + 1 = b₁') (hn' : n' + 2 = n₁') (y : Ext P (constantSheaf F ℓ ∅ b) n) :
    thomAt c @hπ I P d hb₁' hn₁' (y.comp (c.chern θ hb₁) hn₁) =
      (thomAt c @hπ I P d hb hn y).comp (c.chern (θ.pullback (projection χ)) hb') hn' := by
  obtain ⟨x, rfl⟩ := Classes.surjective_component P b n y
  refine (congrArg _ (c.mul_apply θ hb₁ hn₁ x).symm).trans ?_
  rw [thomAt_apply, thom_mul, c.mul_apply _ hb' hn', ← thomAt_apply c @hπ I d hb hn]
  rfl

section Map

variable {χ' : ι → Character T} (hπ' : (projection χ').IsSmooth) {φ : Map S T} (hφ : φ.IsSmooth)
  {h : ∀ i, (χ' i).pullback φ = χ i} (hΦ : (map φ h).IsSmooth)
  {Q : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])} (f : P ⟶ (inverseImage hφ ℤ_[ℓ]).obj Q)
  (d' : SmoothGerbe χ')

/-- The Thom isomorphisms respect the inverse images for a smooth map. -/
theorem zerosHom_comp_thomAt (hb : b + I.card = b') (hn : n + 2 * I.card = n')
    (y : Ext Q (constantSheaf F ℓ ∅ b) n) :
    (Ext.mk₀ (zerosHom @hπ @hπ' @hφ @hΦ f I)).comp (extMap ℤ_[ℓ] (inverseImage hΦ ℤ_[ℓ]) (.refl _)
        (constantIso F hΦ ℓ b') n' (thomAt c @hπ' I Q d' hb hn y)) (zero_add n') =
      thomAt c @hπ I P d hb hn ((Ext.mk₀ f).comp (extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (.refl _)
        (constantIso F hφ ℓ b) n y) (zero_add n)) := by
  obtain ⟨x, rfl⟩ := Classes.surjective_component Q b n y
  refine Eq.trans ?_ (congrArg (thomAt c @hπ I P d hb hn)
    (Classes.comap_apply f (Classes.pull @hφ Q x)))
  rw [thomAt_apply, ← pullZeros_thom_naturality c @hπ d @hπ' @hφ @hΦ f d']
  exact congrArg (fun z ↦ (Ext.mk₀ (zerosHom @hπ @hπ' @hφ @hΦ f I)).comp
    (extMap ℤ_[ℓ] (inverseImage hΦ ℤ_[ℓ]) (.refl _) (constantIso F hΦ ℓ b') n' z) (zero_add n'))
      (thomAt_apply c @hπ' I d' hb hn x)

end Map

end lineSum

end WebsterWilliamson.QuotientStack
