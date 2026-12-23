import Canon.TensorCat.CoendComul
import Canon.TensorCat.CoendHopfPairing
import Canon.TensorCat.Ribbon
import Canon.TensorCat.ThreeModular

/-!
# Lyubashenko's operators on the coend

The mapping class group of a surface acts on tensor powers of the coend `F` of a ribbon category
through three automorphisms: `T` of `F`, `S` of `F` and the twist `(T ⊗ T) Ω` of the inner legs
of two factors.

## Main definitions

* `Lyubashenko.IsHandleOperators θ i w Δ Λ T S J`: the data are those of a ribbon category with
  its coend, pairing, coproduct and integral, and `T`, `S`, `J` are the three automorphisms.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Lyubashenko

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

/-- The automorphisms `T`, `S` of `F` and `J` of `F ⊗ F` are **Lyubashenko's operators** of the
ribbon category with twist `θ` whose coend `F`, with legs `i`, has the non-degenerate Hopf
pairing `w`, the coproduct `Δ` and the normalised two-sided integral `Λ`: `T` is the twist on
the first strand of each leg, `S` is `(F ⊗ w) ∘ (Δ Λ ⊗ F)`, and `J`, the source's `(T ⊗ T) Ω`, is
the twist of the second strand of a leg together with the first strand of the next.

The normalisation is the source's: the loops coloured by `Λ` of framing `±1` have values `λ^±1`,
so their product `(ε T Λ) (ε T⁻¹ Λ)` is one, which leaves only a sign of `Λ` free, as a scalar.
The conditions fix `T`, `S` and `J` on the legs, and so as morphisms, the legs being those of a
coend.

See more: lyubashenko-invariants-mcg p.48
See more: lyubashenko-invariants-mcg p.8
Convention: the coend is that of `X ⊗ X∨`, `X∨ = ᘁX`, in any braided category with duals; `Λ` is normalised by `(ε T Λ) (ε T⁻¹ Λ) = 1`, so unique up to sign, and `S` with it, where integrals form a line; `J` is the composite `(T ⊗ T) Ω` of p.48, fixed by its formula on the legs and carried by name. -/
structure IsHandleOperators (θ : 𝟭 C ≅ 𝟭 C) {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)
    (w : F ⊗ F ⟶ 𝟙_ C) (Δ : F ⟶ F ⊗ F) (Λ : 𝟙_ C ⟶ F) (T S : F ≅ F) (J : F ⊗ F ≅ F ⊗ F) :
    Prop where
  /-- The twist is a ribbon structure. -/
  isRibbon : TensorCat.IsRibbon θ
  /-- The object `F` is the coend and `w` is its Hopf pairing. -/
  isLeftCoendPairing : TensorCat.IsLeftCoendPairing F i w
  /-- The pairing is non-degenerate. -/
  isNondegenerate : TensorCat.IsNondegeneratePairing w
  /-- `Δ` is the coproduct of the coend. -/
  isCoendComul : TensorCat.IsCoendComul (𝟭 C) F i Δ
  /-- `Λ` is a two-sided integral for the multiplication and the counit of the coend, and the
  product of the counits of `T Λ` and `T⁻¹ Λ` is one. -/
  exists_isTwoSidedIntegral : ∃ (m : F ⊗ F ⟶ F) (ε : F ⟶ 𝟙_ C),
    TensorCat.IsDualCoendMul (𝟭 C) isLeftCoendPairing.1 m ∧
      TensorCat.IsCoendCounit (𝟭 C) F i ε ∧ TensorCat.IsTwoSidedIntegral m ε Λ ∧
      (Λ ≫ T.hom ≫ ε) ≫ (Λ ≫ T.inv ≫ ε) = 𝟙 (𝟙_ C)
  /-- `T` is the twist on the first strand of each leg. -/
  comp_T : ∀ X : C, i X ≫ T.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X
  /-- `S` is made of the coproduct of the integral and the pairing. -/
  S_hom : S.hom = (λ_ F).inv ≫ ((Λ ≫ Δ) ▷ F) ≫ (α_ F F F).hom ≫ (F ◁ w) ≫ (ρ_ F).hom
  /-- `J` is the twist of the two inner strands of a pair of legs. -/
  comp_J : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ J.hom =
    (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).hom ≫
      (X ◁ ((α_ (ᘁX : C) Y (ᘁY : C)).inv ≫
        ((θ.hom.app ((ᘁX : C) ⊗ Y) : (ᘁX : C) ⊗ Y ⟶ (ᘁX : C) ⊗ Y) ▷ (ᘁY : C)) ≫
        (α_ (ᘁX : C) Y (ᘁY : C)).hom)) ≫
      (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv ≫ (i X ⊗ₘ i Y)

end Lyubashenko
