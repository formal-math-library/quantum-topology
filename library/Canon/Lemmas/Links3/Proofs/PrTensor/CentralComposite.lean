import Canon.Lemmas.PrTensor.CompositeExistence
import Canon.Lemmas.PrTensor.CompositeUniqueness

/-!
# The composite of two central algebras

An official composite `PrTensor.CentralAlg.Composite C D E` of central algebras is a universal
balanced functor `C × D → E` that is monoidal for the componentwise tensor product, with a central
structure on `E`.  The proofs extend the componentwise tensor product to every relative
Deligne-Kelly tensor product of `C` and `D`.  The result underlies an official composite, and every
official composite is monoidally equivalent to it.

## Main results

* `Published3.Links.CentralComposite.exists_composite_toTensCat`: the tensor category and the
  monoidal balanced functor are those of a composite.
* `Published3.Links.CentralComposite.exists_monoidal_equivalence`: every composite is equivalent to
  them.
* `Published3.Links.CentralComposite.nonempty_monoidal_id`: on a composite the two tensor products
  agree.
-/

open CategoryTheory MonoidalCategory PrTensor PrTensor.CentralAlg
open scoped MonoidalLeftAction MonoidalRightAction

universe u

noncomputable section

namespace Published3.Links.CentralComposite

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensCat k} {C : CentralAlg A₁ A₂}
  {D : CentralAlg A₂ A₃} {E : CentralAlg A₁ A₃}

variable (C D) in
/-- A tensor category with a monoidal balanced functor `C × D` to it. -/
abbrev MonoidalBalanced : Type _ :=
  Σ (T : TensCat k) (b : TensorCat.BalancedFunctor k A₂.carrier C.carrier D.carrier T.carrier),
    (Functor.uncurry.obj b.functor).Monoidal

variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  {b : TensorCat.BalancedFunctor k A₂.carrier C.carrier D.carrier P}

/-- **The tensor category on a relative tensor product is that of an official composite**, with the
same balanced functor and the same monoidal structure on it. -/
theorem exists_composite_toTensCat (R : ProductTensor b) (hb : IsRelativeDeligneKellyProduct k b) :
    ∃ (E : CentralAlg A₁ A₃) (K : Composite C D E),
      (⟨E.toTensCat, K.balanced, K.monoidal⟩ : MonoidalBalanced C D) =
        ⟨R.toTensCat hb, b, R.monoidalUncurry hb⟩ := by
  let b' : TensorCat.BalancedFunctor k A₂.carrier C.carrier D.carrier (R.toTensCat hb).carrier := b
  let : (Functor.uncurry.obj b'.functor).Monoidal := R.monoidalUncurry hb
  have S : MonoidalPresentation b' := ⟨hb, R.balancing, R.balancing'⟩
  exact ⟨S.toCentralAlg, S.toComposite, rfl⟩

/-- **Every official composite is monoidally equivalent to the relative tensor product**, compatibly
with the monoidal functors `(c, d) ↦ c ⊠ d` and their balancings. -/
theorem exists_monoidal_equivalence (K : Composite C D E) (R : ProductTensor b)
    (hb : IsRelativeDeligneKellyProduct k b) :
    letI := K.monoidal
    letI : MonoidalCategory P := R.monoidalCategory hb
    letI : (Functor.uncurry.obj b.functor).Monoidal := R.monoidalUncurry hb
    ∃ (F : E.carrier ⥤ P) (_ : F.Monoidal), F.IsEquivalence ∧ IsCocontinuousLinear k F ∧
      ∃ θ : Functor.uncurry.obj K.balanced.functor ⋙ F ≅ Functor.uncurry.obj b.functor,
        NatTrans.IsMonoidal θ.hom ∧
        ∀ (c : C.carrier) (a : A₂.carrier) (d : D.carrier),
          F.map (K.balanced.balancing c a d).hom ≫ θ.hom.app (c, a ⊙ₗ d) =
            θ.hom.app (c ⊙ᵣ a, d) ≫ (b.balancing c a d).hom := by
  let b' : TensorCat.BalancedFunctor k A₂.carrier C.carrier D.carrier (R.toTensCat hb).carrier := b
  let : (Functor.uncurry.obj b'.functor).Monoidal := R.monoidalUncurry hb
  have S : MonoidalPresentation b' := ⟨hb, R.balancing, R.balancing'⟩
  obtain ⟨F, m, he, hF, hθ, -⟩ := K.exists_monoidal_equivalence S.toComposite
  exact ⟨F, m, he, hF, hθ⟩

/-- **The tensor products agree**: on an official composite the identity functor is monoidal from
the given tensor product to the one that extends the componentwise tensor product. -/
theorem nonempty_monoidal_id (K : Composite C D E) (R : ProductTensor K.balanced) :
    Nonempty (@Functor.Monoidal E.carrier _ E.toTensCat.monoidal E.carrier _
      (R.monoidalCategory K.isRelativeDeligneKellyProduct) (𝟭 E.carrier)) := by
  have hb := K.isRelativeDeligneKellyProduct
  let b' : TensorCat.BalancedFunctor k A₂.carrier C.carrier D.carrier (R.toTensCat hb).carrier :=
    K.balanced
  let : (Functor.uncurry.obj b'.functor).Monoidal := R.monoidalUncurry hb
  have S : MonoidalPresentation b' := ⟨hb, R.balancing, R.balancing'⟩
  obtain ⟨m, -⟩ := Composite.exists_monoidal K S.toComposite (F := 𝟭 E.carrier)
    (Functor.rightUnitor _) (fun a c d => (Category.comp_id _).trans (Category.id_comp _).symm)
    (isCocontinuousLinear_id (M := E.carrier) k)
  exact ⟨m⟩

end Published3.Links.CentralComposite
