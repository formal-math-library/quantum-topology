/-
The extension of balanced functors used in the proofs is the published one.
-/
import Canon.Lemmas.PrTensor.BalancedExtension
import Canon.Published3.PrTensor.BalancedExtension

/-!
# Extension of balanced functors to a relative tensor product

Let `P` be a relative Deligne–Kelly tensor product `M ⊠_A N`. The proofs extend all cocontinuous
balanced functors `F : M × N → E` at once, by an inverse of the composition with `(m, n) ↦ m ⊠ n`,
and take the comparison with `F` from the counit of this equivalence. For every `F` this is an
extension in the published sense, and any other one is isomorphic to it in exactly one way.

## Main results

* `Published3.Links.BalancedExtensions.exists_balancedExtension`: the functor and the comparison
  together are an extension of `F`.
* `Published3.Links.BalancedExtensions.existsUnique_iso_extend`: every extension of `F` is
  isomorphic to this one, by exactly one isomorphism that respects the comparisons.
* `Published3.Links.BalancedExtensions.eq_extend_map_iff`: on a transformation of balanced functors
  the functor of the proofs has as value the only transformation of the extensions that it induces.
-/

open CategoryTheory MonoidalCategory PrTensor TensorCat

universe u

namespace Published3.Links.BalancedExtensions

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  (P : RelativeDeligneKellyProduct k A M N) {E : Type (u + 1)} [Category.{u} E] [Preadditive E]
  [Linear k E] [IsLocallyPresentable.{u} E]

/-- The functor of the proofs with its comparison is an extension of `F`. -/
theorem exists_balancedExtension (F : (cocontinuousBalanced k A M N E).FullSubcategory) :
    ∃ S : BalancedExtension P F.obj, S.functor = P.isUniversal.extend.obj F ∧
      S.iso ≍ P.isUniversal.extendBalancedIso F :=
  ⟨⟨P.isUniversal.extend.obj F, P.isUniversal.isCocontinuousLinear_extend F,
    P.isUniversal.extendBalancedIso F⟩, rfl, .rfl⟩

variable {P}

/-- An extension of `F` is isomorphic to that of the proofs, by exactly one isomorphism that
respects the comparisons with `F`. -/
theorem existsUnique_iso_extend {F : (cocontinuousBalanced k A M N E).FullSubcategory}
    (S : BalancedExtension P F.obj) :
    ∃! θ : S.functor ≅ P.isUniversal.extend.obj F, ∀ m n,
      θ.hom.app ((P.functor.functor.obj m).obj n) ≫
          ((P.isUniversal.extendBalancedIso F).hom.natTrans.app m).app n =
        (S.iso.hom.natTrans.app m).app n := by
  have := P.isUniversal.isEquivalence E
  let Φ := postcompBalanced k E P.functor P.isUniversal.isCocontinuousBilinear
  let f : Φ.obj ⟨S.functor, S.isCocontinuousLinear⟩ ≅
      Φ.obj ⟨P.isUniversal.extend.obj F, P.isUniversal.isCocontinuousLinear_extend F⟩ :=
    ObjectProperty.isoMk _ (S.iso ≪≫ (P.isUniversal.extendBalancedIso F).symm)
  let e := Φ.preimageIso f
  have he (m : M) (n : N) : e.hom.hom.app ((P.functor.functor.obj m).obj n) =
      ((S.iso.hom ≫ (P.isUniversal.extendBalancedIso F).inv).natTrans.app m).app n :=
    congrArg (fun t => (t.hom.natTrans.app m).app n) (Φ.map_preimage f.hom)
  have hc (m : M) (n : N) : e.hom.hom.app ((P.functor.functor.obj m).obj n) ≫
      (P.isUniversal.extendIso F m n).hom = (S.iso.hom.natTrans.app m).app n := by
    rw [he]
    have h : (S.iso.hom ≫ (P.isUniversal.extendBalancedIso F).inv) ≫
        (P.isUniversal.extendBalancedIso F).hom = S.iso.hom := by simp
    exact congrArg (fun t => ((BalancedFunctor.Hom.natTrans t).app m).app n) h
  exact ⟨(cocontinuousLinear k P.carrier E).ι.mapIso e, hc, fun θ hθ => Iso.ext <|
    P.isUniversal.natTrans_ext S.isCocontinuousLinear (P.isUniversal.isCocontinuousLinear_extend F)
      _ _ fun m n => (cancel_mono (P.isUniversal.extendIso F m n).hom).1
        ((hθ m n).trans (hc m n).symm)⟩

/-- A transformation `η` of balanced functors induces the value of the functor of the proofs, and no
other transformation of the extensions. -/
theorem eq_extend_map_iff {F F' : (cocontinuousBalanced k A M N E).FullSubcategory} (η : F ⟶ F')
    (θ : P.isUniversal.extend.obj F ⟶ P.isUniversal.extend.obj F') :
    θ = P.isUniversal.extend.map η ↔ ∀ m n, θ.app ((P.functor.functor.obj m).obj n) ≫
        ((P.isUniversal.extendBalancedIso F').hom.natTrans.app m).app n =
      ((P.isUniversal.extendBalancedIso F).hom.natTrans.app m).app n ≫
        (η.hom.natTrans.app m).app n := by
  have h := P.isUniversal.extendIso_naturality η
  refine ⟨fun e => e ▸ h, fun hθ => P.isUniversal.natTrans_ext
    (P.isUniversal.isCocontinuousLinear_extend F) (P.isUniversal.isCocontinuousLinear_extend F') _ _
    fun m n => (cancel_mono (P.isUniversal.extendIso F' m n).hom).1 ((hθ m n).trans (h m n).symm)⟩

end Published3.Links.BalancedExtensions
