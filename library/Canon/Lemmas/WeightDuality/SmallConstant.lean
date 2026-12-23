import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.SmallExtensions
import Canon.Lemmas.WeightDuality.ConstantRestriction
import Canon.Lemmas.WeightDuality.ConstantTorsion
import Canon.Lemmas.WeightDuality.SmallAdjunction

/-!
# Restrictions of constant sheaves to small étale sites

Let `R` be a domain with fraction field `K`, and `a ≠ 0`. On the affine étale schemes over a scheme
over a quotient stack, multiplication by `a` is surjective on the restriction of the constant sheaf
`K ⧸ R`, and its kernel is the constant sheaf `R ⧸ a`.

## Main results

* `WeightDuality.nonempty_siteRestriction_constantSheaf_iso`: the restriction of a constant sheaf is
  constant.
* `WeightDuality.exists_shortExact_smallConstant`: the exact sequence.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry WebsterWilliamson QuotientStack

noncomputable section

namespace WeightDuality

/-- The first object of a short exact sequence can be replaced by an isomorphic one. -/
theorem exists_shortExact_comp {A : Type*} [Category* A] [Preadditive A] {W X Y Z : A} (e : W ≅ X)
    {f : X ⟶ Y} {g : Y ⟶ Z} {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).ShortExact) :
    ∃ w, (ShortComplex.mk (e.hom ≫ f) g w).ShortExact := by
  have w' : (e.hom ≫ f) ≫ g = 0 := by rw [Category.assoc, w, comp_zero]
  let i : ShortComplex.mk f g w ≅ ShortComplex.mk (e.hom ≫ f) g w' :=
    ShortComplex.isoMk e.symm (Iso.refl _) (Iso.refl _)
  exact ⟨w', ShortComplex.shortExact_of_iso i h⟩

/-- The restriction of a constant sheaf to a smaller site is constant. -/
theorem nonempty_siteRestriction_constantSheaf_iso {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [EssentiallySmall.{0} C] [EssentiallySmall.{0} D] {J : GrothendieckTopology C}
    {K : GrothendieckTopology D} (v : C ⥤ D) [v.IsContinuous J K] [v.IsCocontinuous J K] {R : Type}
    [CommRing R] (M : ModuleCat.{0} R) :
    Nonempty ((siteRestriction J K v R).obj ((constantSheaf K _).obj M) ≅
      (constantSheaf J _).obj M) :=
  nonempty_iso_presheafToSheaf (L := (siteRestriction J K v R).obj ((constantSheaf K _).obj M))
    (W_whiskerLeft v (K.W_toSheafify ((Functor.const _).obj M)))

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] (p : LisseEtale S F) {R : Type} [CommRing R] [IsDomain R] {a : R} (ha : a ≠ 0)

include ha in
/-- On the small étale site of a scheme over a quotient stack, multiplication by `a` is surjective
on the quotient of the fraction field by `R`, with kernel `R ⧸ a`. -/
theorem exists_shortExact_smallConstant :
    ∃ (i : (restrictSheafScalars (Scheme.AffineEtale.topology p.spectrum) R
        (R ⧸ Ideal.span {a})).obj ((constantSheaf _ _).obj (.of _ (R ⧸ Ideal.span {a}))) ⟶
          (smallRestriction R p).obj ((Weil.constantSheaf S F R).obj (.of _ (FractionQuotient R))))
      (w : i ≫ (a • 𝟙 _) = 0), (ShortComplex.mk i (a • 𝟙 _) w).ShortExact := by
  let B := R ⧸ Ideal.span {a}
  let J := Scheme.AffineEtale.topology p.spectrum
  let W := (Weil.constantSheaf S F R).obj (.of _ (FractionQuotient R))
  obtain ⟨f, _, hf⟩ := exists_shortExact_fractionQuotient ha
  obtain ⟨i, w, hi⟩ := exists_shortExact_constantSheaf (S := S) (F := F) hf
  obtain ⟨c⟩ := Weil.nonempty_constantSheaf_iso S F B
  obtain ⟨d⟩ := nonempty_siteRestriction_constantSheaf_iso (J := J) (K := lisseEtaleTopology S F)
    (smallToLisse p) (ModuleCat.of B B)
  have h : (ShortComplex.mk ((smallRestriction R p).map i) (a • 𝟙 ((smallRestriction R p).obj W))
    (congrArg (smallRestriction R p).map w)).ShortExact := hi.map_of_exact (smallRestriction R p)
  let e : (restrictSheafScalars J R B).obj ((constantSheaf J _).obj (ModuleCat.of B B)) ≅
      (smallRestriction R p).obj
        ((restrictSheafScalars _ R B).obj ((Weil.constantSheaf S F B).obj (.of B B))) :=
    (restrictSheafScalars J R B).mapIso
      (d.symm ≪≫ (smallRestriction B p).mapIso (c.symm.app (.of B B)))
  exact ⟨_, exists_shortExact_comp e h⟩

end WeightDuality
