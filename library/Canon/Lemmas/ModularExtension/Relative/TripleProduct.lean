import Canon.Lemmas.FurtherTheorems.RelativeProduct.CanonicalAlgebra
import Canon.Lemmas.ModularExtension.Relative.Triple

/-!
# Local modules from a central triple

A central triple of extensions `(M, ι)`, `(N, κ)` and `(Z, j)` determines each of `Z` and `N` by the
two other ones.

* `TensorCat.IsCentralTriple.isEquivalentExtension_glue`: `Z` is the category of local modules over
  the gluing algebra of `E` in the Deligne product of `M` and `N`.
* `TensorCat.IsCentralTriple.isEquivalentExtension_canonicalAlgebra`: `N`, with the reverse
  braiding, is the category of local modules over the canonical algebra of `C` in the Deligne
  product of `Z`, with the reverse braiding, and `M`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor (MonoidallyIso)

universe v₀ v₁ v u₀ u₁ u₂ u₃ u₄ u₅ u₆

namespace TensorCat

namespace RevBraided

variable {M : Type u₂} [Category.{v} M] {D : Type u₅} [Category.{v₁} D]

/-- A functor on `M`, as a functor on `M` with the braiding reversed twice. -/
def ofRevRev (x : M ⥤ D) : RevBraided (RevBraided M) ⥤ D :=
  x

instance [MonoidalCategory M] [BraidedCategory M] [MonoidalCategory D] [BraidedCategory D]
    (x : M ⥤ D) [x.Braided] : (ofRevRev x).Braided :=
  inferInstanceAs x.Braided

theorem isCentralEmbedding_ofRevRev [Preadditive M] [Linear ℂ M] {F : Type u₅} [Category.{v} F]
    [Preadditive F] [Linear ℂ F] [MonoidalCategory F] [MonoidalPreadditive F] [MonoidalLinear ℂ F]
    {x : M ⥤ DrinfeldCenter F} (h : IsCentralEmbedding x) : IsCentralEmbedding (ofRevRev x) :=
  ⟨h.additive, h.linear, h.full, h.faithful⟩

end RevBraided

namespace IsCentralTriple

open LocalMod FurtherTheorems.RelativeProduct

variable {E : Type u₀} [Category.{v₀} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [IsFusion ℂ E]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [IsFusion ℂ M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N] [IsFusion ℂ N]
  {Z : Type u₄} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z] [IsFusion ℂ Z]
  {F : Type u₅} [Category.{v} F] [Preadditive F] [Linear ℂ F] [MonoidalCategory F]
  [MonoidalPreadditive F] [MonoidalLinear ℂ F] [IsFusion ℂ F]
  {P : Type u₆} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [HasFiniteBiproducts P]
  [IsFusion ℂ P] [HasCoequalizers P] [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {η : E ⥤ C} [η.Braided] {ι : C ⥤ M} [ι.Braided] [ι.Additive] [ι.Linear ℂ] {κ : E ⥤ N}
  [κ.Braided] {j : C ⥤ Z} [j.Braided] {a : M ⥤ DrinfeldCenter F} [a.Braided]
  {b : N ⥤ DrinfeldCenter F} [b.Braided] {z : RevBraided Z ⥤ DrinfeldCenter F} [z.Braided]

/-- **The third extension of a central triple** is the category of local modules over the gluing
algebra. -/
theorem isEquivalentExtension_glue [MonoidalPreadditive E] [MonoidalLinear ℂ E]
    [RightRigidCategory E] [η.Additive] [η.Linear ℂ] [κ.Additive] [κ.Linear ℂ] [κ.Full]
    (h : IsCentralTriple η ι κ j a b z) (hM : HasTrivialMugerCenter M)
    (hN : HasTrivialMugerCenter N) (hι : centralizer ι.essImage ≤ (η ⋙ ι).essImage)
    (dM : FPdimCat ℂ M = FPdimCat ℂ C * FPdimCat ℂ E)
    (dN : FPdimCat ℂ N = FPdimCat ℂ E * FPdimCat ℂ E)
    (dZ : FPdimCat ℂ Z = FPdimCat ℂ C * FPdimCat ℂ E)
    (T : M × N ⥤ P) [T.Monoidal] [hT : Fact (IsDeligneProduct ℂ T)] [hb : Fact (IsProdBraided T)]
    {A : P} [MonObj A] [IsCommMonObj A] (hA : IsCondensable ℂ A) (i : glue (η ⋙ ι) κ T ≅ A)
    [IsMonHom i.hom] (hd : ∀ c, Centralize ((ι ⋙ fstFunctor T).obj c) A) :
    IsEquivalentExtension (freeFunctor (ι ⋙ fstFunctor T) hd) j := by
  have : Fact (IsProdBraided (revRev T)) := hb
  let _ : (RevBraided.toRev (RevBraided.toRev ι)).Braided := inferInstanceAs ι.Braided
  have hσ := (MonoidallyIso.assoc η ι (a ⋙ DrinfeldCenter.forget F)).trans h.monoidallyIso_right
  refine canonicalAlgebra.isEquivalentExtension_fst (M₁ := RevBraided M)
    (RevBraided.toRev (η ⋙ ι)) κ (revRev T) (RevBraided.hasTrivialMugerCenter_iff.2 hM) hN hA i
    (RevBraided.ofRevRev a) (RevBraided.isCentralEmbedding_ofRevRev h.isCentralEmbedding_left)
    b h.isCentralEmbedding_right z h.isCentralEmbedding_rev h.centralize_left_right
    h.centralize_left_rev h.centralize_right_rev hσ ?_ ?_
    (RevBraided.toRev (RevBraided.toRev ι)) hι hd j h.monoidallyIso_rev
  · change _ ≤ FPdimCat ℂ M * _
    rw [h.FPdimCat_eq, dM, dN]
    exact le_of_eq (by ring)
  · change FPdimCat ℂ M * _ ≤ _
    rw [dM, dN, dZ]
    exact le_of_eq (by ring)

/-- **The second extension of a central triple**, with the reverse braiding, is the category of
local modules over the canonical algebra of `C`. -/
theorem isEquivalentExtension_canonicalAlgebra [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [RightRigidCategory C] [j.Additive] [j.Linear ℂ] [ι.Full] (h : IsCentralTriple η ι κ j a b z)
    (hM : HasTrivialMugerCenter M) (hZ : HasTrivialMugerCenter Z)
    (hι : centralizer (η ⋙ ι).essImage ≤ ι.essImage)
    (dM : FPdimCat ℂ M = FPdimCat ℂ C * FPdimCat ℂ E)
    (dN : FPdimCat ℂ N = FPdimCat ℂ E * FPdimCat ℂ E)
    (dZ : FPdimCat ℂ Z = FPdimCat ℂ C * FPdimCat ℂ E)
    (T : RevBraided Z × M ⥤ P) [T.Monoidal] [hT : Fact (IsDeligneProduct ℂ T)]
    [hb : Fact (IsProdBraided T)] {A : P} [MonObj A] [IsCommMonObj A] (hA : IsCondensable ℂ A)
    (i : canonicalAlgebra j ι T ≅ A) [IsMonHom i.hom]
    (hd : ∀ c, Centralize (((η ⋙ ι) ⋙ sndFunctor T).obj c) A) :
    IsEquivalentExtension (freeFunctor ((η ⋙ ι) ⋙ sndFunctor T) hd) (RevBraided.toRev κ) := by
  refine canonicalAlgebra.isEquivalentExtension_snd j ι T hZ hM hA i z h.isCentralEmbedding_rev a
    h.isCentralEmbedding_left (RevBraided.ofRevRev b)
    (RevBraided.isCentralEmbedding_ofRevRev h.isCentralEmbedding_right)
    (fun X Y => (h.centralize_left_rev Y X).symm) (fun X Y => (h.centralize_right_rev Y X).symm)
    h.centralize_left_right h.monoidallyIso_rev.symm ?_ ?_ (η ⋙ ι) hι hd (RevBraided.toRev κ)
    ((MonoidallyIso.assoc η ι (a ⋙ DrinfeldCenter.forget F)).trans h.monoidallyIso_right)
  · rw [h.FPdimCat_eq, dM, dZ]
    exact le_of_eq (by ring)
  · change _ ≤ FPdimCat ℂ N * _
    rw [dM, dN, dZ]
    exact le_of_eq (by ring)

end IsCentralTriple

end TensorCat
