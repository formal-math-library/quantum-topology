/-
Objects of the centralizer of the central functor of a commutative algebra that centralize the
second lift of an invertible object.
-/
import Canon.Lemmas.DrinfeldCenter.CentralizerMinimal
import Canon.Lemmas.TensorCat.FreeMod.Retract
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.InvertibleSimple

/-!
# Local modules that centralize an invertible free local module

Let `A` be a commutative algebra of a semisimple braided category `C` and `K'` the centralizer,
in the Drinfeld centre of the category `ProjMod A` of retracts of free `A`-modules, of the image
of the central functor: the form of the category of local `A`-modules used here.  Let
`G : B ⥤ C` be a monoidal functor whose values centralize `A`, so that the second central
functor `ProjMod.centralRev G h` takes its values in `K'`, and suppose that the free module
functor is full and faithful on the values of `G`.

`TensorCat.ProjMod.exists_iso_centralRev_of_centralize`: let `ψ` be an invertible object of
`B` and `b` an object of `C` whose free module is the unit module (as for `A = 𝟙 ⊕ b`), both
with scalar double braidings with the simple objects.  If the free module on every simple
object that centralizes `G ψ` and `b` is the free module on a value of `G`, then every object of
`K'` that centralizes the image of `ψ` is isomorphic to the image of an object of `B`.
-/

universe w v v₁ u u₁

namespace TensorCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents MonoidalCategory

/-- In a semisimple multitensor category over an algebraically closed field, the double
braiding of an invertible object with a simple object is a scalar. -/
theorem IsInvertible.exists_doubleBraiding_eq_smul (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [IsMultitensor k C] [IsSemisimple C] {g : C} (hg : IsInvertible g)
    (S : C) (hS : Simple S) :
    ∃ c : k, (β_ g S).hom ≫ (β_ S g).hom = c • 𝟙 (g ⊗ S) :=
  IsLocallyFinite.exists_eq_smul_id_of_simple k (g ⊗ S) (hg.simple_tensor_left k S) _

namespace ProjMod

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsLocallyFinite k C] [IsSemisimple C] {A : C} [MonObj A] [IsCommMonObj A]
  {B : Type u₁} [Category.{v₁} B] [Preadditive B] [HasFiniteBiproducts B]
  [IsIdempotentComplete B] [MonoidalCategory B] (G : B ⥤ C) [G.Monoidal] [G.Additive]
  (h : ∀ c, Centralize (G.obj c) A)

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsLocallyFinite k C] [IsSemisimple C] [Preadditive B] [HasFiniteBiproducts B]
  [IsIdempotentComplete B] [MonoidalCategory B] [G.Monoidal] [G.Additive] in
/-- The values of the second central functor centralize the image of the central functor. -/
theorem centralizer_essImage_centralRev (c : B) :
    centralizer (central A).essImage ((centralRev G h).obj c) := fun _ hW =>
  Centralize.of_iso_right hW.getIso (centralize_central_centralRev G h _ c).symm

/-- **Local modules that centralize an invertible free local module.**  Let `A` be a
commutative algebra of a semisimple braided category `C`, and `G : B ⥤ C` a monoidal functor
whose values centralize `A` on which the free module functor is full and faithful.  Let `ψ` be
an object of `B` with a tensor inverse, and `b` an object of `C` whose free module is the unit
module, both with scalar double braidings with the simple objects of `C`.  If the free module
on every simple object of `C` that centralizes `G ψ` and `b` is the free module on a value of
`G`, then every object of the centralizer of the image of the central functor that centralizes
the second lift of `ψ` is isomorphic to the second lift of an object of `B`. -/
theorem exists_iso_centralRev_of_centralize [(G ⋙ free A).Full] [(G ⋙ free A).Faithful]
    {ψ ψ' : B} (eψ : ψ' ⊗ ψ ≅ 𝟙_ B) {b : C} (ub : 𝟙_ (ProjMod A) ≅ (free A).obj b)
    (hψ : ∀ S : C, Simple S →
      ∃ c : k, (β_ (G.obj ψ) S).hom ≫ (β_ S (G.obj ψ)).hom = c • 𝟙 (G.obj ψ ⊗ S))
    (hb : ∀ S : C, Simple S → ∃ c : k, (β_ b S).hom ≫ (β_ S b).hom = c • 𝟙 (b ⊗ S))
    (hdec : ∀ S : C, Simple S → Centralize (G.obj ψ) S → Centralize b S →
      ∃ c : B, Nonempty ((free A).obj S ≅ (free A).obj (G.obj c)))
    {Z : DrinfeldCenter (ProjMod A)} (hZ : centralizer (central A).essImage Z)
    (hZψ : Centralize Z ((centralRev G h).obj ψ)) :
    ∃ c : B, Nonempty (Z ≅ (centralRev G h).obj c) := by
  have : (centralRev G h ⋙ DrinfeldCenter.forget (ProjMod A)).Full :=
    inferInstanceAs (G ⋙ free A).Full
  have : (centralRev G h ⋙ DrinfeldCenter.forget (ProjMod A)).Faithful :=
    inferInstanceAs (G ⋙ free A).Faithful
  let eψ' : (free A).obj (G.obj ψ') ⊗ (free A).obj (G.obj ψ) ≅ 𝟙_ (ProjMod A) :=
    Functor.Monoidal.μIso (G ⋙ free A) ψ' ψ ≪≫ (G ⋙ free A).mapIso eψ ≪≫
      (Functor.Monoidal.εIso (G ⋙ free A)).symm
  refine DrinfeldCenter.exists_iso_of_centralize (k := k) (central A)
    exists_retract_forget_central
    (fun j : Bool => cond j (G.obj ψ) b)
    (fun j : Bool => cond j ((centralRev G h).obj ψ) (𝟙_ (DrinfeldCenter (ProjMod A))))
    ?_ ?_ (fun j : Bool => cond j ((free A).obj (G.obj ψ')) (𝟙_ (ProjMod A))) ?_ ?_
    (centralRev G h) (centralizer_essImage_centralRev G h) ?_ hZ ?_
  · rintro (_ | _)
    · exact centralizer_unit _
    · exact centralizer_essImage_centralRev G h ψ
  · rintro (_ | _)
    · exact ub
    · exact Iso.refl _
  · rintro (_ | _)
    · exact λ_ _
    · exact eψ'
  · rintro (_ | _) S hS
    · exact hb S hS
    · exact hψ S hS
  · intro S hS hc
    exact hdec S hS (hc true) (hc false)
  · rintro (_ | _)
    · exact centralize_unit_right _
    · exact hZψ

end ProjMod

end TensorCat
