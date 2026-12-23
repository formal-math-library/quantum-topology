/-
Simple objects of a product with a minimal extension of super vector spaces that centralize
the diagonal boson.
-/
import Canon.Lemmas.ModularExtension.Mext.ProductSide
import Canon.Lemmas.ModularExtension.SixteenFold
import Canon.Lemmas.TensorCat.FreeMod.Boson

/-!
# Simple objects centralizing the diagonal boson

Let `ι : B ⥤ N` be a minimal extension of a braided fusion category `B` whose transparent
simple objects are the unit object and an object `ψ` with `ψ ⊗ ψ ≅ 𝟙`, let `ι' : sVec ⥤ I` be
a minimal extension of super vector spaces with `f'` the image of the fermion, and let
`T : N × I ⥤ P` exhibit `P` as the Deligne product of `N` and `I`, compatibly with the
braidings.  The diagonal object is `b = T (ι ψ, f')`.

* `TensorCat.IsProdBraided.exists_iso_obj_of_simple_of_centralize_diagonal`: a simple object
  of `P` that centralizes `T (ι ψ, 𝟙)` and `b` is isomorphic to `T (ι c, 𝟙)` or to
  `T (ι c, 𝟙) ⊗ b` for an object `c` of `B`.
* `TensorCat.IsBosonSum.exists_free_iso_of_simple_of_centralize`: over an algebra `A` on
  `𝟙 ⊕ b`, the free module on such a simple object is the free module on some `T (ι c, 𝟙)`.

The second statement is the hypothesis on simple objects of
`TensorCat.DrinfeldCenter.exists_iso_of_centralize` for the central functor of `A` and the
second central functor on the objects `T (ι c, 𝟙)`.
-/

open CategoryTheory MonoidalCategory

universe v v₁ u u₁ u₂ u₃

namespace TensorCat

variable {B : Type u} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion ℂ B]
  {N : Type u₁} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {I : Type u₂} [Category.{v} I] [Preadditive I] [Linear ℂ I] [MonoidalCategory I]
  [BraidedCategory I]
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [RightRigidCategory P]
  {T : N × I ⥤ P} [T.Monoidal] {ι : B ⥤ N} [ι.Braided] {ι' : SVec.1 ⥤ I} [ι'.Braided]

/-- **Simple objects centralizing the diagonal boson.**  Let `ι : B ⥤ N` be a minimal extension
of a braided fusion category whose transparent simple objects are the unit object and `ψ`, with
`ψ ⊗ ψ ≅ 𝟙`, and `ι' : sVec ⥤ I` a minimal extension of super vector spaces, with `f'` the
image of the fermion.  In a Deligne product `P` of `N` and `I`, a simple object that
centralizes `T (ι ψ, 𝟙)` and the diagonal object `b = T (ι ψ, f')` is isomorphic to
`T (ι c, 𝟙)` or to `T (ι c, 𝟙) ⊗ b` for an object `c` of `B`. -/
theorem IsProdBraided.exists_iso_obj_of_simple_of_centralize_diagonal (hb : IsProdBraided T)
    (hT : IsDeligneProduct ℂ T) (hι : IsMinimalExtension ι) {ψ : B}
    (hψ : ∀ c : B, Simple c → mugerCenter B c → Nonempty (c ≅ 𝟙_ B) ∨ Nonempty (c ≅ ψ))
    (eψ : ψ ⊗ ψ ≅ 𝟙_ B) (hι' : IsMinimalExtension ι') {S : P} (hS : Simple S)
    (h1 : Centralize (T.obj (ι.obj ψ, 𝟙_ I)) S)
    (h2 : Centralize (T.obj (ι.obj ψ, ι'.obj SVec.fermion)) S) :
    ∃ c : B, Nonempty (S ≅ T.obj (ι.obj c, 𝟙_ I)) ∨
      Nonempty (S ≅ T.obj (ι.obj c, 𝟙_ I) ⊗ T.obj (ι.obj ψ, ι'.obj SVec.fermion)) := by
  have := hι.isFusion
  have := hι'.isFusion
  -- the square of `ι ψ` is the unit object
  let e₁ : ι.obj ψ ⊗ ι.obj ψ ≅ 𝟙_ N :=
    Functor.Monoidal.μIso ι ψ ψ ≪≫ ι.mapIso eψ ≪≫ (Functor.Monoidal.εIso ι).symm
  -- so `S` centralizes `T (𝟙, f')`
  have h3 : Centralize (T.obj (𝟙_ N, ι'.obj SVec.fermion)) S :=
    (h1.tensor_left h2).of_iso_left
      (Functor.Monoidal.μIso T (ι.obj ψ, 𝟙_ I) (ι.obj ψ, ι'.obj SVec.fermion) ≪≫
        T.mapIso (Iso.prod e₁ (λ_ (ι'.obj SVec.fermion))))
  obtain ⟨x, y, hx, hy, hxc, hyc, ⟨e⟩⟩ :=
    hb.exists_iso_obj_of_simple_of_centralize hT hS h1 h3
  obtain ⟨c, ⟨ec⟩⟩ := hι.essImage_of_centralize hψ hxc
  rcases hι'.nonempty_iso_of_centralize_fermion hy hyc.symm with ⟨⟨ey⟩⟩ | ⟨⟨ey⟩⟩
  · exact ⟨c, Or.inl ⟨e ≪≫ T.mapIso (Iso.prod ec.symm ey)⟩⟩
  · -- `ι c ≅ ι (c ⊗ ψ) ⊗ ι ψ`
    let e₂ : ι.obj (c ⊗ ψ) ⊗ ι.obj ψ ≅ ι.obj c :=
      Functor.Monoidal.μIso ι (c ⊗ ψ) ψ ≪≫
        ι.mapIso (α_ c ψ ψ ≪≫ whiskerLeftIso c eψ ≪≫ ρ_ c)
    exact ⟨c ⊗ ψ, Or.inr ⟨e ≪≫ T.mapIso (Iso.prod (ec.symm ≪≫ e₂.symm)
      (ey ≪≫ (λ_ (ι'.obj SVec.fermion)).symm)) ≪≫
        (Functor.Monoidal.μIso T (ι.obj (c ⊗ ψ), 𝟙_ I) (ι.obj ψ, ι'.obj SVec.fermion)).symm⟩⟩

open CategoryTheory.Idempotents in
/-- **Free modules on the simple objects centralizing the diagonal boson.**  Let `ι : B ⥤ N` be
a minimal extension of a braided fusion category whose transparent simple objects are the unit
object and `ψ`, with `ψ ⊗ ψ ≅ 𝟙`, and `ι' : sVec ⥤ I` a minimal extension of super vector
spaces, with `f'` the image of the fermion.  Let `A` be a commutative algebra on the sum of the
unit object and of `b = T (ι ψ, f')` in a Deligne product `P` of `N` and `I`.  For a simple
object `S` of `P` that centralizes `T (ι ψ, 𝟙)` and `b`, the free `A`-module on `S` is
isomorphic to the free module on `T (ι c, 𝟙)` for an object `c` of `B`. -/
theorem IsBosonSum.exists_free_iso_of_simple_of_centralize (hb : IsProdBraided T)
    (hT : IsDeligneProduct ℂ T) (hι : IsMinimalExtension ι) {ψ : B}
    (hψ : ∀ c : B, Simple c → mugerCenter B c → Nonempty (c ≅ 𝟙_ B) ∨ Nonempty (c ≅ ψ))
    (eψ : ψ ⊗ ψ ≅ 𝟙_ B) (hι' : IsMinimalExtension ι') {A : P} [MonObj A] [IsCommMonObj A]
    {r : T.obj (ι.obj ψ, ι'.obj SVec.fermion) ⟶ A} {p : A ⟶ 𝟙_ P}
    {q : A ⟶ T.obj (ι.obj ψ, ι'.obj SVec.fermion)}
    {φ : T.obj (ι.obj ψ, ι'.obj SVec.fermion) ⊗ T.obj (ι.obj ψ, ι'.obj SVec.fermion) ≅ 𝟙_ P}
    (h : IsBosonSum A r p q φ) {S : P} (hS : Simple S)
    (h1 : Centralize (T.obj (ι.obj ψ, 𝟙_ I)) S)
    (h2 : Centralize (T.obj (ι.obj ψ, ι'.obj SVec.fermion)) S) :
    ∃ c : B, Nonempty ((ProjMod.free A).obj S ≅ (ProjMod.free A).obj (T.obj (ι.obj c, 𝟙_ I))) := by
  obtain ⟨c, ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩⟩ :=
    hb.exists_iso_obj_of_simple_of_centralize_diagonal hT hι hψ eψ hι' hS h1 h2
  · exact ⟨c, ⟨(ProjMod.free A).mapIso e⟩⟩
  · exact ⟨c, ⟨(ProjMod.free A).mapIso e ≪≫
      (toKaroubi (FreeMod A)).mapIso (h.freeTensorIso (FreeMod.of (T.obj (ι.obj c, 𝟙_ I))))⟩⟩

end TensorCat
