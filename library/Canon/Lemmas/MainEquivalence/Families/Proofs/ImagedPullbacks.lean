import Canon.Lemmas.MainEquivalence.Families.Proofs.ComposedImages
import Canon.Lemmas.MainEquivalence.Families.Proofs.ValueSquares
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LinearKernels

/-!
# Inverse images along identities of operations

An object over an operation with its images has an image along the identity that is isomorphic to
it.  So inverse images of tuples of sheaves along the identity lose no map, and a map between
sheaves that are their own inverse images is its own inverse image.

## Main definitions and results

* `SatakeTheory.MainEquivalence.toImagedAlong`: the map to the image along the identity.
* `SatakeTheory.MainEquivalence.pullImaged_id_map`: inverse images along identities.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral InfinityCat InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry.ClassicalPrestack (deRhamMap)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Functors that equivalences identify are faithful together. -/
theorem faithful_of_comp_eq {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] {F : A ⥤ B} {G : B ⥤ D} {F' : A ⥤ C} {G' : C ⥤ D} (h : F ⋙ G = F' ⋙ G')
    [F.Faithful] [G.Faithful] [F'.IsEquivalence] : G'.Faithful := by
  have : (F' ⋙ G').Faithful := h ▸ inferInstance
  have : ((F'.asEquivalence.inverse ⋙ F'.asEquivalence.functor) ⋙ G').Faithful :=
    inferInstanceAs (F'.inv ⋙ F' ⋙ G').Faithful
  exact Functor.Faithful.of_iso (Functor.isoWhiskerRight F'.asEquivalence.counitIso G')

/-- **Inverse images along a map that is isomorphic to the identity** lose no map. -/
theorem faithful_pullValues {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
    {F : X.toBasedCategory ⥤ᵇ X.toBasedCategory} (α : BasedFunctor.id _ ⟶ F) :
    (colourMap (isSymmetricMonoidalFunctor_pullValues (deRhamMap F))).Faithful := by
  let I := BasedFunctor.id X.toBasedCategory
  obtain ⟨i⟩ := nonempty_colourPullback_iso α
  obtain ⟨e, -⟩ := exists_colourPullback_id (φ := deRhamMap I) (ψ := deRhamMap I) rfl
  have : (colourPullback (deRhamMap I)).Faithful := Functor.Faithful.of_comp_iso e
  have : (colourPullback (deRhamMap F)).Faithful := Functor.Faithful.of_iso i
  exact faithful_of_comp_eq (colourPullback_comp_valueColours (deRhamMap F))

namespace ImagedObject

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] {p : C ⥤ B × A}
  (hp : ∀ {a b : C} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ) {ρ : B}

/-- The map to the image along the identity. -/
def toAlong : 𝟭 (ImagedObject p ρ) ⟶ along p hp (𝟙 ρ) where
  app E := InducedCategory.homMk ⟨E.toImage (Under.mk (𝟙 ρ)),
    @isHomLift_map_comp _ _ _ _ _ _ p (CategoryTheory.Prod.fst _ _) _ _ _ _ _ _
      (E.isHomLift (Under.mk (𝟙 ρ)))⟩
  naturality E E' f := InducedCategory.hom_ext (Subtype.ext
    ((images p ρ).hom_functor_map hp (forget_comp p)
      ((𝟙 _, f) : (Under.mk (𝟙 ρ), E) ⟶ (Under.mk (𝟙 ρ), E'))).symm)

end ImagedObject

section

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g} {ρ σ : Operation π}

variable (ρ) in
/-- The map to the image along the identity, over algebras. -/
def toImagedAlong : BasedFunctor.id _ ⟶ imagedAlong (hlift := hlift) (hfac := hfac) (𝟙 ρ) where
  toNatTrans := ImagedObject.toAlong (isStronglyCocartesian_of_factors q hfac)
  isHomLift' E :=
    @SegalAction.isHomLift_of_map _ _ _ _ _ _ _ (ImagedObject.forget q ρ) _ _ _ _ _ _
      (@isHomLift_map_comp _ _ _ _ _ _ q (CategoryTheory.Prod.snd _ _) _ _ _ _ _ _
        (E.isHomLift (Under.mk (𝟙 ρ))))

/-- The inverse image of a map, between objects equal to the inverse images of its ends. -/
theorem exists_heq_pullImaged (u : ρ ⟶ σ)
    {x y : ((SSet.truncation 2).obj (ImagedTuples hlift hfac σ)).HomotopyCategory} {x' y'}
    (hx : x' = (pullImaged u).obj x) (hy : y' = (pullImaged u).obj y) {m n : FinPtd.{u + 1}}
    {f : m ⟶ n} {g : x ⟶ y} (hg : (imagedIndex hlift hfac σ).IsHomLift f g) :
    ∃ g' : x' ⟶ y', g' ≍ (pullImaged u).map g ∧ (imagedIndex hlift hfac ρ).IsHomLift f g' := by
  subst hx hy
  exact ⟨_, HEq.rfl, LanglandsTheory.Hecke.isHomLift_map (pullImaged_index u) hg⟩

end

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g} {ρ : Operation π}

/-- **A map between sheaves that are their inverse images along the identity** is its own inverse
image. -/
theorem pullImaged_id_map
    {x y : ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory}
    (hx : (pullImaged (𝟙 ρ)).obj x = x) (hy : (pullImaged (𝟙 ρ)).obj y = y) {g : x ⟶ y}
    (hg : (imagedIndex hlift hfac ρ).IsHomLift (𝟙 (FinPtd.of 1)) g) :
    (pullImaged (𝟙 ρ)).map g ≍ g := by
  let P := pullImaged (hlift := hlift) (hfac := hfac) (𝟙 ρ)
  have hP : P ⋙ P = P := (pullImaged_comp _ _).symm.trans
    (congrArg (fun u => pullImaged u) (Category.comp_id (𝟙 ρ)))
  obtain ⟨g', hg', h'⟩ := exists_heq_pullImaged (𝟙 ρ) hx.symm hy.symm hg
  have e : P.map g' = P.map g := by
    refine eq_of_heq (HEq.trans ?_ (Functor.hcongr_hom hP g))
    change P.map g' ≍ P.map (P.map g)
    congr 1
    exacts [hx.symm, hy.symm]
  let X : Colours (isOperatorCategory_homotopyIndex
      (valueTensor (imagedPrestack q hlift hfac ρ).deRham)) :=
    ⟨x, IsHomLift.domain_eq (imagedIndex hlift hfac ρ) (𝟙 (FinPtd.of 1)) g⟩
  let Y : Colours (isOperatorCategory_homotopyIndex
      (valueTensor (imagedPrestack q hlift hfac ρ).deRham)) :=
    ⟨y, IsHomLift.codomain_eq (imagedIndex hlift hfac ρ) (𝟙 (FinPtd.of 1)) g⟩
  let a : X ⟶ Y := ⟨g', h'⟩
  let b : X ⟶ Y := ⟨g, hg⟩
  have := faithful_pullValues (toImagedAlong (hlift := hlift) (hfac := hfac) ρ)
  let F := colourMap (isSymmetricMonoidalFunctor_pullValues
    (deRhamMap (imagedAlong (hlift := hlift) (hfac := hfac) (𝟙 ρ))))
  exact hg'.symm.trans (heq_of_eq (congrArg Subtype.val
    (F.map_injective (show F.map a = F.map b from Subtype.ext e))))

end SatakeTheory.MainEquivalence
