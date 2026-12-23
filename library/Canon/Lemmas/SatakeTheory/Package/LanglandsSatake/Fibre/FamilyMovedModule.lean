import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.LanglandsSatake.Fibre.PartsAdjunct
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PartBound
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PartTotal

/-!
# Classes moved from a module of the parameters

Let `f : X ⟶ Y` be smooth and `a` a map from a module `L` on `Y` to the direct image of `K`
shifted by `-δ`, as the inclusion of the lowest cohomology of a family.  Its adjunct is a family
`Ψ` of classes by codimension out of `f^* L` into `K`, and moving classes along it is injective
when following by `a` is injective in each degree.

## Main results

* `LanglandsSatake.exists_codimensionClasses_injective`
-/

noncomputable section

universe t t' w w' v v' u u'

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory ClassicalLanglands
  CategoryTheory.Abelian

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

section Family

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{t} A]
  {C : Type u'} [Category.{v'} C] [Abelian C] [HasDerivedCategory.{t'} C] {κ : Type}

/-- The functor takes the sum of the `N i` shifted by `j i` to `G`. -/
private def SumsTo [Finite κ] (R : DerivedCategory C ⥤ DerivedCategory A) (N : κ → C) (j : κ → ℤ)
    (G : DerivedCategory A) : Prop :=
  Nonempty (R.obj (⨁ fun i => ((singleFunctor C 0).obj (N i))⟦j i⟧) ≅ G)

/-- The family of a map into an object to which the right adjoint takes the sum of the parts. -/
private theorem exists_classes_injective_of_sumsTo [HasExt.{w} A] [HasExt.{w'} C] [Fintype κ]
    {F : A ⥤ C} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {R : DerivedCategory C ⥤ DerivedCategory A} (adj : F.mapDerivedCategory ⊣ R) {N : κ → C}
    {j : κ → ℤ} {G : DerivedCategory A} (h : SumsTo R N j G) {b : Bicone N} (hb : b.IsBilimit)
    {L : A} {S : AddSubgroup (∀ n, Ext (F.obj L) b.pt n)}
    (hS : ∀ x, x ∈ S ↔ x ∈ partsClasses b j (F.obj L)) (a : (singleFunctor A 0).obj L ⟶ G) :
    ∃ Ψ ∈ S, ∀ O : A, (∀ m : ℕ, Function.Injective fun y :
        ((singleFunctor A 0).obj O)⟦-(m : ℤ)⟧ ⟶ (singleFunctor A 0).obj L => y ≫ a) →
      Function.Injective fun x : ∀ m, Ext O L m => gradedComp (LanglandsSatake.gradedMap F
          x) Ψ := by
  classical
  obtain ⟨e⟩ := h
  obtain ⟨Ψ, hΨ, h⟩ := exists_partsClasses_injective F adj hb j e a
  exact ⟨Ψ, (hS Ψ).2 hΨ, h⟩

end Family

section Schemes

variable {Z W : Scheme.{u}} {O : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  {P : Sheaf (Opens.grothendieckTopology W) RingCat.{u}}
  [HasDerivedCategory.{w} (SheafOfModules.{u} O)] [HasDerivedCategory.{w'} (SheafOfModules.{u} P)]
  (R : DerivedCategory (SheafOfModules.{u}
      (J := @Opens.grothendieckTopology _ (TopCat.str _)) O) ⥤
    DerivedCategory (SheafOfModules.{u}
      (J := @Opens.grothendieckTopology _ (TopCat.str _)) P))
  (F : DerivedCategory (SheafOfModules.{u} O) ⥤ DerivedCategory (SheafOfModules.{u} P))
  [R.Additive] [R.CommShift ℤ] [F.Additive] {κ : Type} [Finite κ] (δ : ℤ)
  (N : SheafOfModules.{u} O) {V : ℤ → Z.Opens} {e : κ → ℤ}

/-- A functor that agrees with the shift of another one by `-r` on the extensions from the part of
index `r` takes their sum to a shift of the value of the other functor. -/
private theorem sumsTo_parts (hV : ∀ i, IsClosed (V (e i) : Set Z))
    (hd : Pairwise fun i j => V (e i) ⊓ V (e j) = ⊥) (hc : ⨆ i, V (e i) = ⊤)
    (π : ∀ i, Nonempty (extendFromOpen (V (e i)) O ⋙ singleFunctor (SheafOfModules.{u} O) 0 ⋙ R ≅
      extendFromOpen (V (e i)) O ⋙ singleFunctor (SheafOfModules.{u} O) 0 ⋙ F ⋙
        shiftFunctor _ (-e i))) :
    SumsTo R (fun i => (extendFromOpen (V (e i)) O).obj N) (fun i => e i - δ)
      ((F.obj ((singleFunctor _ 0).obj N))⟦-δ⟧) := by
  have := Fintype.ofFinite κ
  exact (exists_natural_iso_of_clopen_parts_scheme R F V e hV hd hc δ fun i => (π i).some).elim
    fun E _ => ⟨E N⟩

end Schemes

attribute [local instance] SheafOfModules.hasExt SheafOfModules.isGrothendieckAbelian
  isLeftAdjoint_Qh_sheafOfModules DerivedCategory.kInjectiveDerivedCommShift

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom] (f : X ⟶ Y)

/-- The parts that occur cover the space. -/
private theorem iSup_relativeDimensionIndex :
    ⨆ r : {r : ℤ // relativeDimensionPart f r ≠ ⊥}, relativeDimensionPart f r.1 = ⊤ :=
  eq_top_iff.2 fun x hx => by
    obtain ⟨r, hr⟩ := TopologicalSpace.Opens.mem_iSup.1 ((iSup_relativeDimensionPart f).ge hx)
    exact TopologicalSpace.Opens.mem_iSup.2
      ⟨⟨r, (TopologicalSpace.Opens.ne_bot_iff_nonempty _).2 ⟨x, hr⟩⟩, hr⟩

variable [CharZero k] [IsAlgClosed k] [Smooth f.left]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- The right adjoint of the inverse image takes the sum of the shifted parts of a module to the
shift of its direct image. -/
private theorem sumsTo_directImage [Finite {r : ℤ // relativeDimensionPart f r ≠ ⊥}] (δ : ℤ)
    {K : SheafOfModules.{u} (differentialOperatorSheaf X)} :
    SumsTo (kInjectiveDerived (transferBimodule f).sheafHom)
      (fun r : {r : ℤ // relativeDimensionPart f r ≠ ⊥} =>
        (extendFromOpen (relativeDimensionPart f r.1) (differentialOperatorSheaf X)).obj K)
      (fun r => r.1 - δ) (((directImage f).obj ((singleFunctor _ 0).obj K))⟦-δ⟧) :=
  sumsTo_parts (kInjectiveDerived (transferBimodule f).sheafHom) (directImage f) δ K
    (isClosed_relativeDimensionIndex f) (pairwise_disjoint_relativeDimensionIndex f)
    (iSup_relativeDimensionIndex f) fun r => nonempty_kInjectiveDerived_part_iso f r.1

variable [CompactSpace X.left] [PreservesFiniteLimits (modulePullback f)]
  [PreservesFiniteColimits (modulePullback f)]

/-- **The family of a map into a direct image** moves classes injectively where following by the
map does. -/
theorem exists_codimensionClasses_injective (δ : ℕ)
    {K : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {L : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (a : (singleFunctor _ 0).obj L ⟶
      ((directImage f).obj ((singleFunctor _ 0).obj K))⟦-(δ : ℤ)⟧) :
    ∃ Ψ ∈ codimensionClasses f δ L K, ∀ O : SheafOfModules.{u} (differentialOperatorSheaf Y),
      (∀ m : ℕ, Function.Injective fun y :
        ((singleFunctor _ 0).obj O)⟦-(m : ℤ)⟧ ⟶ (singleFunctor _ 0).obj L => y ≫ a) →
      Function.Injective fun x : ∀ m, Ext O L m =>
        gradedComp (LanglandsSatake.gradedMap (modulePullback f) x) Ψ := by
  have : Finite {r : ℤ // relativeDimensionPart f r ≠ ⊥} :=
    (finite_relativeDimensionPart_ne_bot f).to_subtype
  let := Fintype.ofFinite {r : ℤ // relativeDimensionPart f r ≠ ⊥}
  exact exists_classes_injective_of_sumsTo (F := modulePullback f)
    (A := SheafOfModules.{u} (differentialOperatorSheaf Y))
    (C := SheafOfModules.{u} (differentialOperatorSheaf X))
    (S := codimensionClasses f δ L K)
    RelativeBimodule.derivedSheafTensorAdjunction (sumsTo_directImage f δ)
    (isBilimitPartBicone (isClosed_relativeDimensionIndex f)
      (pairwise_disjoint_relativeDimensionIndex f) (iSup_relativeDimensionIndex f) K)
    (fun x => mem_codimensionClasses_iff_partsClasses (f := f) (δ := δ) (M := L) (N := K) (x := x))
    a

end SatakePackage.LanglandsSatake

end
