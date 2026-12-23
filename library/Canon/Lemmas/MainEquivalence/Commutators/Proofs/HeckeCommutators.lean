import Canon.Lemmas.InfinityCat.RelativeLocalization.CartesianCounit
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.ColourJoins
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.ProductCommutators
import Canon.Lemmas.SatakeTheory.Unique.Final.FiniteSums
import Canon.Lemmas.SatakeTheory.Unique.Representations.OutputSpaces

/-!
# Commutators of maps of Hecke colours

A map `κ` of the Hecke colours of two sheaves for one label is given.  The Leibniz rule computes its
commutators with the colours of products of crystals and representations.  In the letters of Hecke
colours, this commutator is the difference of two functors of `κ`: the product acts first, or
second.

## Main definitions and results

* `SatakeTheory.MainEquivalence.hoToFiber`: Hecke colours, as objects over a colour.
* `SatakeTheory.MainEquivalence.toSheafColours_comp_colourImage`: the images of sheaves are their
  Hecke colours, and `SatakeTheory.MainEquivalence.hoSatakeHom`: so are the maps.
* `SatakeTheory.MainEquivalence.additive_colourImage`: sums are kept.
* `SatakeTheory.MainEquivalence.IsProductDifference`: maps of sheaves that are such a difference, up
  to isomorphisms in each term.
* `SatakeTheory.MainEquivalence.IsCommutator.isProductDifference`: **commutators** are.
* `SatakeTheory.MainEquivalence.ColourProduct.isProductDifference`: those with products of crystals
  and representations, by **the Leibniz rule.**
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory
  FactorisationOperad SatakeTheory.CoarseFunctor
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Functors

variable {𝒜 ℬ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞]

/-- Equivalences are additive. -/
theorem additive_of_isEquivalence [Preadditive 𝒜] [Preadditive ℬ] [HasFiniteCoproducts 𝒜]
    (F : 𝒜 ⥤ ℬ) [F.IsEquivalence] : F.Additive := by
  have := HasFiniteBiproducts.of_hasFiniteCoproducts (C := 𝒜)
  have : HasBinaryBiproducts 𝒜 := hasBinaryBiproducts_of_finite_biproducts 𝒜
  exact Functor.additive_of_preserves_binary_products F

variable {L : 𝒜 ⥤ ℬ} {K : ℬ ⥤ 𝒞} {M : 𝒜 ⥤ 𝒞} (e : L ⋙ K = M) {U C : 𝒜} {A A' : ℬ}

/-- The values of a composite functor. -/
def mapIsoOfEq (a : L.obj U ≅ A) : M.obj U ≅ K.obj A :=
  eqToIso (Functor.congr_obj e U).symm ≪≫ K.mapIso a

/-- The values of a composite functor are natural. -/
theorem map_comp_mapIsoOfEq {a : L.obj U ≅ A} {c : L.obj C ≅ A'} {f : U ⟶ C} {d : A ⟶ A'}
    (h : L.map f ≫ c.hom = a.hom ≫ d) :
    M.map f ≫ (mapIsoOfEq e c).hom = (mapIsoOfEq e a).hom ≫ K.map d := by
  subst e
  simp [mapIsoOfEq, ← Functor.map_comp, h]

/-- A map whose image is a difference is a difference. -/
theorem exists_eq_sub_of_map [Preadditive 𝒜] [Preadditive ℬ] (F : 𝒜 ⥤ ℬ) [F.Full] [F.Faithful]
    [F.Additive] {x y x₁ y₁ x₂ y₂ : 𝒜} {I J : ℬ} {i : F.obj x ≅ I} {j : F.obj y ≅ J} {f : x ⟶ y}
    {d : I ⟶ J} (h : F.map f ≫ j.hom = i.hom ≫ d) {g₁ : x₁ ⟶ y₁} {g₂ : x₂ ⟶ y₂} {p : I ≅ F.obj x₁}
    {q : F.obj y₁ ≅ J} {p' : I ≅ F.obj x₂} {q' : F.obj y₂ ≅ J}
    (e : d = p.hom ≫ F.map g₁ ≫ q.hom - p'.hom ≫ F.map g₂ ≫ q'.hom) :
    ∃ (p : x ≅ x₁) (q : y₁ ≅ y) (p' : x ≅ x₂) (q' : y₂ ≅ y),
      f = p.hom ≫ g₁ ≫ q.hom - p'.hom ≫ g₂ ≫ q'.hom := by
  subst e
  refine ⟨F.preimageIso (i ≪≫ p), F.preimageIso (q ≪≫ j.symm), F.preimageIso (i ≪≫ p'),
    F.preimageIso (q' ≪≫ j.symm), F.map_injective (((Iso.eq_comp_inv j).2 h).trans ?_)⟩
  simp [Functor.map_sub, Preadditive.comp_sub, Preadditive.sub_comp]

end Functors

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H)

attribute [local instance] quasicategory_dgAlgebra additiveColours

include hG in
variable (X) in
/-- Hecke colours are carried along all operations. -/
theorem isCoCartesianFibration_automorphicFamily :
    IsCoCartesianFibration (automorphicFamily.proj k H X) :=
  isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hG)
    (isPushforwardClosed_isHalfTwisted hG)

variable {n : ℕ}

variable (X n) in
/-- Hecke colours, as objects over a colour. -/
def hoToFiber : HoHeckeColours (X := X) hG n ⥤
    (indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} n) :=
  fibreToFiber _ _

instance isEquivalence_hoToFiber : (hoToFiber X hG n).IsEquivalence :=
  have := (isCoCartesianFibration_automorphicFamily X hG).1
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  isEquivalence_fibreToFiber _ _

instance [Preadditive ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} n))] :
    (hoToFiber X hG n).Additive :=
  additive_of_isEquivalence _

variable (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (automorphicFamily.proj k H X)) (mapHo S))

include hG hS in
/-- The functor of a map of families keeps operations. -/
theorem keepsOperations_mapHo : KeepsOperations (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (automorphicFamily.proj k H X)) (mapHo S) :=
  have := (isCoCartesianFibration_automorphicFamily X hG).1
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have := (isCoCartesianFibration_representationFamily X BG).1
  have := quasicategory_of_innerFibration (representationFamily.proj X BG)
  keepsOperations_of_preservesValuesAndColimits (isCoCartesianFibration_representationFamily X BG)
    (isCoCartesianFibration_automorphicFamily X hG) hS

variable (n) in
/-- **The images of sheaves** are their Hecke colours. -/
theorem toSheafColours_comp_colourImage :
    toSheafColours (spreadPrestack X BG (Labels.{u} n)) ⋙ colourImage (spreadReading X BG) hΦ n =
      hoSatake hG hS n ⋙ hoToFiber X hG n := by
  refine fiber_functor_ext ?_
  have h₁ := congrArg (· ⋙ mapHo S) (toColours_comp_sheafColour X BG
    (isCoCartesianFamily_moduleFamilyProj k) n)
  refine h₁.trans ((mapHo_comp _ _).symm.trans ((congrArg mapHo ?_).trans (mapHo_comp _ _)))
  rw [Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _).symm

/-- The functor of a map of families is triangulated over one step. -/
theorem exists_isTriangulated_hoSatake :
    ∃ _ : (hoSatake hG hS n).CommShift ℤ, (hoSatake hG hS n).IsTriangulated := by
  have := quasicategory_qcoh (spreadPrestack X BG (Labels.{u} n))
  have := (isCoCartesianFibration_automorphicFamily X hG).1
  have := quasicategory_fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (wholeObj.{u} n))
  have := (isEquivalence_fromSpreadSheaves X BG n).2.1
  have h : SSet.PreservesSmallColimits.{u} (fromSpreadSheaves X BG n ≫
      InfinityCat.fibreMap S hS.choose (nerveEquiv.symm (wholeObj.{u} n))) :=
    PresentableObj.preservesSmallColimits_comp
      (isEquivalence_fromSpreadSheaves X BG n).preservesSmallColimits (hS.choose_spec.2 _)
  exact StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} n)))
    (hD := isStableCategory_fibre_automorphicFamily (X := X) hG
      (nerveEquiv.symm (wholeObj.{u} n))) h

/-- The functor of a map of families is additive over one step. -/
theorem additive_hoSatake : (hoSatake hG hS n).Additive := by
  obtain ⟨_, _⟩ := exists_isTriangulated_hoSatake (n := n) hG hS
  infer_instance

include hG hS in
/-- Images of sheaves keep sums of maps. -/
theorem additive_colourImage
    [Preadditive ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} n))] :
    (colourImage (spreadReading X BG) hΦ n).Additive := by
  have := additive_hoSatake (n := n) hG hS
  let L : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} n))) ⥤
    sheafColours (spreadPrestack X BG (Labels.{u} n)) := toSheafColours _
  have : L.IsEquivalence := Operators.isEquivalence_underlyingToColours _
  have : L.Additive := additive_of_isEquivalence L
  have e : hoSatake hG hS n ⋙ hoToFiber X hG n =
      L ⋙ colourImage (spreadReading X BG) hΦ n := (toSheafColours_comp_colourImage hG n hS hΦ).symm
  have : (L ⋙ colourImage (spreadReading X BG) hΦ n).Additive := e ▸ inferInstance
  exact Functor.additive_of_full_essSurj_comp L _

section Maps

variable {U C : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} n)))}
  {A A' : sheafColours (spreadPrestack X BG (Labels.{u} n))}
  (a : (toSheafColours (spreadPrestack X BG (Labels.{u} n))).obj U ≅ A)
  (c : (toSheafColours (spreadPrestack X BG (Labels.{u} n))).obj C ≅ A')

/-- The image of a sheaf is its Hecke colour. -/
abbrev heckeImageIso : (hoToFiber X hG n).obj ((hoSatake hG hS n).obj U) ≅
    (colourImage (spreadReading X BG) hΦ n).obj A :=
  mapIsoOfEq (toSheafColours_comp_colourImage hG n hS hΦ) a

/-- **Maps of the Hecke colours** of two sheaves are maps of their images. -/
def hoSatakeHom : ((hoSatake hG hS n).obj U ⟶ (hoSatake hG hS n).obj C) ≃
    ((colourImage (spreadReading X BG) hΦ n).obj A ⟶
      (colourImage (spreadReading X BG) hΦ n).obj A') :=
  (Functor.FullyFaithful.ofFullyFaithful (hoToFiber X hG n)).homEquiv.trans
    ((heckeImageIso hG hS hΦ a).homCongr (heckeImageIso hG hS hΦ c))

end Maps

variable {A A' : sheafColours (spreadPrestack X BG (Labels.{u} 0))}
  {U C : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0)))}
  {B B' : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} (n + 1))))}

/-- The Hecke colour of the map `f` of sheaves is a difference: a fixed colour `v` acts first, then
the map `κ` of Hecke colours, or second.  The isomorphisms of the two products with the Hecke
colours of `B` and `B'` are arbitrary, and those of one term need not fit those of the other.  So
`v` and `κ` do not determine the difference, and a sum of two such terms is one, too: commutators
have this property, but it does not characterise them. -/
def IsProductDifference (κ : (hoSatake hG hS 0).obj U ⟶ (hoSatake hG hS 0).obj C)
    (f : B ⟶ B') : Prop :=
  ∃ (v : (heckeColours k H X n) _⦋0⦌) (D D' : heckeColours k H X 0 ⟶ heckeColours k H X (n + 1))
    (_ : IsColourProduct Fin.succ (fun _ => 0) (SSet.const v) (𝟙 _) D)
    (_ : IsColourProduct (fun _ => 0) Fin.succ (𝟙 _) (SSet.const v) D')
    (p : (hoSatake hG hS (n + 1)).obj B ≅
      (StableHomotopy.map _ (isStableCategory_fibre_automorphicFamily hG _) D).obj _)
    (q : (StableHomotopy.map _ (isStableCategory_fibre_automorphicFamily hG _) D).obj _ ≅
      (hoSatake hG hS (n + 1)).obj B')
    (p' : (hoSatake hG hS (n + 1)).obj B ≅
      (StableHomotopy.map _ (isStableCategory_fibre_automorphicFamily hG _) D').obj _)
    (q' : (StableHomotopy.map _ (isStableCategory_fibre_automorphicFamily hG _) D').obj _ ≅
      (hoSatake hG hS (n + 1)).obj B'),
    (hoSatake hG hS (n + 1)).map f =
      p.hom ≫ (StableHomotopy.map _
        (isStableCategory_fibre_automorphicFamily hG _) D).map κ ≫ q.hom -
      p'.hom ≫ (StableHomotopy.map _
        (isStableCategory_fibre_automorphicFamily hG _) D').map κ ≫ q'.hom

variable {hG hS hΦ}
  {a : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj U ≅ A}
  {c : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj C ≅ A'}
  {κ : (hoSatake hG hS 0).obj U ⟶ (hoSatake hG hS 0).obj C}

/-- **Commutators are differences of products** of Hecke colours. -/
theorem IsCommutator.isProductDifference
    [Preadditive ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} (n + 1)))]
    {V : sheafColours (spreadPrestack X BG (Labels.{u} n))} {d}
    (hd : IsCommutator hΦ V (areJointlySurjective_succ n) (hoSatakeHom hG hS hΦ a c κ) d)
    (b : (toSheafColours (spreadPrestack X BG (Labels.{u} (n + 1)))).obj B ≅ _)
    (b' : (toSheafColours (spreadPrestack X BG (Labels.{u} (n + 1)))).obj B' ≅ _) {f : B ⟶ B'}
    (hf : (toSheafColours (spreadPrestack X BG (Labels.{u} (n + 1)))).map f ≫ b'.hom = b.hom ≫ d) :
    IsProductDifference hG hS κ f := by
  have hA := isCoCartesianFibration_automorphicFamily X hG
  have := hA.1
  have hQ := hasTuples_automorphicFamily hG hA
  let v : (heckeColours k H X n) _⦋0⦌ :=
    ⟨((mapHo S).obj (((spreadReading X BG).colour n).obj V)).as.as,
      mem_fibre_of_obj_eq ((colourImage (spreadReading X BG) hΦ n).obj V).2⟩
  obtain ⟨D, hD⟩ := exists_isColourProduct hG hA (fun j => (areJointlySurjective_succ n j).symm)
    (SSet.const v) (𝟙 (heckeColours k H X 0))
  obtain ⟨D', hD'⟩ := exists_isColourProduct hG hA (areJointlySurjective_succ n)
    (𝟙 (heckeColours k H X 0)) (SSet.const v)
  refine ⟨v, D, D', hD, hD', ?_⟩
  obtain ⟨p, q, p', q', e⟩ := hd.exists_eq_sub hA.1 hQ (v := v) rfl hD hD' (f := κ)
    (heckeImageIso hG hS hΦ a) (heckeImageIso hG hS hΦ c)
      ((Iso.eq_inv_comp _).1 (Iso.homCongr_apply _ _ _)).symm
  exact exists_eq_sub_of_map (hoToFiber X hG (n + 1))
    (map_comp_mapIsoOfEq (toSheafColours_comp_colourImage hG (n + 1) hS hΦ) hf) e

/-- **The Leibniz rule for Hecke colours**: if the commutators of `κ` with representations are
given, then those with a product of crystals and representations come from a map of sheaves. -/
theorem ColourProduct.isProductDifference
    [∀ n, Preadditive ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} n))]
    {a : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj U ≅ 𝟙_ _} {𝒜 : Type*}
    [Category* 𝒜] {V : 𝒜 ⥤ sheafColours (spreadPrestack X BG (Labels.{u} 0))}
    {θ : ∀ U : 𝒜, (atLabel (⟨1⟩ : Labels.{u} 1)).obj (V.obj U) ⟶
      (atLabel (⟨1⟩ : Labels.{u} 1)).obj (V.obj U) ⊗ (atLabel (⟨0⟩ : Labels.{u} 1)).obj A'}
    {h : AreJointlySurjective (fun _ : Fin 1 => (0 : Fin 2)) fun _ : Fin 1 => 1}
    (h₁ : IsCommutator hΦ (𝟙_ _) h (hoSatakeHom hG hS hΦ a c κ) 0)
    (hθ : ∀ U, IsCommutator hΦ (V.obj U) h (hoSatakeHom hG hS hΦ a c κ)
      (atUnit (fun _ => 0) (θ U))) (M : ColourProduct 𝒜 X (Labels.{u} n))
    (b : (toSheafColours (spreadPrestack X BG (Labels.{u} (n + 1)))).obj B ≅
      (afterLabel X BG n).obj (M.spreadColour V))
    (b' : (toSheafColours (spreadPrestack X BG (Labels.{u} (n + 1)))).obj B' ≅
      (afterLabel X BG n).obj (M.spreadColour V) ⊗
        (atLabel (⟨0⟩ : Labels.{u} (n + 1))).obj A') {f : B ⟶ B'}
    (hf : (toSheafColours (spreadPrestack X BG (Labels.{u} (n + 1)))).map f ≫ b'.hom =
      b.hom ≫ M.commutator θ) :
    IsProductDifference hG hS κ f := by
  have hA := isCoCartesianFibration_automorphicFamily X hG
  have := hA.1
  have (n : ℕ) : HasFiniteCoproducts
      ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} n)) :=
    have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
    hasFiniteCoproducts_fiber (isStableCategory_fibre_automorphicFamily (X := X) hG
      (nerveEquiv.symm (wholeObj.{u} n)))
  have (n : ℕ) : (colourImage (spreadReading X BG) hΦ n).Additive := additive_colourImage hG hS hΦ
  refine IsCommutator.isProductDifference (ColourProduct.isCommutator
    (hasTuples_representationFamily X BG) (hasTuples_automorphicFamily hG hA)
      (hasAdditiveJoins_automorphicFamily hG) h₁ hθ M)
    (b ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ (Functor.Monoidal.εIso (sheafRelabel fun _ => 0))) b' ?_
  rw [hf]
  simp [atUnit]

end SatakeTheory.MainEquivalence
