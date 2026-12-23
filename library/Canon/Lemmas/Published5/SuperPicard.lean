/-
An invertible module category over the super vector spaces that is not the regular one.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.InvertibleSubgroup
import Canon.Lemmas.FusionMat.Grading
import Canon.Lemmas.ModularExtension.Sixteen.Std
import Canon.Lemmas.TambaraYamagami.ModelGrading
import Canon.Lemmas.TensorCat.GCrossed.OfBraided
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CrossedToGraded
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ExtensionModel
import Canon.Lemmas.TensorCat.SVec
import Canon.Lemmas.TensorCat.SubcategoryLift

/-!
# An invertible module category over the super vector spaces

An Ising category is graded by the group with two elements. Its even part is the category of super
vector spaces, which is symmetric, and its odd part has one simple object. So it is a braided
crossed extension of the super vector spaces, and its odd part is an invertible module category
over them, of order two and not equivalent to the regular one.

* `Published5.SuperPicard.nonempty_product_componentModule`: components of inverse degrees of an
  extension with central structure have the product `C`.
* `Published5.SuperPicard.superSpaces`: the super vector spaces as a finite tensor category, with
  `not_hasTrivialMugerCenter`.
* `Published5.SuperPicard.parityIso`: the parity involution.
* `Published5.SuperPicard.isingExtension`: the Ising category as a crossed extension.
* `Published5.SuperPicard.oddModule`: its odd part, with `isInvertible_oddModule`,
  `nonempty_product_oddModule` and `not_isEquivalent_oddModule_self`.
-/

noncomputable section

namespace Published5.SuperPicard

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.SemisimpleModuleCat
  TensorCat.Sixteen

universe w v u t

section Product

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier] {M N P : SemisimpleModuleCat k C}

/-- A product that is `C` up to module equivalence presents `C`. -/
theorem nonempty_product_self {c : FinBimodCat.Composite M.toBimod N.toBimod P.toBimod}
    (hc : IsModuleComposite c) (F : (self C).carrier ⥤ P.carrier) [F.LeftLinear C.carrier]
    [F.IsEquivalence] (hF : IsRightExactLinear k F) : Nonempty (Product M N (self C)) := by
  let : F.asEquivalence.functor.LeftLinear C.carrier := ‹F.LeftLinear C.carrier›
  let : F.asEquivalence.inverse.LeftLinear C.carrier := inverseLeftLinear F.asEquivalence
  have hJ := IsRightExactLinear.inverse F.asEquivalence hF
  let J := moduleFunctor (M := P) (N := self C) F.asEquivalence.inverse hJ
  have hJe : J.toFunctor.IsEquivalence :=
    inferInstanceAs F.asEquivalence.inverse.IsEquivalence
  exact ⟨⟨c.postcomp J hJe, hc.postcomp J (isModuleFunctor_moduleFunctor _ hJ) hJe⟩⟩

end Product

section Component

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier] {G : Type t} [Group G] {E : GradedExtension C G}

/-- Components of inverse degrees of an extension with central structure have the product `C`. -/
theorem nonempty_product_componentModule (κ : E.CentralStructure) {g h : G} (p : g * h = 1) :
    Nonempty (Product (E.componentModule h) (E.componentModule g) (self C)) := by
  obtain ⟨hadd, hlin, -, -, hcol⟩ := E.ι_isTensorFunctor
  obtain ⟨c⟩ := @nonempty_product_self k _ C (reverseBraiding C.carrier) _
    (E.componentModule g) (E.componentModule h) (E.componentModule 1) (κ.product p)
    (κ.isModuleComposite_product _) E.ι E.ιLeftLinear E.ι_isEquivalence ⟨hadd, hlin, hcol⟩
  exact ⟨⟨@swapComposite k _ C (reverseBraiding C.carrier) _ _ _ c.1,
    @isModuleComposite_swapComposite k _ C (reverseBraiding C.carrier) _ _ _ c.1 c.2⟩⟩

end Component

/-- The complex super vector spaces, as a finite tensor category. -/
def superSpaces : FinTensorCat.{0, 0, 1} ℂ where
  carrier := SVec.1
  isFiniteAbelian := inferInstance
  tensor_bilinear := isRightExactBilinear_curriedTensor_of_rigid ℂ _ SVec.isFusion.rigid
  rigid := SVec.isFusion.rigid

/-- The braiding with the Koszul sign. -/
instance : BraidedCategory superSpaces.carrier :=
  inferInstanceAs (BraidedCategory SVec.1)

instance : IsFusion ℂ superSpaces.carrier :=
  SVec.isFusion

/-- No non-zero map joins the even and the odd line. -/
theorem hom_unit_fermion_eq_zero (f : 𝟙_ SVec.1 ⟶ SVec.fermion) : f = 0 := by
  have : Simple (𝟙_ SVec.1) := simple_unit_of_isSemisimple ℂ
  have : Simple SVec.fermion := inferInstance
  by_contra h
  have := isIso_of_hom_simple h
  exact SVec.not_nonempty_fermion_iso_unit ⟨(asIso f).symm⟩

/-- **The super vector spaces are degenerate**: the odd line is transparent, and not the unit. -/
theorem not_hasTrivialMugerCenter : ¬ HasTrivialMugerCenter superSpaces.carrier := fun h =>
  SVec.not_nonempty_fermion_iso_unit
    ((hasTrivialMugerCenter_iff_forall_simple (C := SVec.1) ℂ).1 h SVec.fermion SVec.simple_fermion
      (by rw [SVec.mugerCenter_eq_top]; trivial))

/-- The parity involution, as an automorphism of the identity. -/
def parityIso : 𝟭 superSpaces.carrier ≅ 𝟭 superSpaces.carrier :=
  NatIso.ofComponents (fun X : SVec.1 => ⟨SVec.parity X, SVec.parity X,
    SVec.parity_comp_parity X, SVec.parity_comp_parity X⟩) fun f => (SVec.parity_naturality f).symm

/-- It moves the odd line. -/
theorem parityIso_fermion_ne : parityIso.hom.app SVec.fermion ≠ 𝟙 _ := fun h => by
  have h' : -𝟙 SVec.fermion = 𝟙 SVec.fermion := SVec.parity_fermion.symm.trans h
  have h2 : (2 : ℂ) • 𝟙 SVec.fermion = 0 := by
    rw [two_smul]
    nth_rw 1 [← h']
    exact neg_add_cancel _
  exact SVec.id_fermion_ne_zero ((smul_eq_zero_iff_right two_ne_zero).1 h2)

section Ising

variable {ξ : ℂ} (hξ : ξ ^ 8 = -1)

/-- The Ising category with parameter `ξ`. -/
abbrev Ising : Type 1 := Model (isingExtensionData hξ)

/-- Its grading: `𝟙` and `ψ` are even, `σ` is odd. -/
def degrees : Grading (Multiplicative (ZMod 2)) (Ising hξ) :=
  FusionMat.grading TambaraYamagami.fusion _ _ (some 1) (isingExtensionData hξ).coherent
    TambaraYamagami.degree TambaraYamagami.degree_of_fusion

/-- The simple object of a label has the degree of the label only. -/
theorem component_X_iff (s : Option (Multiplicative (ZMod 2))) (g : Multiplicative (ZMod 2)) :
    (degrees hξ).component g ((Model.realization (isingExtensionData hξ)).X s) ↔
      TambaraYamagami.degree s = g :=
  FusionMat.homogeneous_unitObj_iff (k := ℂ) TambaraYamagami.degree s g

/-- Sums of objects of degree `g` have degree `g`. -/
theorem component_of_decomp {S : Type} [Fintype S] {J : S → Type} [∀ s, Fintype (J s)]
    {Y : Ising hξ} {Z : S → Ising hξ} {g : Multiplicative (ZMod 2)}
    (hZ : ∀ s, (degrees hξ).component g (Z s)) (π : ∀ s, J s → (Y ⟶ Z s))
    (ι : ∀ s, J s → (Z s ⟶ Y)) (h : ∑ s, ∑ i, π s i ≫ ι s i = 𝟙 Y) :
    (degrees hξ).component g Y := by
  have h' : ∑ j : Σ s, J s, π j.1 j.2 ≫ ι j.1 j.2 = 𝟙 Y := by
    rw [Fintype.sum_sigma]
    exact h
  exact FusionMat.homogeneous_of_total (J := Σ s, J s) (fun j => π j.1 j.2)
    (fun j => ι j.1 j.2) h' fun j => hZ j.1

/-- Super vector spaces are even in the Ising category. -/
theorem component_ι (X : SVec.1) :
    (degrees hξ).component 1 ((Model.ι (isingExtensionData hξ)).obj X) := by
  let Q := Model.fermionRealization (isingExtensionData hξ)
  let d := svecRealization_generates.decomp X
  let e : (Model.ι (isingExtensionData hξ)).obj X ≅ Q.sumObj _ :=
    FSymbol.transferFunctorObjIso svecRealization Q svecRealization_generates d (Q.sumDecomp _)
  have := (degrees hξ).isClosedUnderIsomorphisms 1
  refine ((degrees hξ).component 1).prop_of_iso e.symm ?_
  refine component_of_decomp hξ (fun x => ?_) _ _ (Q.sumDecomp _).sum_π_ι
  refine (component_X_iff hξ _ 1).2 ?_
  rcases zmod_two_cases x with rfl | rfl
  · rfl
  · rfl

/-- An even object of the Ising category is a super vector space. -/
theorem essImage_ι {Y : Ising hξ} (hY : (degrees hξ).component 1 Y) :
    (Model.ι (isingExtensionData hξ)).essImage Y := by
  let h := isingExtensionData hξ
  let d := (Model.realization_generates h).decomp Y
  refine essImage_svecEmbedding _ (svecRestrictDecomp (Model.realization h)
    (Model.realization_isUnital h) h.fermion_ne.symm h.fusion_fermion d
    fun s hse hsp => ⟨fun i => ?_⟩)
  have hs : TambaraYamagami.degree s ≠ 1 := by
    rcases s with _ | a
    · exact TambaraYamagami.ofAdd_one_ne_one
    · have key : ∀ a : Multiplicative (ZMod 2), a ≠ 1 → a ≠ Multiplicative.ofAdd 1 → False := by
        decide
      exact (key a (fun ha => hse (congrArg some ha)) fun ha => hsp (congrArg some ha)).elim
  have h0 := (degrees hξ).eq_zero_of_ne hs ((component_X_iff hξ s _).2 rfl) hY (d.ι s i)
  have := (Model.realization h).simple (Model.realization_generates h) s
  refine id_nonzero ((Model.realization h).X s) ?_
  rw [← d.ι_π s i, h0, zero_comp]

/-- The Ising category with the trivial action and its own braiding. -/
def isingCrossed : BraidedGCrossedFusion.{0, 0, 0, 1} ℂ (Multiplicative (ZMod 2)) where
  carrier := Ising hξ
  crossed := BraidedGCrossed.ofBraided ℂ (degrees hξ) fun g h X hX => by
    rwa [mul_comm g h, mul_inv_cancel_right]

instance : (Model.ι (isingExtensionData hξ)).Monoidal :=
  (Model.ι_braided (isingExtensionData hξ)).toMonoidal

/-- The super vector spaces as the even part of the Ising category. -/
abbrev evenPart : SVec.1 ⥤ ((degrees hξ).component 1).FullSubcategory :=
  ((degrees hξ).component 1).lift (Model.ι (isingExtensionData hξ)) (component_ι hξ)

instance : (evenPart hξ).Monoidal :=
  SubcategoryLift.monoidal ((degrees hξ).component 1) (Model.ι (isingExtensionData hξ))
    (component_ι hξ)

instance : (evenPart hξ).Additive :=
  SubcategoryLift.additive ((degrees hξ).component 1) (Model.ι (isingExtensionData hξ))
    (component_ι hξ)

instance : (evenPart hξ).Linear ℂ :=
  SubcategoryLift.linear (k := ℂ) ((degrees hξ).component 1) (Model.ι (isingExtensionData hξ))
    (component_ι hξ)

instance : (evenPart hξ).IsEquivalence :=
  have : (evenPart hξ).EssSurj := ⟨fun Y => by
    obtain ⟨X, ⟨e⟩⟩ := essImage_ι hξ Y.property
    exact ⟨X, ⟨((degrees hξ).component 1).isoMk e⟩⟩⟩
  { }

theorem isTensorFunctor_evenPart : IsTensorFunctor ℂ (evenPart hξ) :=
  IsTensorFunctor.of_isEquivalence _

theorem exists_degree_eq : ∀ g : Multiplicative (ZMod 2),
    ∃ s : Option (Multiplicative (ZMod 2)), TambaraYamagami.degree s = g := by
  decide

theorem isFaithful_degrees : (degrees hξ).IsFaithful := fun g => by
  obtain ⟨s, hs⟩ := exists_degree_eq g
  have := (Model.realization (isingExtensionData hξ)).simple
    (Model.realization_generates (isingExtensionData hξ)) s
  exact ⟨(Model.realization (isingExtensionData hξ)).X s, (component_X_iff hξ s _).2 hs,
    Simple.not_isZero _⟩

/-- The crossed braiding in degree one is the braiding of the Ising category. -/
theorem trivialBraiding_isingCrossed (X Y : Ising hξ) (hX : (degrees hξ).component 1 X) :
    ((isingCrossed hξ).crossed.trivialBraiding X hX Y).hom = (β_ X Y).hom := by
  have h : (GroupAction.trivial (Multiplicative (ZMod 2)) (Ising hξ)).unitIso.hom.app Y = 𝟙 Y := by
    have h1 := (GroupAction.trivial (Multiplicative (ZMod 2)) (Ising hξ)).map_unitIso_hom_app Y
    rw [NatTrans.comp_app, GroupAction.congrIso_hom_app] at h1
    simpa [GroupAction.trivial] using h1
  change (β_ X Y).hom ≫
    (GroupAction.trivial (Multiplicative (ZMod 2)) (Ising hξ)).unitIso.hom.app Y ▷ X = _
  rw [h]
  exact (congrArg _ (id_whiskerRight Y X)).trans (Category.comp_id _)

/-- **The Ising category as a crossed extension of the super vector spaces** by the group with two
elements. -/
def isingExtension :
    BraidedGCrossedExtension ℂ (Multiplicative (ZMod 2)) superSpaces.carrier where
  total := isingCrossed hξ
  isFaithful := isFaithful_degrees hξ
  emb := evenPart hξ
  monoidal := SubcategoryLift.monoidal ((degrees hξ).component 1) (Model.ι (isingExtensionData hξ))
    (component_ι hξ)
  isTensorFunctor := isTensorFunctor_evenPart hξ
  isEquivalence := (inferInstance : (evenPart hξ).IsEquivalence)
  map_braiding X Y := by
    refine ObjectProperty.hom_ext _
      ((Functor.LaxBraided.braided (F := Model.ι (isingExtensionData hξ)) X Y).trans ?_)
    rw [← trivialBraiding_isingCrossed hξ _ _ (component_ι hξ X)]
    rfl

/-- The simple object `σ`. -/
abbrev sigma : Ising hξ := (Model.realization (isingExtensionData hξ)).X none

theorem id_sigma_ne_zero : 𝟙 (sigma hξ) ≠ 0 :=
  have := (Model.realization (isingExtensionData hξ)).simple
    (Model.realization_generates (isingExtensionData hξ)) none
  id_nonzero _

/-- A non-zero odd object has `σ` as a summand. -/
theorem exists_retract_sigma {Y : Ising hξ}
    (hY : (degrees hξ).component (Multiplicative.ofAdd 1) Y) (h0 : ¬ IsZero Y) :
    ∃ (i : sigma hξ ⟶ Y) (p : Y ⟶ sigma hξ), i ≫ p = 𝟙 _ := by
  let h := isingExtensionData hξ
  let d := (Model.realization_generates h).decomp Y
  by_contra hne
  push Not at hne
  refine h0 ((IsZero.iff_id_eq_zero Y).2 ?_)
  rw [← d.sum_π_ι]
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun i _ => ?_
  rcases s with _ | a
  · exact absurd (d.ι_π none i) (hne _ _)
  · rw [(degrees hξ).eq_zero_of_ne (fun e => TambaraYamagami.ofAdd_one_ne_one e.symm)
      ((component_X_iff hξ (some a) 1).2 rfl) hY (d.ι (some a) i), comp_zero]

/-- Two non-zero odd objects have a non-zero morphism between them. -/
theorem exists_hom_ne_zero {Y Z : Ising hξ}
    (hY : (degrees hξ).component (Multiplicative.ofAdd 1) Y)
    (hZ : (degrees hξ).component (Multiplicative.ofAdd 1) Z) (hY0 : ¬ IsZero Y) (hZ0 : ¬ IsZero Z) :
    ∃ f : Y ⟶ Z, f ≠ 0 := by
  obtain ⟨i, p, hip⟩ := exists_retract_sigma hξ hY hY0
  obtain ⟨j, q, hjq⟩ := exists_retract_sigma hξ hZ hZ0
  refine ⟨p ≫ j, fun h => id_sigma_ne_zero hξ ?_⟩
  rw [← hip, ← Category.comp_id (i ≫ p), ← hjq, Category.assoc, reassoc_of% h, zero_comp, comp_zero]

/-- **The odd part of the Ising category**, as a module category over the super vector spaces. -/
def oddModule : SemisimpleModuleCat ℂ superSpaces :=
  (isingExtension hξ).gradedExtension.componentModule (Multiplicative.ofAdd 1)

/-- The square of the odd part is `C`. -/
theorem nonempty_product_oddModule :
    Nonempty (Product (oddModule hξ) (oddModule hξ) (self superSpaces)) :=
  nonempty_product_componentModule (isingExtension hξ).centralStructure (by decide)

/-- The odd part is invertible. -/
theorem isInvertible_oddModule : (oddModule hξ).IsInvertible :=
  ⟨_, nonempty_product_oddModule hξ⟩

/-- **The odd part is not equivalent to the super vector spaces**, which have two simple objects. -/
theorem not_isEquivalent_oddModule_self : ¬ (oddModule hξ).IsEquivalent (self superSpaces) := by
  rintro ⟨F, -, hF⟩
  let G : ((degrees hξ).component (Multiplicative.ofAdd 1)).FullSubcategory ⥤ SVec.1 := F.toFunctor
  have : G.IsEquivalence := hF
  have : G.Additive := F.isRightExactLinear.1
  have hne {X : SVec.1} (hX : ¬ IsZero X) : ¬ IsZero (G.objPreimage X).obj := fun h =>
    hX ((G.map_isZero ((IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _
      ((IsZero.iff_id_eq_zero _).1 h)))).of_iso (G.objObjPreimageIso X).symm)
  have : Simple (𝟙_ SVec.1) := simple_unit_of_isSemisimple ℂ
  have : Simple SVec.fermion := inferInstance
  obtain ⟨f, hf⟩ := exists_hom_ne_zero hξ (G.objPreimage (𝟙_ SVec.1)).property
    (G.objPreimage SVec.fermion).property (hne (Simple.not_isZero _)) (hne (Simple.not_isZero _))
  have h0 := hom_unit_fermion_eq_zero ((G.objObjPreimageIso _).inv ≫
    G.map (ObjectProperty.homMk f) ≫ (G.objObjPreimageIso _).hom)
  rw [Iso.inv_comp_eq, comp_zero, Preadditive.IsIso.comp_right_eq_zero] at h0
  exact hf (congrArg (fun g => g.hom) (G.map_injective (h0.trans (G.map_zero _ _).symm)))

end Ising

end Published5.SuperPicard

end
