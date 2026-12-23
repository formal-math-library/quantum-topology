import Canon.Lemmas.MainEquivalence.Families.Proofs.BaseChangedEdges
import Canon.Lemmas.MainEquivalence.Families.Proofs.SeenImages
import Canon.Lemmas.MainEquivalence.Families.Proofs.SinglePositions
import Canon.Lemmas.MainEquivalence.Families.Proofs.UniversalReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.UniversalTuples

/-!
# Families whose coCartesian edges have universal readings

The sections of a family on correspondences are read at the objects over operations with their
images.  When the coCartesian edges have universal values, and the objects that are read are all
objects over an operation and over its output, cocartesian arrows over the operation are read as
universal arrows.

## Main results

* `SatakeTheory.MainEquivalence.ImagedReadings.ReadsUniversally.comp_iso`
* `SatakeTheory.MainEquivalence.ImagedReadings.readsUniversally_ofFamily`
-/

universe u w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  LanglandsTheory.Sections SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A map of operations is invertible if the maps before and after the part are. -/
theorem isIso_operation_of_isIso {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}}
    {ρ σ : Operation π} (f : ρ ⟶ σ) [IsIso f.pre] [IsIso f.post] : IsIso f := by
  have hf : f.pre ≫ σ.hom ≫ f.post = ρ.hom := f.fac
  refine ⟨⟨⟨inv f.pre, inv f.post, ?_, ?_⟩, Operation.Hom.ext ?_ ?_, Operation.Hom.ext ?_ ?_⟩⟩
  · rw [← hf]
    simp
  · have h := positionMap_comp π f.post (inv f.post) σ.root
    rw [IsIso.hom_inv_id, positionMap_id, f.map_root, Option.bind_some] at h
    exact h.symm
  · exact IsIso.hom_inv_id f.pre
  · exact IsIso.inv_hom_id f.post
  · exact IsIso.inv_hom_id f.pre
  · exact IsIso.hom_inv_id f.post

/-- Universal arrows followed by an isomorphism over an identity. -/
theorem isUniversalOver_comp_map {C C' D : Type*} [Category* C] [Category* C'] [Category* D]
    {P : C ⥤ D} {P' : C' ⥤ D} {R : C' ⥤ C} {a b c : D} {φ : a ⟶ b} {ψ : b ⟶ c} {x : C} {y y' : C'}
    {θ : x ⟶ R.obj y} {θ' : x ⟶ R.obj y'} (h : IsUniversalOver P P' R φ ψ θ) (hx : P.obj x = a)
    (j : y ⟶ y') [IsIso j] (hj : P'.IsHomLift (𝟙 b) j) (w : θ ≫ R.map j = θ') :
    IsUniversalOver P P' R φ ψ θ' :=
  have := IsHomLift.id (p := P) hx
  LanglandsTheory.IsUniversalOver.of_square (𝟙 x) j (w.trans (Category.id_comp _).symm) h

namespace ImagedReadings

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ O} {R : ImagedReadings hlift hfac P}

/-- Universal readings do not depend on the target up to isomorphism. -/
theorem ReadsUniversally.comp_iso {ρ : Operation π} {x z y : 𝒴} {φ : x ⟶ z}
    (hu : R.ReadsUniversally ρ φ) (hφ : P.IsHomLift ρ.hom φ) (i : z ≅ y)
    (hi : P.IsHomLift (𝟙 ρ.tgt) i.hom) : R.ReadsUniversally ρ (φ ≫ i.hom) := by
  intro hx hy h
  have hz : P.obj z = ρ.tgt := IsHomLift.codomain_eq P ρ.hom φ
  let τ := Operation.identity ρ.tgt ρ.root
  let a : (⟨RootTuple.output τ, z, hz⟩ : BaseChange (RootTuple.operator τ) P) ⟶
    ⟨RootTuple.output τ, y, hy⟩ := ⟨𝟙 _, i.hom, hi⟩
  have hi' : P.IsHomLift (𝟙 ρ.tgt) i.inv := inferInstance
  let b : (⟨RootTuple.output τ, y, hy⟩ : BaseChange (RootTuple.operator τ) P) ⟶
    ⟨RootTuple.output τ, z, hz⟩ := ⟨𝟙 _, i.inv, hi'⟩
  have ha : IsIso a := ⟨b, BaseChange.Hom.ext (Category.comp_id _) i.hom_inv_id,
    BaseChange.Hom.ext (Category.comp_id _) i.inv_hom_id⟩
  have hj : (imagedIndex hlift hfac τ).IsHomLift (𝟙 _) ((R.read τ).map a) :=
    isHomLift_of_comp_eq (R.read_index τ) a
  refine isUniversalOver_comp_map (hu hx hz hφ)
    (Functor.congr_obj (R.read_index ρ) ⟨RootTuple.inputs ρ, x, hx⟩) ((R.read τ).map a) hj ?_
  rw [Category.assoc]
  refine (congrArg (_ ≫ ·) (R.map_read_output ρ hz hy i.hom hi).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
  exact ((R.read ρ).map_comp _ _).symm.trans
    (congrArg (R.read ρ).map (BaseChange.Hom.ext (Category.comp_id _) rfl))

end ImagedReadings

section Family

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {C Q : Type (u + 1)} [Category.{u} C] [Category.{u} Q]
  {p : C ⥤ Operation π × CommAlgCat.{u} k} {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  {F : Q ⥤ C} (hF : F ⋙ p = q) {A : SSet.{u + 1}} {α : A ⟶ nerve O} (hα : IsCoCartesianFibration α)
  (m : A ⟶ correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
    (moduleFamilyProj k)) (hm : m ≫ correspondenceFamily.proj _ _ _ = α)
  (hlift₀ : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac₀ : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  (hW : leftFibrations (lift ω a))
  (hV : leftFibrations (lift (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))))

include hW hV in
/-- **CoCartesian edges with universal values have universal readings** at operations over which
the objects that are read are those of the family. -/
theorem ImagedReadings.readsUniversally_ofFamily
    (hu : ∀ {e : A _⦋1⦌}, IsCoCartesianEdge α e → IsUniversalEdge _ _ _ (m.app _ e))
    (ρ : Operation π)
    (h₀ : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (Hecke.fibreFunctor F (𝟭 _) hF hlift hfac hlift₀ hfac₀ ρ)
        R)).IsEquivalence)
    (h₁ : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (Hecke.fibreFunctor F (𝟭 _) hF hlift hfac hlift₀ hfac₀
        (Operation.identity ρ.tgt ρ.root)) R)).IsEquivalence)
    {x z : ((truncation 2).obj A).HomotopyCategory} {φ : x ⟶ z}
    (hφ : (indexFunctor α).IsStronglyCocartesian ρ.hom φ) :
    (ImagedReadings.ofFamily (hlift := hlift) (hfac := hfac) hc hF hα m hm).ReadsUniversally ρ
      φ := by
  obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective x
  obtain ⟨d, e, i, he, he', hi, rfl⟩ := exists_isHomLift_homMk hα hφ
  refine ImagedReadings.ReadsUniversally.comp_iso ?_ he' i hi
  intro hx hz h
  let τ := Operation.identity ρ.tgt ρ.root
  let f : RootTuple.inputs ρ ⟶ (RootTuple.along (toOutput ρ.hom ρ.root)).obj (RootTuple.output τ) :=
    ⟨(RootTuple.operation ρ).map, (Category.id_comp _).trans (Category.comp_id _).symm,
      (congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)⟩
  have hf : f = RootTuple.operation ρ ≫ eqToHom (RootTuple.along_output ρ).symm := by
    refine RootTuple.Hom.ext (Eq.symm ?_)
    refine ((RootTuple.forget ρ).map_comp _ _).trans ((congrArg (_ ≫ ·)
      (eqToHom_map (RootTuple.forget ρ) (RootTuple.along_output ρ).symm)).trans ?_)
    exact Category.comp_id (RootTuple.operation ρ).map
  obtain ⟨A, B, E, hE₁, hE₂, hA, hB, hE⟩ := exists_baseChangeHo_map hα (κ := RootTuple.operator ρ)
    (⟨RootTuple.operation ρ, HomotopyCategory.homMk e.toTruncated, h⟩ :
      (⟨_, _, hx⟩ : BaseChange _ (indexFunctor α)) ⟶ ⟨_, _, hz⟩) e rfl rfl HEq.rfl
  obtain ⟨v, hv₁, hv₂, hv⟩ := exists_baseChangeHo_obj hα (κ := RootTuple.operator τ)
    (Y := RootTuple.output τ) (b := d) hz
  let K (σ : Operation π) : pullback (nerveMap (RootTuple.operator σ)) α ⟶
      pullback (nerveMap (RootTuple.operator σ)) (correspondenceFamily.proj _ _ _) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ m) (familyMap_condition m hm _)
  have hK₁ (σ : Operation π) : K σ ≫ pullback.fst _ _ = _ := pullback.lift_fst _ _ _
  have hK₂ (σ : Operation π) : K σ ≫ pullback.snd _ _ = _ := pullback.lift_snd _ _ _
  let r := E.map (K ρ ≫ imagedReading (hlift := hlift) (hfac := hfac) hc hF ρ)
  have hZ : (RootTuple.output τ).tuple.part = FinPtd.of 1 :=
    ULift.ext _ _ (PartTuple.card_ofSet_singleton (F := π) ρ.root)
  let b : Fin (RootTuple.output τ).tuple.part.card :=
    ⟨0, (congrArg FinPtd.card hZ).symm ▸ Nat.zero_lt_one⟩
  have hb : (RootTuple.output τ).tuple.position b = ρ.root := PartTuple.position_mem_ofSet b
  have hρ : (rootOutput (ComposableArrows.mk₁ f) 0 b).right = ρ :=
    congrArg (fun r => (⟨ρ.src, ρ.tgt, ρ.hom, r⟩ : Operation π)) hb
  have hτ : (rootVertex (RootTuple.output τ) b).right = τ :=
    congrArg (fun r => (⟨ρ.tgt, ρ.tgt, 𝟙 _, r⟩ : Operation π)) hb
  have hρ' : IsIso (rootOutput (ComposableArrows.mk₁ f) 0 b).hom :=
    @isIso_operation_of_isIso _ _ _ _ _ _ (inferInstanceAs (IsIso (𝟙 ρ.src)))
      (inferInstanceAs (IsIso (𝟙 ρ.tgt ≫ 𝟙 ρ.tgt)))
  have hτ' : IsIso (rootVertex (RootTuple.output τ) b).hom :=
    @isIso_operation_of_isIso _ _ _ _ _ _ (inferInstanceAs (IsIso (𝟙 ρ.tgt)))
      (inferInstanceAs (IsIso (𝟙 ρ.tgt)))
  have key : ∀ {σ σ' : Operation π} (_ : σ = σ') (_ : ∀ R : CommAlgCat.{u} k, IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (Hecke.fibreFunctor F (𝟭 _) hF hlift
        hfac hlift₀ hfac₀ σ') R)).IsEquivalence) (R : CommAlgCat.{u} k), IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (Hecke.fibreFunctor F (𝟭 _) hF hlift
        hfac hlift₀ hfac₀ σ) R)).IsEquivalence := by
    rintro _ _ rfl h
    exact h
  refine isUniversalOver_rootReading (imagedFamily hc hF ρ) (imagedFamily hc hF τ)
    (toOutput ρ.hom ρ.root) (ClassicalPrestack.deRhamMap (imagedAlong (toOutput ρ.hom ρ.root)))
    (imagedFamily_along hc hF (toOutput ρ.hom ρ.root)) hV f hZ b
    (isEquivalence_sectionsFunctor_underPoint hc hlift₀ hfac₀ hF hW _ (key hρ h₀))
    (isEquivalence_sectionsFunctor_underPoint hc hlift₀ hfac₀ hF hW _ (key hτ h₁))
    (e := (K ρ).app _ E.edge) ?_ ?_ (z := (K τ).app _ v) ?_ ?_ (r := r) ?_ ?_ ?_ ?_
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hK₁ ρ) (op ⦋1⦌)) E.edge).trans
      (hE₁.trans ((mk₁_comp_eqToHom _ _).symm.trans (congrArg ComposableArrows.mk₁ hf.symm)))
  · have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (hK₂ ρ) (op ⦋1⦌)) E.edge
    have h₃ := h₂.trans (congrArg (m.app (op ⦋1⦌)) hE₂)
    exact h₃ ▸ hu he
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hK₁ τ) (op ⦋0⦌)) v).trans hv₁
  · have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (hK₂ ρ) (op ⦋1⦌)) E.edge
    have h₃ := h₂.trans (congrArg (m.app (op ⦋1⦌)) hE₂)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hK₂ τ) (op ⦋0⦌)) v).trans
      ((congrArg (m.app (op ⦋0⦌)) (hv₂.trans e.tgt_eq.symm)).trans
        ((δ_naturality_apply m 0 e.edge).trans (congrArg _ h₃.symm)))
  · rfl
  · exact congrArg (mapHo (K ρ ≫ imagedReading (hlift := hlift) (hfac := hfac) hc hF ρ)).obj hA
  · exact congrArg (mapHo (K τ ≫ imagedReading (hlift := hlift) (hfac := hfac) hc hF τ)).obj hv
  · let G := mapHo (K ρ ≫ imagedReading (hlift := hlift) (hfac := hfac) hc hF ρ)
    have hG : ∀ {a b a' b'} (_ : a = a') (_ : b = b') {s : a ⟶ b} {t : a' ⟶ b'} (_ : s ≍ t),
        G.map s ≍ G.map t := by
      rintro _ _ _ _ rfl rfl _ _ ⟨⟩
      exact HEq.rfl
    exact (CategoryTheory.comp_eqToHom_heq _ _).trans (hG hA hB hE)

end Family

end SatakeTheory.MainEquivalence

end
