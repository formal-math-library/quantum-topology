import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.FullInclusionFullyFaithful
import Canon.Lemmas.InfinityCat.MarkedDescent.ArrowsRestriction
import Canon.Lemmas.InfinityCat.Replacement.Proofs.UniversalArrow
import Canon.Lemmas.LanglandsTheory.LevelFibre.Equivalence
import Canon.Lemmas.SatakeTheory.Tori.Localisation.FibrewiseSections
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.LastVertexLocality
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ReadingValues
import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionInclusion

/-!
# Sections given by points are fully faithful

Let `g : D ⥤ O` be the functor from the objects over an object of a category to a category of
operators.  If the points over the images of operations of `D` map to the replacement of a diagram
`P` over `K`, and are those of `P` at identities as far as sections are concerned, then coCartesian
sections along `K`, read at these points, are full among the sections over `D` of the family on
correspondences.  For sections along `K` are sections over the replacement with inverted last
vertices, these are families of sections over the values of `P`, and reading such families is an
equivalence on coCartesian sections over `D`.

## Main results

* `SatakeTheory.isFullyFaithful_restriction_desc`: restriction to the replacement.
* `SatakeTheory.isFullyFaithful_overFiber_reading`: sections given by points.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.replacement LanglandsSpectral
open InfinityCat.MarkedPair (sectionsOver restriction familyOver)
open Export (RelativeNerveSimplex relativeNerve)

open FoundationalLemmas.FullyFaithful (isFullyFaithful_iff_infinityCat)

noncomputable section

namespace SatakeTheory

variable {D O L : Type w} [Category.{0} D] [Category.{0} O] [Category.{0} L] {π : O ⥤ FinPtd.{w}}
  {t : D ⥤ L} {g' : L ⥤ O}
  {B E W K M : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {ζ : imagePoints (t ⋙ g') ω ⟶ K} {β : W ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {P : (ULiftHom.{w} D)ᵒᵖ ⥤ SSet.{w}}
  {ε : P ⟶ (Functor.const _).obj K}

section Descent

variable {J : Type w} [SmallCategory J] {P : Jᵒᵖ ⥤ SSet.{w}} {K X S : SSet.{w}} {q : X ⟶ S}
  {ε : P ⟶ (Functor.const Jᵒᵖ).obj K}

/-- **CoCartesian sections are full among those over the replacement** of a diagram of discrete left
fibrations whose points over each vertex have a universal object. -/
theorem isFullyFaithful_restriction_desc [Quasicategory S] [Quasicategory K]
    (hq : IsCoCartesianFibration q) (hd : ∀ i, IsDiscreteLeftFibration (ε.app i))
    (hI : ∀ y : K _⦋0⦌, ∃ i : (fibrePoints ε y).Elements, Nonempty (IsInitial i)) (v : K ⟶ S) :
    InfinityCat.IsFullyFaithful
      (restriction q (desc ε) (rfl : desc ε ≫ v = _ ≫ v)) := by
  have := MarkedPair.quasicategory_sectionsOver hq.1 v
  have := MarkedPair.quasicategory_sectionsOver hq.1 (desc ε ≫ v)
  refine isFullyFaithful_iff.2 fun a b => ?_
  have hab := (InfinityCat.sectionsAt.value_comp a).trans (InfinityCat.sectionsAt.value_comp b).symm
  have ha := InfinityCat.sectionsAt.isCoCartesianEdge_value a
  have hb := InfinityCat.sectionsAt.isCoCartesianEdge_value b
  exact (MarkedPair.isLocalAlong_sectionArrows_iff hq hab ha hb (desc ε) (𝟙 K) rfl
    (Category.id_comp _).symm (Category.id_comp _).symm).1
      (isLocalAlong_desc ε hd hI (𝟙 K) (sectionArrows.leftFibrations_proj hq hab ha hb))

end Descent

/-- CoCartesian sections along `K` are those over `K` and one point. -/
private theorem exists_isIso_sectionsAlong :
    ∃ c : sectionsAlong p a ⟶ sectionsOver p (lift a (SSet.const (NFin.pt 1))),
      IsIso c ∧ K ◁ c ≫ familyOver p _ = sectionsEvaluation p a := by
  have hb : MarkedPair.baseAt (a ▷ NFin.{w}) (NFin.pt 1) = lift a (SSet.const (NFin.pt.{w} 1)) :=
    (lift_whiskerRight _ _ _).trans (by rw [Category.id_comp])
  obtain ⟨c, hc⟩ := MarkedPair.exists_restrict (q := p)
    (g' := fst _ Δ[0] ≫ lift a (SSet.const (NFin.pt 1))) (t' := stdSimplex.obj₀Equiv.symm 0)
    (g := a ▷ NFin.{w}) (t := NFin.pt 1) (𝟙 K)
    (by rw [Category.id_comp, hb, MarkedPair.baseAt_fst])
  exact ⟨c, MarkedPair.isIso_of_restrict_id (by rw [hb, MarkedPair.baseAt_fst]) hc,
    hc.trans ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _))⟩

/-- The fibre of a relative nerve over an object is the value there. -/
private theorem exists_iso_value {I : Type w} [SmallCategory I] (F : I ⥤ SSet.{w}) (j : I) :
    ∃ e : (fibre (Export.relativeNerve.proj F) (Monadicity.objVertex j) : SSet.{w}) ≅ F.obj j,
      e.hom ≫ Monadicity.valueIncl F j = (fibre _ _).ι := by
  have key : ∀ {q : relativeNerve F ⟶ nerve I} (_ : Export.relativeNerve.proj F ≫ 𝟙 _ = q),
      ∃ e : (fibre q (Monadicity.objVertex j) : SSet.{w}) ≅ F.obj j,
        e.hom ≫ Monadicity.valueIncl F j = (fibre _ _).ι := by
    rintro _ rfl
    let e := Monadicity.fibreValueIso F (𝟙 (nerve I)) j
    have he : e.hom ≫ (fibre _ _).ι = Monadicity.valueIncl F j := rfl
    exact ⟨e.symm, (Iso.inv_comp_eq e).2 he.symm⟩
  exact key (Category.comp_id _)

namespace LabelledPoints

variable (Λ : LabelledPoints ζ ε) (h : HasOnePosition ((t ⋙ g') ⋙ π))
  (hζ : ζ ≫ a = pullback.snd _ _ ≫ β) [Quasicategory B] [Quasicategory (B ⊗ NFin.{w})]
  (hp : IsCoCartesianFibration p) {m : M ⟶ nerve L} {θ : M ⟶ correspondenceFamily ω β p}
  (sq : IsPullback θ m (correspondenceFamily.proj ω β p) (nerveMap g'))
  {f : relativeNerve (sectionsDiagram p (lift a (SSet.const (NFin.pt 1))) ε) ⟶ M}
  (hf : f ≫ θ = Λ.readFamily h hζ hp)
  (hf' : f ≫ m = Export.relativeNerve.proj _ ≫ (lowerNerve D).hom ≫ nerveMap t)

include sq hf hf' in
/-- Families of sections over one object are equivalent to the fibre of the family on
correspondences if sections descend to the points of the identity. -/
private theorem exists_fibre_equivalence {d : D}
    (hq : InnerFibration (correspondenceFamily.proj ω β p))
    {ξ : partPoints ω (constantChain (ComposableArrows.mk₀ d ⋙ t ⋙ g') 0) ⟶
      P.obj (op (ULiftHom.objUp d))}
    (hξ : Λ.map (ComposableArrows.mk₀ d) = ξ ≫ inclusion P (ULiftHom.objUp d))
    (hv : ξ ≫ levelBase ε (lift a (SSet.const (NFin.pt 1))) (ULiftHom.objUp d) =
      vertexBase ω β (ComposableArrows.mk₀ d ⋙ t ⋙ g'))
    (hr : IsEquivalence (restriction p ξ hv)) :
    ∃ φ : (fibre (Export.relativeNerve.proj (sectionsDiagram p (lift a (SSet.const (NFin.pt 1))) ε))
        (Monadicity.objVertex (ULiftHom.objUp d)) : SSet.{w}) ⟶
        (fibre m (((lowerNerve D).hom ≫ nerveMap t).app _
          (Monadicity.objVertex (ULiftHom.objUp d))) : SSet.{w}),
      IsEquivalence φ ∧ φ ≫ (fibre m _).ι = (fibre _ _).ι ≫ f := by
  let F := sectionsDiagram p (lift a (SSet.const (NFin.pt 1))) ε
  let j := Monadicity.objVertex (ULiftHom.objUp.{_, w} d)
  let σ₀ : ComposableArrows O 0 := ComposableArrows.mk₀ d ⋙ t ⋙ g'
  obtain ⟨e, he⟩ := exists_iso_value F (ULiftHom.objUp d)
  obtain ⟨e', he'⟩ := exists_fibre_iso_of_isPullback sq
    (s := ((lowerNerve D).hom ≫ nerveMap t).app _ j) (v := (σ₀ : (nerve O) _⦋0⦌)) rfl
  have : Quasicategory (tupleFibre ω β p σ₀) := quasicategory_fibre _ _
  refine ⟨e.hom ≫ restriction p ξ hv ≫ toFibre ω β p σ₀ ≫ e'.inv, ?_, ?_⟩
  · have hF : ∀ i, Quasicategory (F.obj i) := fun _ => MarkedPair.quasicategory_sectionsOver hp.1 _
    have := hF (ULiftHom.objUp d)
    have := Monadicity.innerFibration_proj F hF
    have := quasicategory_fibre (Export.relativeNerve.proj F) j
    have hm : InnerFibration m := ⟨innerFibrations.of_isPullback sq hq.mem⟩
    have := quasicategory_fibre m (((lowerNerve D).hom ≫ nerveMap t).app _ j)
    have h₀ := LanglandsTheory.LevelFibre.isEquivalence_toFibre ω β p σ₀ hp
    exact (isEquivalence_of_isIso e.hom).comp
      (hr.comp (h₀.comp (isEquivalence_of_isIso e'.inv)))
  · refine sq.hom_ext ?_ ?_
    · have h₁ : e'.inv ≫ (fibre m _).ι ≫ θ = (fibre _ _).ι := (Iso.inv_comp_eq e').2 he'.symm
      have h₂ := Λ.valueIncl_readFamily h hζ hp hξ hv
      simp only [Category.assoc]
      rw [hf, h₁, ← he, Category.assoc, h₂]
      rfl
    · simp only [Category.assoc]
      rw [hf', fibre_ι_comp, ← Category.assoc (fibre _ _).ι, fibre_ι_comp, const_comp]
      simp only [comp_const]

end LabelledPoints

section Object

variable {O' : Type w} [Category.{0} O'] {π' : L ⥤ O'} {o : O'}
  {ζ : imagePoints ((Functor.Fiber.fiberInclusion : π'.Fiber o ⥤ L) ⋙ g') ω ⟶ K}
  {P : (ULiftHom.{w} (π'.Fiber o))ᵒᵖ ⥤ SSet.{w}} {ε : P ⟶ (Functor.const _).obj K}

/-- **Sections given by points are fully faithful**, if they are read at the points of a diagram of
discrete left fibrations whose points over each vertex have a universal object, and sections over
its values descend to the points over identities. -/
theorem isFullyFaithful_overFiber_reading (Λ : LabelledPoints ζ ε)
    (h : HasOnePosition (((Functor.Fiber.fiberInclusion : π'.Fiber o ⥤ L) ⋙ g') ⋙ π))
    (hζ : ζ ≫ a = pullback.snd _ _ ≫ β) [Quasicategory B] [Quasicategory K]
    (hp : IsCoCartesianFibration p) (hW : leftFibrations (lift ω β)) (hO : LiftsAlongOutputs ω β)
    (hpart : HasPartitionExtensions p) (hd : ∀ i, IsDiscreteLeftFibration (ε.app i))
    (hI : ∀ y : K _⦋0⦌, ∃ i : (fibrePoints ε y).Elements, Nonempty (IsInitial i))
    [π'.IsFibered] (hξ : ∀ d, ∃ ξ : _ ⟶ P.obj (op (ULiftHom.objUp d)),
      Λ.map (ComposableArrows.mk₀ d) = ξ ≫ inclusion P (ULiftHom.objUp d) ∧ MarkedPair.Descends p
        (levelBase ε (lift a (SSet.const (NFin.pt 1))) (ULiftHom.objUp d)) ξ)
    {m : M ⟶ nerve L} {θ : M ⟶ correspondenceFamily ω β p}
    (sq : IsPullback θ m (correspondenceFamily.proj ω β p) (nerveMap g'))
    {H : nerve (π'.Fiber o) ⊗ sectionsAlong p a ⟶ M}
    (hH : H ≫ m = fst _ _ ≫ nerveMap Functor.Fiber.fiberInclusion)
    (hH' : H ≫ θ = (β_ _ _).hom ≫ reading ω β p a h ζ hζ) :
    InfinityCat.IsFullyFaithful (SectionFamily.overFiber H hH) := by
  have := quasicategory_tensor_NFin B
  have hq := isCoCartesianFibration_proj_of_liftsAlongOutputs hW hO hp hpart
  have hm := hq.of_isPullback sq
  let F := sectionsDiagram p (lift a (SSet.const (NFin.pt 1))) ε
  have hF : ∀ i, Quasicategory (F.obj i) := fun i => MarkedPair.quasicategory_sectionsOver hp.1 _
  have hR : IsCoCartesianFibration (Export.relativeNerve.proj F) := by
    have h := Monadicity.isCoCartesianFibration_proj_comp hF (𝟙 (nerve (ULiftHom.{w} (π'.Fiber o))))
    rwa [Category.comp_id] at h
  let e := lowerNerve (π'.Fiber o)
  let i : nerve (π'.Fiber o) ⟶ nerve L := nerveMap Functor.Fiber.fiberInclusion
  obtain ⟨f, hf, hf'⟩ : ∃ f : relativeNerve F ⟶ M, f ≫ θ = Λ.readFamily h hζ hp ∧
      f ≫ m = Export.relativeNerve.proj F ≫ e.hom ≫ i :=
    ⟨sq.lift _ _ (Λ.readFamily_proj h hζ hp), sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
  have hfc : ∀ x, IsCoCartesianEdge (Export.relativeNerve.proj F) x →
      IsCoCartesianEdge m (f.app _ x) := fun x hx => by
    refine IsCoCartesianEdge.of_isPullback sq ?_
    have := Λ.isCoCartesianEdge_readFamily h hζ hp hW hO hpart hx
    rw [← hf] at this
    exact this
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : sectionsOver (Export.relativeNerve.proj F) (𝟙 _) ⟶
      sectionsOver m (e.hom ≫ i), nerve (ULiftHom.{w} (π'.Fiber o)) ◁ Φ ≫ familyOver m _ =
        familyOver (Export.relativeNerve.proj F) (𝟙 _) ≫ f :=
    MarkedPair.exists_hom_sectionsAt _ (by
      rw [Category.assoc, hf', MarkedPair.baseAt_fst, ← Category.assoc,
        MarkedPair.sectionFamily_comp, MarkedPair.baseAt_fst, Category.comp_id])
      fun x y => hfc _ (MarkedPair.isCoCartesianEdge_sectionFamily x y)
  have hE : IsEquivalence Φ := by
    refine isEquivalence_sectionsOver_map_over hR hm hf' hfc (fun s => ?_) (Category.id_comp _) hΦ
    obtain ⟨d, rfl⟩ : ∃ d, Monadicity.objVertex (ULiftHom.objUp d) = s :=
      ⟨_, ComposableArrows.ext₀ rfl⟩
    obtain ⟨ξ, h₁, hr⟩ := hξ d
    have hv := Λ.comp_levelBase h hζ h₁
    exact Λ.exists_fibre_equivalence h hζ hp sq hf hf' hq.1 h₁ hv
      ((MarkedPair.descends_iff_isEquivalence hv).1 hr)
  obtain ⟨c, hc, hc'⟩ := exists_isIso_sectionsAlong (p := p) (a := a)
  let b := baseSectionsMap (lift a (SSet.const (NFin.pt 1))) ε hp
  let H' := SectionFamily.fiberFamily m e
  have hH₁ : H' ≫ m = _ := SectionFamily.fiberFamily_comp e
  have e₁ : SectionFamily.overFiber H hH = (c ≫ b ≫ Φ) ≫ SectionFamily.overFiber H' hH₁ := by
    refine (SectionFamily.comp_overFiber H' hH₁ (c ≫ b ≫ Φ) ?_ hH).symm
    have e₂ : nerve (π'.Fiber o) ◁ (c ≫ b ≫ Φ) ≫ H' = e.inv ▷ _ ≫
        nerve (ULiftHom.{w} (π'.Fiber o)) ◁ c ≫ baseFamily _ ε hp ≫ f := by
      refine (whisker_exchange_assoc _ _ _).trans (congrArg (e.inv ▷ _ ≫ ·) ?_)
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [hΦ]
      simp only [b, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rfl
    rw [e₂]
    refine sq.hom_ext ?_ ?_
    · have h₁ := Λ.baseFamily_readFamily h hζ hp hc'
      simp only [Category.assoc, hf] at h₁ ⊢
      rw [h₁, hH']
      exact inv_hom_whiskerRight_assoc e _ _
    · have h₁ := restriction_sectionsIso_proj (ε := ε) (v := lift a (SSet.const (NFin.pt 1))) hp
      simp only [Category.assoc, hf'] at h₁ ⊢
      rw [reassoc_of% h₁, hH, whiskerLeft_fst_assoc, whiskerRight_fst_assoc, e.inv_hom_id_assoc]
  have := SectionFamily.innerFibration_proj (π := π') hm.1
  have := quasicategory_fibre (SectionFamily.proj (nerveMap π') m) (nerveEquiv.symm o)
  have := MarkedPair.quasicategory_sectionsOver hp.1 (lift a (SSet.const (NFin.pt 1)))
  have := MarkedPair.quasicategory_sectionsOver hm.1 (e.hom ≫ i)
  have := MarkedPair.quasicategory_sectionsOver hR.1 (𝟙 (nerve (ULiftHom.{w} (π'.Fiber o))))
  have := MarkedPair.quasicategory_sectionsOver hp.1 (desc ε ≫ lift a (SSet.const (NFin.pt 1)))
  have : Quasicategory (sectionsAlong p a) := MarkedPair.quasicategory_sectionsAt hp.1
  have hb : InfinityCat.IsFullyFaithful b :=
    isFullyFaithful_comp_of_quasicategory (isFullyFaithful_restriction_desc hp hd hI _)
      (isEquivalence_of_isIso (sectionsIso _ ε hp).hom).isFullyFaithful_mapSpace
  have hff : InfinityCat.IsFullyFaithful (c ≫ b ≫ Φ) :=
    isFullyFaithful_comp_of_quasicategory (isEquivalence_of_isIso c).isFullyFaithful_mapSpace
      (isFullyFaithful_comp_of_quasicategory hb hE.isFullyFaithful_mapSpace)
  rw [e₁]
  exact (isFullyFaithful_iff_infinityCat _).1 (isFullyFaithful_comp_fullInclusion
    ((isFullyFaithful_iff_infinityCat _).2 hff) (SectionFamily.isFullInclusion_overFiber e))

end Object

end SatakeTheory

end
