import Canon.Lemmas.MainEquivalence.Families.ConstantFactors
import Canon.Lemmas.MainEquivalence.Families.ConstantReadings
import Canon.Lemmas.LanglandsTheory.Family.SectionPushes
import Canon.Lemmas.LanglandsTheory.Family.UniversalFromSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.FamilyReading
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SpanUniversal

/-!
# Universal edges are read as universal arrows

Let an edge of a correspondence family have a universal value at an output, and let `Z` have points
over the operations of the family along the edge, such that sections over `Z` and over the points of
the family agree at the beginning. Then the reading of the edge over `Z` is a universal arrow of
tuples followed by an arrow of sections that is universal for the pullback of sections to `Z` from
the points at the end (`exists_universalFactor_reading`).
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral LanglandsTheory SatakeTheory.CoarseFunctor
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- An arrow that is universal over the identity of one position factors by a universal arrow of
underlying objects. -/
theorem isUniversalArrowTo_of_factor {C D : SymmetricMonoidalInfinityCategory.{w}}
    {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f) {x : D.total _⦋0⦌}
    {m : (underlying D.proj : SSet.{w}) _⦋0⦌} {n : (underlying C.proj : SSet.{w}) _⦋0⦌}
    {u : Edge x m.1} (hu : IsCoCartesianEdge D.proj u.edge)
    (d : Edge m ((underlyingFunctor hf).hom.app _ n)) {g : Edge x (f.app _ n.1)}
    (c : Edge.CompStruct u (d.map (underlying D.proj).ι) g) {a b : FinPtd.{w}} {φ : a ⟶ b}
    (hb : b = FinPtd.of 1) (hg : D.proj.app _ g.edge = ComposableArrows.mk₁ φ)
    (h : IsUniversalOver (homotopyIndex D.proj) (homotopyIndex C.proj)
      (mapHomotopyCategory ((truncation 2).map f)) (x := HomotopyCategory.mk x)
      (y := HomotopyCategory.mk n.1) φ (𝟙 b) (HomotopyCategory.homMk g.toTruncated)) :
    (HoCat.functor (underlyingFunctor hf)).IsUniversalArrowTo (N := HomotopyCategory.mk n)
      (HomotopyCategory.homMk d.toTruncated) := by
  subst hb
  exact isUniversalArrowTo_underlying hf hu d c (isHomLift_homMk (projNerve D) g φ hg) h

section Change

variable {B E Z Z' W' : SSet.{w}} {b : Z ⟶ B} {b' : Z' ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} {O' : Type w}
  [Category.{0} O'] {π' : O' ⥤ FinPtd.{w}} {σ : ComposableArrows FinPtd.{w} 1} {m : ℕ}
  {σ' : ComposableArrows O' m} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
  (Φ : partPoints (constantOperations Z) σ ⟶ partPoints ω' σ')
  (F : SubOperation (𝟭 FinPtd.{w}) σ ⥤ SubOperation π' σ')
  (hΦ : Φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap F)
  (hΦβ : Φ ≫ pullback.snd _ _ ≫ β' = pullback.snd _ _ ≫ snd _ _ ≫ b)
  (hF : F ⋙ SubOperation.toFinPtd σ' = SubOperation.toFinPtd σ)
  {s : partPoints (constantOperations Z) σ ⟶ E} {s' : partPoints ω' σ' ⟶ E}
  (hs : IsCorrespondenceSection (constantOperations Z) (snd _ _ ≫ b) p σ s)
  (hs' : IsCorrespondenceSection ω' β' p σ' s') (hss : Φ ≫ s' = s) [Quasicategory B]

include hss hF in
/-- **An arrow of tuples over one space with a universal value** is a universal arrow of tuples
followed by an arrow of sections that is universal for the pullback of sections. -/
theorem exists_universalFactor (hq : IsCoCartesianFamily p) (hb : leftFibrations b)
    (hW' : leftFibrations (lift ω' β')) (c : Fin (σ.obj 1).card)
    (h₀ : (sectionsFunctor p (constantPointsAt Φ F hΦ (startPart (π := 𝟭 FinPtd.{w}) (σ := σ) c))
      (constantPointsAt_base Φ F hΦ hΦβ _)).IsEquivalence)
    (j : Z' ⟶ partSpace ω' (F.obj (endPart (π := 𝟭 FinPtd.{w}) (σ := σ) c)))
    (hj : j ≫ partSpace.base ω' β' _ = b')
    (h₁ : (sectionsFunctor p j hj).IsEquivalence) (q : Z ⟶ Z') (hqb : q ≫ b' = b)
    (hqj : q ≫ j = constantPointsAt Φ F hΦ (endPart c))
    (hu : IsUniversalValue hs' (F.map (pushHom (π := 𝟭 FinPtd.{w}) (σ := σ) c)) (𝟙 _))
    {f : sectionsOn p b' ⟶ sectionsOn p b} (hfq : sectionsPullback p q hqb = f)
    (hf : IsSymmetricMonoidalFunctor ⟨_, _, hq.isSymmetricMonoidal_sections b'⟩
      ⟨_, _, hq.isSymmetricMonoidal_sections b⟩ f)
    {n : (underlying (coCartesianSectionsProj p (b' ▷ NFin.{w})) : SSet.{w}) _⦋0⦌}
    (hn : n.1 = (sectionsPullback p j hj).app _ (SSet.yonedaEquiv (partValue _ hs')))
    {x : (constantFamily b p) _⦋0⦌}
    (r : Edge x ((constantFamily.ofSections b p).app _ ((underlyingFunctor hf).hom.app _ n)))
    (hr : r.edge = ⟨σ, s, hs⟩) :
    ∃ (m : (underlying (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w}) _⦋0⦌)
      (θ : Edge x ((constantFamily.ofSections b p).app _ m))
      (d : Edge m ((underlyingFunctor hf).hom.app _ n)),
      (constantFamily.proj b p).app _ θ.edge = (constantFamily.proj b p).app _ r.edge ∧
      IsCoCartesianEdge (constantFamily.proj b p) θ.edge ∧
      Nonempty (Edge.CompStruct θ (d.map (constantFamily.ofSections b p)) r) ∧
      (HoCat.functor (underlyingFunctor hf)).IsUniversalArrowTo
          (N := HomotopyCategory.mk n) (HomotopyCategory.homMk d.toTruncated) := by
  subst hfq
  obtain ⟨n, hn₁⟩ := n
  obtain rfl : n = _ := hn
  have hpart := hasPartitionExtensions_of_isCoCartesianFamily hq
  have key : ∀ X : (constantFamily b p) _⦋1⦌, X = ⟨σ, s, hs⟩ → ∃ c' : Fin (X.1.obj 1).card,
      (constantValues X.2.2).app (op ⦋1⦌)
        (nerve.edgeMk (pushHom (π := 𝟭 FinPtd.{w}) (σ := X.1) c')).edge =
      (constantValues hs).app (op ⦋1⦌)
        (nerve.edgeMk (pushHom (π := 𝟭 FinPtd.{w}) (σ := σ) c)).edge := by
    rintro _ rfl
    exact ⟨c, rfl⟩
  obtain ⟨c', hc'⟩ := key _ hr
  obtain ⟨m, θ, d, hθ, hθc, hT, y, u, g, hu', hg, hc⟩ := exists_constantFactor hb hq.1 hpart r c'
  let eP := (nerve.edgeMk (pushHom (π := 𝟭 FinPtd.{w}) (σ := σ) c)).map (constantValues hs)
  obtain rfl : (constantValues hs).app (op ⦋0⦌) (nerveEquiv.symm (startPart c)) = y :=
    eP.src_eq.symm.trans ((congrArg _ (hg.trans hc')).symm.trans g.src_eq)
  obtain ⟨T⟩ := hc
  refine ⟨m, θ, d, hθ, hθc, hT, isUniversalArrowTo_of_factor hf hu' d T
    (φ := (SubOperation.toFinPtd σ).map (pushHom (π := 𝟭 FinPtd.{w}) (σ := σ) c))
    (toFinPtd_endPart (π := 𝟭 FinPtd.{w}) (σ := σ) c) ?_ ?_⟩
  · refine (congrArg _ (hg.trans hc')).trans ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (constantValues_proj hs) (op ⦋1⦌)) (nerve.edgeMk (pushHom c)).edge).trans ?_)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine isUniversalOver_constantValues Φ F hΦ hΦβ hF hs hs' hss hq hW' j hj q hqb hqj (𝟙 _) ?_ g
      (hg.trans hc')
    have hid : ∀ {a : FinPtd.{w}} (e : (SubOperation.toFinPtd σ').obj _ = a),
        IsUniversalValue hs' (F.map (pushHom (π := 𝟭 FinPtd.{w}) (σ := σ) c)) (eqToHom e) := by
      rintro _ rfl
      exact hu
    rw [Category.comp_id]
    exact hid _

end Change

variable {O D : Type w} [Category.{0} O] [Category.{0} D]
  {Ψ : D ⥤ O} {π : O ⥤ FinPtd.{w}} {B E W Z Z' : SSet.{w}} {ω : W ⟶ nerve (Operation π)}
  {β : W ⟶ B} {b : Z ⟶ B} {b' : Z' ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  (a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W)
  (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π)) (hβ : a ≫ β = snd _ _ ≫ b)

/-- The points of a reading over one operation. -/
def readingPoint (ρ : Operation (Ψ ⋙ π)) :
    Z ⟶ operationPoints ω ((Operation.along Ψ π).obj ρ) :=
  pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
    (lift (SSet.const (nerveEquiv.symm ρ)) (𝟙 Z) ≫ a) (by
      rw [Category.assoc, hω, lift_fst_assoc]
      refine (SSet.comp_const _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl))

include hβ in
theorem readingPoint_base (ρ : Operation (Ψ ⋙ π)) :
    readingPoint a hω ρ ≫ operationPoints.base ω β _ = b := by
  refine (pullback.lift_snd_assoc _ _ _ β).trans ?_
  rw [Category.assoc, hβ, lift_snd_assoc, Category.id_comp]

theorem constantPointsAt_span {n : ℕ} {σ : ComposableArrows D n}
    (x : SubOperation (𝟭 FinPtd.{w}) (σ ⋙ Ψ ⋙ π)) :
    constantPointsAt (partPoints.span (allPositions (Ψ ⋙ π)) (familyReading.points a)
      (familyReading.points_operation a hω) σ) (SubOperation.span (allPositions (Ψ ⋙ π)) σ)
        (partPoints.span_fst _ _ _ σ) x =
      readingPoint a hω ((SubOperation.toKeptOperation (allPositions (Ψ ⋙ π)) σ ⋙
        KeptOperation.toWhole _).obj x) := by
  refine (congrArg (constantPartPoint Z x ≫ ·) (partChange_span (allPositions (Ψ ⋙ π))
    (familyReading.points a) (familyReading.points_operation a hω) σ x)).trans ?_
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  refine (Category.assoc _ _ _).trans ((congrArg (constantPartPoint Z x ≫ ·)
    (pullback.lift_snd _ _ _)).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm))
  refine (congrArg (constantPartPoint Z x ≫ ·) (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a)
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)))
  · refine Eq.trans ?_ (lift_fst _ _).symm
    refine (Category.assoc _ _ _).trans ((congrArg (constantPartPoint Z x ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
        (pullback.lift_fst_assoc _ _ _ _)))).trans ?_)
    refine (congrArg (constantPartPoint Z x ≫ ·) (SSet.const_comp _ _)).trans
      ((SSet.comp_const _ _).trans ?_)
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  · refine Eq.trans ?_ (lift_snd _ _).symm
    refine (Category.assoc _ _ _).trans ((congrArg (constantPartPoint Z x ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
        (pullback.lift_snd_assoc _ _ _ _)))).trans ?_)
    exact constantPartPoint_snd Z x

variable [Quasicategory B] {σ : ComposableArrows D 1} {s : partPoints ω (σ ⋙ Ψ) ⟶ E}
  (hs : IsCorrespondenceSection ω β p (σ ⋙ Ψ) s)

/-- The operation of an output of an arrow, up to a level. -/
abbrev outputOperation (π : O ⥤ FinPtd.{w}) (σ : ComposableArrows D 1) (i : Fin 2)
    (c : Fin (π.obj (Ψ.obj (σ.obj 1))).card) : Operation (Ψ ⋙ π) :=
  ⟨σ.obj i, σ.obj 1, σ.map (homOfLE (Fin.le_last i)), c⟩

/-- **The reading of an edge with a universal value** is a universal arrow of tuples followed by an
arrow of sections that is universal for the pullback of sections. -/
theorem exists_universalFactor_reading (hq : IsCoCartesianFamily p)
    (hW : leftFibrations (lift ω β)) (hb : leftFibrations b)
    {e : (pullback (nerveMap Ψ) (correspondenceFamily.proj ω β p)) _⦋1⦌}
    (he : (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj ω β p)).app _ e = σ)
    (he' : (pullback.snd (nerveMap Ψ) (correspondenceFamily.proj ω β p)).app _ e = ⟨σ ⋙ Ψ, s, hs⟩)
    (c : Fin (π.obj (Ψ.obj (σ.obj 1))).card)
    (hu : IsUniversalValue hs (pushHom (π := π) (σ := σ ⋙ Ψ) c) (𝟙 _))
    (h₀ : (sectionsFunctor p (readingPoint a hω (outputOperation π σ 0 c))
      (readingPoint_base a hω hβ _)).IsEquivalence)
    (j : Z' ⟶ operationPoints ω ((Operation.along Ψ π).obj (outputOperation π σ 1 c)))
    (hj : j ≫ operationPoints.base ω β _ = b') (h₁ : (sectionsFunctor p j hj).IsEquivalence)
    (q : Z ⟶ Z') (hqb : q ≫ b' = b) (hqj : q ≫ j = readingPoint a hω (outputOperation π σ 1 c))
    {f : sectionsOn p b' ⟶ sectionsOn p b} (hfq : sectionsPullback p q hqb = f)
    (hf : IsSymmetricMonoidalFunctor ⟨_, _, hq.isSymmetricMonoidal_sections b'⟩
      ⟨_, _, hq.isSymmetricMonoidal_sections b⟩ f)
    {n : (underlying (coCartesianSectionsProj p (b' ▷ NFin.{w})) : SSet.{w}) _⦋0⦌}
    (hn : n.1 = (sectionsPullback p j hj).app _
      (SSet.yonedaEquiv (partValue (endPart (π := π) (σ := σ ⋙ Ψ) c) hs)))
    {x : (constantFamily b p) _⦋0⦌}
    (r : Edge x ((constantFamily.ofSections b p).app _ ((underlyingFunctor hf).hom.app _ n)))
    (hr : r.edge = (familyReading p a hω hβ).app _ e) :
    ∃ (m : (underlying (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w}) _⦋0⦌)
      (θ : Edge x ((constantFamily.ofSections b p).app _ m))
      (d : Edge m ((underlyingFunctor hf).hom.app _ n)),
      (constantFamily.proj b p).app _ θ.edge = (constantFamily.proj b p).app _ r.edge ∧
      IsCoCartesianEdge (constantFamily.proj b p) θ.edge ∧
      Nonempty (Edge.CompStruct θ (d.map (constantFamily.ofSections b p)) r) ∧
      (HoCat.functor (underlyingFunctor hf)).IsUniversalArrowTo
          (N := HomotopyCategory.mk n) (HomotopyCategory.homMk d.toTruncated) := by
  have hr' := hr.trans (correspondenceFamily.span_app (allPositions (Ψ ⋙ π)) p
    (familyReading.points a) (familyReading.points_operation a hω)
      (familyReading.points_base a hβ) e σ he ⟨s, hs⟩ he')
  have := quasicategory_tensor_NFin B
  let ι := allPositions (Ψ ⋙ π)
  have hα := familyReading.points_operation a hω
  have hΦβ : partPoints.span ι (familyReading.points a) hα σ ≫ pullback.snd _ _ ≫ β =
      pullback.snd _ _ ≫ snd _ _ ≫ b := by
    refine (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (familyReading.points_base a hβ)).trans
      (pullback.lift_snd_assoc _ _ _ _)
  have h₂ : (sectionsFunctor p (constantPointsAt (partPoints.span ι (familyReading.points a) hα σ)
      (SubOperation.span ι σ) (partPoints.span_fst _ _ _ σ)
        (startPart (π := 𝟭 FinPtd.{w}) (σ := σ ⋙ Ψ ⋙ π) c))
          (constantPointsAt_base _ _ _ hΦβ _)).IsEquivalence :=
    (congrArg CategoryTheory.Functor.IsEquivalence (sectionsFunctor_congr p
      (constantPointsAt_span a hω _) _ (readingPoint_base a hω hβ _))).mpr h₀
  have hs₁ := hs.comp_span ι p (familyReading.points a) hα (familyReading.points_base a hβ)
  have hqj' := hqj.trans (constantPointsAt_span a hω (σ := σ) (endPart (π := 𝟭 FinPtd.{w})
    (σ := σ ⋙ Ψ ⋙ π) c)).symm
  refine exists_universalFactor (σ := σ ⋙ Ψ ⋙ π) (σ' := σ ⋙ Ψ)
    (partPoints.span ι (familyReading.points a) hα σ)
    (SubOperation.span ι σ) (partPoints.span_fst _ _ _ σ) hΦβ (SubOperation.keep_toFinPtd ι σ)
    hs₁ hs rfl hq hb hW c h₂ j hj h₁ q hqb ?_ ?_ hfq hf ?_ r ?_
  · exact hqj'
  · exact hu
  · exact hn
  · exact hr'

end SatakeTheory.MainEquivalence
