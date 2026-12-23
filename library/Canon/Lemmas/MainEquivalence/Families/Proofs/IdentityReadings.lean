import Canon.Lemmas.MainEquivalence.Families.ImagedFibres
import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedPullbacks
import Canon.Lemmas.MainEquivalence.Families.Proofs.SinglePositions
import Canon.Lemmas.MainEquivalence.Families.SingleSections
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PointArrows

/-!
# Readings at one position

An object of a family is a tuple of sheaves.  It is read at the identity of one of its positions as
the sheaf there, on the objects over the identity with chosen images.

## Main results

* `SatakeTheory.MainEquivalence.ofSections_app_eq`: single sections as tuples in one position.
* `SatakeTheory.MainEquivalence.const_imagedFamily`: the points at one of the chosen images.
* `SatakeTheory.MainEquivalence.exists_iso_read_identity`: the reading at one position.
-/

universe w u

open CategoryTheory InfinityCat DerivedGeometry SSet Limits LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke LanglandsTheory.Sections MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The objects of the base change of a homotopy category are vertices of the base change. -/
theorem exists_baseChangeHo_eq {D S : Type w} [Category.{0} D] [Category.{0} S] {X : SSet.{w}}
    (κ : D ⥤ S) {p : X ⟶ nerve S} (hp : IsCoCartesianFibration p) {d : D} {x : X _⦋0⦌}
    (h : (indexFunctor p).obj (HomotopyCategory.mk x) = κ.obj d) :
    ∃ z : (pullback (nerveMap κ) p : SSet.{w}) _⦋0⦌,
      (baseChangeHo κ hp).obj ⟨d, HomotopyCategory.mk x, h⟩ = HomotopyCategory.mk z ∧
        (pullback.fst (nerveMap κ) p).app (op ⦋0⦌) z = nerveEquiv.symm d ∧
          (pullback.snd (nerveMap κ) p).app (op ⦋0⦌) z = x := by
  obtain ⟨z, hz⟩ := HomotopyCategory.mk_surjective
    ((baseChangeHo κ hp).obj ⟨d, HomotopyCategory.mk x, h⟩)
  refine ⟨z, hz.symm, nerveEquiv.injective ?_, ?_⟩
  · exact (congrArg (indexFunctor (pullback.fst (nerveMap κ) p)).obj hz).trans
      (Functor.congr_obj (baseChangeHo_comp_index κ hp) ⟨d, HomotopyCategory.mk x, h⟩)
  · exact congrArg (fun y : ((truncation 2).obj X).HomotopyCategory => y.as.as)
      ((congrArg (mapHo (pullback.snd (nerveMap κ) p)).obj hz).trans
        (Functor.congr_obj (baseChangeHo_comp_mapHo κ hp) ⟨d, HomotopyCategory.mk x, h⟩))

/-- **A single section as a tuple in one position** is determined by its family. -/
theorem ofSections_app_eq {B E Z : SSet.{w}} {b : Z ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
    {σ : ComposableArrows FinPtd.{w} 0} {s : partPoints (constantOperations Z) σ ⟶ E}
    (hs : IsCorrespondenceSection (constantOperations Z) (snd _ _ ≫ b) p σ s)
    (h : σ = constChain (FinPtd.of 1) 0) (x : SubOperation (𝟭 FinPtd.{w}) σ)
    {N : (underlying (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w}) _⦋0⦌}
    (hN : familyAt N.1 = constantPartPoint Z x ≫ toPoints _ σ x ≫ s) :
    (constantFamily.ofSections b p).app (op ⦋0⦌) N = ⟨σ, s, hs⟩ := by
  subst h
  obtain rfl : x = singlePart := by
    obtain ⟨i, j, l, h, h', r⟩ := x
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    obtain rfl := Subsingleton.elim (α := Fin 1) j 0
    obtain rfl := Subsingleton.elim (α := Fin 1) l 0
    exact congrArg (SubOperation.mk _ _ _ _ _) (Subsingleton.elim (α := Fin 1) r 0)
  exact congrArg (Sigma.mk _) (Subtype.ext (sectionsToSimplex_eq_of_value hs N (familyAt_ext
    (((vertex_mem_fibre_iff _ _ _).1 N.2).trans
      ((vertex_mem_fibre_iff _ _ _).1 (constantValues_singlePart_mem hs)).symm)
    (hN.trans (familyAt_constantValues hs _).symm))))

/-- **The points of the output of an identity** are those over its position. -/
theorem constantPartPoint_span {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B K W : SSet.{w}}
    {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {a : K ⟶ B} {Y : O} {r : Fin (π.obj Y).card}
    (P : UnderFamily ω β a (Operation.identity Y r))
    (j : Fin (RootTuple.output (Operation.identity Y r)).tuple.part.card)
    {f : K ⟶ operationPoints ω (Operation.identity Y r)}
    (hf : lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk (𝟙 (Operation.identity Y r))))) ≫
      P.path = f ≫ pullback.snd _ _) :
    constantPartPoint K (σ := ComposableArrows.mk₀ (RootTuple.output _) ⋙ RootTuple.part _)
        ⟨0, 0, 0, le_rfl, le_rfl, j⟩ ≫ toPoints _ _ _ ≫
      partPoints.span (RootTuple.positions _) (rootTuplePoints P) (rootTuplePoints_operation P) _ =
        f ≫ toPoints ω (ComposableArrows.mk₀ Y) (tuplePart r) := by
  let y := ComposableArrows.mk₀ (RootTuple.output (Operation.identity Y r))
  have hj : (RootTuple.output (Operation.identity Y r)).tuple.position j = r :=
    PartTuple.position_mem_ofSet (s := {r}) j
  refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation (ComposableArrows.mk₀ Y)))
    (g := ω) ?_ ?_
  · have e := partPoints.span_fst (RootTuple.positions _) (rootTuplePoints P)
      (rootTuplePoints_operation P) y
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) e).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (pullback.lift_fst _ _ _)))))).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·)
      (pullback.lift_fst _ _ _)).trans (SSet.comp_const _ _))).symm
    refine (congrArg (_ ≫ ·) (SSet.const_comp _ _)).trans ((SSet.comp_const _ _).trans
      (congrArg SSet.const (ComposableArrows.ext₀ ?_)))
    exact congrArg (SubOperation.mk _ _ _ _ _) hj
  · have e := partPoints.span_snd (RootTuple.positions _) (rootTuplePoints P)
      (rootTuplePoints_operation P) y
    have e' := toPoints_snd (ω := ω) (σ := ComposableArrows.mk₀ Y) (tuplePart r)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) e))).trans (Eq.trans ?_ (hf.trans ((congrArg (f ≫ ·) e').symm.trans
        (Category.assoc _ _ _).symm))))
    let v := constantPartPoint K (σ := y ⋙ RootTuple.part _) ⟨0, 0, 0, le_rfl, le_rfl, j⟩ ≫
      toPoints _ _ _ ≫ partPoints.toKept (RootTuple.positions _) y
    have h₁ : v ≫ pullback.snd _ _ ≫ snd _ _ = 𝟙 K := by
      simp only [v, Category.assoc]
      rw [partPoints.toKept, pullback.lift_snd_assoc, reassoc_of% toPoints_snd]
      exact constantPartPoint_snd _ _
    have h₂ : v ≫ pullback.fst _ _ ≫ nerveMap (RootTuple.toUnder _) =
        SSet.const (nerveEquiv.symm (Under.mk (𝟙 (Operation.identity Y r)))) := by
      have key : ∀ {t : Fin (π.obj Y).card} (_ : t = r) h h',
          (Under.mk (Y := (⟨Y, Y, 𝟙 Y, t⟩ : Operation π)) ⟨𝟙 Y, 𝟙 Y, h, h'⟩ :
            Under (Operation.identity Y r)) = Under.mk (𝟙 _) := by
        rintro _ rfl _ _
        rfl
      simp only [v, Category.assoc]
      rw [partPoints.toKept, pullback.lift_fst_assoc, toPoints, Category.assoc,
        pullback.lift_fst_assoc, ← Category.assoc]
      exact (congrArg (· ≫ _) (SSet.comp_const _ _)).trans ((SSet.const_comp _ _).trans
        (congrArg SSet.const (ComposableArrows.ext₀ (key hj _ _))))
    rw [← h₁, ← h₂, ← comp_lift, Category.assoc]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a))

/-- **The points at one of the chosen images.** -/
theorem const_imagedFamily {ρ σ : Operation π} (f : ρ ⟶ σ) :
    lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk f))) ≫
        (imagedFamily (hlift := hlift) (hfac := hfac) (F := 𝟭 C) hc rfl ρ).path =
      Prestack.dgPointsMap (deRhamMap ((imagedAlong f).comp (forgetImages p hlift hfac σ))) ≫
        (fibreSpaceIso hlift hfac hc hW σ).hom ≫ pullback.snd _ _ := by
  have h {T : SSet.{u + 1}} (g : pullback a (toAnimated k) ⟶ T) :
      (lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk f))) ≫
        (imagedFamily (hlift := hlift) (hfac := hfac) (F := 𝟭 C) hc rfl ρ).path) ≫ g =
      lift (SSet.const (nerveEquiv.symm (Under.mk f))) (𝟙 _) ≫ chainPoints hc
        (chainImages_comp (hlift := hlift) (hfac := hfac) (F := 𝟭 C) rfl ρ) ≫ g := by
    rw [Category.assoc, imagedFamily, Category.assoc, comp_lift_assoc, lift_snd, lift_fst]
  refine _root_.MainEquivalence.PointArrows.eq_of_chains hc hlift hfac hW _ rfl ?_ ?_ ?_
  · rw [h, chainPoints_chains]
    rfl
  · rw [h, chainPoints_operation, lift_fst_assoc]
    rfl
  · rw [h, chainPoints_algebra, lift_snd_assoc, Category.id_comp]

variable [CharZero k]

/-- **A tuple of sheaves, read at one position**: the inverse image of the sheaf there. -/
theorem imagedReading_identity {Y : O}
    {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) (ComposableArrows.mk₀ Y) ⟶ moduleFamily k}
    (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
      (moduleFamilyProj k) (ComposableArrows.mk₀ Y) s) {r : Fin (π.obj Y).card}
    {N : (Prestack.QCoh (operationFibre p hlift hfac (Operation.identity Y r)).deRham :
      SSet.{u + 1}) _⦋0⦌}
    (hN : Prestack.sectionMap _ N = (fibreSpaceIso hlift hfac hc hW (Operation.identity Y r)).hom ≫
      toPoints (pullback.fst a (toAnimated k) ≫ ω) (ComposableArrows.mk₀ Y) (tuplePart r) ≫ s)
    {z : (pullback (nerveMap (RootTuple.operator
      (Operation.identity Y r))) (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
        (pullback.snd _ _) (moduleFamilyProj k)) : SSet.{u + 1}) _⦋0⦌}
    (h₁ : (pullback.fst (nerveMap (RootTuple.operator _)) (correspondenceFamily.proj _ _ _)).app
      (op ⦋0⦌) z = ComposableArrows.mk₀ (RootTuple.output _))
    (h₂ : (pullback.snd (nerveMap (RootTuple.operator _)) (correspondenceFamily.proj _ _ _)).app
      (op ⦋0⦌) z = ⟨ComposableArrows.mk₀ Y, s, hs⟩) :
    (imagedReading (hlift := hlift) (hfac := hfac) (F := 𝟭 C) hc rfl _).app (op ⦋0⦌) z =
      (constantFamily.ofSections _ _).app (op ⦋0⦌) ((Prestack.underlyingPullback (deRhamMap
        ((imagedAlong (𝟙 _)).comp (forgetImages p hlift hfac _)))).app (op ⦋0⦌) N) := by
  let ρ := Operation.identity Y r
  let P := imagedFamily (hlift := hlift) (hfac := hfac) (F := 𝟭 C) hc rfl ρ
  have hj := PartTuple.card_ofSet_singleton (F := π) r
  have e := correspondenceFamily.span_app (RootTuple.positions ρ) (moduleFamilyProj k)
    (rootTuplePoints P) (rootTuplePoints_operation _) (rootTuplePoints_base _) z _ h₁ ⟨s, hs⟩ h₂
  let g := (imagedAlong (𝟙 ρ)).comp (forgetImages p hlift hfac ρ)
  let N₁ := (Prestack.underlyingPullback (deRhamMap g)).app (op ⦋0⦌) N
  have e' := constantPartPoint_span P (Fin.cast hj.symm 0)
    ((const_imagedFamily hc hW (𝟙 ρ)).trans (Category.assoc _ _ _).symm)
  have hN₁ : familyAt N₁.1 = Prestack.dgPointsMap (deRhamMap g) ≫ Prestack.sectionMap _ N :=
    (Prestack.sectionMap_eq _).symm.trans (HeckeAction.sectionMap_underlyingPullback _ _)
  have e₁ := hN₁.trans ((congrArg (_ ≫ ·) hN).trans ((Category.assoc _ _ _).symm.trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) e').symm.trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))))
  exact e.trans (ofSections_app_eq _ (ComposableArrows.ext₀ (congrArg FinPtd.of hj)) _ e₁).symm

/-- **The reading of an object of a family at one position** is its value there. -/
theorem exists_iso_read_identity {A : SSet.{u + 1}} {α : A ⟶ nerve O}
    (hα : IsCoCartesianFibration α)
    (m : A ⟶ correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
      (moduleFamilyProj k)) (hm : m ≫ correspondenceFamily.proj _ _ _ = α) {x : A _⦋0⦌} {Y : O}
    {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) (ComposableArrows.mk₀ Y) ⟶ moduleFamily k}
    (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
      (moduleFamilyProj k) (ComposableArrows.mk₀ Y) s)
    (h : m.app _ x = ⟨ComposableArrows.mk₀ Y, s, hs⟩) (r : Fin (π.obj Y).card)
    {N : (Prestack.QCoh (operationFibre p hlift hfac (Operation.identity Y r)).deRham :
      SSet.{u + 1}) _⦋0⦌}
    (hN : Prestack.sectionMap _ N = (fibreSpaceIso hlift hfac hc hW (Operation.identity Y r)).hom ≫
      toPoints (pullback.fst a (toAnimated k) ≫ ω) (ComposableArrows.mk₀ Y) (tuplePart r) ≫ s)
    (hY : (indexFunctor α).obj (HomotopyCategory.mk x) = Y) :
    ∃ i : ((ImagedReadings.ofFamily (hlift := hlift) (hfac := hfac) (F := 𝟭 C) hc rfl hα m
        hm).read (Operation.identity Y r)).obj ⟨RootTuple.output _, HomotopyCategory.mk x, hY⟩ ≅
        ((valueColours _).obj ((colourPullback (deRhamMap (forgetImages p hlift hfac _))).obj
          ((toSheafColours _).obj (hoObj N)))).1,
      (valuePositions _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) i.hom := by
  have := quasicategory_dgAlgebra k
  let κ := RootTuple.operator (Operation.identity Y r)
  let q := pullback.lift (pullback.fst (nerveMap κ) α) (pullback.snd _ _ ≫ m)
    (familyMap_condition m hm κ)
  obtain ⟨z, hz, h₁, h₂⟩ := exists_baseChangeHo_eq κ hα (d := RootTuple.output _) hY
  have e₁ := imagedReading_identity hc hW hs hN (z := q.app (op ⦋0⦌) z)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _
      (familyMap_condition m hm κ)) (op ⦋0⦌)) z).trans h₁)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _
      (familyMap_condition m hm κ)) (op ⦋0⦌)) z).trans ((congrArg (m.app (op ⦋0⦌)) h₂).trans h))
  have e₂ := e₁.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((exists_constantTuples (isCoCartesianFamily_moduleFamilyProj k).1
      (hasPartitionExtensions_moduleFamilyProj k)).choose_spec.2.2.2 _) (op ⦋0⦌)) _).symm
  obtain ⟨j⟩ := nonempty_colourPullback_iso (BasedCategory.whiskerRight
    (toImagedAlong (ρ := Operation.identity Y r)) (forgetImages p hlift hfac _))
  let i := (valueColours _).mapIso (j.app ((toSheafColours _).obj (hoObj N))).symm
  have e := (congrArg (mapHo (q ≫ imagedReading (hlift := hlift) (hfac := hfac) (F := 𝟭 C) hc rfl
    (Operation.identity Y r))).obj hz).trans
      (congrArg (HomotopyCategory.mk (V := (truncation 2).obj (constantFamily _ _))) e₂)
  exact ⟨eqToIso e ≪≫ Functor.Fiber.fiberInclusion.mapIso i,
    (IsHomLift.comp_eqToHom_lift_iff (valuePositions _) (𝟙 (FinPtd.of.{u + 1} 1)) i.hom.1 e).2
      i.hom.2⟩

end SatakeTheory.MainEquivalence

end
