import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleTuples
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.PointChange
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Beside.NoScalars
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ColourPart
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SpanUniversal

/-!
# Crystals on the local Hecke spaces when colours are forgotten

When some colours of a tuple are forgotten, crystals on the local Hecke spaces are transported to
those of the colours that are kept.  So they are pulled back along maps of the spaces of chains over
the operations of these colours to those over the operations of all colours.

## Main definitions and results

* `SatakeTheory.ForgottenPoints`: the maps of spaces, with `ForgottenPoints.family`.
* `SatakeTheory.exists_forgottenPoints`: they give the transports of all crystals.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsSpectral

noncomputable section

namespace SatakeTheory

/-- All points over the operations of a family. -/
instance isIso_pointsOfι_top {O J : Type u} [Category.{0} O] [Category.{0} J] {π : O ⥤ FinPtd.{u}}
    {W : SSet.{u}} (ω : W ⟶ nerve (Operation π)) (K : J ⥤ Operation π) :
    IsIso (pointsOfι ω K ⊤) := by
  let s : pullback (nerveMap K) ω ⟶ pointsOf ω K ⊤ :=
    Subcomplex.lift (𝟙 _) (range_le_fullSubcomplex _ fun _ => trivial)
  have h : s ≫ pointsOfι ω K ⊤ = 𝟙 _ := Subcomplex.lift_ι _ _
  exact ⟨s, (cancel_mono (pointsOfι ω K ⊤)).1 (by rw [Category.assoc, h]; simp), h⟩

namespace ColourPart

/-- An operation where no colours are forgotten. -/
def IsSelf (κ : KeptOperation positions.{u}) : Prop :=
  Arrow.mk (middleToPart.app κ) = Arrow.mk (𝟙 ((KeptOperation.toKept positions).obj κ)) ∧
    Arrow.mk (middleToWhole.app κ) = Arrow.mk (𝟙 ((KeptOperation.toWhole positions ⋙
      Operation.along whole FactorisationOperad.toFinPtd).obj κ))

lemma isSelf {P Q : FactorisationOperad.{u}} (f : P ⟶ Q) (b : Fin Q.index.card) :
    IsSelf ⟨self.obj P, self.obj Q, self.map f, b⟩ := by
  have h : ∀ {ρ ρ' : FactorisationOperation.{u}} {g : ρ ⟶ ρ'},
      Arrow.mk g = Arrow.mk (𝟙 ρ) → Arrow.mk g = Arrow.mk (𝟙 ρ') := fun e =>
    e.trans (congrArg (fun ρ => Arrow.mk (𝟙 ρ)) (congrArg Arrow.rightFunc.obj e).symm)
  exact ⟨h (arrow_operation_eq_id rfl rfl), h (arrow_operation_eq_id rfl rfl)⟩

end ColourPart

section

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

variable (k H X) in
/-- Crystals on the local Hecke spaces lie over the tuples of colours. -/
abbrev localHeckeProj : localHeckeSheaves k H X ⟶ nerve FactorisationOperad.{u + 1} :=
  sheafFamily.proj _ _

variable (k H X) in
/-- Maps from the spaces over the operations of the colours that are kept to those over the
operations of all colours. -/
abbrev ForgottenPoints : Type (u + 1) :=
  PointChange (localOperations k H X) (localAlgebras k H X) ColourPart.middleToPart.{u + 1}
    (Functor.whiskerLeft (ObjectProperty.ι ⊤) ColourPart.middleToWhole)

variable (k H X) in
/-- Crystals on the spaces of all colours, none of which are forgotten. -/
def noneForgotten : localHeckeSheaves k H X ⟶
    pullback (nerveMap ColourPart.whole.{u + 1}) (localHeckeProj k H X) :=
  pullback.lift (localHeckeProj k H X ≫ nerveMap ColourPart.self) (𝟙 _)
    ((Category.assoc _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm))

lemma noneForgotten_fst : noneForgotten k H X ≫ pullback.fst _ _ =
    localHeckeProj k H X ≫ nerveMap ColourPart.self :=
  pullback.lift_fst _ _ _

lemma noneForgotten_snd : noneForgotten k H X ≫ pullback.snd _ _ = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- The crystals on the spaces of the colours that are kept. -/
def ForgottenPoints.family (c : ForgottenPoints k H X) :
    pullback (nerveMap ColourPart.whole.{u + 1}) (localHeckeProj k H X) ⟶ localHeckeSheaves k H X :=
  correspondenceFamily.span ColourPart.positions (moduleFamilyProj k) c.map c.map_operation
    c.map_base

/-- Where these are transports, so are the crystals of the colours that are kept in any family of
tuples. -/
theorem ForgottenPoints.isTransportOf {c : ForgottenPoints k H X}
    (h : IsTransportOf (localHeckeProj k H X) ColourPart.forget (pullback.fst _ _)
      (pullback.snd _ _) c.family)
    {D : Type (u + 1)} [Category.{0} D] (F : D ⥤ ColourPart.{u + 1}) {K : SSet.{u + 1}}
    {t : K ⟶ nerve D} {y : K ⟶ localHeckeSheaves k H X}
    (hy : t ≫ nerveMap F ≫ nerveMap ColourPart.whole = y ≫ localHeckeProj k H X) :
    IsTransportOf (localHeckeProj k H X) (Functor.whiskerLeft F ColourPart.forget) t y
      (pullback.lift (t ≫ nerveMap F) y ((Category.assoc _ _ _).trans hy) ≫ c.family) := by
  obtain ⟨e, he, h₀, h₁, hc⟩ := h.comp_left
    (pullback.lift (t ≫ nerveMap F) y ((Category.assoc _ _ _).trans hy))
  refine ⟨e, he.trans ?_, h₀.trans (pullback.lift_snd _ _ _), h₁, hc⟩
  rw [pullback.lift_fst, comp_whiskerRight, Category.assoc, nerveMap_whiskerRight_nerveHomotopy]

/-- Where none are forgotten these are all crystals. -/
lemma noneForgotten_family {c : ForgottenPoints k H X} (hc : ∀ {C : SSet.{u + 1}}
    (f : C ⟶ pullback (nerveMap (KeptOperation.toKept ColourPart.positions))
      (localOperations k H X)),
    (∀ z : C _⦋0⦌, ColourPart.IsSelf (nerveEquiv ((f ≫ pullback.fst _ _).app _ z))) →
      f ≫ c.map = f ≫ pullback.snd _ _) :
    noneForgotten k H X ≫ c.family = 𝟙 _ := by
  have key : ∀ {n : ℕ} (σ : ComposableArrows FactorisationOperad.{u + 1} n),
      partPoints.span ColourPart.positions c.map c.map_operation (σ ⋙ ColourPart.self) =
        𝟙 (partPoints (localOperations k H X) σ) := fun σ => by
    refine pullback.hom_ext ?_ ?_
    · exact (partPoints.span_fst _ _ _ _).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    · refine (partPoints.span_snd _ _ _ _).trans ((hc _ fun z => ?_).trans
        ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm))
      have e : partPoints.toKept ColourPart.positions (σ ⋙ ColourPart.self) ≫
        pullback.fst _ (localOperations k H X) = pullback.fst _ _ ≫ nerveMap _ :=
          pullback.lift_fst _ _ _
      rw [e]
      exact ColourPart.isSelf _ _
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨σ, s⟩ => ?_)
  refine (correspondenceFamily.span_app ColourPart.positions (moduleFamilyProj k) c.map
    c.map_operation c.map_base _ (σ ⋙ ColourPart.self)
    (ConcreteCategory.congr_hom (NatTrans.congr_app noneForgotten_fst d) ⟨σ, s⟩) s
    (ConcreteCategory.congr_hom (NatTrans.congr_app noneForgotten_snd d) ⟨σ, s⟩)).trans ?_
  exact congrArg (Sigma.mk σ) (Subtype.ext ((congrArg (· ≫ s.1) (key σ)).trans
    (Category.id_comp _)))

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H)

include hH

/-- Chains lift backwards along maps of operations that keep colours. -/
theorem liftsBackwardsAlong_keepsColours :
    LiftsBackwardsAlong (localOperations k H X) (localAlgebras k H X)
      fun a => KeepsColours a.hom.pre ∧ KeepsColours a.hom.post :=
  LiftsBackwardsAlong.pullback (liftsBackwardsAlong_automorphicPoints
    (exists_isStronglyCartesian_of_keepsColours hH (leftFibrations_chains hH).1)) _

lemma exists_forgottenPoints_self : ∃ c : ForgottenPoints k H X, ∀ {C : SSet.{u + 1}}
    (f : C ⟶ pullback (nerveMap (KeptOperation.toKept ColourPart.positions))
      (localOperations k H X)),
    (∀ z : C _⦋0⦌, ColourPart.IsSelf (nerveEquiv ((f ≫ pullback.fst _ _).app _ z))) →
      f ≫ c.map = f ≫ pullback.snd _ _ := by
  refine PointChange.exists_of_lifts ColourPart.middleToPart
    (Functor.whiskerLeft _ ColourPart.middleToWhole)
    (leftFibrations_localOperations (leftFibrations_chains hH).1)
    (liftsBackwardsAlong_keepsColours hH) (fun κ => ⟨κ.src.keepsColours, keepsColours_id _⟩)
    (fun _ _ => trivial) (fun κ h => h.1) (fun κ h => h.2) fun α₀ hα₀ => ?_
  exact ⟨inv (pointsOfι _ _ _) ≫ α₀, IsIso.hom_inv_id_assoc _ _, by
    rw [Category.assoc, hα₀, IsIso.inv_hom_id_assoc]⟩

/-- Over each operation of the colours that are kept the crystals are those over the operation of
all colours. -/
lemma isEquivalence_keptPoints (c : ForgottenPoints k H X)
    (κ : KeptOperation ColourPart.positions.{u + 1}) : (sectionsFunctor (moduleFamilyProj k)
      (keptPoints ColourPart.positions c.map c.map_operation κ)
      (keptPoints_base ColourPart.positions c.map c.map_operation c.map_base κ)).IsEquivalence := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have h := c.isEquivalence_sections (isCoCartesianFibration_moduleFamilyProj k)
    (leftFibrations_localOperations (leftFibrations_chains hH).1)
    (liftsBackwardsAlong_keepsColours hH) (κ := κ) trivial
    ⟨keepsColours_id _, keepsColours_id _⟩ ⟨κ.src.keepsColours, keepsColours_id _⟩
    ⟨keepsColours_id _, κ.tgt.keepsColours⟩
  have e : keptPoints ColourPart.positions c.map c.map_operation κ =
      changeAt c.map c.map_operation κ :=
    pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)
  exact (congrArg CategoryTheory.Functor.IsEquivalence (sectionsFunctor_congr _ e _ _)).mpr h

/-- **Crystals on the spaces of the colours that are kept** are the transports of all crystals. -/
theorem exists_forgottenPoints : ∃ c : ForgottenPoints k H X,
    IsTransportOf (localHeckeProj k H X) ColourPart.forget (pullback.fst _ _) (pullback.snd _ _)
      c.family := by
  obtain ⟨c, hc⟩ := exists_forgottenPoints_self (X := X) hH
  let q := localHeckeProj k H X
  let j : pullback (nerveMap ColourPart.whole.{u + 1}) q ⟶ nerve ColourPart := pullback.fst _ _
  let s : pullback (nerveMap ColourPart.whole.{u + 1}) q ⟶ localHeckeSheaves k H X :=
    pullback.snd _ _
  have hw : Functor.whiskerRight ColourPart.fromSelf.{u + 1} ColourPart.whole =
    𝟙 ColourPart.whole := rfl
  let h : pullback (nerveMap ColourPart.whole.{u + 1}) q ⊗ Δ[1] ⟶
      pullback (nerveMap ColourPart.whole.{u + 1}) q :=
    pullback.lift (j ▷ Δ[1] ≫ nerveHomotopy ColourPart.fromSelf) (fst _ _ ≫ s) (by
      rw [Category.assoc, nerveHomotopy_comp_nerveMap_eq_whiskerRight, hw]
      refine (congrArg (_ ≫ ·) (nerveHomotopy_id _)).trans ?_
      rw [whiskerRight_fst_assoc, Category.assoc]
      exact congrArg (fst _ _ ≫ ·) pullback.condition)
  have hj : h ≫ j = j ▷ Δ[1] ≫ nerveHomotopy ColourPart.fromSelf := pullback.lift_fst _ _ _
  have hs : h ≫ s = fst _ _ ≫ s := pullback.lift_snd _ _ _
  refine ⟨c, h ≫ c.family, ?_, ?_, ?_, fun y => ?_⟩
  · have e : c.family ≫ q = j ≫ nerveMap ColourPart.part := correspondenceFamily.span_proj _ _ _ _ _
    rw [Category.assoc, e, reassoc_of% hj, nerveHomotopy_comp_nerveMap_eq_whiskerRight]
    rfl
  · have e : ι₀ ≫ h = s ≫ noneForgotten k H X := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, noneForgotten_fst]
        refine (congrArg (ι₀ ≫ ·) hj).trans ?_
        rw [ι₀_comp_assoc, ι₀_nerveHomotopy]
        exact (congrArg (· ≫ nerveMap ColourPart.self) pullback.condition)
      · rw [Category.assoc, Category.assoc, noneForgotten_snd, Category.comp_id]
        exact (congrArg (ι₀ ≫ ·) hs).trans (ι₀_fst_assoc _ _)
    rw [reassoc_of% e, noneForgotten_family hc, Category.comp_id]
  · have e : ι₁ ≫ h = 𝟙 _ := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.id_comp]
        refine (congrArg (ι₁ ≫ ·) hj).trans ?_
        rw [ι₁_comp_assoc, ι₁_nerveHomotopy]
        rfl
      · rw [Category.assoc, Category.id_comp]
        exact (congrArg (ι₁ ≫ ·) hs).trans (ι₁_fst_assoc _ _)
    rw [reassoc_of% e]
  · let e := SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ h)
    have hW := leftFibrations_localOperations (leftFibrations_chains (X := X) hH).1
    have hfib := isCoCartesianFibration_localHeckeSheaves (X := X) hH
    have := quasicategory_dgAlgebra k
    have he : s.app _ e = (localHeckeSheaves k H X).σ 0 (s.app _ y) := by
      rw [← SSet.yonedaEquiv_comp, Category.assoc]
      refine (congrArg (fun f => SSet.yonedaEquiv (lift (SSet.const y) (𝟙 _) ≫ f)) hs).trans ?_
      rw [lift_fst_assoc, SSet.const_comp]
      exact yonedaEquiv_const_one _
    have hu : IsUniversalLocalEdge k H X (s.app _ e) := isUniversalLocalEdge_of_isCoCartesianEdge hH
      (he ▸ Straightening.isCoCartesianEdge_degenerateEdge hfib _)
    have := isUniversalEdge_span ColourPart.positions c.map c.map_operation c.map_base
      (isCoCartesianFamily_moduleFamilyProj k) hW hW hu rfl
      fun _ => Or.inl fun _ _ => isEquivalence_keptPoints hH c _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hfib _).2
      (isLocallyCoCartesianEdge_of_fillsHornsOverEdge
        (fillsHornsOverEdge_of_isUniversalEdge hW this))

end SatakeTheory

end
