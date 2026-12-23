import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CommutingIntegrals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ExchangedColours
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.PointActions

/-!
# Hecke actions at two points of the curve

A sheaf on the spread of a classifying stack acts on half-twisted crystals on bundles with a tuple
of points at any further label.  This action restricts to constant tuples of points as the action at
one of the points.  So sheaves at two points of the curve act in either order.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_labelledAction_atConstant_iso`: actions at further labels.
* `SatakeTheory.MainEquivalence.nonempty_representationActions_comm`: representations at two points.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor
  MonoidalCategory CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback)
open DerivedGeometry.Prestack (pullbackClass sheafClass QCoh)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Labels

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} (L : StackLine (bunStack X (hopfGroup k H)))

/-- A constant tuple of points after a map of labels. -/
theorem labelPullback_comp_atConstant {m n : ℕ} (φ : Fin m → Fin n)
    (x : ULift.{u} (Fin n) → (testScheme (CommAlgCat.of k k) ⟶ X)) :
    labelPullback L φ ≫ atConstant L x = atConstant L fun i => x ⟨φ i.down⟩ := by
  refine (cancel_mono (halfTwisted L).ι).1 ?_
  have h {ι : Type u} (x : ι → (testScheme (CommAlgCat.of k k) ⟶ X)) :
      atConstant L x ≫ (halfTwisted L).ι = (halfTwistedProd L (pointsStack X ι)).ι ≫
        dmodPullback (withConstant x (squareRootGerbe L)) := negatedPullback_ι _ _
  rw [Category.assoc, h, ← Category.assoc, labelPullback_ι, Category.assoc, h,
    ← dmodPullback_comp_eq]
  rfl

end Labels

section Value

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {t : ℕ} {e : Fin (0 + 1) → Fin t}
  (x : ULift.{u} (Fin t) → (testScheme (CommAlgCat.of k k) ⟶ X))

/-- **Values of a colour at a constant tuple of points** depend only on the crystal there. -/
theorem nonempty_iso_atConstant_of_isAction (hH : HopfAlgebra.IsReductive k H)
    {c : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject 0).points) :
      SSet.{u + 1}) _⦋0⦌}
    {M N M' N' : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin t))) : SSet.{u + 1}) _⦋0⦌}
    (h : IsAction χ hχ e (SSet.const c : Δ[0] ⟶ _) (SSet.const M ≫ crystalsToFibre hG t)
      (SSet.const N ≫ crystalsToFibre hG t))
    (h' : IsAction χ hχ e (SSet.const c : Δ[0] ⟶ _) (SSet.const M' ≫ crystalsToFibre hG t)
      (SSet.const N' ≫ crystalsToFibre hG t))
    (i : (atConstant L x).app _ M = (atConstant L x).app _ M') :
    Nonempty (hoObj ((atConstant L x).app _ N) ≅ hoObj ((atConstant L x).app _ N')) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hU := isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG
  obtain ⟨v, hv, h₀⟩ := exists_colourSection c
  have hT : Prestack.IsUniversallyLeftAdjointable (deRhamMap (lastTuple L e)) :=
    isUniversallyLeftAdjointable_endTuple hH
  obtain ⟨P, η, hη, hP⟩ := exists_isUniversalArrowTo_product x hT
    (hasProductArrow_of_isAction hG hv hL hA hU h₀ h)
  obtain ⟨P', η', hη', hP'⟩ := exists_isUniversalArrowTo_product x hT
    (hasProductArrow_of_isAction hG hv hL hA hU h₀ h')
  obtain ⟨j⟩ : Nonempty (hoObj P ≅ hoObj P') := Prestack.sheafClass_eq_iff.1 (hP.trans
    ((congrArg (fun F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌ =>
      _ * pullbackClass _ (sheafClass F.1)) i).trans hP'.symm))
  obtain ⟨j⟩ := nonempty_iso_of_isUniversalArrowTo j hη hη'
  exact nonempty_iso_halfTwisted L j

variable {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {r t : ℕ} {φ : Fin (r + 1) → Fin (t + 1)} {ψ : Fin (0 + 1) → Fin (t + 1)}
  (x : Labels.{u} t → (testScheme (CommAlgCat.of k k) ⟶ X))
  {Z : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
  {a : (halfTwistedProd L (pointsStack X (Labels.{u} r)) : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} t))}

variable {hG}

/-- The action of a sheaf at a further label, restricted to a tuple of points. -/
theorem nonempty_atConstant_labelledAction (hH : HopfAlgebra.IsReductive k H)
    (hb : IsColourValue hS hG b)
    (ha : IsAction χ hχ ψ (SSet.const Z ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _)
      (labelPullback L φ ≫ crystalsToFibre hG (t + 1)) (a ≫ crystalsToFibre hG (t + 1)))
    (M : (halfTwistedProd L (pointsStack X (Labels.{u} r)) : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (hoObj ((atConstant L x).app _ (a.app _ M)) ≅
      hoObj ((actionAtPoint b (fun i => x ⟨ψ i.down⟩) Z).app _
        ((atConstant L fun i => x ⟨φ i.down⟩).app _ M))) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  let M₀ := (atConstant L fun i => x ⟨φ i.down⟩).app _ M
  let bZ := lift (SSet.const Z) (𝟙 (halfTwisted L : SSet.{u + 1})) ≫ b
  have e {K : SSet.{u + 1}} (F : (Δ[0] : SSet.{u + 1}) ⟶ K) : F ≫ SSet.const Z ≫
      fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _ = SSet.const ((fibreMap S hS.choose _).app _
        ((fromSpreadSheaves X BG 0).app _ Z)) := by
    rw [← Category.assoc, SSet.comp_const]
    exact SSet.const_comp _ _
  have h₁ := isAction_comp ha (SSet.const M : Δ[0] ⟶ _) (e _) (SSet.const_comp _ _)
  have h₂ := isAction_comp_labelPullback hL hA (isAction_comp (hb.isAction Z)
    (SSet.const M₀ : Δ[0] ⟶ _) (e _) rfl) ψ
  simp only [SSet.const_comp] at h₁ h₂
  have e₁ : (atConstant L x).app _ ((labelPullback L φ).app _ M) =
      (atConstant L x).app _ ((halfTwistedFst L _).app _ M₀) :=
    (congrArg (fun f => f.app _ M) (labelPullback_comp_atConstant L φ x)).trans
      (congrArg (fun f => f.app _ M₀) (halfTwistedFst_comp_atConstant L x)).symm
  have e₂ : (atConstant L x).app _ ((labelPullback L ψ).app _ (bZ.app _ M₀)) =
      (actionAtPoint b (fun i => x ⟨ψ i.down⟩) Z).app _ M₀ :=
    congrArg (fun f => f.app _ (bZ.app _ M₀)) (labelPullback_comp_atConstant L ψ x)
  exact e₂ ▸ nonempty_iso_atConstant_of_isAction hG x hH h₁ h₂ e₁

/-- On pullbacks from bundles sheaves act at further labels by their values. -/
theorem areNaturallyEquivalent_labelledAction (hH : HopfAlgebra.IsReductive k H)
    (hb : IsColourValue hS hG b)
    (ha : IsAction χ hχ ψ (SSet.const Z ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _)
      (labelPullback L φ ≫ crystalsToFibre hG (t + 1)) (a ≫ crystalsToFibre hG (t + 1))) :
    AreNaturallyEquivalent (halfTwistedFst L _ ≫ a)
      ((lift (SSet.const Z) (𝟙 (halfTwisted L : SSet.{u + 1})) ≫ b) ≫ labelPullback L ψ) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} t))).quasicategory
  have hZ {J K : SSet.{u + 1}} (f : J ⟶ K) : f ≫ SSet.const Z ≫ fromSpreadSheaves X BG 0 ≫
      fibreMap S hS.choose _ = SSet.const Z ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _ :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (comp_const _ _))
  refine (isEquivalence_crystalsToFibre (hχ := hχ) hG (t + 1)).cancel_right
    ((isAction_comp ha (halfTwistedFst L _) (hZ _)
      (CoarseFunctor.halfTwistedFst_comp_labelPullback L φ)).unique hG hL hA ?_)
  have h := isAction_comp_labelPullback hL hA (isAction_comp (hb.isAction Z) (𝟙 _) (hZ _) rfl) ψ
  exact Category.id_comp (lift _ _ ≫ b) ▸ Category.id_comp (halfTwistedFst L _) ▸ h

/-- **The action of a sheaf at a further label** restricts to an action at a point, naturally. -/
theorem nonempty_labelledAction_atConstant_iso (hH : HopfAlgebra.IsReductive k H)
    (hb : IsColourValue hS hG b)
    (ha : IsAction χ hχ ψ (SSet.const Z ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _)
      (labelPullback L φ ≫ crystalsToFibre hG (t + 1)) (a ≫ crystalsToFibre hG (t + 1))) :
    Nonempty (StableHomotopy.map (isStableCategory_halfTwistedProd L _)
        (isStableCategory_halfTwistedProd L _) a ⋙ hoAtConstant L x ≅
      hoAtConstant L (fun i => x ⟨φ i.down⟩) ⋙
        StableHomotopy.map _ _ (actionAtPoint b (fun i => x ⟨ψ i.down⟩) Z)) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hP (n : ℕ) := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} n))
  have hC := isStableCategory_halfTwisted L
  have := (hP r).quasicategory
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hP r) (hD := hP t)
    (preservesSmallColimits_of_isAction (hS := hS) hH (preservesSmallColimits_labelPullback L φ) ha)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hP r) (hD := hC)
    (preservesSmallColimits_atConstant L fun i => x ⟨φ i.down⟩)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hP t) (hD := hC)
    (preservesSmallColimits_atConstant L x)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hC) (hD := hC)
    (preservesSmallColimits_actionAtPoint (fun i => x ⟨ψ i.down⟩) Z hH hb)
  obtain ⟨J, adj, _⟩ := exists_adjunction_atConstant (fun i : Labels.{u} r => x ⟨φ i.down⟩) L
  obtain ⟨j⟩ := StableHomotopy.nonempty_iso (hC := hC) (hD := hC)
    ((areNaturallyEquivalent_labelledAction hH hb ha).comp_right (atConstant L x))
  let A := StableHomotopy.map (hP r) (hP t) a
  let I := hoAtConstant L x
  let I' := hoAtConstant L fun i : Labels.{u} r => x ⟨φ i.down⟩
  let B := StableHomotopy.map hC hC (actionAtPoint b (fun i => x ⟨ψ i.down⟩) Z)
  let P := hoHalfTwistedFst L (pointsStack X (Labels.{u} r))
  have h (M : HoHalfTwistedProd L (pointsStack X (Labels.{u} r))) :
      Nonempty ((A ⋙ I).obj M ≅ B.obj (I'.obj M)) :=
    nonempty_atConstant_labelledAction x hH hb ha M.as.as
  have e : StableHomotopy.map hC hC (halfTwistedFst L _ ≫ a ≫ atConstant L x) = P ⋙ A ⋙ I :=
    (StableHomotopy.map_comp (hD := hP r) _ _).trans
      (congrArg (P ⋙ ·) (StableHomotopy.map_comp (hD := hP t) _ _))
  have e' : ((lift (SSet.const Z) (𝟙 (halfTwisted L : SSet.{u + 1})) ≫ b) ≫ labelPullback L ψ) ≫
      atConstant L x = actionAtPoint b (fun i => x ⟨ψ i.down⟩) Z :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (labelPullback_comp_atConstant L ψ x))
  exact nonempty_iso_comp_of_forall adj (eqToIso (hoHalfTwistedFst_comp_hoAtConstant L _)) h
    (eqToIso e.symm ≪≫ eqToIso (congrArg (StableHomotopy.map hC hC) (Category.assoc _ _ _).symm) ≪≫
      j ≪≫ eqToIso (congrArg (StableHomotopy.map hC hC) e'))

end Value

section Exchange

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}

/-- **Sheaves at two points of a tuple act in either order**, naturally. -/
theorem nonempty_actionAtPoint_comm (hH : HopfAlgebra.IsReductive k H)
    (hb : IsColourValue hS hG b) {t : ℕ} (φ ψ : Fin (0 + 1) → Fin (t + 1))
    (z : Labels.{u} t → (testScheme (CommAlgCat.of k k) ⟶ X))
    (O O' : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
          (actionAtPoint b (fun i => z ⟨φ i.down⟩) O) ⋙
        StableHomotopy.map _ (isStableCategory_halfTwisted L)
          (actionAtPoint b (fun i => z ⟨ψ i.down⟩) O') ≅
      StableHomotopy.map _ (isStableCategory_halfTwisted L)
          (actionAtPoint b (fun i => z ⟨ψ i.down⟩) O') ⋙
        StableHomotopy.map _ _ (actionAtPoint b (fun i => z ⟨φ i.down⟩) O)) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hP (n : ℕ) := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} n))
  have hC := isStableCategory_halfTwisted L
  let l {K : SSet.{u + 1}} : K ⟶ (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗ K :=
    lift (SSet.const O) (𝟙 K)
  let b₁ : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0)) :=
    l ≫ b
  let b₂ := lift (SSet.const O') (𝟙 (halfTwisted L : SSet.{u + 1})) ≫ b
  obtain ⟨a, ha⟩ := exists_crystalAction hG hL hA ψ (SSet.const O' ≫ fromSpreadSheaves X BG 0 ≫
    fibreMap S hS.choose _) (labelPullback L φ)
  obtain ⟨a', ha'⟩ := exists_crystalAction hG hL hA φ
    (fst (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1})
      (halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}) ≫
        fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _) (snd _ _ ≫ labelPullback L ψ)
  obtain ⟨-, -, h⟩ := hb.exchange hL hA (hb.isAction O') ha ha'
  have h₁ : AreNaturallyEquivalent (b₁ ≫ a) (b₂ ≫ l ≫ a') := by
    have e : l ≫ (_ ◁ b₂) ≫ a' = b₂ ≫ l ≫ a' := by
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ a') (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simp [l, SSet.comp_const]
      · simp [l]
    exact e ▸ Category.assoc l b a ▸ h.comp_left l
  have ha₁ : IsAction χ hχ φ (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _)
      (labelPullback L ψ ≫ crystalsToFibre hG (t + 1)) ((l ≫ a') ≫ crystalsToFibre hG (t + 1)) :=
    isAction_comp ha' l ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (lift_fst _ _)))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (lift_snd _ _)).trans
        (Category.id_comp _)))
  obtain ⟨i₁⟩ := nonempty_labelledAction_atConstant_iso z hH hb ha
  obtain ⟨i₂⟩ := nonempty_labelledAction_atConstant_iso z hH hb ha₁
  obtain ⟨j⟩ := StableHomotopy.nonempty_iso (hC := hC) (hD := hC) (h₁.comp_right (atConstant L z))
  have e₁ (c : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0)))
      (d : (halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} t))) :
      StableHomotopy.map hC hC ((c ≫ d) ≫ atConstant L z) =
        StableHomotopy.map hC (hP 0) c ⋙ StableHomotopy.map (hP 0) (hP t) d ⋙ hoAtConstant L z := by
    rw [Category.assoc]
    exact (StableHomotopy.map_comp (hD := hP 0) _ _).trans
      (congrArg (StableHomotopy.map hC (hP 0) c ⋙ ·) (StableHomotopy.map_comp (hD := hP t) _ _))
  have e₂ (c : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0)))
      (w : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)) :
      StableHomotopy.map hC (hP 0) c ⋙ hoAtConstant L w =
        StableHomotopy.map hC hC (c ≫ atConstant L w) :=
    (StableHomotopy.map_comp (hD := hP 0) _ _).symm
  have key {C D E : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D] [Category.{u + 1} E]
      {B : C ⥤ D} {A : D ⥤ E} {I : E ⥤ C} {I' : D ⥤ C} {V V' : C ⥤ C} (i : A ⋙ I ≅ I' ⋙ V')
      (e : B ⋙ I' = V) : Nonempty (B ⋙ A ⋙ I ≅ V ⋙ V') :=
    ⟨Functor.isoWhiskerLeft B i ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso e) _⟩
  obtain ⟨k₁⟩ := key i₁ (e₂ b₁ _)
  obtain ⟨k₂⟩ := key i₂ (e₂ b₂ _)
  exact ⟨k₁.symm ≪≫ eqToIso (e₁ _ _).symm ≪≫ j ≪≫ eqToIso (e₁ _ _) ≪≫ k₂⟩

/-- **Representations at two points of the curve act in either order**, naturally. -/
theorem nonempty_representationActions_comm {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    {η : classifyingPoints k Hd ⟶ BG.obj} (hH : HopfAlgebra.IsReductive k H)
    (hb : IsColourValue hS hG b) (x y : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))
    (O O' : RepresentationSheaf X η) :
    Nonempty (representationActions η b x O ⋙ representationActions η b y O' ≅
      representationActions η b y O' ⋙ representationActions η b x O) := by
  let z : Labels.{u} 1 → (testScheme (CommAlgCat.of k k) ⟶ X) :=
    fun i => if i.down = 0 then x ⟨0⟩ else y ⟨0⟩
  have hx : (fun i : Labels.{u} 0 => z ⟨(fun _ => 0 : Fin (0 + 1) → Fin (1 + 1)) i.down⟩) = x :=
    funext fun ⟨i⟩ => congrArg (x ⟨·⟩) (Fin.fin_one_eq_zero i).symm
  have hy : (fun i : Labels.{u} 0 => z ⟨(fun _ => 1 : Fin (0 + 1) → Fin (1 + 1)) i.down⟩) = y :=
    funext fun ⟨i⟩ => congrArg (y ⟨·⟩) (Fin.fin_one_eq_zero i).symm
  have h := nonempty_actionAtPoint_comm hH hb (fun _ => 0) (fun _ => 1) z O.1 O'.1
  rw [hx, hy] at h
  exact h

end Exchange

end SatakeTheory.MainEquivalence

end
