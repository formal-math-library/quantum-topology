/-
The bubbles of the layers generate at models, with short kernel checks.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Kh.LayerValues
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.ModelBubbles
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.RowObjects
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.ThetaPoint

/-!
# The bubbles of the layers generate at models

On a row that fits a model is an object made by caps from the point, and the dot of a bubble at it
links the two ends of the bubble when the dots are carried by caps and crossings.  Read in the
category of the rows, the image of the first end then generates the value of every continuation
under the dot, at a minimum and at a turn back of either height.  On a row that does not fit every
value is zero.

## Main definitions

* `KernelCalculus.KhovanovStudies.KernelModels.rowPlaceTheta`

## Main results

* `KernelCalculus.KhovanovStudies.KernelModels.isCapModel_of_isModel`
* `KernelCalculus.KhovanovStudies.KernelModels.exists_generates_of_links`
* `KernelCalculus.KhovanovStudies.KernelModels.rowPlaceTheta_capTransform_pointObject_ne_zero`
* `KernelCalculus.KhovanovStudies.KernelModels.exists_generates_bubble`
* `KernelCalculus.KhovanovStudies.KernelModels.exists_generates_turnBubble`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry KernelCalculus.AlgebraicGeometry
  GradedRingDiagram Diagram

open CautisKamnitzer KernelCalculus.CautisKamnitzer

namespace KernelCalculus.KhovanovStudies.KernelModels

open KernelCalculus

attribute [local instance] wordOrder

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- The dot at a place, on the derived category of a row that fits. -/
def rowPlaceTheta (n : ℕ) (hn : n < N) (a : ℕ) :
    𝟭 (DerivedCategory (chartDiagram hn.le 2 w).Modules) ⟶ dotTwistShift w hn.le :=
  ((-1 : ℤ) ^ a) • directionTheta hn 2 w (Pi.single a 1)

/-- A square of maps with a shift passes to the values. -/
theorem map_comp_app_comp {C M : Type*} [Category* C] [Category* M] {Sh : C ⥤ C} (G : C ⥤ M)
    (a : Sh ⋙ G ⟶ G) {Y' Y Z : C} (e : Y' ⟶ Y) (g : Y' ⟶ Z) (σ : Z ⟶ Sh.obj Y')
    (D : Y ⟶ Sh.obj Y) (h : g ≫ σ ≫ Sh.map e = e ≫ D) :
    (G.map g ≫ G.map σ ≫ a.app Y') ≫ G.map e = G.map e ≫ G.map D ≫ a.app Y := by
  rw [← G.map_comp_assoc e D, ← h, Category.assoc, Category.assoc, ← a.naturality e]
  simp

variable (hN : 0 < N)

/-- **A model of a row that fits is made by caps from the point.** -/
theorem isCapModel_of_isModel {n : ℕ} {X : RowCategory w N n}
    (h : (layerFunctors w hN).IsModel (pointBase w hN) n X) (hn : n < N) :
    IsCapModel w n hn.le (X ⟨hn⟩) := by
  induction h with
  | base hX e =>
    obtain ⟨s, t, ⟨u⟩⟩ := hX
    obtain ⟨e⟩ := e
    exact .point ⟨(rowEval w N 0 hn).mapIso e ≪≫ u⟩
  | @pairUp m i X₀ Y hX₀ hi e ih =>
    obtain ⟨e⟩ := e
    exact .cap (ih (by omega)) ⟨(rowEval w N (m + 2) hn).mapIso e ≪≫
      eqToIso (pairUp_obj_eq w hN hi (show m < N by omega) hn X₀)⟩

/-- **A layer that makes the dot link two ends generates from the first.** -/
theorem exists_generates_of_links {s : LayerStep} {n i : ℕ} (hn : n < N)
    (hm : afterLayer s n < N) {X : RowCategory w N n}
    {A B : DerivedCategory (chartDiagram hm.le 2 w).Modules}
    (h : LinksEnds (dotTwistShift w hm.le)
      ((kernelTransform w (layerKernel w N s n hn.le hm.le)).mapArrow.obj
        (Arrow.mk ((rowPlaceTheta w n hn i).app (X ⟨hn⟩)))) A B)
    (h₀ : ∀ u : A ⟶ B, u = 0)
    (h₁ : ∀ u : (shiftFunctor (DerivedCategory (chartDiagram hm.le 2 w).Modules) (1 : ℤ)).obj A ⟶ B,
      u = 0) :
    ∃ ι : (rowLift w hm).obj A ⟶ ((layerFunctors w hN).step s n).obj X,
      LayerFunctors.Generates (layerFunctors w hN) s i ι := by
  let F := layerFunctors w hN
  let Y := (F.step s n).obj X
  let γ := (F.stepShift s n).app X
  let D : Y ⟶ (F.shift _).obj Y := (F.step s n).map ((F.dot n i).app X) ≫ γ.hom
  let Dd : Y ⟨hm⟩ ⟶ (dotTwistShift w hm.le).obj (Y ⟨hm⟩) := D ⟨hm⟩
  have hD : LinksEnds (dotTwistShift w hm.le)
      (Arrow.mk Dd) A B :=
    (h.of_iso (((Functor.mapArrowFunctor _ _).mapIso (layerStepEvalIso w N s hn hm)).app
        (Arrow.mk ((F.dot n i).app X))).symm).of_iso
      (Arrow.isoMk' _ _ (Iso.refl _) ((rowEval w N _ hm).mapIso γ) (Category.id_comp _))
  obtain ⟨ι, π, δ, hT, hiso⟩ := hD.exists_isIso h₀ h₁
  let e : (rowLift w hm).obj (Y ⟨hm⟩) ≅ Y := (rowEvalLiftIso w hm).app Y
  refine ⟨(rowLift w hm).map ι ≫ e.hom, fun W hW S hS hcl => ?_⟩
  have := isHomological_rowLift_along w hN W _ hm hW.tail
  let v : dotTwistShift w hm.le ⋙ (rowLift w hm ⋙ F.along W _) ≅ rowLift w hm ⋙ F.along W _ :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (rowLiftShiftIso w hm) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (F.alongShift W _)
  let j := ((F.along W _).map e.hom).hom
  have key := eq_top_of_range_le (rowLift w hm ⋙ F.along W _) v (D := Dd) hT (S.comap j) ?_
    fun x hx => ?_
  · refine top_unique fun x _ => ?_
    obtain ⟨u, rfl⟩ := ((F.along W _).mapIso e).toLinearEquiv.surjective x
    exact (key ▸ Submodule.mem_top : u ∈ S.comap j)
  · rintro _ ⟨x, rfl⟩
    refine hS ⟨x, ?_⟩
    rw [Functor.map_comp]
    rfl
  · have hup : (rowLift w hm).map Dd ≫ (rowLiftShiftIso w hm).hom.app (Y ⟨hm⟩) ≫
        (rowShift w N _).map e.hom = e.hom ≫ D := funext fun _ => by
      show Dd ≫ 𝟙 _ ≫ (rowDotShift w N _ ⟨hm⟩).map (𝟙 _ ≫ 𝟙 _) = (𝟙 _ ≫ 𝟙 _) ≫ Dd
      simp
    have hdot : (F.dotAt (s :: W) n (W.length + 1, i)).app X =
        (F.along W _).map D ≫ (F.alongShift W _).hom.app Y := by
      refine (F.dotAt_bottom (s :: W) n i _).trans ?_
      rw [StepFunctors.alongShift_cons_app, Functor.map_comp]
      exact (Category.assoc _ _ _).symm
    have hcomm : ((rowLift w hm ⋙ F.along W _).map Dd ≫ v.hom.app _) ≫
        (F.along W _).map e.hom = (F.along W _).map e.hom ≫
          (F.dotAt (s :: W) n (W.length + 1, i)).app X := by
      rw [hdot]
      refine Eq.trans ?_ (map_comp_app_comp (F.along W _) (F.alongShift W _).hom e.hom _ _ D hup)
      simp [v]
      rfl
    show j _ ∈ S
    exact (congrArg (fun f : _ ⟶ (F.along W _).obj Y => f.hom x) hcomm).symm ▸ hcl _ hx

/-- **The dot at the left end is not zero at the cap of the point.** -/
theorem rowPlaceTheta_capTransform_pointObject_ne_zero (hn₂ : 0 + 2 < N) (s t : ℤ) :
    (rowPlaceTheta w (0 + 2) hn₂ 0).app
      ((capTransform w (Nat.zero_le N) hn₂.le 0).obj (pointObject w N s t)) ≠ 0 := by
  rw [rowPlaceTheta, pow_zero, one_smul]
  exact deformedTheta_capTransform_pointObject_ne_zero hn₂ w
    (c := fun k => (Pi.single 0 1 : ℕ → ℂ) k) (by simp) s t

variable {w}

/-- At a row that does not fit every map generates. -/
theorem generates_of_le {s : LayerStep} {n : ℕ} (hn : N ≤ n) (i : ℕ) {X : RowCategory w N n}
    {X' : RowCategory w N (afterLayer s n)} (ι : X' ⟶ ((layerFunctors w hN).step s n).obj X) :
    LayerFunctors.Generates (layerFunctors w hN) s i ι := by
  intro B hB S _ _
  have := ModuleCat.subsingleton_of_isZero
    (isZero_along w hN (s :: B) n X hB fun h => absurd h.down (not_lt.2 hn))
  exact Subsingleton.elim _ _

/-- The dot at the place of a bubble, at the object of a row. -/
theorem nonempty_rowBubbleArrowIso {n i : ℕ} (hi : i ≤ n) (hn : n < N) (hn₂ : n + 2 < N)
    (X : RowCategory w N n) :
    Nonempty (Arrow.mk ((rowPlaceTheta w (n + 2) hn₂ i).app
        (((layerFunctors w hN).flat.pairUp i n).obj X ⟨hn₂⟩)) ≅
      Arrow.mk ((rowPlaceTheta w (n + 2) hn₂ i).app
        ((capTransform w hn.le hn₂.le ⟨i, Nat.lt_succ_of_le hi⟩).obj (X ⟨hn⟩)))) :=
  ⟨natTransArrowIso _ (eqToIso (pairUp_obj_eq w hN hi hn hn₂ X))⟩

variable (hθ : IsBubbleDots (N := N) w (rowPlaceTheta w))

include hθ

/-- **A minimum at a bubble generates from a model.** -/
theorem exists_generates_bubble (n i : ℕ) (X : RowCategory w N n)
    (hX : (layerFunctors w hN).IsModel (pointBase w hN) n X) (hi : i ≤ n) :
    ∃ (X' : RowCategory w N n) (ι : X' ⟶ ((layerFunctors w hN).flat.pairDown i n).obj
        (((layerFunctors w hN).flat.pairUp i n).obj X)),
      (layerFunctors w hN).IsModel (pointBase w hN) n X' ∧
        LayerFunctors.Generates (layerFunctors w hN) (.inl (true, i)) i (k := n + 2) ι := by
  by_cases hn₂ : n + 2 < N
  · have hn : n < N := by omega
    have hM := isCapModel_of_isModel w hN hX hn
    obtain ⟨g⟩ := nonempty_rowBubbleArrowIso hN hi hn hn₂ X
    have hbubble := hθ.linksEnds hM hn₂ ⟨i, Nat.lt_succ_of_le hi⟩
    have harrow := hbubble.of_iso
      ((cupTransform w hn₂.le hn.le ⟨i, Nat.lt_succ_of_le hi⟩).mapArrow.mapIso
        g.symm ≪≫ (((Functor.mapArrowFunctor _ _).mapIso
          ((fourierMukai _ _).mapIso (eqToIso (layerKernel_cup w hi hn₂.le hn.le)))).app _).symm)
    obtain ⟨ι, hι⟩ := exists_generates_of_links w hN hn₂ (s := .inl (true, i)) hn harrow
      hM.isInOneDegree.bubble_ends.1 hM.isInOneDegree.bubble_ends.2
    exact ⟨_, ι, (isModel_shiftTwist w hN 1 (-1) hX).of_iso (rowIso w hn (Iso.refl _)), hι⟩
  · exact ⟨X, 0, hX, generates_of_le hN (not_lt.1 hn₂) i 0⟩

/-- **A turn back at a bubble generates from a model.** -/
theorem exists_generates_turnBubble (n i : ℕ) (h : Bool) (X : RowCategory w N n)
    (hX : (layerFunctors w hN).IsModel (pointBase w hN) n X) (hi : i ≤ n) :
    ∃ (X' : RowCategory w N (n + 2))
      (ι : X' ⟶ ((layerFunctors w hN).step (.inr ((true, h), i)) (n + 2)).obj
        (((layerFunctors w hN).flat.pairUp i n).obj X)),
      (layerFunctors w hN).IsModel (pointBase w hN) (n + 2) X' ∧
        LayerFunctors.Generates (layerFunctors w hN) (.inr ((true, h), i)) i (k := n + 2) ι := by
  have hY : (layerFunctors w hN).IsModel (pointBase w hN) (n + 2)
      (((layerFunctors w hN).flat.pairUp i n).obj X) := .pairUp hX hi ⟨Iso.refl _⟩
  by_cases hn₂ : n + 2 < N
  · have hn : n < N := by omega
    let _ := wordOrder (n + 2)
    let j : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    obtain ⟨s, ⟨u⟩⟩ : ∃ s, Nonempty (resolutionKernel w hn₂.le true h j ≅
        (GradedRingDiagram.shiftTwist _ s (1 - s)).obj
          (inDegreeZero hn₂.le 2 w (capComponentSheaf hn₂.le 2 w j))) := by
      let u : resolutionKernel w hn₂.le true false j ≅ (GradedRingDiagram.shiftTwist _ 0 1).obj
          (inDegreeZero hn₂.le 2 w (capComponentSheaf hn₂.le 2 w j)) :=
        (GradedRingDiagram.derivedTwist _ 1).mapIso ((shiftFunctorZero _ ℤ).app _).symm
      cases h
      · exact ⟨0, ⟨u⟩⟩
      · exact ⟨1, ⟨eqToIso (resolutionKernel_height w hn₂.le true j) ≪≫
          (GradedRingDiagram.shiftTwist _ 1 (-1)).mapIso u ≪≫
          (shiftTwistAddIso _ (zero_add 1) (by norm_num)).app _⟩⟩
    have hM := isCapModel_of_isModel w hN hX hn
    obtain ⟨g⟩ := nonempty_rowBubbleArrowIso hN hi hn hn₂ X
    obtain ⟨harrow, h₀, h₁⟩ := linksEnds_turnTransform w hn.le hn₂.le j (s := s) (t := 1 - s)
      hM.isInOneDegree hM.isBoundedCoherent ((hθ.linksEnds hM hn₂ j).of_iso
        ((cupTransform w hn₂.le hn.le j).mapArrow.mapIso g.symm))
    have hlink := harrow.of_iso (((Functor.mapArrowFunctor _ _).mapIso ((fourierMukai _ _).mapIso
      (eqToIso (layerKernel_resolution w true h hi hn₂.le) ≪≫ u))).app _).symm
    obtain ⟨ι, hι⟩ := exists_generates_of_links w hN hn₂ (s := .inr ((true, h), i)) hn₂ hlink h₀ h₁
    exact ⟨_, ι, (isModel_shiftTwist w hN 1 (-1) (isModel_shiftTwist w hN s (1 - s - 1) hY)).of_iso
      (rowIso w hn₂ ((GradedRingDiagram.shiftTwist _ 1 (-1)).mapIso
        ((GradedRingDiagram.shiftTwist _ s (1 - s - 1)).mapIso
          (eqToIso (pairUp_obj_eq w hN hi hn hn₂ X)))).symm), hι⟩
  · exact ⟨_, fun hm => absurd hm.down hn₂, hY, generates_of_le hN (not_lt.1 hn₂) i _⟩

end KernelCalculus.KhovanovStudies.KernelModels

end
