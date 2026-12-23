/-
The moves and the resolutions of the layers at models, with short kernel checks.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.TransformShiftTwist
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.RowObjects
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.TurnBack

/-!
# The moves and the resolutions of the layers at models

Exchanges of heights and zigzags are isomorphisms at models, the values of models without strands
are lines, the resolutions of a crossing keep models, and every layer keeps the objects whose
components are bounded coherent.

## Main results

* `KernelCalculus.KhovanovStudies.KernelModels.layerFunctors_hasMoves`
* `KernelCalculus.KhovanovStudies.KernelModels.exists_span_rowValue`
* `KernelCalculus.KhovanovStudies.KernelModels.isModel_still`,
  `KernelCalculus.KhovanovStudies.KernelModels.isModel_turn`
* `KernelCalculus.KhovanovStudies.KernelModels.good_layerStep`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry KernelCalculus.AlgebraicGeometry GradedRingDiagram
  Diagram

open CautisKamnitzer KernelCalculus.CautisKamnitzer

open ZeroObject

namespace KernelCalculus.KhovanovStudies.KernelModels

open KernelCalculus

variable (w : Fin 2 → ℤ) {N : ℕ}

section Objects

attribute [local instance] wordOrder

/-- Equal kernels have equal transforms at objects. -/
theorem kernelTransform_obj_congr {a b : ℕ} {ha : a ≤ N} {hb : b ≤ N}
    {K K' : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules}
    (h : K = K') (X : DerivedCategory (chartDiagram ha 2 w).Modules) :
    (kernelTransform w K).obj X = (kernelTransform w K').obj X := by
  rw [h]

theorem eq_single_of_eq {P : Type} [Preorder P] {Z X : GradedRingDiagram P} (h : Z = X)
    {M : Z.Modules} {M' : X.Modules} (hM : HEq M M') {K : DerivedCategory X.Modules}
    (hK : HEq K ((DerivedCategory.singleFunctor Z.Modules 0).obj M)) :
    K = (DerivedCategory.singleFunctor X.Modules 0).obj M' := by
  subst h
  obtain rfl := eq_of_heq hM
  exact eq_of_heq hK

theorem resolutionKernel_still_heq {a : ℕ} (ha₂ : a + 2 ≤ N) (i : Fin (a + 1)) :
    HEq (resolutionKernel w ha₂ false false i) ((DerivedCategory.singleFunctor
      (crossingProduct ha₂ 2 w).Modules 0).obj (diagonalSheaf ha₂ 2 w)) :=
  HEq.rfl

theorem resolutionKernel_still {a : ℕ} (ha₂ : a + 2 ≤ N) (i : Fin (a + 1)) :
    resolutionKernel w ha₂ false false i = (DerivedCategory.singleFunctor
      ((chartDiagram ha₂ 2 w).prod (chartDiagram ha₂ 2 w)).Modules 0).obj
        (diagonalSheaf ha₂ 2 w) :=
  eq_single_of_eq (Z := crossingProduct ha₂ 2 w)
    (X := (chartDiagram ha₂ 2 w).prod (chartDiagram ha₂ 2 w)) rfl
    (M' := diagonalSheaf ha₂ 2 w) HEq.rfl (resolutionKernel_still_heq w ha₂ i)

/-- **The diagonal fixes bounded coherent objects.** -/
theorem nonempty_stillTransform_obj {n : ℕ} (hn : n ≤ N)
    {X : DerivedCategory (chartDiagram hn 2 w).Modules} (hX : isBoundedCoherent _ X) :
    Nonempty ((kernelTransform w ((DerivedCategory.singleFunctor _ 0).obj
      (diagonalSheaf hn 2 w))).obj X ≅ X) :=
  ⟨(fourierMukaiDiagonalSheafIso hn 2 w).app ⟨X, hX⟩⟩

/-- **The vertical resolution fixes bounded coherent objects.** -/
theorem nonempty_resolutionTransform_still {n : ℕ} (hn : n + 2 ≤ N) (i : Fin (n + 1))
    {X : DerivedCategory (chartDiagram hn 2 w).Modules} (hX : isBoundedCoherent _ X) :
    Nonempty ((kernelTransform w (resolutionKernel w hn false false i)).obj X ≅ X) :=
  (nonempty_stillTransform_obj w hn hX).map fun e =>
    eqToIso (kernelTransform_obj_congr w (resolutionKernel_still w hn i) X) ≪≫ e

/-- **At height one a resolution is shifted and twisted, at every object.** -/
theorem nonempty_resolutionTransform_height {n : ℕ} (hn : n + 2 ≤ N) (t : Bool) (i : Fin (n + 1))
    (X : DerivedCategory (chartDiagram hn 2 w).Modules) :
    Nonempty ((kernelTransform w (resolutionKernel w hn t true i)).obj X ≅
      ((chartDiagram hn 2 w).shiftTwist 1 (-1)).obj
        ((kernelTransform w (resolutionKernel w hn t false i)).obj X)) :=
  ⟨eqToIso (kernelTransform_obj_congr w (resolutionKernel_height w hn t i) X) ≪≫
    fourierMukaiShiftTwistAppIso _ _ _ 1 (-1) X⟩

/-- **The turn back is a cup and a cap, shifted and twisted, at every object.** -/
theorem nonempty_turnTransform_obj {n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N) (i : Fin (n + 1))
    {s t u : ℤ} (h : u + 1 = t) (X : DerivedCategory (chartDiagram hn₂ 2 w).Modules) :
    Nonempty ((kernelTransform w ((shiftTwist _ s t).obj
        (inDegreeZero hn₂ 2 w (capComponentSheaf hn₂ 2 w i)))).obj X ≅
      ((chartDiagram hn₂ 2 w).shiftTwist s u).obj
        ((capTransform w hn hn₂ i).obj ((cupTransform w hn₂ hn i).obj X))) := by
  obtain ⟨e⟩ := nonempty_turnTransform_iso w hn hn₂ i (s := s) h
  exact ⟨e.app X ≪≫ fourierMukaiShiftTwistAppIso _ _ _ s u _⟩

/-- **The kernels of the resolutions are bounded coherent.** -/
theorem isBoundedCoherent_resolutionKernel {a : ℕ} (ha₂ : a + 2 ≤ N) (t e : Bool)
    (i : Fin (a + 1)) : isBoundedCoherent _ (resolutionKernel w ha₂ t e i) := by
  have ha : a ≤ N := by omega
  have h₀ : isBoundedCoherent _ (resolutionKernel w ha₂ t false i) := by
    cases t
    · exact resolutionKernel_still w ha₂ i ▸
        isBoundedCoherent_singleFunctor (isCoherent_diagonalSheaf ha₂ 2 w) 0
    · obtain ⟨q⟩ := nonempty_capObject_conv_cupObject ha₂ ha 2 w i
      obtain ⟨k⟩ := nonempty_kernelComp_shiftTwist_iso w (s := 0) (m := 0) (t := 1)
        (capKernelIso w ha₂ ha i) (cupKernelIso w ha₂ ha i) q (k := -(i.val : ℤ) + 0) rfl (by omega)
      exact (isBoundedCoherent _).prop_of_iso (k ≪≫ (GradedRingDiagram.derivedTwist _ 1).mapIso
          ((shiftFunctorZero _ ℤ).app _))
        (isBoundedCoherent_convolution ha 2 w (isPolynomialLocalization_chartDiagram ha₂ 2 w)
          (isPolynomialLocalization_chartDiagram ha₂ 2 w)
          (isBoundedCoherent_derivedTwist
            (isBoundedCoherent_shift (isBoundedCoherent_capKernel w ha ha₂ i) 0) 0)
          (isBoundedCoherent_cupKernel w ha₂ ha i))
  cases e
  · exact h₀
  · exact isBoundedCoherent_derivedTwist (isBoundedCoherent_shift h₀ 1) (-1)

end Objects

/-- A resolved layer at an object of a row that fits. -/
theorem crossing_obj_eq {m i : ℕ} (t e : Bool) (hi : i ≤ m) (hn : m + 2 < N)
    (X : RowCategory w N (m + 2)) :
    (layerStepFunctor w N (.inr ((t, e), i)) (m + 2)).obj X ⟨hn⟩ =
      (kernelTransform w (ha := hn.le) (hb := hn.le)
        (resolutionKernel w hn.le t e ⟨i, Nat.lt_succ_of_le hi⟩)).obj (X ⟨hn⟩) :=
  rowTransform_obj_eq w (m := m + 2) (layerKernel w N (.inr ((t, e), i)) (m + 2)) hn hn
    (layerKernel_resolution w t e hi hn.le) X

variable (hN : 0 < N)

/-- **Exchanges of heights and zigzags at models.** -/
theorem layerFunctors_hasMoves : (layerFunctors w hN).flat.HasMoves (pointBase w hN) where
  upUp {n i j X} _ hij hj := by
    by_cases hn : n + 2 + 2 < N
    · have hn₀ : n < N := by omega
      have hn₂ : n + 2 < N := by omega
      obtain ⟨e⟩ := nonempty_capTransform_capTransform w hn₀.le hn₂.le hn.le
        ⟨i, by omega⟩ ⟨j, by omega⟩ hij (X ⟨hn₀⟩)
      exact ⟨rowIso w hn (eqToIso (pairUp_obj_eq w hN (by omega) hn₂ hn _) ≪≫
        (capTransform w hn₂.le hn.le _).mapIso
          (eqToIso (pairUp_obj_eq w hN (by omega) hn₀ hn₂ X)) ≪≫ e ≪≫
        ((capTransform w hn₂.le hn.le ⟨i, by omega⟩).mapIso
          (eqToIso (pairUp_obj_eq w hN hj hn₀ hn₂ X))).symm ≪≫
        (eqToIso (pairUp_obj_eq w hN (by omega) hn₂ hn _)).symm)⟩
    · exact isDegenerate_rowCategory w (not_lt.1 hn) _ _
  downUpLeft {m i j X} _ hij hj hdeg := by
    have hn : m + 2 + 2 < N := not_le.1 fun h => hdeg (isDegenerate_rowCategory w h)
    have hn₀ : m < N := by omega
    have hn₂ : m + 2 < N := by omega
    obtain ⟨e⟩ := nonempty_cupTransform_capTransform_left w hn₀.le hn₂.le hn.le
      ⟨i, by omega⟩ ⟨j, by omega⟩ hij (X ⟨hn₂⟩)
    exact ⟨rowIso w hn₂ (eqToIso (pairDown_obj_eq w hN (by omega) hn hn₂ _) ≪≫
      (cupTransform w hn.le hn₂.le _).mapIso
        (eqToIso (pairUp_obj_eq w hN (by omega) hn₂ hn X)) ≪≫ e ≪≫
      ((capTransform w hn₀.le hn₂.le _).mapIso
        (eqToIso (pairDown_obj_eq w hN (by omega) hn₂ hn₀ X))).symm ≪≫
      (eqToIso (pairUp_obj_eq w hN hj hn₀ hn₂ _)).symm)⟩
  downUpRight {m i j X} _ hji hi hdeg := by
    have hn : m + 2 + 2 < N := not_le.1 fun h => hdeg (isDegenerate_rowCategory w h)
    have hn₀ : m < N := by omega
    have hn₂ : m + 2 < N := by omega
    obtain ⟨e⟩ := nonempty_cupTransform_capTransform_right w hn₀.le hn₂.le hn.le
      ⟨i, by omega⟩ ⟨j, by omega⟩ hji (X ⟨hn₂⟩)
    exact ⟨rowIso w hn₂ (eqToIso (pairDown_obj_eq w hN (by omega) hn hn₂ _) ≪≫
      (cupTransform w hn.le hn₂.le _).mapIso
        (eqToIso (pairUp_obj_eq w hN (by omega) hn₂ hn X)) ≪≫ e ≪≫
      ((capTransform w hn₀.le hn₂.le _).mapIso
        (eqToIso (pairDown_obj_eq w hN hi hn₂ hn₀ X))).symm ≪≫
      (eqToIso (pairUp_obj_eq w hN (by omega) hn₀ hn₂ _)).symm)⟩
  zigzag {n j X} hX hj hdeg := by
    have hn₂ : n + 2 < N := not_le.1 fun h => hdeg (isDegenerate_rowCategory w h)
    have hn : n < N := by omega
    obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := nonempty_cupTransform_capTransform_zigzag w hn.le hn₂.le
      (j := j) (by omega) (X ⟨hn⟩) (isBoundedCoherent_of_isModel w hN hX hn)
    exact ⟨⟨rowIso w hn (eqToIso (pairDown_obj_eq w hN (by omega) hn₂ hn _) ≪≫
        (cupTransform w hn₂.le hn.le _).mapIso
          (eqToIso (pairUp_obj_eq w hN (by omega) hn hn₂ X)) ≪≫ e₁)⟩,
      ⟨rowIso w hn (eqToIso (pairDown_obj_eq w hN (by omega) hn₂ hn _) ≪≫
        (cupTransform w hn₂.le hn.le _).mapIso
          (eqToIso (pairUp_obj_eq w hN (by omega) hn hn₂ X)) ≪≫ e₂)⟩⟩

/-- **The values of models without strands are lines.** -/
theorem exists_span_rowValue (X : RowCategory w N 0)
    (hX : (layerFunctors w hN).IsModel (pointBase w hN) 0 X) :
    ∃ g : ((layerFunctors w hN).value 0).obj X, Submodule.span ℂ {g} = ⊤ := by
  cases hX with
  | base hX hY =>
    obtain ⟨s, t, ⟨e⟩⟩ := hX
    obtain ⟨f⟩ := hY
    obtain ⟨g, hg⟩ := exists_span_totalValue_unit w (N := N) s t
    show ∃ g : (totalValue w N).obj (X ⟨hN⟩), Submodule.span ℂ {g} = ⊤
    let u := ((totalValue w N).mapIso
      ((Pi.eval (rowModules w N 0) ⟨hN⟩).mapIso f ≪≫ e)).symm.toLinearEquiv
    refine ⟨u g, top_unique fun v _ => ?_⟩
    obtain ⟨x, rfl⟩ := u.surjective v
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1
      (hg ▸ Submodule.mem_top : x ∈ Submodule.span ℂ {g})
    exact Submodule.mem_span_singleton.2 ⟨c, (map_smul u c g).symm⟩

/-- A resolution at height one of a crossing gives models where that at height zero does. -/
theorem isModel_resolution_height {m i : ℕ} {t : Bool} {X : RowCategory w N (m + 2)} (hi : i ≤ m)
    (hn : m + 2 < N) (h : (layerFunctors w hN).IsModel (pointBase w hN) (m + 2)
      ((layerStepFunctor w N (.inr ((t, false), i)) (m + 2)).obj X)) :
    (layerFunctors w hN).IsModel (pointBase w hN) (m + 2)
      ((layerStepFunctor w N (.inr ((t, true), i)) (m + 2)).obj X) := by
  obtain ⟨g⟩ := nonempty_resolutionTransform_height w hn.le t ⟨i, Nat.lt_succ_of_le hi⟩ (X ⟨hn⟩)
  refine (isModel_shiftTwist w hN 1 (-1) h).of_iso (rowIso w hn ?_)
  exact eqToIso (crossing_obj_eq w t true hi hn X) ≪≫ g ≪≫
    (GradedRingDiagram.shiftTwist _ 1 (-1)).mapIso
      (eqToIso (crossing_obj_eq w t false hi hn X)).symm ≪≫
    eqToIso (rowShiftTwist_obj_apply w 1 (-1) hn _).symm

/-- **The vertical resolution keeps models.** -/
theorem isModel_still {n i : ℕ} {e : Bool} {X : RowCategory w N n} (hi : i + 2 ≤ n)
    (hX : (layerFunctors w hN).IsModel (pointBase w hN) n X) :
    (layerFunctors w hN).IsModel (pointBase w hN) n
      ((layerStepFunctor w N (.inr ((false, e), i)) n).obj X) := by
  by_cases hn : n < N
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h₀ : (layerFunctors w hN).IsModel (pointBase w hN) (m + 2)
        ((layerStepFunctor w N (.inr ((false, false), i)) (m + 2)).obj X) := by
      obtain ⟨f⟩ := nonempty_resolutionTransform_still w hn.le ⟨i, Nat.lt_succ_of_le
        (Nat.le_of_add_le_add_right hi)⟩ (isBoundedCoherent_of_isModel w hN hX hn)
      exact hX.of_iso (rowIso w hn
        (eqToIso (crossing_obj_eq w false false (Nat.le_of_add_le_add_right hi) hn X) ≪≫ f))
    cases e
    · exact h₀
    · exact isModel_resolution_height w hN (Nat.le_of_add_le_add_right hi) hn h₀
  · obtain ⟨f⟩ := isDegenerate_rowCategory w (not_lt.1 hn)
      ((layerStepFunctor w N (.inr ((false, e), i)) n).obj X) X
    exact hX.of_iso f

/-- **The turn back keeps models whose joined pair leaves models.** -/
theorem isModel_turn {m i : ℕ} {e : Bool} {X : RowCategory w N (m + 2)} (hi : i ≤ m)
    (hX : (layerFunctors w hN).IsModel (pointBase w hN) (m + 2) X)
    (hdown : (layerFunctors w hN).IsModel (pointBase w hN) m
      (((layerFunctors w hN).flat.pairDown i m).obj X)) :
    (layerFunctors w hN).IsModel (pointBase w hN) (m + 2)
      ((layerStepFunctor w N (.inr ((true, e), i)) (m + 2)).obj X) := by
  by_cases hn : m + 2 < N
  · have hm : m < N := by omega
    have h₀ : (layerFunctors w hN).IsModel (pointBase w hN) (m + 2)
        ((layerStepFunctor w N (.inr ((true, false), i)) (m + 2)).obj X) := by
      let _ := wordOrder (m + 2)
      let u : resolutionKernel w hn.le true false ⟨i, Nat.lt_succ_of_le hi⟩ ≅
          (GradedRingDiagram.shiftTwist _ 0 1).obj
            (inDegreeZero hn.le 2 w (capComponentSheaf hn.le 2 w ⟨i, Nat.lt_succ_of_le hi⟩)) :=
        (GradedRingDiagram.derivedTwist _ 1).mapIso ((shiftFunctorZero _ ℤ).app _).symm
      obtain ⟨f⟩ := nonempty_turnTransform_obj w hm.le hn.le ⟨i, Nat.lt_succ_of_le hi⟩ (s := 0)
        (t := 1) (u := 0) rfl (X ⟨hn⟩)
      refine (FlatWord.FlatFunctors.IsModel.pairUp hdown hi ⟨rowIso w hn ?_⟩)
      exact eqToIso (crossing_obj_eq w true false hi hn X) ≪≫
        ((fourierMukai _ _).mapIso u).app _ ≪≫ f ≪≫
        (shiftTwistZeroIso _).app _ ≪≫
        (capTransform w hm.le hn.le _).mapIso
          (eqToIso (pairDown_obj_eq w hN hi hn hm X)).symm ≪≫
        (eqToIso (pairUp_obj_eq w hN hi hm hn _)).symm
    cases e
    · exact h₀
    · exact isModel_resolution_height w hN hi hn h₀
  · obtain ⟨f⟩ := isDegenerate_rowCategory w (not_lt.1 hn)
      ((layerStepFunctor w N (.inr ((true, e), i)) (m + 2)).obj X) X
    exact hX.of_iso f

/-- The kernels of the layers are bounded coherent. -/
theorem isBoundedCoherent_layerKernel (s : LayerStep) (n : ℕ) (hn : n ≤ N)
    (hm : afterLayer s n ≤ N) : isBoundedCoherent _ (layerKernel w N s n hn hm) := by
  have hdite : ∀ {P : Type} [Preorder P] {D : GradedRingDiagram P} {p : Prop} [Decidable p]
      (K : p → DerivedCategory D.Modules), (∀ h, isBoundedCoherent D (K h)) →
        isBoundedCoherent D (if h : p then K h else 0) := fun {P _ D p _} K hK => by
    split
    · exact hK _
    · exact ObjectProperty.prop_zero _
  rcases s with ⟨_ | _, i⟩ | ⟨⟨t, e⟩, i⟩
  · exact hdite _ fun _ => isBoundedCoherent_capKernel w _ _ _
  · rcases n with _ | _ | n
    · exact ObjectProperty.prop_zero _
    · exact ObjectProperty.prop_zero _
    · exact hdite _ fun _ => isBoundedCoherent_cupKernel w _ _ _
  · rcases n with _ | _ | n
    · exact ObjectProperty.prop_zero _
    · exact ObjectProperty.prop_zero _
    · exact hdite _ fun _ => isBoundedCoherent_resolutionKernel w _ _ _ _

/-- **The layers keep objects with bounded coherent components.** -/
theorem good_layerStep (s : LayerStep) (n : ℕ) (Y : RowCategory w N n)
    (hY : ∀ h : PLift (n < N), isBoundedCoherent _ (Y h)) (h' : PLift (afterLayer s n < N)) :
    isBoundedCoherent _ ((layerStepFunctor w N s n).obj Y h') := by
  by_cases hn : n < N
  · let _ := wordOrder n
    have e : (layerStepFunctor w N s n).obj Y ⟨h'.down⟩ =
        (kernelTransform w (ha := hn.le) (hb := h'.down.le)
          (layerKernel w N s n hn.le h'.down.le)).obj (Y ⟨hn⟩) :=
      rows_obj_eq_of_eq w (S := layerStepFunctor w N s n)
        (S' := rowTransform w N n (afterLayer s n) (layerKernel w N s n)) rfl rfl Y
        (rowTransform_obj_eq w (layerKernel w N s n) hn h'.down rfl Y)
    exact (isBoundedCoherent _).prop_of_iso (eqToIso e).symm
      (isBoundedCoherent_fourierMukai hn.le 2 w
        (isPolynomialLocalization_chartDiagram h'.down.le 2 w)
        (isBoundedCoherent_layerKernel w s n hn.le h'.down.le) (hY ⟨hn⟩))
  · show isBoundedCoherent _ ((guardedFunctor (n < N) fun h =>
      rowEval w N n h ⋙ kernelTransform w (layerKernel w N s n h.le h'.down.le)).obj Y)
    unfold guardedFunctor
    rw [dif_neg hn]
    exact ObjectProperty.prop_zero _

end KernelCalculus.KhovanovStudies.KernelModels

end
