import Canon.Lemmas.MainEquivalence.Commutators.Proofs.SheafOperations
import Canon.Lemmas.SatakeTheory.Existence.Eigen.Generators

/-!
# Sheaves as a monoidal functor to the objects over one label

Let the objects over colours with labels be read as tuples of sheaves.  The colours of two sheaves
at one label give two steps, whose convolution is the colour of the tensor product.  This is natural
and associative, because maps to the colour of a sheaf are determined by their readings.

## Main definitions and results

* `SatakeTheory.MainEquivalence.StepSheaves`: two steps with the colours of two sheaves, with their
  convolution `StepSheaves.mul` and its reading `StepSheaves.ofHom_comp_mul`.
* `SatakeTheory.MainEquivalence.sheafFunctor`: the monoidal functor.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor FactorisationOperad
open CategoryTheory.Functor (BaseChange)
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.UnitAssociative (steps stepsMap joinFirst joinLast surjective_joinFirst
  surjective_joinLast)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} (R : SheafReading hm X W P O)

/-- Objects over steps, with their common label. -/
abbrev ofSteps {n : ℕ} {Z : 𝒴} (hZ : P.obj Z = steps n) :
    BaseChange (CommonLabels.forget (Fin (0 + 1))) P :=
  ⟨⟨steps n, fun _ _ _ => trivial, fun _ _ => 0⟩, Z, hZ⟩

/-- Arrows to objects over steps keep the label. -/
abbrev homOfSteps {x y : BaseChange (CommonLabels.forget (Fin (0 + 1))) P}
    (g : x.base.colours ⟶ y.base.colours) (f : x.total ⟶ y.total) (hf : P.IsHomLift g f) : x ⟶ y :=
  ⟨⟨g, fun _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _⟩, f, hf⟩

variable {m : ℕ} {x : BaseChange (CommonLabels.forget (Fin (m + 1))) P}
  {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} m))}

theorem SheafOp.positions_ofHom (f : x ⟶ (R.point m).obj A) : (SheafOp.ofHom R f).positions =
    eqToHom (Functor.congr_obj (R.read_comp m) x) ≫ FactorisationOperad.toFinPtd.map f.base.1 :=
  (R.selection_read f (c := (sheafReadings R m).obj _) (R.read_point A) rfl).trans
    (congrArg (_ ≫ ·) (Category.comp_id _))

theorem SheafOp.isUniversalArrow_ofHom {f : x ⟶ (R.point m).obj A}
    (hf : P.IsStronglyCocartesian f.base.1 f.total) :
    Operators.IsUniversalArrow (O m) (SheafOp.ofHom R f) :=
  (R.isUniversalArrow_read f hf).comp (isUniversalArrow_of_isIso (eqToHom (R.read_point A)))

/-- Two steps with the colours of two sheaves. -/
structure StepSheaves (V V' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} 0))) where
  /-- The steps. -/
  tuple : 𝒴
  /-- The first step. -/
  fst : tuple ⟶ (R.colour 0).obj V
  /-- The last step. -/
  snd : tuple ⟶ (R.colour 0).obj V'
  isStronglyCocartesian_fst : P.IsStronglyCocartesian (firstSteps 1) fst
  isStronglyCocartesian_snd : P.IsStronglyCocartesian (lastSteps 1) snd

/-- Two sheaves give two steps. -/
theorem nonempty_stepSheaves (hP : HasStepTuples P)
    (V V' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} 0))) :
    Nonempty (StepSheaves R V V') := by
  obtain ⟨Z, a, b, ha, hb⟩ :=
    hP.exists_pair ((R.point 0).obj V).obj_total ((R.point 0).obj V').obj_total
  exact ⟨⟨Z, a, b, ha, hb⟩⟩

namespace StepSheaves

variable {R} {U U' V V' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} 0))}
  (E : StepSheaves R V V')

theorem obj_tuple : P.obj E.tuple = steps 2 :=
  have := E.isStronglyCocartesian_fst
  IsHomLift.domain_eq P (firstSteps 1) E.fst

/-- The two steps, with their common label. -/
abbrev labelled : BaseChange (CommonLabels.forget (Fin (0 + 1))) P := ofSteps E.obj_tuple

/-- The first step, with its label. -/
abbrev fstHom : E.labelled ⟶ (R.point 0).obj V :=
  homOfSteps (firstSteps 1) E.fst E.isStronglyCocartesian_fst.toIsHomLift

/-- The last step, with its label. -/
abbrev sndHom : E.labelled ⟶ (R.point 0).obj V' :=
  homOfSteps (lastSteps 1) E.snd E.isStronglyCocartesian_snd.toIsHomLift

theorem disjoint : Disjoint (SheafOp.ofHom R E.fstHom).positions
    (SheafOp.ofHom R E.sndHom).positions := by
  refine (congrArg₂ Disjoint (SheafOp.positions_ofHom R _) (SheafOp.positions_ofHom R _)).mpr ?_
  refine Disjoint.comp (fun (i : Fin 2) => ?_) _
  match i with
  | 0 => exact .inr rfl
  | 1 => exact .inl rfl

/-- There is one map over the convolution of two steps whose reading is the tensor product. -/
theorem existsUnique_mul : ∃! f : E.labelled ⟶ (R.point 0).obj (V ⊗ V'),
    f.base = ⟨convolveSteps 1, fun _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _⟩ ∧
      SheafOp.ofHom R f =
        (SheafOp.ofHom R E.fstHom).tensor (SheafOp.ofHom R E.sndHom) E.disjoint := by
  refine SheafOp.existsUnique_ofHom R _ ?_
  refine (OpTo.positions_tensor _).trans ((congrArg₂ Operators.union (SheafOp.positions_ofHom R _)
    (SheafOp.positions_ofHom R _)).trans ?_)
  refine (comp_union _ _ _).symm.trans (congrArg (_ ≫ ·) (funext fun (i : Fin 2) => ?_))
  match i with
  | 0 =>
    have h := (index_selectSteps.{u + 1} (Fin.castSuccEmb (n := 1)) (a := 0) (b := 0)).2 rfl
    exact congrArg (Option.or · (toFinPtd.map (lastSteps.{u + 1} 1) (0 : Fin 2))) h
  | 1 => exact (index_selectSteps.{u + 1} (Fin.succEmb 1) (a := 1) (b := 0)).2 rfl

/-- **The convolution of two sheaves**: the colour of their tensor product. -/
def mul : E.labelled ⟶ (R.point 0).obj (V ⊗ V') := E.existsUnique_mul.choose

theorem base_mul : E.mul.base.1 = convolveSteps 1 :=
  congrArg Subtype.val E.existsUnique_mul.choose_spec.1.1

variable {x : BaseChange (CommonLabels.forget (Fin (0 + 1))) P} (p : x ⟶ E.labelled)

theorem disjoint_comp : Disjoint (SheafOp.ofHom R (p ≫ E.fstHom)).positions
    (SheafOp.ofHom R (p ≫ E.sndHom)).positions := by
  rw [SheafOp.ofHom_comp, SheafOp.ofHom_comp]
  exact OpTo.disjoint_comp _ E.disjoint

/-- The reading of the convolution. -/
theorem ofHom_comp_mul : SheafOp.ofHom R (p ≫ E.mul) =
    (SheafOp.ofHom R (p ≫ E.fstHom)).tensor (SheafOp.ofHom R (p ≫ E.sndHom))
      (E.disjoint_comp p) := by
  refine (SheafOp.ofHom_comp R p E.mul).trans
    ((congrArg (OpTo.comp _) E.existsUnique_mul.choose_spec.1.2).trans ?_)
  exact (OpTo.comp_tensor _ E.disjoint).trans (OpTo.tensor_congr (SheafOp.ofHom_comp R _ _).symm
    (SheafOp.ofHom_comp R _ _).symm _)

theorem ofHom_mul : SheafOp.ofHom R E.mul =
    (SheafOp.ofHom R E.fstHom).tensor (SheafOp.ofHom R E.sndHom) E.disjoint :=
  E.existsUnique_mul.choose_spec.1.2

theorem isStronglyCocartesian_mul : P.IsStronglyCocartesian (convolveSteps 1) E.mul.total := by
  have h := SheafOp.isStronglyCocartesian_of_ofHom R (f := E.mul) (E.ofHom_mul ▸
    OpTo.isUniversalArrow_tensor _ (SheafOp.isUniversalArrow_ofHom R E.isStronglyCocartesian_fst)
      (SheafOp.isUniversalArrow_ofHom R E.isStronglyCocartesian_snd))
  exact (congrArg (P.IsStronglyCocartesian · E.mul.total) E.base_mul).mp h

/-- The convolution is natural. -/
theorem mul_natural (E' : StepSheaves R U U') (f : V ⟶ U) (g : V' ⟶ U') (h : E.tuple ⟶ E'.tuple)
    (hh : P.IsHomLift (𝟙 (steps 2)) h) (h₁ : h ≫ E'.fst = E.fst ≫ (R.colour 0).map f)
    (h₂ : h ≫ E'.snd = E.snd ≫ (R.colour 0).map g) :
    h ≫ E'.mul.total = E.mul.total ≫ (R.colour 0).map (f ⊗ₘ g) := by
  let p : E.labelled ⟶ E'.labelled := homOfSteps (𝟙 (steps 2)) h hh
  have e₁ : p ≫ E'.fstHom = E.fstHom ≫ (R.point 0).map f :=
    BaseChange.Hom.ext (Subtype.ext ((Category.id_comp _).trans (Category.comp_id _).symm)) h₁
  have e₂ : p ≫ E'.sndHom = E.sndHom ≫ (R.point 0).map g :=
    BaseChange.Hom.ext (Subtype.ext ((Category.id_comp _).trans (Category.comp_id _).symm)) h₂
  refine congrArg BaseChange.Hom.total (SheafOp.hom_ext R (f := p ≫ E'.mul)
    (g := E.mul ≫ (R.point 0).map (f ⊗ₘ g)) (Subtype.ext ?_) ?_)
  · exact (Category.id_comp _).trans ((E'.base_mul.trans E.base_mul.symm).trans
      (Category.comp_id _).symm)
  · refine (E'.ofHom_comp_mul p).trans (Eq.trans ?_ (SheafOp.ofHom_map R _ _).symm)
    refine Eq.trans ?_ (congrArg (OpTo.map · _) E.ofHom_mul).symm
    refine Eq.trans ?_ (OpTo.tensor_map E.disjoint f g).symm
    exact OpTo.tensor_congr ((congrArg (SheafOp.ofHom R) e₁).trans (SheafOp.ofHom_map R _ _))
      ((congrArg (SheafOp.ofHom R) e₂).trans (SheafOp.ofHom_map R _ _)) _

/-- The middle one of three steps. -/
theorem firstSteps_lastSteps : firstSteps.{u} 2 ≫ lastSteps 1 = lastSteps 2 ≫ firstSteps 1 := by
  have e : firstSteps.{u} 2 ≫ lastSteps 1 = singleStep 1 :=
    lastSteps_one ▸ selectSteps_singleStep _ 1
  have e' : lastSteps.{u} 2 ≫ firstSteps 1 = singleStep 1 :=
    firstSteps_one ▸ selectSteps_singleStep _ 0
  exact e.trans e'.symm

/-- The convolution is associative. -/
theorem mul_assoc (E₁ : StepSheaves R U V) (E₂ : StepSheaves R V V') (E₃ : StepSheaves R (U ⊗ V) V')
    (E₄ : StepSheaves R U (V ⊗ V')) {T : 𝒴} (a : T ⟶ E₁.tuple) (b : T ⟶ E₂.tuple) (l : T ⟶ E₃.tuple)
    (r : T ⟶ E₄.tuple) (ha : P.IsHomLift (firstSteps 2) a) (hb : P.IsHomLift (lastSteps 2) b)
    (hl : P.IsHomLift (stepsMap joinFirst surjective_joinFirst) l)
    (hr : P.IsHomLift (stepsMap joinLast surjective_joinLast) r) (hab : a ≫ E₁.snd = b ≫ E₂.fst)
    (l₁ : l ≫ E₃.fst = a ≫ E₁.mul.total) (l₂ : l ≫ E₃.snd = b ≫ E₂.snd)
    (r₁ : r ≫ E₄.fst = a ≫ E₁.fst) (r₂ : r ≫ E₄.snd = b ≫ E₂.mul.total) :
    l ≫ E₃.mul.total ≫ (R.colour 0).map (α_ U V V').hom = r ≫ E₄.mul.total := by
  have hT : P.obj T = steps 3 := IsHomLift.domain_eq P (firstSteps 2) a
  let a' : ofSteps hT ⟶ E₁.labelled := homOfSteps (firstSteps 2) a ha
  let b' : ofSteps hT ⟶ E₂.labelled := homOfSteps (lastSteps 2) b hb
  let l' : ofSteps hT ⟶ E₃.labelled := homOfSteps (stepsMap joinFirst surjective_joinFirst) l hl
  let r' : ofSteps hT ⟶ E₄.labelled := homOfSteps (stepsMap joinLast surjective_joinLast) r hr
  have e : a' ≫ E₁.sndHom = b' ≫ E₂.fstHom :=
    BaseChange.Hom.ext (Subtype.ext firstSteps_lastSteps) hab
  have e₁ : l' ≫ E₃.fstHom = a' ≫ E₁.mul := BaseChange.Hom.ext (Subtype.ext
    (joinFirst_firstSteps.trans (congrArg (firstSteps 2 ≫ ·) E₁.base_mul.symm))) l₁
  have e₂ : l' ≫ E₃.sndHom = b' ≫ E₂.sndHom :=
    BaseChange.Hom.ext (Subtype.ext joinFirst_lastSteps) l₂
  have e₃ : r' ≫ E₄.fstHom = a' ≫ E₁.fstHom :=
    BaseChange.Hom.ext (Subtype.ext joinLast_firstSteps) r₁
  have e₄ : r' ≫ E₄.sndHom = b' ≫ E₂.mul := BaseChange.Hom.ext (Subtype.ext
    (joinLast_lastSteps.trans (congrArg (lastSteps 2 ≫ ·) E₂.base_mul.symm))) r₂
  refine (Category.assoc _ _ _).symm.trans (congrArg BaseChange.Hom.total (SheafOp.hom_ext R
    (f := (l' ≫ E₃.mul) ≫ (R.point 0).map (α_ U V V').hom) (g := r' ≫ E₄.mul)
      (Subtype.ext ?_) ?_))
  · refine (Category.comp_id _).trans ((congrArg _ E₃.base_mul).trans
      (joinFirst_convolveSteps.trans (congrArg _ E₄.base_mul.symm)))
  · have h₁ := (congrArg (SheafOp.ofHom R) e₁).trans (E₁.ofHom_comp_mul a')
    have h₂ := congrArg (SheafOp.ofHom R) e₂
    have h₃ := congrArg (SheafOp.ofHom R) e₃
    have h₄ := (congrArg (SheafOp.ofHom R) e₄).trans ((E₂.ofHom_comp_mul b').trans
      (OpTo.tensor_congr (congrArg (SheafOp.ofHom R) e.symm) rfl _))
    refine (SheafOp.ofHom_map R _ _).trans ((congrArg (OpTo.map · _)
      ((E₃.ofHom_comp_mul l').trans (OpTo.tensor_congr h₁ h₂ _))).trans ?_)
    exact (OpTo.tensor_associator _ _ _ (h₃ ▸ h₄ ▸ E₄.disjoint_comp r')).trans
      ((E₄.ofHom_comp_mul r').trans (OpTo.tensor_congr h₃ h₄ _)).symm

end StepSheaves

variable (hP : HasStepTuples P)

/-- Two steps of two sheaves. -/
def stepSheaves (V V' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} 0))) : StepSheaves R V V' :=
  (nonempty_stepSheaves R hP V V').some

/-- **Sheaves form a monoidal functor** to the objects over one label. -/
def sheafFunctor : OneLabelFunctor (ColoursQCoh hm (spreadPrestack X W (Labels.{u} 0))) P where
  toFunctor := R.colour 0
  isHomLift_map := R.isHomLift_colour
  pair V V' := (stepSheaves R hP V V').tuple
  fst V V' := (stepSheaves R hP V V').fst
  snd V V' := (stepSheaves R hP V V').snd
  isStronglyCocartesian_fst V V' := (stepSheaves R hP V V').isStronglyCocartesian_fst
  isStronglyCocartesian_snd V V' := (stepSheaves R hP V V').isStronglyCocartesian_snd
  mul V V' := (stepSheaves R hP V V').mul.total
  isStronglyCocartesian_mul V V' := (stepSheaves R hP V V').isStronglyCocartesian_mul
  mul_natural f g h hh h₁ h₂ := StepSheaves.mul_natural _ _ f g h hh h₁ h₂
  mul_assoc a b l r ha hb hl hr hab l₁ l₂ r₁ r₂ :=
    StepSheaves.mul_assoc _ _ _ _ a b l r ha hb hl hr hab l₁ l₂ r₁ r₂

end SatakeTheory.MainEquivalence
