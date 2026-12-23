import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.PointwisePerfect
import Canon.Lemmas.FurtherTheory.IntegralKernel.TwoPoints
import Canon.Lemmas.InfinityCat.NerveToHomotopy
import Canon.Models.FurtherTheory.SimplicialModules.PerfectModules

/-!
# A perfect complex on two points

On the constant prestack with two values there is a sheaf that is the structure sheaf at one value
and zero at the other.  At each simplicial point its value is a retract of the algebra, so it is
dualisable, that is, a perfect complex.

## Main results

* `FurtherTheorems.PerfectStacks.exists_isDualisable_twoPoints`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.SimplicialModuleTuple
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k]

/-- The zero map between the free modules on two sets. -/
def zeroMap (σ τ : Type u) (A : CommAlgCat.{u} k) :
    (freeModuleTuples fun _ : Fin 1 => σ).obj A ⟶ (freeModuleTuples fun _ : Fin 1 => τ).obj A where
  algHom := 𝟙 _
  indexHom := 𝟙 _
  maps _ :=
    { toFun := fun _ => 0
      mem' := fun _ => zero_mem _
      congr' := fun _ => rfl
      map_add' := fun _ _ _ _ _ _ _ => (add_zero _).symm
      map_smul' := fun _ _ _ _ _ => by rw [smul_zero, smul_zero]
      d_apply' := fun _ => by simp }

/-- The zero map between the free modules on two sets over a simplicial algebra. -/
def zeroTuples (σ τ : Type u) (B : SimplicialObject (CommAlgCat.{u} k)) :
    freeObj σ B ⟶ freeObj τ B :=
  let f : (freeTuples fun _ : Fin 1 => σ).obj B ⟶ (freeTuples fun _ : Fin 1 => τ).obj B :=
    ObjectProperty.homMk
      { app := fun m => zeroMap σ τ (B.obj m)
        naturality := fun m l f => by
          refine ModuleTuple.Hom.ext (DegreeZero.hom_ext rfl) rfl fun j x => ?_
          change (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) •
              (0 : (freeModule (B.obj l) τ).toDGModule.carrier) =
            (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • coefficientMap (B.map f) τ 0
          simp only [smul_zero, map_zero] }
  ⟨f, by
    have := IsHomLift.map (base k) f
    exact this⟩

/-- The free module on the empty set is a retract of the algebra. -/
def retractFreeObj (B : SimplicialObject (CommAlgCat.{u} k)) :
    Retract (freeObj PEmpty.{u + 1} B) (freeObj PUnit.{u + 1} B) where
  i := zeroTuples _ _ B
  r := zeroTuples _ _ B
  retract := by
    refine Subtype.ext (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun m => ?_)))
    refine ModuleTuple.Hom.ext (DegreeZero.hom_ext rfl) rfl fun j x => ?_
    exact (subsingleton_freeModule (B.obj m) PEmpty.{u + 1}).elim _ _

/-- The modules in the fibre of the family over a simplicial algebra and one position. -/
def toModules {v : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌}
    {B : SimplicialObject (CommAlgCat.{u} k)} (hv : v = nerveEquiv.symm B) :
    (fibre (simplicialModuleFamilyProj k) (fibreVertex B) : SSet.{u + 1}) ⟶
      (underlying (familyFibreProj (simplicialModuleFamilyProj k) v) : SSet.{u + 1}) :=
  Subcomplex.lift (Subcomplex.lift (fibre _ _).ι (range_le_fibre _ _ _ (by
      subst hv
      rw [← Category.assoc, fibre_ι_comp, const_comp]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl))))
    (range_le_fibre _ _ _ (by
      rw [Subcomplex.lift_ι_assoc, ← Category.assoc, fibre_ι_comp, const_comp]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)))

/-- A retract of a dualisable module over a simplicial algebra is dualisable. -/
theorem isDualisable_of_retract
    {v : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌}
    {x b : (underlying (familyFibreProj (simplicialModuleFamilyProj k) v) : SSet.{u + 1}) _⦋0⦌}
    (r : Retract (hoObj x) (hoObj b))
    (hb : IsDualisable (familyFibreProj (simplicialModuleFamilyProj k) v) b) :
    IsDualisable (familyFibreProj (simplicialModuleFamilyProj k) v) x := by
  obtain ⟨B, rfl⟩ := nerveEquiv.symm.surjective v
  have h := FurtherTheory.SimplicialModules.isDualisable_algebraModules_iff_forall_mem B (x := b)
  exact (FurtherTheory.SimplicialModules.isDualisable_algebraModules_iff_forall_mem B).2
    fun Q h₁ h₂ h₃ h₄ => h₄ r (h.1 hb Q h₁ h₂ h₃ h₄)

variable {Y : Prestack k}

/-- The value of a sheaf that is given by a section of the family of modules. -/
theorem eval_of_uncurry_eq {h : (Δ[0] : SSet.{u + 1}) ⟶ Prestack.QCTensor Y}
    {s : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) ⟶ simplicialModuleFamily k}
    (hs : MonoidalClosed.uncurry (h ≫ (Prestack.QCTensor Y).ι ≫ fst _ _) = fst _ _ ≫ s)
    (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌) :
    (coCartesianSectionsEval (simplicialModuleFamilyProj k)
      (Prestack.simplicialPointsOf.algebra Y ▷ NFin.{u + 1}) y).app _ (SSet.yonedaEquiv h) =
        s.app _ y := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      ((comp_lift_const_assoc y h _).trans (congrArg (_ ≫ ·)
        (MonoidalClosed.uncurry_natural_left _ _).symm))).trans ?_)
  refine (congrArg (fun m => SSet.yonedaEquiv (lift (SSet.const y) (𝟙 _) ≫ m)) hs).trans ?_
  refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (lift_fst _ _)))).trans ?_
  rw [SSet.const_comp]
  exact SSet.yonedaEquiv_const _

/-- At every point the value of the zero sheaf is a retract of that of the structure sheaf. -/
theorem nonempty_retract_qcValue (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (Retract
      (hoObj ((DerivedGeometry.FurtherTheory.qcValue Y y).app _ (freeSheaf PEmpty.{u + 1} Y)))
      (hoObj ((DerivedGeometry.FurtherTheory.qcValue Y y).app _ (freeSheaf PUnit.{u + 1} Y)))) := by
  let B := nerveEquiv ((Prestack.simplicialPointsOf.algebra Y).app _ y)
  have hy : (Prestack.simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm B :=
    (nerveEquiv.symm_apply_apply _).symm
  have e : ∀ σ : Type u, (toModules hy).app _ ((fibreUnit B).app _ (freeVertex σ B)) =
      (DerivedGeometry.FurtherTheory.qcValue Y y).app _ (freeSheaf σ Y) := fun σ => by
    rw [← evalFibre_freeSheaf y hy σ]
    exact DerivedGeometry.FurtherTheory.eq_qcValue Y y _ _ rfl
  rw [← e, ← e]
  exact ⟨((retractFreeObj B).map nerveToHo).map
    (mapHomotopyCategory ((truncation 2).map (fibreUnit B ≫ toModules hy)))⟩

/-- The structure sheaf has dualisable values. -/
theorem isDualisable_qcValue_punit (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌) :
    IsDualisable (familyFibreProj (simplicialModuleFamilyProj k)
      ((Prestack.simplicialPointsOf.algebra Y).app _ y))
        ((DerivedGeometry.FurtherTheory.qcValue Y y).app _ (freeSheaf PUnit.{u + 1} Y)) :=
  (DerivedGeometry.FurtherTheory.isDualisable_iff_forall_isDualisable_qcValue Y _).1
    (Operators.isDualisable_of_isUnitObject
      (C := Prestack.qcMonoidal (isCoCartesianFamily_simplicialModuleFamilyProj k) Y)
      (IsUnitVertex.isUnitObject
        (Prestack.isSymmetricMonoidal_qcProj (isCoCartesianFamily_simplicialModuleFamilyProj k) Y)
        (isUnitVertex_freeSheaves Y))) y

open FurtherTheory.IntegralKernel in
/-- **A perfect complex on two points**: a dualisable sheaf on the constant prestack with two values
that is a unit at one and no unit at the other. -/
theorem exists_isDualisable_twoPoints (k : Type u) [CommRing k] [Nontrivial k] :
    ∃ M : (Prestack.QC (twoPoints k) : SSet.{u + 1}) _⦋0⦌,
      IsDualisable (Prestack.qcProj (twoPoints k)) M ∧
        IsUnitVertex (Prestack.qcProj (Prestack.point k))
          ((Prestack.qcPullback (atPoint k true)).app _ M.1) ∧
        ¬ IsUnitVertex (Prestack.qcProj (Prestack.point k))
          ((Prestack.qcPullback (atPoint k false)).app _ M.1) := by
  let σ : Bool → Type u := fun b => if b then PUnit.{u + 1} else PEmpty.{u + 1}
  let h := (exists_glued_sheaf (k := k) σ).choose
  let M : (Prestack.QC (twoPoints k) : SSet.{u + 1}) _⦋0⦌ := ⟨SSet.yonedaEquiv h,
    (vertex_mem_fibre_iff _ _ _).2 ((SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (exists_glued_sheaf σ).choose_spec.2).trans
        (SSet.yonedaEquiv_const _)))⟩
  have key : ∀ b, (Prestack.qcPullback (atPoint k b)).app _ M.1 =
      (freeSheaf (σ b) (Prestack.point k)).1 := fun b =>
    (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (glued_atPoint σ b))
  refine ⟨M, (DerivedGeometry.FurtherTheory.isDualisable_iff_forall_isDualisable_qcValue _ _).2
    fun y => ?_, ?_, ?_⟩
  · have e : (DerivedGeometry.FurtherTheory.qcValue _ y).app _ M =
        (DerivedGeometry.FurtherTheory.qcValue _ y).app _
          (freeSheaf (σ (bitOf y.1.1.2)) (twoPoints k)) := by
      refine (DerivedGeometry.FurtherTheory.eq_qcValue _ y _ _ ?_).symm
      refine Eq.trans ?_ (eval_of_uncurry_eq (exists_glued_sheaf σ).choose_spec.1 y).symm
      exact eval_of_uncurry_eq (exists_freeSheaves (fun _ : Fin 1 => σ (bitOf y.1.1.2))
        (twoPoints k)).choose_spec.1 y
    rw [e]
    match bitOf y.1.1.2 with
    | true => exact isDualisable_qcValue_punit y
    | false =>
      exact isDualisable_of_retract (nonempty_retract_qcValue y).some (isDualisable_qcValue_punit y)
  · rw [key true]
    exact isUnitVertex_freeSheaves _
  · rw [key false]
    exact not_isUnitVertex_zero_point

end FurtherTheorems.PerfectStacks
