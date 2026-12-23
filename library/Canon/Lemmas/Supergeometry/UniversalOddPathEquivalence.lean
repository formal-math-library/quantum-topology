/-
Field theories of dimension 0|1 and their values on a universal family.
-/
import Canon.Lemmas.Supergeometry.UniversalOddPathInvariance
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Field theories are closed forms

A field theory is determined up to isomorphism by its value on the universal family of connected
bordisms, and every twist-invariant function of the right parity on a universal base is such a
value. Given universal families over `X` and `X × ℝ`, this makes the groupoid of field theories
equivalent to the discrete groupoid of closed forms of the parity of the degree.

## Main results

* `Supermanifold.EuclideanFieldTheory.onPath_eq_of_universal`: the values of a field theory on
  connected families are determined by that on a universal family.
* `Supermanifold.EuclideanFieldTheory.exists_equivalence_closedForms`: the equivalence, its values
  and their naturality.
-/

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Supermanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

namespace EuclideanFieldTheory

variable {n : ℤ}

/-- Field theories with the same value on a universal family have the same values on all connected
families. -/
theorem onPath_eq_of_universal (U : UniversalOddPath I X) {Φ Ψ : EuclideanFieldTheory n I X}
    (h : Φ.onPath U.eval = Ψ.onPath U.eval) {S : Supermanifold.{u}} (P : OddPath I X S) :
    Φ.onPath P = Ψ.onPath P := by
  obtain ⟨f, hf, -⟩ := U.existsUnique_classify P
  rw [← hf, Φ.onPath_comp, Ψ.onPath_comp, h]

/-- The value on a universal family is twist-invariant. -/
theorem isTwistInvariant_value (Φ : EuclideanFieldTheory n I X) (U : UniversalOddPath I X) :
    U.IsTwistInvariant n (Φ.onPath U.eval) :=
  U.isTwistInvariant_iff_reparam.2 fun f f' g hg => by
    rw [← Φ.onPath_comp, hg, Φ.onPath_comp_reparam]

end EuclideanFieldTheory

namespace UniversalOddPath

variable (U : UniversalOddPath I X)

/-- The morphism classifying a family. -/
def classify {S : Supermanifold.{u}} (P : OddPath I X S) : Supermanifold.Hom S U.base :=
  (U.existsUnique_classify P).choose

/-- The classifying morphism classifies. -/
theorem comp_classify {S : Supermanifold.{u}} (P : OddPath I X S) :
    U.eval.comp (U.classify P) = P :=
  (U.existsUnique_classify P).choose_spec.1

/-- The classifying morphism of a base change. -/
theorem classify_comp {S T : Supermanifold.{u}} (P : OddPath I X S) (f : Supermanifold.Hom T S) :
    U.classify (P.comp f) = (U.classify P).comp f :=
  ((U.existsUnique_classify (P.comp f)).choose_spec.2 ((U.classify P).comp f)
    (congrArg (fun Q : OddPath I X S => Q.comp f) (U.comp_classify P))).symm

variable {n : ℤ} {a : U.base.functions ⊤}

/-- **An invariant function is the value of a field theory.** -/
theorem exists_fieldTheory (ha : U.IsTwistInvariant n a) :
    ∃ Φ : EuclideanFieldTheory n I X, Φ.onPath U.eval = a := by
  refine ⟨.ofConnected n (fun P => (U.classify P).onGlobal a)
    (fun P f => by rw [U.classify_comp, Hom.onGlobal_comp_apply]) (fun P g => ?_),
    (EuclideanFieldTheory.ofConnected_onPath _ _ _).trans ?_⟩
  · refine U.isTwistInvariant_iff_reparam.1 ha _ _ g ?_
    rw [U.comp_classify, U.comp_classify]
  have hid : U.classify U.eval = Hom.id U.base :=
    ((U.existsUnique_classify U.eval).choose_spec.2 _ rfl).symm
  rw [hid, Hom.onGlobal_id_apply]

end UniversalOddPath

namespace EuclideanFieldTheory

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] {n : ℤ}

/-- The forms of the value on one universal family are those of the values on all. -/
theorem hasValue_of_universal (Φ : EuclideanFieldTheory n I X) (U : UniversalOddPath I X) :
    Φ.HasValue (U.forms (Φ.onPath U.eval)).1 := by
  intro V
  obtain ⟨φ, hφ, -⟩ := U.existsUnique_classify V.eval
  refine (congrArg (fun a => (V.forms a).1) ((congrArg Φ.onPath hφ).symm.trans
    (Φ.onPath_comp U.eval φ))).trans ?_
  rw [U.forms_onGlobal V ⟨id, contMDiff_id⟩ φ hφ]
  funext q y
  refine ContinuousAlternatingMap.ext fun v => ?_
  show (U.forms _).1 q y (fun i => mfderiv I I id y (v i)) = _
  rw [mfderiv_id]
  rfl

/-- The pullback of a field theory has the pulled back value. -/
theorem hasValue_pullback (Φ : EuclideanFieldTheory n I X) (U : UniversalOddPath I X)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G} {Y : Type u} [TopologicalSpace Y] [ChartedSpace G Y]
    [IsManifold J ∞ Y] (g : C^∞⟮J, Y; I, X⟯) :
    (Φ.pullback g).HasValue (pullbackForms g (U.forms (Φ.onPath U.eval)).1) := by
  intro V
  obtain ⟨φ, hφ, -⟩ := U.existsUnique_classify (V.eval.push g)
  refine (congrArg (fun a => (V.forms a).1) ((congrArg Φ.onPath hφ).symm.trans
    (Φ.onPath_comp U.eval φ))).trans ?_
  rw [U.forms_onGlobal V g φ hφ]

/-- **Field theories are equivalent to closed forms**, given universal families over `X` and
`X × ℝ`. -/
theorem exists_equivalence_closedForms (U : UniversalOddPath I X)
    (hX : Nonempty (UniversalOddPath (I.prod 𝓘(ℝ)) (X × ℝ))) :
    ∃ e : EuclideanFieldTheory n I X ≌ Discrete (closedFormsOfParity I X n),
      ∀ Φ, (e.functor.obj Φ).as.1 = (U.forms (Φ.onPath U.eval)).1 := by
  let F : EuclideanFieldTheory n I X ⥤ Discrete (closedFormsOfParity I X n) :=
    { obj := fun Φ => ⟨⟨(U.forms (Φ.onPath U.eval)).1,
        (U.isTwistInvariant_iff hX _).1 (Φ.isTwistInvariant_value U)⟩⟩
      map := fun θ => Discrete.eqToHom (Subtype.ext
        (congrArg (fun a => (U.forms a).1) (onPath_eq_of_hom θ U.eval)))
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  have : F.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have : F.Full := ⟨fun {Φ Ψ} h => ⟨homOfOnPath (onPath_eq_of_universal U (U.forms.injective
    (Subtype.ext (congrArg (fun z : closedFormsOfParity I X n => z.1)
      (Discrete.eq_of_hom (X := F.obj Φ) (Y := F.obj Ψ) h))))), Subsingleton.elim _ _⟩⟩
  have : F.EssSurj := ⟨fun d => by
    obtain ⟨⟨η, hη⟩⟩ := d
    have hf : (U.forms (U.forms.symm ⟨η, hη.1⟩)).1 = η := by rw [LinearEquiv.apply_symm_apply]
    obtain ⟨Φ, hΦ⟩ := U.exists_fieldTheory (n := n)
      (U.isTwistInvariant_of_mem (by rw [hf]; exact hη))
    refine ⟨Φ, ⟨Discrete.eqToIso (Subtype.ext ?_)⟩⟩
    show (U.forms (Φ.onPath U.eval)).1 = η
    rw [hΦ, hf]⟩
  have : F.IsEquivalence := { }
  exact ⟨F.asEquivalence, fun _ => rfl⟩

end EuclideanFieldTheory

end Supermanifold
