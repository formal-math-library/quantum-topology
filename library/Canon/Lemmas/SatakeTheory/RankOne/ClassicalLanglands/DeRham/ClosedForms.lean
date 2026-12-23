import Canon.Lemmas.ClassicalLanglands.DeRham.Coregular
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.InjectiveSections
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DeRham.FormsSheaf
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DeRham.HorizontalExtension
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DeRham.Tautological
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.SixOperations.RelativeDeRhamChart
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.SixOperations.RelativeDeRhamStalk
import Canon.Lemmas.Topology.Sheaves.GlobalPreimage

/-!
# Closed forms with values in an injective D-module are exact

On a chart the coordinate derivations act coregularly on an injective sheaf of D-modules, since
right multiplication by one of them is injective on the operators modulo the earlier ones. So a
closed form of positive degree is locally exact, and by induction on the degree closed forms
extend from every open and are exact on every open.

## Main results

* `ClassicalLanglands.exists_formDiff_eq_of_injective`: closed forms of positive degree are exact.
* `ClassicalLanglands.exists_closedForm_extension`: closed forms extend.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands
open _root_.ClassicalLanglands.SixOperations
  SatakeTheory.RankOne.ClassicalLanglands.SixOperations.SheafRightQuotient
  SatakeTheory.RankOne.ClassicalLanglands.SixOperations.RelativeDeRham

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

-- on a domain over itself the functions act through the base
attribute [local instance high]
  instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatLeftSchemePresheafOpOpensPullSections

namespace RelativeForm

variable {N : X.left.Modules} {W : X.left.Opens}

/-- The form of degree zero with a given value. -/
def constForm (s : Γ(N, W)) : RelativeForm (𝟙 X) N 0 W :=
  ⟨fun D => AlternatingMap.constOfIsEmpty Γ(X.left, D.base) (vectorFields X D.base) (Fin 0)
      (PullSections.res (p := 𝟙 X) (h := (selfDomain W).le_preimage) D.le_preimage D.le s),
    fun D _ _ hd _ => Scheme.Modules.res_res (M := N) D.le hd s⟩

/-- The value of a form of degree zero determines it. -/
theorem eval_zero_eq (η : RelativeForm (𝟙 X) N 0 W) (D : FormDomain (𝟙 X) W)
    (v : Fin 0 → vectorFields X D.base) :
    η.eval D v = restrictModuleSection N D.le (η.chartEval ![]) := by
  refine (eval_innerDomain η D v).trans ?_
  rw [show (fun j => restrictVectorField (inf_le_left : D.base ⊓ W ≤ D.base) (v j)) =
    fun j => restrictVectorField (inf_le_right : D.base ⊓ W ≤ W) ((![] : Fin 0 → _) j) from
      funext fun j => j.elim0]
  exact eval_restrict_chartEval η (innerDomain D) inf_le_right ![]

end RelativeForm

/-- The de Rham differential on forms with values in a D-module. -/
abbrev dForm (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (i : ℕ) (W : X.left.Opens) :
    RelativeForm (𝟙 X) ((forgetAction X).obj M) i W →+
      RelativeForm (𝟙 X) ((forgetAction X).obj M) (i + 1) W :=
  (tautologicalConnection M).formDiff i W

/-- The de Rham differential commutes with restriction. -/
theorem formDiff_restrict {N : X.left.Modules} {S : Over (Spec (CommRingCat.of k))} {q : X ⟶ S}
    (C : ConnectionAlong (𝟙 X) q N) (i : ℕ) {V W : X.left.Opens} (h : V ≤ W)
    (η : RelativeForm (𝟙 X) N i W) :
    C.formDiff i V (RelativeForm.restrict h η) = RelativeForm.restrict h (C.formDiff i W η) :=
  RelativeForm.ext fun _ _ => rfl

variable {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {W : X.left.Opens}

/-- The differential of a form of degree zero on a vector field is the covariant derivative of
the value. -/
theorem eval_dForm_zero (η : RelativeForm (𝟙 X) ((forgetAction X).obj M) 0 W)
    (D : FormDomain (𝟙 X) W) (v : Fin 1 → vectorFields X D.base) :
    (dForm M 0 W η).eval D v = (tautologicalConnection M).act D.le_preimage (v 0)
      (restrictModuleSection ((forgetAction X).obj M) D.le (η.chartEval ![])) := by
  let : LieRingModule (vectorFields X D.base)
      (PullSections (𝟙 X) ((forgetAction X).obj M) D.le_preimage) :=
    (tautologicalConnection M).lieRingModule D.le_preimage
  have : IsFlatConnection Γ(X.left, D.base) (vectorFields X D.base)
      (PullSections (𝟙 X) ((forgetAction X).obj M) D.le_preimage) :=
    (tautologicalConnection M).isFlatConnection D.le_preimage
  have e := DFunLike.congr_fun (DeRhamForm.curryLeft_diff_zero (v 0) (η.eval D)) (Fin.tail v)
  refine Eq.trans ?_ ((e.trans (DeRhamForm.lieDeriv_zero_apply
    (A := Γ(X.left, D.base)) (L := vectorFields X D.base)
    (N := PullSections (𝟙 X) ((forgetAction X).obj M) D.le_preimage) (v 0) (η.eval D))).trans
    (congrArg ((tautologicalConnection M).act D.le_preimage (v 0))
      (RelativeForm.eval_zero_eq η D ![])))
  exact congrArg (DeRhamForm.diff 0 (η.eval D)) (Fin.cons_self_tail v).symm

/-- A form of degree zero is closed if and only if its value is horizontal. -/
theorem dForm_zero_eq_zero_iff (η : RelativeForm (𝟙 X) ((forgetAction X).obj M) 0 W) :
    dForm M 0 W η = 0 ↔ ∀ (U : X.left.Opens) (hU : U ≤ W) (θ : vectorFields X U),
      vectorFieldSMul M θ
        (restrictModuleSection ((forgetAction X).obj M) hU (η.chartEval ![]) : DSections M U) =
          0 := by
  constructor
  · intro h U hU θ
    let D : FormDomain (𝟙 X) W := .mk U U hU fun _ hz => hz
    refine Eq.trans ?_ ((eval_dForm_zero η D fun _ => θ).symm.trans
      (congrArg (fun ω : RelativeForm (𝟙 X) ((forgetAction X).obj M) 1 W =>
        ω.eval D fun _ => θ) h))
    exact congrArg (fun R : vectorFields X U => vectorFieldSMul M R
      (restrictModuleSection ((forgetAction X).obj M) hU (η.chartEval ![]) : DSections M U))
      (Subtype.ext (congrArg (fun f : differentialOperatorsOn X U => f)
        (show θ.1 = (restrictVectorField le_rfl θ).1 from
          Subtype.ext (funext fun _ => rfl))))
  · intro h
    refine RelativeForm.ext fun D v => (eval_dForm_zero η D v).trans ?_
    exact h D.dom D.le (restrictVectorField (show D.dom ≤ D.base from D.le_preimage) (v 0))

/-- Closed forms of positive degree are exact, if forms are given by their values on one domain
and a frame of the vector fields acts coregularly there. -/
theorem exists_formDiff_eq_of_frame {N : X.left.Modules} {S : Over (Spec (CommRingCat.of k))}
    {q : X ⟶ S} (C : ConnectionAlong (𝟙 X) q N) (D : FormDomain (𝟙 X) W) {n : ℕ}
    (b : Module.Basis (Fin n) Γ(X.left, D.base) (vectorFields X D.base))
    (hb : ∀ i i', ⁅b i, b i'⁆ = 0)
    (hN : ∀ (l : Fin n) (x : PullSections (𝟙 X) N D.le_preimage),
      (∀ i < l, C.act D.le_preimage (b i) x = 0) →
        ∃ y, (∀ i < l, C.act D.le_preimage (b i) y = 0) ∧ C.act D.le_preimage (b l) y = x)
    (hD : ∀ i, Function.Bijective fun η : RelativeForm (𝟙 X) N i W => η.eval D) {j : ℕ}
    (η : RelativeForm (𝟙 X) N (j + 1) W) (hη : C.formDiff (j + 1) W η = 0) :
    ∃ ξ, C.formDiff j W ξ = η := by
  let : LieRingModule (vectorFields X D.base) (PullSections (𝟙 X) N D.le_preimage) :=
    C.lieRingModule D.le_preimage
  have : IsFlatConnection Γ(X.left, D.base) (vectorFields X D.base)
      (PullSections (𝟙 X) N D.le_preimage) := C.isFlatConnection D.le_preimage
  obtain ⟨ζ, hζ⟩ := DeRhamForm.exists_diff_eq_of_coregular b hb hN (η.eval D)
    (congrArg (fun η : RelativeForm (𝟙 X) N (j + 1 + 1) W => η.eval D) hη)
  obtain ⟨ξ, rfl⟩ := (hD j).2 ζ
  exact ⟨ξ, (hD (j + 1)).1 hζ⟩

variable [CharZero k] [Smooth X.hom] (I : SheafOfModules.{u} (differentialOperatorSheaf X))
  [Injective I]

section Chart

variable {V : X.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, V) (Fin n)) (hW : W ≤ V)

omit [Smooth X.hom] [Injective I] in
/-- A coordinate derivation acts through the operator. -/
theorem act_coordinateField (i : Fin n) (s : Γ((forgetAction X).obj I, W)) :
    (tautologicalConnection I).act (selfDomain W).le_preimage (coordinateField hV c hW i) s =
      operatorSMul I (resElts (differentialOperatorSheaf X) (chartOps X hV c id) hW i)
        (s : DSections I W) :=
  congrArg (fun R : vectorFields X W => vectorFieldSMul I R (s : DSections I W))
    (restrictVectorField_coordinateField hV c hW le_rfl i)

set_option maxHeartbeats 400000 in
-- sections of the module are read over two rings
omit [Smooth X.hom] in
/-- The coordinate derivations act coregularly on an injective D-module. -/
theorem exists_act_coordinateField_eq (l : Fin n) (s : Γ((forgetAction X).obj I, W))
    (hs : ∀ i < l, (tautologicalConnection I).act (selfDomain W).le_preimage
      (coordinateField hV c hW i) s = 0) :
    ∃ t, (∀ i < l, (tautologicalConnection I).act (selfDomain W).le_preimage
      (coordinateField hV c hW i) t = 0) ∧
        (tautologicalConnection I).act (selfDomain W).le_preimage (coordinateField hV c hW l) t =
          s := by
  obtain ⟨t, htl, ht⟩ := exists_smul_eq_of_injective (differentialOperatorSheaf X)
    (commute_chartOps X hV c id)
    (isLocallyRightRegular_op X hV c id Function.injective_id) I l hW (s : DSections I W)
    fun i hi => (act_coordinateField I hV c hW i s).symm.trans (hs i hi)
  exact ⟨t, fun i hi => (act_coordinateField I hV c hW i t).trans (ht i hi),
    (act_coordinateField I hV c hW l t).trans htl⟩

set_option maxHeartbeats 400000 in
-- sections of the module are read over two rings
omit [Smooth X.hom] in
include hV c hW in
/-- Closed forms of positive degree on an open inside a chart are exact. -/
theorem exists_dForm_eq_of_le_chart {j : ℕ}
    (η : RelativeForm (𝟙 X) ((forgetAction X).obj I) (j + 1) W) (hη : dForm I (j + 1) W η = 0) :
    ∃ ξ, dForm I j W ξ = η := by
  refine exists_formDiff_eq_of_frame (tautologicalConnection I) (selfDomain W)
    (coordinateFieldBasis hV c hW) (fun i i' => ?_) ?_
    (fun i => RelativeForm.bijective_chartEval hV c hW) η hη
  · rw [coe_coordinateFieldBasis]
    exact vectorFieldBracket_coordinateField hV c hW i i'
  · rw [coe_coordinateFieldBasis]
    exact exists_act_coordinateField_eq I hV c hW

end Chart

/-- Closed forms of positive degree are exact, if the closed forms of one degree less extend. -/
theorem exists_dForm_eq_of_extension {j : ℕ}
    (hext : ∀ (U : X.left.Opens) (η : RelativeForm (𝟙 X) ((forgetAction X).obj I) j U),
      dForm I j U η = 0 → ∃ η', dForm I j ⊤ η' = 0 ∧ RelativeForm.restrict le_top η' = η)
    (η : RelativeForm (𝟙 X) ((forgetAction X).obj I) (j + 1) W) (hη : dForm I (j + 1) W η = 0) :
    ∃ ξ, dForm I j W ξ = η := by
  refine TopCat.Sheaf.exists_app_eq_of_locally
    ((SheafOfModules.toSheaf _).map ((tautologicalConnection I).deRhamDifferential j))
    (fun U t ht => hext U t ht) η fun x hx => ?_
  obtain ⟨m, V, hVW, hxV, hV, ⟨c⟩⟩ := exists_coordinateChart (X := X) hx
  have hVW : V ≤ W := hVW.trans inf_le_left
  obtain ⟨ξ, hξ⟩ := exists_dForm_eq_of_le_chart I hV c le_rfl (RelativeForm.restrict hVW η)
    ((formDiff_restrict _ (j + 1) hVW η).trans
      ((congrArg (RelativeForm.restrict hVW) hη).trans (map_zero _)))
  exact ⟨V, hVW, hxV, ξ, hξ⟩

/-- Closed forms with values in an injective D-module extend to the whole space. -/
theorem exists_closedForm_extension : ∀ (j : ℕ) (U : X.left.Opens)
    (η : RelativeForm (𝟙 X) ((forgetAction X).obj I) j U), dForm I j U η = 0 →
      ∃ η', dForm I j ⊤ η' = 0 ∧ RelativeForm.restrict le_top η' = η
  | 0, U, η, hη => by
    obtain ⟨n, hn⟩ := isFlasque_forgetAction_of_injective I (le_top : U ≤ ⊤) (η.chartEval ![])
    obtain ⟨t, ht, htU⟩ := exists_horizontalSection_extension I (U := U) (n : sectionsModule X I ⊤)
      fun W hW θ => by
        have e : restrictModule X I (le_top : W ≤ ⊤) (n : sectionsModule X I ⊤) =
            restrictModuleSection ((forgetAction X).obj I) hW (η.chartEval ![]) := by
          rw [← hn]
          exact (restrictModule_trans (le_top : U ≤ ⊤) hW _).symm
        rw [e]
        exact (dForm_zero_eq_zero_iff η).1 hη W hW θ
    refine ⟨RelativeForm.constForm (t : Γ((forgetAction X).obj I, ⊤)), ?_,
      RelativeForm.ext fun D v => ?_⟩
    · refine (dForm_zero_eq_zero_iff _).2 fun V hV θ => ?_
      refine Eq.trans ?_ (ht V θ)
      exact congrArg (fun s : DSections I V => vectorFieldSMul I θ s)
        (congrArg (restrictModuleSection ((forgetAction X).obj I) hV)
          (Scheme.Modules.res_self (M := (forgetAction X).obj I) _))
    · refine Eq.trans ?_ (RelativeForm.eval_zero_eq η D v).symm
      rw [← hn]
      refine (Scheme.Modules.res_res (M := (forgetAction X).obj I) (le_top : U ≤ ⊤) D.le
        _).symm.trans
        ?_
      exact congrArg (restrictModuleSection ((forgetAction X).obj I) D.le) htU
  | j + 1, U, η, hη => by
    obtain ⟨ξ, rfl⟩ :=
      exists_dForm_eq_of_extension I (exists_closedForm_extension j) η hη
    obtain ⟨ξ', hξ'⟩ : ∃ ξ' : RelativeForm (𝟙 X) ((forgetAction X).obj I) j ⊤,
        RelativeForm.restrict le_top ξ' = ξ :=
      isFlasque_relativeForms (i := j) (isFlasque_forgetAction_of_injective I) (le_top : U ≤ ⊤) ξ
    exact ⟨dForm I j ⊤ ξ', (tautologicalConnection I).formDiff_formDiff j (V := ⊤) ξ',
      (formDiff_restrict _ j le_top ξ').symm.trans (congrArg (dForm I j U) hξ')⟩

/-- Closed forms of positive degree with values in an injective D-module are exact. -/
theorem exists_formDiff_eq_of_injective {j : ℕ}
    (η : RelativeForm (𝟙 X) ((forgetAction X).obj I) (j + 1) W) (hη : dForm I (j + 1) W η = 0) :
    ∃ ξ, dForm I j W ξ = η :=
  exists_dForm_eq_of_extension I (exists_closedForm_extension I j) η hη

end SatakeTheory.RankOne.ClassicalLanglands

end
