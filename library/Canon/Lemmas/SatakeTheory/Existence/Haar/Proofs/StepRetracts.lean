import Canon.Lemmas.SatakeTheory.Existence.GeneratorCriterion
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.ColourRetracts
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.ObjectClasses
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.ValueTransport
import Canon.Lemmas.SatakeTheory.Existence.Haar.StepCovers

/-!
# Sheaves on the spectral space as retracts of products of steps

Let a sheaf on `W` split products with `W`, as the regular representation does on the classifying
stack of a reductive group.  Every sheaf on the spectral space over a tuple with separate labels is
then a retract of a product of copies of this sheaf, one at each label, with a sheaf on the tuples.

## Main definitions and results

* `SatakeTheory.firstLabelClass`: the copy of a class of sheaves at a step.
* `SatakeTheory.exists_isRetractOfClass_prod`: sheaves at one colour.
* `SatakeTheory.isRetractOfSteps_spectralSpace`: objects over tuples of separate labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial MonoidalCategory InfinityCat SSet
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement ClassicalLanglands
  CartesianMonoidalCategory LanglandsSpectral LanglandsTheory
open LanglandsTheory.Sections (positionOperation)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {U Z : FactorisationOperad.{u + 1}}

/-- The first label of a colour of Hecke kind. -/
def stepLabel {a : Fin U.index.card} (ha : (U.colour a).isHecke = true) :
    labelPresheaf.{u}.obj (op (positionOperation (π := FactorisationOperad.toFinPtd)
      (ComposableArrows.mk₀ U) a)) :=
  ⟨⟨0, ha⟩⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {R : SheafClasses W}

variable (X R) in
/-- The copy of a class of sheaves on `W` at the first label of a colour of Hecke kind. -/
def firstLabelClass {a : Fin U.index.card} (ha : (U.colour a).isHecke = true) :
    SheafClasses (colourPrestack (leftFibrations_lift_spectralSpace X W) U a) :=
  pullbackClass (spectralValue X W (stepLabel ha)) R

section

variable {u : U ⟶ Z} (hu : IsStepCover u) {c : Fin Z.index.card}
  (M : OutputMaps (π := FactorisationOperad.toFinPtd) (leftFibrations_lift_spectralSpace X W) u c)

/-- The inputs that are steps. -/
@[reducible] def StepInput : Type :=
  {i : Fin M.card // (U.colour (M.input i)).isHecke = true}

/-- The label at the output of a step. -/
def stepInputLabel (i : StepInput M) :
    labelPresheaf.{u}.obj (op (operationAtOutput (π := FactorisationOperad.toFinPtd) u c)) :=
  labelPresheaf.map (toInputPosition ((M.mem_range (M.input i.1)).2 ⟨i.1, rfl⟩)).op
    (stepLabel i.2)

omit [CharZero k] in
include hu in
/-- The labels of the output are those of the steps. -/
theorem bijective_stepInputLabel : Function.Bijective (stepInputLabel M) := by
  refine ⟨fun i i' h => ?_, fun ⟨⟨j, hb⟩⟩ => ?_⟩
  · by_contra hne
    have hi : ∀ i, u.index (M.input i) = some c := fun i => (M.mem_range _).2 ⟨i, rfl⟩
    have h' : u.label _ c (hi i.1) 0 = u.label _ c (hi i'.1) 0 := congrArg (fun l => l.down.1) h
    obtain hlt | hlt := u.before_total c (u.label _ c (hi i.1) 0) _ _
      ⟨i.2, hi i.1, 0, (Z.colour c).cluster.refl _⟩ ⟨i'.2, hi i'.1, 0, by rw [h']⟩
        fun he => hne (Subtype.ext (M.strictMono.injective he))
    exacts [hu.isOrderless _ _ _ _ hlt, hu.isOrderless _ _ _ _ hlt]
  · obtain ⟨a, h, l, ha, hj⟩ := u.exists_eq_label c hb j
    obtain ⟨i, rfl⟩ := (M.mem_range a).1 h
    have := (show IsSingleStep U (M.input i) from ⟨ha, hu.hasSingleSteps _ ha⟩).subsingleton
    exact ⟨⟨i, ha⟩, congrArg ULift.up (Subtype.ext ((congrArg _ (Subsingleton.elim 0 l)).trans hj))⟩

include hu in
/-- **Sheaves at a colour** with separate labels are retracts of products over the inputs. -/
theorem exists_isRetractOfClass_prod (hR : SplitsProducts W R) (hc : (Z.colour c).cluster = ⊥)
    (N : sheafColours (outputPrestack (π := FactorisationOperad.toFinPtd)
      (leftFibrations_lift_spectralSpace X W) u c)) :
    ∃ e : ∀ a, SheafClasses (colourPrestack (leftFibrations_lift_spectralSpace X W) U a),
      (∀ a (ha : (U.colour a).isHecke = true), e a = firstLabelClass X R ha) ∧
        IsRetractOfClass N (∏ i, pullbackClass (M.toInput i) (e (M.input i))) := by
  obtain ⟨d, hd⟩ := splitsAlong_spectralTuple hR hc
    (Equiv.ofBijective _ (bijective_stepInputLabel hu M)) N
  obtain ⟨a₀, h₀, hb, hcl, hbij, huniq⟩ := hu.exists_copy c
  obtain ⟨i₀, rfl⟩ := (M.mem_range a₀).1 h₀
  obtain ⟨d', hd'⟩ := exists_pullbackClass_spectralTuple (M.isOperationMap_toInput i₀)
    (bijective_operationTupleFunctor_map hbij fun i j h => by
      obtain rfl : i = j := by
        change (U.colour (M.input i₀)).cluster i j at h
        rwa [hcl] at h
      exact Setoid.refl' _ _) d
  let e₀ : ∀ a, SheafClasses (colourPrestack (leftFibrations_lift_spectralSpace X W) U a) :=
    fun a => if ha : (U.colour a).isHecke = true then firstLabelClass X R ha else 1
  have he : ∀ a (ha : (U.colour a).isHecke = true),
      Function.update e₀ (M.input i₀) d' a = firstLabelClass X R ha := fun a ha =>
    (Function.update_of_ne (fun h => by rw [h, hb] at ha; cases ha) _ _).trans (dif_pos ha)
  refine ⟨Function.update e₀ (M.input i₀) d', he, ?_⟩
  rw [← Fintype.prod_subtype_mul_prod_subtype fun i => (U.colour (M.input i)).isHecke = true,
    mul_comm]
  refine (congrArg₂ (fun x y => IsRetractOfClass N (x * y)) ?_ ?_).mpr hd
  · have key : ∀ i : {i // ¬ (U.colour (M.input i)).isHecke = true}, M.input i.1 = M.input i₀ :=
      fun i => huniq _ ((M.mem_range _).2 ⟨i.1, rfl⟩) (Bool.eq_false_iff.2 i.2)
    have : Subsingleton {i // ¬ (U.colour (M.input i)).isHecke = true} :=
      ⟨fun i i' => Subtype.ext (M.strictMono.injective ((key i).trans (key i').symm))⟩
    refine (Fintype.prod_subsingleton _ ⟨i₀, by simp [hb]⟩).trans ?_
    exact (congrArg _ (Function.update_self _ _ _)).trans hd'
  · refine Fintype.prod_congr _ _ fun i => ?_
    rw [he _ i.2]
    exact pullbackClass_spectralValue (M.isOperationMap_toInput i.1) _ _

end

omit [CharZero k] in
/-- The points over an operator are those over its outputs. -/
theorem exists_outputMaps_spectralSpace (u : U ⟶ Z) (c : Fin Z.index.card) :
    ∃ M : OutputMaps (π := FactorisationOperad.toFinPtd) (leftFibrations_lift_spectralSpace X W)
      u c, IsPointwiseEquivalence M.toOutput := by
  obtain ⟨h, hh, hE⟩ := exists_spectralTransport
    (f := toOutputPosition (π := FactorisationOperad.toFinPtd) u c) (keepsLabelsAt_id _ _) W
      (leftFibrations_lift_spectralSpace X W)
  obtain ⟨M, rfl⟩ := exists_outputMaps _ _ hh
  exact ⟨M, hE⟩

variable [InnerFibration (sheafFamily.proj (spectralSpace.toOperation X W)
    (spectralSpace.toAlgebras X W))]
  (hq : IsCoCartesianFibration (sheafFamily.proj (spectralSpace.toOperation X W)
    (spectralSpace.toAlgebras X W)))
  {𝒱 : ObjectProperty
    ((truncation 2).obj (sheafFamily (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W))).HomotopyCategory}
  (h𝒱 : ∀ v : (fibre (sheafFamily.proj (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W)) (nerveEquiv.symm (steps.{u + 1} 1)) : SSet.{u + 1}) _⦋0⦌,
    colourClass (leftFibrations_lift_spectralSpace X W) v (0 : Fin 1) =
      firstLabelClass X R (U := steps.{u + 1} 1) (a := (0 : Fin 1)) rfl → 𝒱 (hoObj v.1))

include hq h𝒱 in
/-- Objects whose sheaves at the steps are copies of `R` have their steps in a class with the copy
of `R` over one step. -/
theorem hasStepsIn_of_colourClass {x : (fibre (sheafFamily.proj (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W)) (nerveEquiv.symm U) : SSet.{u + 1}) _⦋0⦌}
    (hx : ∀ a (ha : (U.colour a).isHecke = true),
      colourClass (leftFibrations_lift_spectralSpace X W) x a = firstLabelClass X R ha) :
    HasStepsIn (indexFunctor (sheafFamily.proj (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W))) 𝒱 U (hoObj x.1) := by
  intro a ha v φ hφ
  choose M hM using exists_outputMaps_spectralSpace (X := X) (W := W) (stepAt a ha)
  obtain ⟨v', hv'⟩ := exists_colourClass (leftFibrations_lift_spectralSpace X W)
    (Y := steps.{u + 1} 1) fun c => firstLabelClass X R (a := c) rfl
  have key : ∀ c, pullbackClass (M c).toOutput
      (colourClass (leftFibrations_lift_spectralSpace X W) v' c) = ∏ i,
        pullbackClass ((M c).toInput i)
          (colourClass (leftFibrations_lift_spectralSpace X W) x ((M c).input i)) := by
    intro c
    have hc : ∀ i, (M c).input i = a := fun i =>
      (positionAt_eq_some_iff.1 (((M c).mem_range _).2 ⟨i, rfl⟩)).symm
    obtain ⟨i, -⟩ := ((M c).mem_range a).1 (positionAt_eq_some_iff.2 rfl)
    have : Subsingleton (Fin (M c).card) :=
      ⟨fun i i' => (M c).strictMono.injective ((hc i).trans (hc i').symm)⟩
    have hi : (U.colour ((M c).input i)).isHecke = true := by rw [hc i, ha.1]
    have hl : Subsingleton (labelPresheaf.{u}.obj (op (operationAtOutput
        (π := FactorisationOperad.toFinPtd) (stepAt a ha) c))) :=
      ⟨fun l l' => congrArg ULift.up (Subtype.ext (Subsingleton.elim (α := Fin 1) _ _))⟩
    rw [Fintype.prod_subsingleton _ i, hv' c, hx _ hi]
    refine (pullbackClass_spectralValue (M c).isOperationMap_toOutput _ _).trans (Eq.trans ?_
      (pullbackClass_spectralValue ((M c).isOperationMap_toInput i) _ _).symm)
    exact congrArg (fun l => pullbackClass (spectralValue X W l) R) (Subsingleton.elim _ _)
  obtain ⟨ψ, hψ⟩ := exists_isStronglyCocartesian_of_colourClass (Y := U) (Z := steps.{u + 1} 1)
    (f := stepAt a ha) _ M hq hM key
  let P := indexFunctor (sheafFamily.proj (spectralSpace.toOperation X W)
    (spectralSpace.toAlgebras X W))
  obtain ⟨w, rfl⟩ := exists_fibre_vertex_mk v (IsHomLift.codomain_eq P (stepAt a ha) φ)
  obtain ⟨e, he, -⟩ := Functor.exists_iso_of_isStronglyCocartesian (π := P) (f := stepAt a ha) φ ψ
  obtain ⟨i⟩ := (isFibreModel_fibreHo (steps.{u + 1} 1)).nonempty_iso
    (x := Truncated.HomotopyCategory.mk w) (y := Truncated.HomotopyCategory.mk v') e he
  exact h𝒱 w ((sheafClass_eq_iff.2 ⟨(hoFunctor.map (colourSheaf
    (leftFibrations_lift_spectralSpace X W) (steps.{u + 1} 1) (0 : Fin 1))).toFunctor.mapIso
      i⟩).trans (hv' (0 : Fin 1)))

include hq h𝒱 in
/-- **Sheaves on the spectral space are retracts of products of steps** with sheaves on tuples. -/
theorem isRetractOfSteps_spectralSpace (hR : SplitsProducts W R) (hZ : IsSeparate Z)
    {y : ((truncation 2).obj (sheafFamily (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W))).HomotopyCategory}
    (hy : (indexFunctor (sheafFamily.proj (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W))).obj y = Z) :
    IsRetractOfSteps (indexFunctor (sheafFamily.proj (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W))) 𝒱 Z y := by
  have hV := leftFibrations_lift_spectralSpace X W
  obtain ⟨U, u, hu⟩ := exists_isStepCover hZ
  obtain ⟨y, rfl⟩ := exists_fibre_vertex_mk y hy
  choose M hM using exists_outputMaps_spectralSpace (X := X) (W := W) u
  choose e he hr using fun c => exists_isRetractOfClass_prod hu (M c) hR (hZ c)
    ((colourPullback (M c).toOutput).obj (sheafAtColour hV y c))
  -- the sheaves at the inputs
  choose t ht using fun a => Option.ne_none_iff_exists'.1 (hu.index_ne_none a)
  obtain ⟨x, hx⟩ := exists_colourClass hV fun a => e (t a) a
  have hxe : ∀ c i, colourClass hV x ((M c).input i) = e c ((M c).input i) := fun c i =>
    (hx _).trans (congrArg (fun c' => e c' ((M c).input i))
      (Option.some_injective _ ((ht _).symm.trans (((M c).mem_range _).2 ⟨i, rfl⟩))))
  -- the sheaves at the outputs
  choose b hb using fun c => (bijective_pullbackClass (hM c)).2
    (∏ i, pullbackClass ((M c).toInput i) (colourClass hV x ((M c).input i)))
  obtain ⟨x', hx'⟩ := exists_colourClass hV b
  have hc : ∀ c, pullbackClass (M c).toOutput (colourClass hV x' c) =
      ∏ i, pullbackClass ((M c).toInput i) (colourClass hV x ((M c).input i)) := fun c =>
    (congrArg _ (hx' c)).trans (hb c)
  obtain ⟨φ, hφ⟩ := exists_isStronglyCocartesian_of_colourClass (Y := U) (Z := Z) (f := u) hV M hq
    hM (x := x) (y := x') hc
  obtain ⟨r⟩ := nonempty_retract_of_colourClass hV (x := x') (y := y) fun c =>
    .of_pullback (hM c) (((hc c).trans (Fintype.prod_congr _ _ fun i =>
      congrArg _ (hxe c i))).symm ▸ hr c)
  let F := fibreHo (sheafFamily.proj (spectralSpace.toOperation X W)
    (spectralSpace.toAlgebras X W)) Z
  have h := isFibreModel_fibreHo (p := sheafFamily.proj (spectralSpace.toOperation X W)
    (spectralSpace.toAlgebras X W)) Z
  exact ⟨U, u, hoObj x.1, hoObj x'.1, φ, F.map r.i, F.map r.r, hu.hasSingleSteps, hu.isOrderless,
    fun a _ => hu.index_ne_none a,
    hasStepsIn_of_colourClass hq h𝒱 fun a ha => (hx a).trans (he _ a ha), hφ, h.isHomLift _,
    h.isHomLift _, (F.map_comp _ _).symm.trans ((congrArg F.map r.retract).trans (F.map_id _))⟩

end SatakeTheory
