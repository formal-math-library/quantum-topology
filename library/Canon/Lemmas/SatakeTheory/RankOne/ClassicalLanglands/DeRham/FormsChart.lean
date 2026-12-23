import Canon.Lemmas.ClassicalLanglands.Fourier.FormsFrame
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.TopForm.Frame

/-!
# Forms on an open inside a chart

On an open inside an affine open with coordinates the forms with values in an `O_X`-module are the
alternating maps on the vector fields of that open with values in its sections, that is the
families of their values on the increasing tuples of coordinate derivations.

## Main results

* `ClassicalLanglands.RelativeForm.bijective_chartEval`: forms are alternating maps on the open.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- The domain of an open over itself. -/
abbrev selfDomain (W : X.left.Opens) : FormDomain (𝟙 X) W :=
  .mk W W le_rfl fun _ h => h

/-- The part of a domain over an open, with the same sections. -/
abbrev innerDomain {W : X.left.Opens} (D : FormDomain (𝟙 X) W) : FormDomain (𝟙 X) W :=
  .mk (D.base ⊓ W) D.dom D.le (le_inf (show D.dom ≤ D.base from D.le_preimage) D.le)

namespace RelativeForm

open _root_.ClassicalLanglands.RelativeForm

variable {N N' : X.left.Modules} {i : ℕ} {W W' : X.left.Opens}

-- on a domain over itself the functions act through the base
attribute [local instance high]
  instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatLeftSchemePresheafOpOpensPullSections

/-- The value of a form on the open over itself. -/
def chartEval (η : RelativeForm (𝟙 X) N i W) :
    vectorFields X W [⋀^Fin i]→ₗ[Γ(X.left, W)] PullSections (𝟙 X) N (selfDomain W).le_preimage :=
  η.eval (selfDomain W)

/-- The value on the open over itself determines the values on the tuples from a smaller base. -/
theorem eval_restrict_chartEval (η : RelativeForm (𝟙 X) N i W) (D : FormDomain (𝟙 X) W)
    (hb : D.base ≤ W) (v : Fin i → vectorFields X W) :
    η.eval D (fun j => restrictVectorField hb (v j)) =
      PullSections.res D.le_preimage D.le (η.chartEval v) :=
  (η.res_eval (selfDomain W) D hb D.le v).symm

/-- The values on a tuple and on its restriction to the part over the open agree. -/
theorem eval_innerDomain (η : RelativeForm (𝟙 X) N i W) (D : FormDomain (𝟙 X) W)
    (v : Fin i → vectorFields X D.base) :
    η.eval D v = η.eval (innerDomain D) fun j => restrictVectorField inf_le_left (v j) :=
  ((Scheme.Modules.res_self (M := N) (η.eval D v)).symm).trans
    (η.res_eval D (innerDomain D) inf_le_left le_rfl v)

/-- Evaluation on the open commutes with maps of the values. -/
theorem chartEval_mapValues (φ : N ⟶ N') (η : RelativeForm (𝟙 X) N i W)
    (v : Fin i → vectorFields X W) :
    (mapValues φ η).chartEval v = (φ.app W).hom (η.chartEval v) :=
  rfl

/-- Evaluation on the open commutes with restriction. -/
theorem chartEval_restrict (h : W' ≤ W) (η : RelativeForm (𝟙 X) N i W)
    (v : Fin i → vectorFields X W) :
    (restrict h η).chartEval (fun j => restrictVectorField h (v j)) =
      restrictModuleSection N h (η.chartEval v) :=
  η.eval_restrict_chartEval ((selfDomain W').map h) h v

variable [CharZero k] {V : X.left.Opens} {n : ℕ} (hV : IsAffineOpen V)
  (c : CoordinateSystem k Γ(X.left, V) (Fin n))

/-- The increasing tuple of coordinate derivations of a set of indices. -/
@[reducible] def chartTuple {B : X.left.Opens} (hB : B ≤ V) (s : Set.powersetCard (Fin n) i) :
    Fin i → vectorFields X B :=
  coordinateFieldBasis hV c hB ∘ Set.powersetCard.ofFinEmbEquiv.symm s

/-- Increasing tuples restrict to increasing tuples. -/
theorem restrictVectorField_chartTuple {B B' : X.left.Opens} (hB : B ≤ V) (h : B' ≤ B)
    (s : Set.powersetCard (Fin n) i) :
    (fun j => restrictVectorField h (chartTuple hV c hB s j)) = chartTuple hV c (h.trans hB) s := by
  funext j
  simp only [chartTuple, Function.comp_apply, coe_coordinateFieldBasis]
  exact restrictVectorField_coordinateField hV c hB h _

variable (hW : W ≤ V) (θ : vectorFields X W [⋀^Fin i]→ₗ[Γ(X.left, W)]
  PullSections (𝟙 X) N (selfDomain W).le_preimage)

/-- The alternating map on the vector fields over a base inside the open, with values on a domain,
given by one on the open. -/
def chartSpread (D : FormDomain (𝟙 X) W) (hb : D.base ≤ W) :
    vectorFields X D.base [⋀^Fin i]→ₗ[Γ(X.left, D.base)] PullSections (𝟙 X) N D.le_preimage :=
  (DeRhamForm.formCoords (coordinateFieldBasis hV c (hb.trans hW)) i).symm fun s =>
    PullSections.res D.le_preimage D.le (θ (chartTuple hV c hW s))

/-- The value on an increasing tuple. -/
theorem chartSpread_tuple (D : FormDomain (𝟙 X) W) (hb : D.base ≤ W)
    (s : Set.powersetCard (Fin n) i) :
    chartSpread hV c hW θ D hb (chartTuple hV c (hb.trans hW) s) =
      PullSections.res D.le_preimage D.le (θ (chartTuple hV c hW s)) := by
  rw [← DeRhamForm.formCoords_apply]
  exact congrFun (LinearEquiv.apply_symm_apply
    (DeRhamForm.formCoords (coordinateFieldBasis hV c (hb.trans hW)) i) _) s

/-- The spread maps commute with restriction. -/
theorem res_chartSpread (D D' : FormDomain (𝟙 X) W) (hD : D.base ≤ W) (hb : D'.base ≤ D.base)
    (hd : D'.dom ≤ D.dom) (v : Fin i → vectorFields X D.base) :
    PullSections.res D'.le_preimage hd (chartSpread hV c hW θ D hD v) =
      chartSpread hV c hW θ D' (hb.trans hD) fun j => restrictVectorField hb (v j) := by
  have hle : D'.dom ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ D.base := hd.trans D.le_preimage
  let ρ : PullSections (𝟙 X) N D.le_preimage →ₗ[Γ(X.left, D.base)] PullSections (𝟙 X) N hle :=
    { PullSections.res hle hd with
      map_smul' := fun a s => PullSections.res_pullSmul hle hd a s }
  suffices h : ρ.compAlternatingMap (chartSpread hV c hW θ D hD) =
      restrictAlternating hb D'.le_preimage hle (chartSpread hV c hW θ D' (hb.trans hD)) from
    DFunLike.congr_fun h v
  refine (DeRhamForm.formCoords (coordinateFieldBasis hV c (hD.trans hW)) i).injective
    (funext fun s => ?_)
  refine (DeRhamForm.formCoords_apply _ i _ s).trans
    (Eq.trans ?_ (DeRhamForm.formCoords_apply _ i _ s).symm)
  refine (congrArg ρ (chartSpread_tuple hV c hW θ D hD s)).trans ?_
  refine (Scheme.Modules.res_res (M := N) D.le hd (θ (chartTuple hV c hW s))).trans ?_
  exact (chartSpread_tuple hV c hW θ D' (hb.trans hD) s).symm.trans
    (congrArg (chartSpread hV c hW θ D' (hb.trans hD))
      (restrictVectorField_chartTuple hV c (hD.trans hW) hb s).symm)

/-- The value on any domain: through the part over the open. -/
def chartExtendAt (D : FormDomain (𝟙 X) W) :
    vectorFields X D.base [⋀^Fin i]→ₗ[Γ(X.left, D.base)] PullSections (𝟙 X) N D.le_preimage :=
  restrictAlternating inf_le_left (innerDomain D).le_preimage D.le_preimage
    (chartSpread hV c hW θ (innerDomain D) inf_le_right)

/-- The form given by an alternating map on the open. -/
def chartExtend : RelativeForm (𝟙 X) N i W :=
  ⟨chartExtendAt hV c hW θ, fun D D' hb hd v => by
    have e := res_chartSpread hV c hW θ (innerDomain D) (innerDomain D') inf_le_right
      (inf_le_inf_right W hb) hd fun j => restrictVectorField inf_le_left (v j)
    refine e.trans (congrArg (chartSpread hV c hW θ (innerDomain D') inf_le_right)
      (funext fun j => ?_))
    exact (restrictVectorField_trans _ _ _).trans (restrictVectorField_trans hb _ _).symm⟩

include hV c hW in
/-- On an open inside a chart forms are the alternating maps on its vector fields. -/
theorem bijective_chartEval :
    Function.Bijective (chartEval (X := X) (N := N) (i := i) (W := W)) := by
  refine ⟨fun η η' h => RelativeForm.ext fun D v => ?_, fun θ => ⟨chartExtend hV c hW θ, ?_⟩⟩
  · suffices e : η.eval (innerDomain D) = η'.eval (innerDomain D) by
      exact ((eval_innerDomain η D v).trans (DFunLike.congr_fun e _)).trans
        (eval_innerDomain η' D v).symm
    apply (DeRhamForm.formCoords (N := PullSections (𝟙 X) N (innerDomain D).le_preimage)
      (coordinateFieldBasis hV c (V := D.base ⊓ W) (inf_le_right.trans hW)) i).injective
    funext s
    refine (DeRhamForm.formCoords_apply _ i _ s).trans
      (Eq.trans ?_ (DeRhamForm.formCoords_apply _ i _ s).symm)
    refine Eq.trans ?_ ((congrArg (η'.eval (innerDomain D))
      (restrictVectorField_chartTuple hV c hW inf_le_right s)))
    refine (congrArg (η.eval (innerDomain D))
      (restrictVectorField_chartTuple hV c hW inf_le_right s)).symm.trans ?_
    exact (eval_restrict_chartEval η (innerDomain D) inf_le_right (chartTuple hV c hW s)).trans
      ((congrArg (PullSections.res (innerDomain D).le_preimage (innerDomain D).le)
        (DFunLike.congr_fun h (chartTuple hV c hW s))).trans
          (eval_restrict_chartEval η' (innerDomain D) inf_le_right (chartTuple hV c hW s)).symm)
  · refine (DeRhamForm.formCoords (coordinateFieldBasis hV c hW) i).injective (funext fun s => ?_)
    refine (DeRhamForm.formCoords_apply _ i _ s).trans
      (Eq.trans ?_ (DeRhamForm.formCoords_apply _ i _ s).symm)
    refine (congrArg (chartSpread hV c hW θ (innerDomain (selfDomain W)) inf_le_right)
      (restrictVectorField_chartTuple hV c hW inf_le_left s)).trans ?_
    exact (chartSpread_tuple hV c hW θ (innerDomain (selfDomain W)) inf_le_right s).trans
      (Scheme.Modules.res_self (M := N) _)

/-- Evaluation on the open, as an additive map. -/
def chartEvalHom : RelativeForm (𝟙 X) N i W →+
    (vectorFields X W [⋀^Fin i]→ₗ[Γ(X.left, W)]
      PullSections (𝟙 X) N (selfDomain W).le_preimage) :=
  AddMonoidHom.mk' chartEval fun _ _ => rfl

/-- Forms on an open inside a chart as families of sections. -/
def chartEquiv : RelativeForm (𝟙 X) N i W ≃+ (Set.powersetCard (Fin n) i → Γ(N, W)) :=
  let e := (AddEquiv.ofBijective (chartEvalHom (N := N) (i := i) (W := W))
    (bijective_chartEval hV c hW)).trans
      (DeRhamForm.formCoords (coordinateFieldBasis hV c hW) i).toAddEquiv
  AddEquiv.mk' e.toEquiv fun η η' => e.map_add η η'

/-- A member of the family is the value on the increasing tuple. -/
theorem chartEquiv_apply (η : RelativeForm (𝟙 X) N i W) (s : Set.powersetCard (Fin n) i) :
    chartEquiv hV c hW η s = η.chartEval (chartTuple hV c hW s) :=
  DeRhamForm.formCoords_apply (N := PullSections (𝟙 X) N (selfDomain W).le_preimage)
    (coordinateFieldBasis hV c hW) i (η.chartEval) s

/-- The families commute with maps of the values. -/
theorem chartEquiv_mapValues (φ : N ⟶ N') (η : RelativeForm (𝟙 X) N i W)
    (s : Set.powersetCard (Fin n) i) :
    chartEquiv hV c hW (mapValues φ η) s = (φ.app W).hom (chartEquiv hV c hW η s) := by
  rw [chartEquiv_apply, chartEquiv_apply, chartEval_mapValues]

/-- The families commute with restriction. -/
theorem chartEquiv_restrict (h : W' ≤ W) (η : RelativeForm (𝟙 X) N i W)
    (s : Set.powersetCard (Fin n) i) :
    chartEquiv hV c (h.trans hW) (restrict h η) s =
      restrictModuleSection N h (chartEquiv hV c hW η s) := by
  rw [chartEquiv_apply, chartEquiv_apply, ← chartEval_restrict h η]
  exact congrArg _ (restrictVectorField_chartTuple hV c hW h s).symm

/-- The families are linear over the functions. -/
theorem chartEquiv_smul (a : Γ(X.left, W)) (η : RelativeForm (𝟙 X) N i W)
    (s : Set.powersetCard (Fin n) i) :
    chartEquiv hV c hW (a • η) s = a • chartEquiv hV c hW η s := by
  refine (chartEquiv_apply hV c hW (a • η) s).trans
    ((smul_eval a η (selfDomain W) (chartTuple hV c hW s)).trans ?_)
  refine congrArg₂ (fun (b : Γ(X.left, W)) (x : Γ(N, W)) => b • x) ?_
    (chartEquiv_apply hV c hW η s).symm
  exact ConcreteCategory.congr_hom (X.left.presheaf.map_id (op W)) a

end RelativeForm

end SatakeTheory.RankOne.ClassicalLanglands

end
