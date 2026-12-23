import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Exact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantPresheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.RankOneSequences
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TwistMaps
import Canon.StatementNotions.WebsterWilliamson.Charts.HalfTwist

/-!
# Maps from the restriction of a constant sheaf of rank one

Let `O(u)` be the constant sheaf on the charts with values in a ring, with Frobenius acting by a
unit `u`. The maps from its restriction to a chart `X`, extended by zero, to a sheaf `V` are the
sections of `V` over `X`. This is compatible with the maps of charts if `V` is twisted by the
inverse of `u`.

## Main definitions and results

* `WebsterWilliamson.bijective_restrictedUnit`, `WebsterWilliamson.map_restrictedUnit`
-/

open CategoryTheory MonoidalCategory Opposite TensorProduct

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

section

variable {C : Type 1} [Category.{0} C] {R : Type} [CommRing R] {X Y : C}

/-- The maps from the linear combinations of the maps to `X` to a presheaf are its sections over
`X`. -/
theorem bijective_freeYoneda (E : Cᵒᵖ ⥤ ModuleCat.{0} R) : Function.Bijective
    fun f : yoneda.obj X ⋙ ModuleCat.free R ⟶ E ↦ f.app (op X) (ModuleCat.freeMk (𝟙 X)) :=
  ((((ModuleCat.adj R).whiskerRight Cᵒᵖ).homEquiv (yoneda.obj X) E).trans yonedaEquiv).bijective

/-- A map between two objects, as a linear combination. -/
theorem map_freeMk_id (a : X ⟶ Y) :
    (yoneda.obj Y ⋙ ModuleCat.free R).map a.op (ModuleCat.freeMk (𝟙 Y)) =
      (Functor.whiskerRight (yoneda.map a) (ModuleCat.free R)).app (op X)
        (ModuleCat.freeMk (𝟙 X)) := by
  simp

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (u : Rˣ) (X : Chart S F)

/-- The maps between two presheaves are the maps between their twists. -/
def unitTwistHomEquiv (Q E : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R) :
    (Q ⟶ E) ≃ (unitTwistPresheaf u Q ⟶ unitTwistPresheaf u E) where
  toFun φ :=
    { app := φ.app
      naturality _ _ f := (Linear.units_smul_comp ..).trans
        ((congrArg (u ^ f.unop.power • ·) (φ.naturality f)).trans
          (Linear.comp_units_smul ..).symm) }
  invFun φ :=
    { app := φ.app
      naturality _ _ f := smul_left_cancel (u ^ f.unop.power)
        ((Linear.units_smul_comp ..).symm.trans
          ((φ.naturality f).trans (Linear.comp_units_smul ..))) }
  left_inv _ := rfl
  right_inv _ := rfl

variable (S F) in
/-- The constant sheaf with values in `R`, with Frobenius acting by the unit `u`. -/
abbrev valueSheaf : WeilSheaf S F R := locallyConstantSheaf F (constantValues R) (scalarAut _ u) ∅

/-- The tensor product of the constant sheaf with the linear combinations of the maps to `X`. -/
abbrev valueTensor : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R :=
  (yoneda.obj X ⋙ ModuleCat.free R) ⊗ (valueSheaf S F u).obj

/-- The map from the linear combinations of the maps to `X` to their tensor product with the
constant sheaf. -/
def freeToTensor :
    yoneda.obj X ⋙ ModuleCat.free R ⟶ unitTwistPresheaf u⁻¹ (valueTensor u X) where
  app Y := ModuleCat.ofHom ((TensorProduct.mk R (ModuleCat.free R |>.obj (Y.unop ⟶ X))
    (LocallyConstant (Y.unop.locus (∅ : Set (SemiInvariant S))) R)).flip (.const _ (1 : R)))
  naturality Y Y' f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    let K := (valueSheaf S F u).obj
    let x' : (ModuleCat.free R).obj (Y'.unop ⟶ X) := (yoneda.obj X ⋙ ModuleCat.free R).map f x
    let o (Y : (Chart S F)ᵒᵖ) : K.obj Y := (.const _ 1 : LocallyConstant (Y.unop.locus ∅) R)
    have h : K.map f (o Y) = (u ^ f.unop.power : Rˣ).1 • o Y' :=
      LocallyConstant.ext fun P ↦ valueMap_scalarAut (M := constantValues R) u f.unop (1 : R)
    change x' ⊗ₜ[R] o Y' = (u⁻¹ ^ f.unop.power : Rˣ).1 • (x' ⊗ₜ[R] K.map f (o Y))
    rw [h, TensorProduct.tmul_smul, smul_smul, ← Units.val_mul, ← mul_zpow, inv_mul_cancel,
      one_zpow, Units.val_one, one_smul]

instance : Presheaf.IsLocallyInjective (etaleTopology S F) (freeToTensor u X) where
  equalizerSieve_mem {p} x y h P := by
    let V := (ModuleCat.free R).obj (p.unop ⟶ X)
    let e : V ⊗[R] LocallyConstant (p.unop.locus (∅ : Set (SemiInvariant S))) R →ₗ[R] V :=
      (TensorProduct.rid R V).toLinearMap ∘ₗ
        LinearMap.lTensor V (LocallyConstant.evalₗ R ⟨P, fun _ h ↦ h.elim⟩)
    have he (x : V) : e (x ⊗ₜ .const _ 1) = x := by simp [e]
    obtain rfl : x = y := (he x).symm.trans ((congrArg e h).trans (he y))
    exact ⟨_, 𝟙 _, rfl, .id, P, rfl⟩

instance : Presheaf.IsLocallySurjective (etaleTopology S F) (freeToTensor u X) where
  imageSieve_mem {p} s := by
    let c := constantHom (S := S) (F := F) (constantValues R) (scalarAut _ u)
    refine (etaleTopology S F).superset_covering
      (S := Presheaf.imageSieve ((yoneda.obj X ⋙ ModuleCat.free R) ◁ c) s) (fun q f ⟨t, ht⟩ ↦ ?_)
      (Presheaf.imageSieve_mem ..)
    let V := (ModuleCat.free R).obj (q ⟶ X)
    obtain ⟨x, rfl⟩ := (TensorProduct.rid R V).symm.surjective t
    exact ⟨(u⁻¹ ^ f.power : Rˣ).1 • x, (map_smul ((freeToTensor u X).app (op q)).hom _ x).trans
      (congrArg ((u⁻¹ ^ f.power : Rˣ).1 • ·) ht)⟩

/-- The section of the restriction of the constant sheaf to `X` that is `1` over `X`. -/
def restrictedUnit :
    (((extendedRestriction (etaleTopology S F) R).obj X).obj (valueSheaf S F u)).obj.obj (op X) :=
  (toSheafify (etaleTopology S F) (valueTensor u X)).app (op X) ((ModuleCat.freeMk (𝟙 X)) ⊗ₜ[R]
    (.const _ 1 : LocallyConstant (X.locus (∅ : Set (SemiInvariant S))) R))

/-- The maps from the restriction of the constant sheaf to `X`. -/
theorem bijective_restrictedUnit (I : WeilSheaf S F R) : Function.Bijective
    fun f : ((extendedRestriction (etaleTopology S F) R).obj X).obj (valueSheaf S F u) ⟶ I ↦
      f.hom.app (op X) (restrictedUnit u X) := by
  let I' := (unitTwist S F u⁻¹).obj I
  let h₁ := ((sheafificationAdjunction (etaleTopology S F) _).homEquiv (valueTensor u X) I).trans
    (unitTwistHomEquiv u⁻¹ _ _)
  have h₂ := (etaleTopology S F).W_of_isLocallyBijective (freeToTensor u X) I'.obj I'.property
  refine (congrArg Function.Bijective (funext fun f ↦ ?_)).mp
    ((bijective_freeYoneda (X := X) I'.obj).comp (h₂.comp h₁.bijective))
  exact congr(($((sheafificationAdjunction (etaleTopology S F) (ModuleCat.{0} R)).homEquiv_unit
    (X := valueTensor u X) (f := f))).app (op X)
      ((freeToTensor u X).app (op X) (ModuleCat.freeMk (𝟙 X))))

/-- The section is compatible with restrictions. -/
theorem map_restrictedUnit {X Y : Chart S F} (a : X ⟶ Y) :
    let E := extendedRestriction (etaleTopology S F) R
    ((unitTwist S F u⁻¹).obj ((E.obj Y).obj (valueSheaf S F u))).obj.map a.op (restrictedUnit u Y) =
      ((E.map a).app (valueSheaf S F u)).hom.app (op X) (restrictedUnit u X) := by
  let t := toSheafify (etaleTopology S F) (valueTensor u Y)
  let b : valueTensor u X ⟶ valueTensor u Y :=
    (Functor.whiskerRight (yoneda.map a) (ModuleCat.free R)) ▷ (valueSheaf S F u).obj
  let o (X : Chart S F) := (freeToTensor u X).app (op X) (ModuleCat.freeMk (𝟙 X))
  have h₁ : t.app (op X) ((valueTensor u Y).map a.op (o Y)) =
      (sheafify (etaleTopology S F) (valueTensor u Y)).map a.op (restrictedUnit u Y) :=
    congr($(t.naturality a.op) _)
  have h₂ := congr($((freeToTensor u Y).naturality a.op) (ModuleCat.freeMk (𝟙 Y)))
  have h₃ := congr(($(toSheafify_naturality (etaleTopology S F) b)).app (op X) (o X))
  refine Eq.trans ?_ h₃
  refine (congrArg ((u⁻¹ ^ a.power : Rˣ).1 • ·) h₁.symm).trans
    ((map_smul (t.app (op X)).hom _ _).symm.trans (congrArg (t.app (op X)) ?_))
  exact h₂.symm.trans (congrArg ((freeToTensor u Y).app (op X)) (map_freeMk_id a))

end WebsterWilliamson
