/-
Tensoring with an object on the left as a module endofunctor of augmented objects.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.Regular
import Canon.HigherFusion.FusionTwo.LinearEnd
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Action

/-!
# Alpha induction on augmented objects

Tensoring on the left with an object `x` of a braided monoidal 2-category preserves augmented
objects and compatible 1-morphisms, and so does its comparison with the action. All cells and
equations are those of the regular module.

## Main definitions

* `FarTopology.Fusion.algActFunctor`: `Y ↦ x ⊗ Y` as a module endofunctor of `algModule`.
* `FarTopology.Fusion.algActEnd`: it as an object of `LinearModuleEnd`.

## Main results

* `FarTopology.Fusion.algActFunctor_isLinear`: it is linear.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator}

variable (β) in
/-- The comparison on augmented objects: the same composite taken there. -/
def algActApp (x c : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    (algModule MB μ η).actObj c ((algModule MB μ η).actObj x m) ⟶
      (algModule MB μ η).actObj x ((algModule MB μ η).actObj c m) :=
  (algModule MB μ η).assoc.inv.app ((c, x), m) ≫
    (algModule MB μ η).actHom (β.bApp c x) (𝟙 m) ≫ (algModule MB μ η).assocApp x c m

/-- It is an equivalence. -/
theorem isEquivalence_algActApp (x c : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    Bicategory.IsEquivalence (algActApp β x c m) := by
  refine IsEquivalence.comp ?_ (IsEquivalence.comp ?_
    ((algModule MB μ η).isEquivalence_assocApp x c m))
  · exact ⟨(algModule MB μ η).assocApp c x m,
      ⟨(modAppIso (algModule MB μ η).assoc.counit ((c, x), m)).symm⟩,
      ⟨((algModule MB μ η).assocUnit c x m).symm⟩⟩
  · exact SymBicatGeneral.isEquivalence_pseudofunctor_map
      ((algModule MB μ η).freePseudofunctor m) (isEquivalence_bApp β c x)

variable (H : Hexagonators β)

/-- The comparisons as a transformation. -/
def algActχ (x : B) : ((Pseudofunctor.id B).prod ((algModule MB μ η).actBy x)).comp
    (algModule MB μ η).act ⟶ (algModule MB μ η).act.comp ((algModule MB μ η).actBy x) where
  app p := algActApp β x p.1 p.2
  naturality f := TransMonad.isoMk (actAppNat β x f.1 f.2.1)
  naturality_naturality {_ _ f g} θ :=
    (regularAct x H).χ.naturality_naturality (f := f.1 ×ₘ f.2.1) (g := g.1 ×ₘ g.2.1)
      (θ.1 ×ₘ θ.2)
  naturality_id p := (regularAct x H).χ.naturality_id (p.1, p.2.obj)
  naturality_comp f g :=
    (regularAct x H).χ.naturality_comp (f.1 ×ₘ f.2.1) (g.1 ×ₘ g.2.1)

/-- The data of alpha induction on augmented objects. -/
def algActData (x : B) : ModuleTwoFunctorData (algModule MB μ η) (algModule MB μ η) where
  toPseudofunctor := (algModule MB μ η).actBy x
  χ := algActχ H x
  χ_isEquivalence p := by
    obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := isEquivalence_algActApp (β := β) x p.1 p.2
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit i j, rfl⟩

/-- The associativity cell of alpha induction. -/
def algActω (x c d : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    (algActData H x).AssocCell c d m :=
  TransMonad.isoMk ((regularAct x H).ω c d m.obj)

/-- The unit cell of alpha induction. -/
def algActγ (x : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    (algActData H x).UnitCell m :=
  TransMonad.isoMk ((regularAct x H).γ m.obj)

/-- The unit cells form a modification. -/
theorem algActγ_naturality (x : B) {m m' : (endMonad MB.toTensorAssociator μ η).Alg} (y : m ⟶ m') :
    (algModule MB μ η).actHom (𝟙 MB.tensorUnit.unit) ((algActData H x).map y) ◁
          (algActγ H x m').hom ≫
        (pasteNat ((algActData H x).χNat (𝟙 MB.tensorUnit.unit) y)
          ((algActData H x).toPseudofunctor.mapSquare ((algModule MB μ η).unitNat y))).hom =
      ((algModule MB μ η).unitNat ((algActData H x).map y)).hom ≫
        (algActγ H x m).hom ▷ (algActData H x).map y :=
  (regularAct x H).γ_naturality y.1

-- The equation is checked against that of the regular module cell by cell.
set_option maxHeartbeats 400000 in
/-- The associativity cells form a modification. -/
theorem algActω_naturality (x : B) {c d c' d' : B} {m m' : (endMonad MB.toTensorAssociator μ η).Alg}
    (f : c ⟶ c') (g : d ⟶ d') (y : m ⟶ m') :
    (algModule MB μ η).actHom (MB.tensorHom f g) ((algActData H x).map y) ◁
          (algActω H x c' d' m').hom ≫
        (pasteNat ((algModule MB μ η).assocNat f g ((algActData H x).map y))
          (pasteNat ((algModule MB μ η).actNat (idNat f) ((algActData H x).χNat g y))
            ((algActData H x).χNat f ((algModule MB μ η).actHom g y)))).hom =
      (pasteNat ((algActData H x).χNat (MB.tensorHom f g) y)
          ((algActData H x).toPseudofunctor.mapSquare ((algModule MB μ η).assocNat f g y))).hom ≫
        (algActω H x c d m).hom ▷
          (algActData H x).map ((algModule MB μ η).actHom f ((algModule MB μ η).actHom g y)) :=
  (regularAct x H).ω_naturality f g y.1

/-- The equation at `(a, b, c, m)`. -/
theorem algAct_assocAxiom (x : B) :
    (algActData (μ := μ) (η := η) H x).AssocAxiom (algActω H x) := by
  intro c d d' m
  have h := (regularAct x H).assoc_axiom c d d' m.obj
  simp only [ModuleTwoFunctorData.assocSource, ModuleTwoFunctorData.assocTarget,
    Pseudofunctor.mapComp₃, bicategoricalComp, BicategoricalCoherence.iso,
    ActionData.actComp, ActionData.actHomIso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom] at h ⊢
  exact h

/-- The equation at `(a, I, m)`. -/
theorem algAct_unitAxiom (x : B) :
    (algActData (μ := μ) (η := η) H x).UnitAxiom (algActω H x) (algActγ H x) := by
  intro c m
  have h := (regularAct x H).unit_axiom c m.obj
  simp only [bicategoricalComp, BicategoricalCoherence.iso,
    ActionData.actComp, ActionData.actHomIso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom] at h ⊢
  exact h

/-- **Alpha induction**: `Y ↦ x ⊗ Y` as a module endofunctor of augmented objects. -/
def algActFunctor (x : B) : ModuleTwoFunctor (algModule MB μ η) (algModule MB μ η) where
  toModuleTwoFunctorData := algActData H x
  ω := algActω H x
  ω_naturality := algActω_naturality H x
  γ := algActγ H x
  γ_naturality := algActγ_naturality H x
  assoc_axiom := algAct_assocAxiom H x
  unit_axiom := algAct_unitAxiom H x

variable (k : Type w₀) [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] (hlin : MB.IsLinear k)

include hlin in
/-- Alpha induction is linear. -/
theorem algActFunctor_isLinear (x : B) :
    (algActFunctor (μ := μ) (η := η) H x).toPseudofunctor.IsLinear k := by
  have h {p q : B} {f g : p ⟶ q} (θ θ' : f ⟶ g) (r : k) :=
    hlin.map₂_add_smul_right (𝟙 (𝟙 x)) θ θ' r
  refine ⟨fun p q => ⟨fun {f g θ θ'} => ?_⟩, fun p q => ⟨fun {f g} θ r => ?_⟩⟩
  · change MB.tensorHom₂ (𝟙 (𝟙 x)) (θ + θ') =
      MB.tensorHom₂ (𝟙 (𝟙 x)) θ + MB.tensorHom₂ (𝟙 (𝟙 x)) θ'
    simpa using h (f := f.1) (g := g.1) θ θ' 1
  · change MB.tensorHom₂ (𝟙 (𝟙 x)) (r • θ) = r • MB.tensorHom₂ (𝟙 (𝟙 x)) θ
    have h₀ := h (f := f.1) (g := g.1) 0 0 1
    simp only [one_smul, add_zero, left_eq_add] at h₀
    simpa [h₀] using h (f := f.1) (g := g.1) 0 θ r

/-- Alpha induction as an object of the linear module endofunctors. -/
def algActEnd (x : B) : LinearModuleEnd k (algModule MB μ η) :=
  ⟨algActFunctor H x, algActFunctor_isLinear H k hlin x⟩

end FarTopology.Fusion
