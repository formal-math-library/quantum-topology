/-
The twist of a realised lift on the components of a model.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ModelLineators

/-!
# The twist on the components of a model

For a realisation of a lift `L` and a model of its gluing data, the twist `b ⊙ m ≅ L_g b ⊙ m`
composed with the lineators gives `q m ⊗ ι b ≅ ι (L_g b) ⊗ q m` on the component of degree `g`.

* `TensorCat.LiftRealisation.twistExchange`: the isomorphism.
* `TensorCat.LiftRealisation.twistExchange_left`, `twistExchange_right`: its values at `a ⊙ m`.
* `TensorCat.LiftRealisation.twistExchange_monoidal`: it is monoidal in `b`.
* `TensorCat.LiftRealisation.twistExchange_comparison`: its value on a product.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear
  Functor.LaxRightLinear Functor.OplaxRightLinear GradedExtension ModuleGluingData.Model

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]

/-- The middle associator of a module category through the reversed braiding. -/
theorem SemisimpleModuleCat.revBimod_middle (M : SemisimpleModuleCat k C) (c : C.carrier)
    (m : M.revBimod.carrier) (d : C.carrier) :
    (BimoduleCategory.middleAssocIso c m d).hom =
      (αₗ d c m).inv ≫ (β_ d c).hom ⊵ₗ m ≫ (αₗ c d m).hom := by
  change (αₗ d c (show M.carrier from m)).inv ≫ (β_ d c).hom ⊵ₗ _ ≫ (αₗ c d _).hom = _
  rfl

variable {G : Type t} [Group G] [IsSemisimple C.carrier]
  {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}

namespace LiftRealisation

variable {R : LiftRealisation L}
  {a : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
    (q' : g * hl = m),
    BimodClass.AssocIso (R.product p) (R.product p') (R.product q) (R.product q')}
  {ha : ∀ {g h l n gh hl ln ghl hln m : G} (p₁ : g * h = gh) (p₂ : h * l = hl)
    (p₃ : l * n = ln) (p₄ : gh * l = ghl) (p₅ : g * hl = ghl) (p₆ : hl * n = hln)
    (p₇ : h * ln = hln) (p₈ : ghl * n = m) (p₉ : gh * ln = m) (p₁₀ : g * hln = m)
    (b₁ : (R.module g).revBimod.carrier) (b₂ : (R.module h).revBimod.carrier)
    (b₃ : (R.module l).revBimod.carrier) (b₄ : (R.module n).revBimod.carrier),
    ((a p₄ p₃ p₈ p₉).iso (((R.product p₁).functor.functor.obj b₁).obj b₂) b₃ b₄).hom ≫
        ((a p₁ p₇ p₉ p₁₀).iso b₁ b₂ (((R.product p₃).functor.functor.obj b₃).obj b₄)).hom =
      ((R.product p₈).functor.functor.map ((a p₁ p₂ p₄ p₅).iso b₁ b₂ b₃).hom).app b₄ ≫
        ((a p₅ p₆ p₈ p₁₀).iso b₁ (((R.product p₂).functor.functor.obj b₂).obj b₃) b₄).hom ≫
          ((R.product p₁₀).functor.functor.obj b₁).map ((a p₂ p₃ p₆ p₇).iso b₂ b₃ b₄).hom}
  (P : (R.gluingData a ha).Model)

/-- The twist at `m ⊙ a`. -/
theorem twist_action_right (g : G) (b c : C.carrier) (m : (R.module g).revBimod.carrier) :
    (R.twist g b (m ⊙ᵣ c :)).hom =
      ((αᵣ m c b).inv ≫ m ⊴ᵣ (β_ c b).hom ≫ (αᵣ m b c).hom ≫
        (show (b ⊙ₗ m : (R.module g).revBimod.carrier) ⟶ (autFunctor L g).obj b ⊙ₗ m from
          (R.twist g b m).hom) ⊵ᵣ c ≫
        (BimoduleCategory.middleAssocIso ((autFunctor L g).obj b) m c).hom :) := by
  let m₀ : (R.module g).carrier := m
  change (R.twist g b (c ⊙ₗ m₀)).hom = ((αₗ b c m₀).inv ≫ (β_ b c).hom ⊵ₗ m₀) ≫
    (β_ c b).hom ⊵ₗ m₀ ≫ ((β_ c b).inv ⊵ₗ m₀ ≫ (αₗ c b m₀).hom) ≫ c ⊴ₗ (R.twist g b m₀).hom ≫
      (αₗ c ((autFunctor L g).obj b) m₀).inv ≫ (β_ c ((autFunctor L g).obj b)).hom ⊵ₗ m₀ ≫
        (αₗ ((autFunctor L g).obj b) c m₀).hom
  rw [R.twist_action g b c m₀]
  simp

/-- The twist at `b ⊗ b'`. -/
theorem twist_tensor_revBimod (g : G) (b b' : C.carrier) (m : (R.module g).revBimod.carrier) :
    (R.twist g (b ⊗ b') m).hom =
      ((αᵣ m b b').hom ≫
        (show (b ⊙ₗ m : (R.module g).revBimod.carrier) ⟶ (autFunctor L g).obj b ⊙ₗ m from
          (R.twist g b m).hom) ⊵ᵣ b' ≫
        (BimoduleCategory.middleAssocIso ((autFunctor L g).obj b) m b').hom ≫
          (autFunctor L g).obj b ⊴ₗ (R.twist g b' m).hom ≫
            (αₗ ((autFunctor L g).obj b) ((autFunctor L g).obj b') m).inv ≫
              μ (autFunctor L g) b b' ⊵ₗ m :) := by
  let m₀ : (R.module g).carrier := m
  change (R.twist g (b ⊗ b') m₀).hom = ((β_ b' b).inv ⊵ₗ m₀ ≫ (αₗ b' b m₀).hom) ≫
    b' ⊴ₗ (R.twist g b m₀).hom ≫ ((αₗ b' ((autFunctor L g).obj b) m₀).inv ≫
      (β_ b' ((autFunctor L g).obj b)).hom ⊵ₗ m₀ ≫ (αₗ ((autFunctor L g).obj b) b' m₀).hom) ≫
        (autFunctor L g).obj b ⊴ₗ (R.twist g b' m₀).hom ≫
          (αₗ ((autFunctor L g).obj b) ((autFunctor L g).obj b') m₀).inv ≫
            μ (autFunctor L g) b b' ⊵ₗ m₀
  rw [R.twist_tensor g b b' m₀]
  simp only [Category.assoc]

/-- The isomorphism `q m ⊗ ι b ≅ ι (L_g b) ⊗ q m` given by the twist and the lineators. -/
def twistExchange (g : G) (b : C.carrier) (m : (R.module g).revBimod.carrier) :
    (P.compFunctor g).obj m ⊗ P.extension.incl.obj b ≅
      P.extension.incl.obj ((autFunctor L g).obj b) ⊗ (P.compFunctor g).obj m :=
  (asIso (rightLineator (P.comp g) m b)).symm ≪≫
    (P.compFunctor g).mapIso (R.twist g b m) ≪≫
      (asIso (leftLineator (P.comp g) ((autFunctor L g).obj b) m) :
        (P.compFunctor g).obj ((autFunctor L g).obj b ⊙ₗ m) ≅
          P.extension.incl.obj ((autFunctor L g).obj b) ⊗ (P.compFunctor g).obj m)

/-- The right lineator followed by the exchange is the twist followed by the left lineator. -/
theorem rightLineator_twistExchange (g : G) (b : C.carrier) (m : (R.module g).revBimod.carrier) :
    rightLineator (P.comp g) m b ≫ (twistExchange P g b m).hom =
      (P.compFunctor g).map (R.twist g b m).hom ≫
        leftLineator (P.comp g) ((autFunctor L g).obj b) m :=
  (asIso (rightLineator (P.comp g) m b)).hom_inv_id_assoc _

/-- It is natural in `m`. -/
theorem twistExchange_naturality (g : G) (b : C.carrier)
    {m m' : (R.module g).revBimod.carrier} (f : m ⟶ m') :
    (P.compFunctor g).map f ▷ P.extension.incl.obj b ≫ (twistExchange P g b m').hom =
      (twistExchange P g b m).hom ≫
        P.extension.incl.obj ((autFunctor L g).obj b) ◁ (P.compFunctor g).map f := by
  have h := R.twist_naturality g (𝟙 b) f
  erw [CategoryTheory.Functor.map_id, MonoidalLeftAction.id_actionHom,
    MonoidalLeftAction.id_actionHom] at h
  rw [← cancel_epi (rightLineator (P.comp g) m b)]
  erw [← reassoc_of% rightLineator_naturality (P.comp g) f b, rightLineator_twistExchange,
    reassoc_of% rightLineator_twistExchange P g b m,
    Category.assoc, ← leftLineator_naturality (P.comp g) ((autFunctor L g).obj b) f,
    ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc]
  exact congrArg (· ≫ _) (congrArg (P.compFunctor g).map h)

/-- It is natural in `b`. -/
theorem twistExchange_naturality_obj (g : G) {b b' : C.carrier} (f : b ⟶ b')
    (m : (R.module g).revBimod.carrier) :
    (P.compFunctor g).obj m ◁ P.extension.incl.map f ≫ (twistExchange P g b' m).hom =
      (twistExchange P g b m).hom ≫
        P.extension.incl.map ((autFunctor L g).map f) ▷ (P.compFunctor g).obj m := by
  have h := R.twist_naturality g f (𝟙 (show (R.module g).carrier from m))
  rw [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionHom_id] at h
  rw [← cancel_epi (rightLineator (P.comp g) m b)]
  erw [← reassoc_of% δᵣ_naturality_right (P.comp g).toFunctor m f, rightLineator_twistExchange,
    reassoc_of% rightLineator_twistExchange P g b m,
    Category.assoc, ← δₗ_naturality_left (P.comp g).toFunctor ((autFunctor L g).map f) m,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  exact congrArg (· ≫ _) (congrArg (P.compFunctor g).map h)

/-- At `a ⊙ m`, through the left lineator: the twist at `m` and the double braiding. -/
theorem twistExchange_left (g : G) (b c : C.carrier) (m : (R.module g).revBimod.carrier) :
    leftLineator (P.comp g) c m ▷ P.extension.incl.obj b ≫ (α_ _ _ _).hom ≫
        P.extension.incl.obj c ◁ (twistExchange P g b m).hom ≫ (α_ _ _ _).inv ≫
          (μ P.extension.incl c ((autFunctor L g).obj b) ≫
            P.extension.incl.map (β_ c ((autFunctor L g).obj b)).hom ≫
              δ P.extension.incl ((autFunctor L g).obj b) c) ▷ (P.compFunctor g).obj m ≫
            (α_ _ _ _).hom =
      (twistExchange P g b (c ⊙ₗ m)).hom ≫
        P.extension.incl.obj ((autFunctor L g).obj b) ◁ leftLineator (P.comp g) c m := by
  rw [← cancel_epi (rightLineator (P.comp g) (c ⊙ₗ m) b)]
  erw [reassoc_of% rightLineator_twistExchange P g b (c ⊙ₗ m),
    ← reassoc_of% P.lineator_middle g c b m, ← whiskerLeft_comp_assoc,
    rightLineator_twistExchange P g b m]
  set d := (autFunctor L g).obj b
  have hr : leftLineator (P.comp g) c (d ⊙ₗ m) ≫
      P.extension.incl.obj c ◁ leftLineator (P.comp g) d m ≫ (α_ _ _ _).inv =
      (P.compFunctor g).map (αₗ c d m).inv ≫ leftLineator (P.comp g) (c ⊗ d) m ≫
        δ P.extension.incl c d ▷ (P.compFunctor g).obj m := by
    rw [← cancel_epi ((P.compFunctor g).map (αₗ c d m).hom),
      ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    erw [← reassoc_of% P.leftLineator_tensor g c d m, Iso.hom_inv_id, Category.comp_id]
  have hn : leftLineator (P.comp g) (c ⊗ d) m ≫
      P.extension.incl.map (β_ c d).hom ▷ (P.compFunctor g).obj m =
      (P.compFunctor g).map ((β_ c d).hom ⊵ₗ m) ≫ leftLineator (P.comp g) (d ⊗ c) m :=
    (δₗ_naturality_left (P.comp g).toFunctor (β_ c d).hom m).symm
  erw [whiskerLeft_comp_assoc, ← reassoc_of% leftLineator_naturality (P.comp g) c (R.twist g b m).hom,
    reassoc_of% hr]
  erw [← comp_whiskerRight_assoc, Functor.Monoidal.δ_μ_assoc, comp_whiskerRight_assoc,
    reassoc_of% hn, P.leftLineator_tensor g d c m, R.twist_action g b c m,
    SemisimpleModuleCat.revBimod_middle, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  repeat erw [Category.assoc]
  rfl

/-- At `a ⊙ m`, through the right lineator: the twist at `m` and the braiding. -/
theorem twistExchange_right (g : G) (b c : C.carrier) (m : (R.module g).revBimod.carrier) :
    rightLineator (P.comp g) m c ▷ P.extension.incl.obj b ≫ (α_ _ _ _).hom ≫
        (P.compFunctor g).obj m ◁ (μ P.extension.incl c b ≫ P.extension.incl.map (β_ c b).hom ≫
          δ P.extension.incl b c) ≫ (α_ _ _ _).inv ≫
            (twistExchange P g b m).hom ▷ P.extension.incl.obj c ≫ (α_ _ _ _).hom =
      (twistExchange P g b (m ⊙ᵣ c)).hom ≫
        P.extension.incl.obj ((autFunctor L g).obj b) ◁ rightLineator (P.comp g) m c := by
  rw [← cancel_epi (rightLineator (P.comp g) (m ⊙ᵣ c) b)]
  set d := (autFunctor L g).obj b
  have hr : rightLineator (P.comp g) (m ⊙ᵣ c) b ≫
      rightLineator (P.comp g) m c ▷ P.extension.incl.obj b ≫ (α_ _ _ _).hom =
      (P.compFunctor g).map (αᵣ m c b).inv ≫ rightLineator (P.comp g) m (c ⊗ b) ≫
        (P.compFunctor g).obj m ◁ δ P.extension.incl c b := by
    rw [← cancel_epi ((P.compFunctor g).map (αᵣ m c b).hom),
      ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    erw [← reassoc_of% P.rightLineator_tensor g c b m, Iso.inv_hom_id, Category.comp_id]
  have hn : rightLineator (P.comp g) m (c ⊗ b) ≫
      (P.compFunctor g).obj m ◁ P.extension.incl.map (β_ c b).hom =
      (P.compFunctor g).map (m ⊴ᵣ (β_ c b).hom) ≫ rightLineator (P.comp g) m (b ⊗ c) :=
    (δᵣ_naturality_right (P.comp g).toFunctor m (β_ c b).hom).symm
  erw [reassoc_of% hr, ← whiskerLeft_comp_assoc, Functor.Monoidal.δ_μ_assoc,
    whiskerLeft_comp_assoc, reassoc_of% hn, reassoc_of% P.rightLineator_tensor g b c m,
    ← comp_whiskerRight_assoc, rightLineator_twistExchange P g b m, comp_whiskerRight_assoc,
    ← reassoc_of% rightLineator_naturality (P.comp g) (R.twist g b m).hom c,
    ← P.lineator_middle g d c m,
    reassoc_of% rightLineator_twistExchange P g b (m ⊙ᵣ c), ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  refine ((congrArg (fun u => (P.compFunctor g).map u ≫ _) ?_).trans (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (twist_action_right (R := R) g b c m).symm
  erw [Category.assoc, Category.assoc, Category.assoc]
  rfl

/-- It is monoidal in `b`. -/
theorem twistExchange_monoidal (g : G) (b b' : C.carrier) (m : (R.module g).revBimod.carrier) :
    ((α_ _ _ _).inv ≫ (twistExchange P g b m).hom ▷ P.extension.incl.obj b' ≫ (α_ _ _ _).hom ≫
        P.extension.incl.obj ((autFunctor L g).obj b) ◁ (twistExchange P g b' m).hom ≫
          (α_ _ _ _).inv) ≫
        (μ P.extension.incl _ _ ≫ P.extension.incl.map (μ (autFunctor L g) b b')) ▷
          (P.compFunctor g).obj m =
      (P.compFunctor g).obj m ◁ μ P.extension.incl b b' ≫
        (twistExchange P g (b ⊗ b') m).hom := by
  set d := (autFunctor L g).obj b
  set d' := (autFunctor L g).obj b'
  rw [← cancel_epi (rightLineator (P.comp g) m (b ⊗ b') ≫
    (P.compFunctor g).obj m ◁ δ P.extension.incl b b')]
  simp only [Category.assoc]
  have hr : leftLineator (P.comp g) d (d' ⊙ₗ m) ≫
      P.extension.incl.obj d ◁ leftLineator (P.comp g) d' m ≫ (α_ _ _ _).inv =
      (P.compFunctor g).map (αₗ d d' m).inv ≫ leftLineator (P.comp g) (d ⊗ d') m ≫
        δ P.extension.incl d d' ▷ (P.compFunctor g).obj m := by
    rw [← cancel_epi ((P.compFunctor g).map (αₗ d d' m).hom),
      ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    erw [← reassoc_of% P.leftLineator_tensor g d d' m, Iso.hom_inv_id, Category.comp_id]
  have hn : leftLineator (P.comp g) (d ⊗ d') m ≫
      P.extension.incl.map (μ (autFunctor L g) b b') ▷ (P.compFunctor g).obj m =
      (P.compFunctor g).map (μ (autFunctor L g) b b' ⊵ₗ m) ≫
        leftLineator (P.comp g) ((autFunctor L g).obj (b ⊗ b')) m :=
    (δₗ_naturality_left (P.comp g).toFunctor (μ (autFunctor L g) b b') m).symm
  erw [← whiskerLeft_comp_assoc, Functor.Monoidal.δ_μ, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, rightLineator_twistExchange P g (b ⊗ b') m,
    reassoc_of% P.rightLineator_tensor g b b' m,
    ← comp_whiskerRight_assoc, rightLineator_twistExchange P g b m, comp_whiskerRight_assoc,
    ← reassoc_of% rightLineator_naturality (P.comp g) (R.twist g b m).hom b',
    ← reassoc_of% P.lineator_middle g d b' m, ← whiskerLeft_comp_assoc,
    rightLineator_twistExchange P g b' m, whiskerLeft_comp_assoc,
    ← reassoc_of% leftLineator_naturality (P.comp g) d (R.twist g b' m).hom, reassoc_of% hr,
    ← comp_whiskerRight, Functor.Monoidal.δ_μ_assoc, hn,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  refine congrArg (fun u => (P.compFunctor g).map u ≫ _) ?_
  refine Eq.trans ?_ (twist_tensor_revBimod (R := R) g b b' m).symm
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  rfl

/-- On a product it is made from those of the factors and the tensorator of `L`. -/
theorem twistExchange_comparison {g h f : G} (e : g * h = f) (b : C.carrier)
    (m : (R.module g).revBimod.carrier) (n : (R.module h).revBimod.carrier) :
    ((P.comparison e).iso m n).hom ▷ P.extension.incl.obj b ≫ (α_ _ _ _).hom ≫
        (P.compFunctor g).obj m ◁ (twistExchange P h b n).hom ≫ (α_ _ _ _).inv ≫
          (twistExchange P g ((autFunctor L h).obj b) m).hom ▷ (P.compFunctor h).obj n ≫
            (α_ _ _ _).hom ≫ P.extension.incl.map (autTensorator L e b) ▷ _ =
      (twistExchange P f b (((R.product e).functor.functor.obj m).obj n)).hom ≫
        P.extension.incl.obj ((autFunctor L f).obj b) ◁ ((P.comparison e).iso m n).hom := by
  set d := (autFunctor L h).obj b
  set c := (autFunctor L g).obj d
  let P' := ((R.product e).functor.functor.obj m).obj n
  rw [← cancel_epi ((P.compFunctor f).map (δᵣ ((R.product e).functor.functor.obj m) n b) ≫
    rightLineator (P.comp f) P' b)]
  simp only [Category.assoc]
  have hl : leftLineator (P.comp f) c P' ≫
      P.extension.incl.obj c ◁ ((P.comparison e).iso m n).hom ≫
        P.extension.incl.map (autTensorator L e b) ▷ _ =
      (P.compFunctor f).map (autTensorator L e b ⊵ₗ P') ≫
        leftLineator (P.comp f) ((autFunctor L f).obj b) P' ≫
          P.extension.incl.obj ((autFunctor L f).obj b) ◁ ((P.comparison e).iso m n).hom := by
    erw [whisker_exchange, reassoc_of% δₗ_naturality_left (P.comp f).toFunctor
      (autTensorator L e b) P']
    rfl
  have hb : ((P.comparison e).iso m (d ⊙ₗ n)).hom ≫
      (P.compFunctor g).obj m ◁ leftLineator (P.comp h) d n ≫ (α_ _ _ _).inv =
      (P.compFunctor f).map ((R.product e).functor.balancing m d n).inv ≫
        ((P.comparison e).iso (m ⊙ᵣ d) n).hom ≫
          rightLineator (P.comp g) m d ▷ (P.compFunctor h).obj n := by
    rw [← cancel_epi ((P.compFunctor f).map ((R.product e).functor.balancing m d n).hom),
      ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    erw [reassoc_of% (P.comparison e).balancing m d n, Iso.hom_inv_id, Category.comp_id]
  erw [reassoc_of% (P.comparison e).right m n b, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
    rightLineator_twistExchange P h b n, whiskerLeft_comp_assoc,
    ← reassoc_of% (P.comparison e).naturality_right m (R.twist h b n).hom, reassoc_of% hb,
    ← comp_whiskerRight_assoc, rightLineator_twistExchange P g d m, comp_whiskerRight_assoc,
    ← reassoc_of% (P.comparison e).naturality_left (R.twist g d m).hom n,
    ← reassoc_of% (P.comparison e).left c m n, hl,
    reassoc_of% rightLineator_twistExchange P f b P', ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
  erw [← Functor.map_comp_assoc]
  refine congrArg (fun u => (P.compFunctor f).map u ≫ _) ?_
  erw [R.twist_product e b m n, R.product_isModuleComposite e m b n]
  repeat erw [Category.assoc]
  erw [reassoc_of% Functor.LeftLinear.δₗ_comp_μₗ ((R.product e).functor.functor.flip.obj n) b m,
    Iso.inv_hom_id_assoc]
  rfl

end LiftRealisation

end TensorCat

end
