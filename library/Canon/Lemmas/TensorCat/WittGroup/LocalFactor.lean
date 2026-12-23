/-
Braided functors that trivialise a transparent algebra factor through its local modules.
-/
import Canon.Lemmas.CategoryTheory.KaroubiBraided
import Canon.Lemmas.CategoryTheory.KaroubiMonoidalExtension
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.LocalBridge.Free
import Canon.Lemmas.TensorCat.LocalBridge.Monoidal
import Canon.Lemmas.TensorCat.LocalModule.MonoidalLinear
import Canon.Lemmas.TensorCat.WittGroup.FullyFaithful
import Canon.TensorCat.Condensable

/-!
# Factorisation of a braided functor through local modules

Let `Φ : P ⥤ M` be a braided linear functor between braided fusion categories, `E` a condensable
algebra of `P` centralized by all objects, and `e : Φ E ⟶ 𝟙` a morphism of algebras.

* `TensorCat.FreeMod.lift Φ e`: the monoidal functor on free `E`-modules that sends
  `h : V ⟶ W ⊗ E` to `Φ h` followed by the evaluation of `E` by `e`.
* `TensorCat.LocalMod.evalFunctor`: its extension to local modules, a braided functor to the
  Karoubi envelope of `M`.
* `TensorCat.LocalMod.exists_braided_factorization`: `Φ` factors through the free module functor
  by a faithful braided linear functor `LocalMod E ⥤ M`, which is full when the morphism spaces
  of `M` between values of `Φ` have the dimensions of those between free modules.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents MonoidalCategory MonObj

universe w v v₂ u u₂

namespace TensorCat

namespace FreeMod

section Lift

variable {P : Type u} [Category.{v} P] [MonoidalCategory P]
  {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M]
  (Φ : P ⥤ M) [Φ.Monoidal] {E : P} (e : Φ.obj E ⟶ 𝟙_ M)

/-- The image of the free module on `W` under `Φ`, with its factor `E` evaluated by `e`. -/
def evalAt (W : P) : Φ.obj (W ⊗ E) ⟶ Φ.obj W :=
  Functor.OplaxMonoidal.δ Φ W E ≫ Φ.obj W ◁ e ≫ (ρ_ (Φ.obj W)).hom

/-- Evaluating the factor `E` after the tensorator. -/
@[reassoc]
theorem μ_evalAt (W : P) :
    Functor.LaxMonoidal.μ Φ W E ≫ evalAt Φ e W = Φ.obj W ◁ e ≫ (ρ_ (Φ.obj W)).hom :=
  Functor.Monoidal.μ_δ_assoc _ _ _ _

/-- Evaluating the factor `E` is natural. -/
@[reassoc]
theorem map_whiskerRight_evalAt {V W : P} (a : V ⟶ W) :
    Φ.map (a ▷ E) ≫ evalAt Φ e W = evalAt Φ e V ≫ Φ.map a := by
  simp only [evalAt, Category.assoc]
  rw [← Functor.OplaxMonoidal.δ_natural_left_assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality]

/-- Evaluating the factor `E` is compatible with a left factor. -/
@[reassoc]
theorem μ_associator_inv_evalAt (V W : P) :
    Functor.LaxMonoidal.μ Φ V (W ⊗ E) ≫ Φ.map (α_ V W E).inv ≫ evalAt Φ e (V ⊗ W) =
      Φ.obj V ◁ evalAt Φ e W ≫ Functor.LaxMonoidal.μ Φ V W := by
  rw [← cancel_epi (Φ.obj V ◁ Functor.LaxMonoidal.μ Φ W E),
    ← whiskerLeft_comp_assoc, μ_evalAt]
  have h := Functor.LaxMonoidal.associativity_inv_assoc (F := Φ) V W E (evalAt Φ e (V ⊗ W))
  rw [h, μ_evalAt, ← whisker_exchange_assoc, rightUnitor_naturality]
  monoidal

variable [MonObj E] (he₁ : Functor.LaxMonoidal.ε Φ ≫ Φ.map η[E] ≫ e = 𝟙 (𝟙_ M))
  (he₂ : Functor.LaxMonoidal.μ Φ E E ≫ Φ.map μ[E] ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ M)).hom)

include he₁ in
/-- The unit of a free module evaluates to the identity. -/
theorem map_unit_evalAt (W : P) : Φ.map (unit E W) ≫ evalAt Φ e W = 𝟙 (Φ.obj W) := by
  have h : Φ.map η[E] ≫ e = Functor.OplaxMonoidal.η Φ := by
    rw [← cancel_epi (Functor.LaxMonoidal.ε Φ), he₁, Functor.Monoidal.ε_η]
  simp only [unit, evalAt, Functor.map_comp, Category.assoc]
  rw [← Functor.OplaxMonoidal.δ_natural_right_assoc, ← whiskerLeft_comp_assoc, h,
    ← Functor.OplaxMonoidal.right_unitality_assoc, Iso.inv_hom_id]

include he₂ in
/-- Evaluating after the multiplication of the factors `E` is evaluating twice. -/
@[reassoc]
theorem map_act_evalAt (U : P) :
    Φ.map (act E U) ≫ evalAt Φ e U = evalAt Φ e (U ⊗ E) ≫ evalAt Φ e U := by
  rw [← cancel_epi (Functor.LaxMonoidal.μ Φ (U ⊗ E) E),
    ← cancel_epi (Functor.LaxMonoidal.μ Φ U E ▷ Φ.obj E), act, Functor.map_comp, Category.assoc,
    Functor.LaxMonoidal.associativity_assoc, μ_evalAt_assoc,
    ← Functor.LaxMonoidal.μ_natural_right_assoc, μ_evalAt, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc, Category.assoc, he₂, ← whisker_exchange_assoc,
    rightUnitor_naturality_assoc, μ_evalAt, MonoidalCategory.tensorHom_def']
  monoidal

/-- The functor on free modules induced by a monoidal functor `Φ` and an algebra map
`e : Φ E ⟶ 𝟙`: a morphism `h : V ⟶ W ⊗ E` goes to `Φ h` followed by the evaluation of `E`. -/
def lift : FreeMod E ⥤ M where
  obj V := Φ.obj V.obj
  map {_ W} h := Φ.map h.hom ≫ evalAt Φ e W.obj
  map_id V := map_unit_evalAt Φ e he₁ V.obj
  map_comp {_ W U} f g := by
    simp only [comp_hom, Functor.map_comp, Category.assoc]
    rw [map_act_evalAt Φ e he₂, map_whiskerRight_evalAt_assoc]

/-- The functor on free modules at a morphism. -/
theorem lift_map {V W : FreeMod E} (h : V ⟶ W) :
    (lift Φ e he₁ he₂).map h = Φ.map h.hom ≫ evalAt Φ e W.obj :=
  rfl

/-- The functor on free modules at a morphism of `P` is its image. -/
theorem lift_map_inc {V W : P} (a : V ⟶ W) :
    (lift Φ e he₁ he₂).map (inc a : (of V : FreeMod E) ⟶ of W) = Φ.map a := by
  rw [lift_map, inc_hom, Functor.map_comp, Category.assoc, map_unit_evalAt Φ e he₁,
    Category.comp_id]

/-- The functor on free modules extends `Φ`. -/
def freeLiftIso : free E ⋙ lift Φ e he₁ he₂ ≅ Φ :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
    ((Category.comp_id _).trans (lift_map_inc Φ e he₁ he₂ f)).trans (Category.id_comp _).symm

section Linear

variable [Preadditive P] [MonoidalPreadditive P] [Preadditive M] [Φ.Additive]

/-- The lifted functor is additive. -/
instance lift_additive : (lift Φ e he₁ he₂).Additive where
  map_add {V W f g} := by
    simp only [lift_map, add_hom, Functor.map_add, Preadditive.add_comp]
    rfl

omit [Φ.Additive] in
/-- The functor on free modules is linear. -/
theorem lift_linear (k : Type w) [Semiring k] [Linear k P] [MonoidalLinear k P] [Linear k M]
    [Φ.Linear k] : (lift Φ e he₁ he₂).Linear k where
  map_smul f r := by
    simp only [lift_map, smul_hom, Functor.map_smul, Linear.smul_comp]
    rfl

end Linear

end Lift

section LiftMonoidal

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
  {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M] (Φ : P ⥤ M) [Φ.Monoidal] {E : P}
  (e : Φ.obj E ⟶ 𝟙_ M) [MonObj E] [IsCommMonObj E]
  (he₁ : Functor.LaxMonoidal.ε Φ ≫ Φ.map η[E] ≫ e = 𝟙 (𝟙_ M))
  (he₂ : Functor.LaxMonoidal.μ Φ E E ≫ Φ.map μ[E] ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ M)).hom)
  (hs : ∀ V W : P, Functor.LaxMonoidal.μ Φ (V ⊗ E) W ≫ Φ.map (slide E V W) ≫
    evalAt Φ e (V ⊗ W) = evalAt Φ e V ▷ Φ.obj W ≫ Functor.LaxMonoidal.μ Φ V W)

/-- **The functor on free modules is monoidal**, with the structure morphisms of `Φ`, when
evaluating the factor `E` is compatible with a right factor. -/
@[instance_reducible]
def liftMonoidalOfSlide : (lift Φ e he₁ he₂).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso Φ
      μIso := fun V W => Functor.Monoidal.μIso Φ V.obj W.obj
      μIso_hom_natural_left := fun {V V'} f W => by
        change (Φ.map f.hom ≫ evalAt Φ e V'.obj) ▷ Φ.obj W.obj ≫
            Functor.LaxMonoidal.μ Φ V'.obj W.obj =
          Functor.LaxMonoidal.μ Φ V.obj W.obj ≫
            Φ.map (f.hom ▷ W.obj ≫ slide E V'.obj W.obj) ≫ evalAt Φ e (V'.obj ⊗ W.obj)
        rw [comp_whiskerRight, Category.assoc, ← hs, Functor.map_comp, Category.assoc,
          Functor.LaxMonoidal.μ_natural_left_assoc]
      μIso_hom_natural_right := fun {W W'} V g => by
        change Φ.obj V.obj ◁ (Φ.map g.hom ≫ evalAt Φ e W'.obj) ≫
            Functor.LaxMonoidal.μ Φ V.obj W'.obj =
          Functor.LaxMonoidal.μ Φ V.obj W.obj ≫
            Φ.map (V.obj ◁ g.hom ≫ (α_ V.obj W'.obj E).inv) ≫ evalAt Φ e (V.obj ⊗ W'.obj)
        rw [whiskerLeft_comp, Category.assoc, ← μ_associator_inv_evalAt, Functor.map_comp,
          Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc]
      associativity := fun V W U => by
        change Functor.LaxMonoidal.μ Φ V.obj W.obj ▷ Φ.obj U.obj ≫
            Functor.LaxMonoidal.μ Φ (V.obj ⊗ W.obj) U.obj ≫
              (lift Φ e he₁ he₂).map (inc (α_ V.obj W.obj U.obj).hom) =
          (α_ (Φ.obj V.obj) (Φ.obj W.obj) (Φ.obj U.obj)).hom ≫
            Φ.obj V.obj ◁ Functor.LaxMonoidal.μ Φ W.obj U.obj ≫
              Functor.LaxMonoidal.μ Φ V.obj (W.obj ⊗ U.obj)
        rw [lift_map_inc]
        exact Functor.LaxMonoidal.associativity ..
      left_unitality := fun V => by
        change (λ_ (Φ.obj V.obj)).hom = Functor.LaxMonoidal.ε Φ ▷ Φ.obj V.obj ≫
          Functor.LaxMonoidal.μ Φ (𝟙_ P) V.obj ≫ (lift Φ e he₁ he₂).map (inc (λ_ V.obj).hom)
        rw [lift_map_inc]
        exact Functor.LaxMonoidal.left_unitality ..
      right_unitality := fun V => by
        change (ρ_ (Φ.obj V.obj)).hom = Φ.obj V.obj ◁ Functor.LaxMonoidal.ε Φ ≫
          Functor.LaxMonoidal.μ Φ V.obj (𝟙_ P) ≫ (lift Φ e he₁ he₂).map (inc (ρ_ V.obj).hom)
        rw [lift_map_inc]
        exact Functor.LaxMonoidal.right_unitality .. }

end LiftMonoidal

section LiftBraided

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
  {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M] [BraidedCategory M]
  (Φ : P ⥤ M) [Φ.Braided] {E : P} (e : Φ.obj E ⟶ 𝟙_ M)

/-- Evaluating the factor `E` is compatible with a right factor. -/
theorem μ_slide_evalAt (V W : P) :
    Functor.LaxMonoidal.μ Φ (V ⊗ E) W ≫ Φ.map (slide E V W) ≫ evalAt Φ e (V ⊗ W) =
      evalAt Φ e V ▷ Φ.obj W ≫ Functor.LaxMonoidal.μ Φ V W := by
  have hb : Functor.LaxMonoidal.μ Φ E W ≫ Φ.map (β_ W E).inv =
      (β_ (Φ.obj W) (Φ.obj E)).inv ≫ Functor.LaxMonoidal.μ Φ W E := by
    rw [← cancel_mono (Φ.map (β_ W E).hom), Category.assoc, Category.assoc,
      Functor.LaxBraided.braided, Iso.inv_hom_id_assoc, ← Functor.map_comp, Iso.inv_hom_id,
      Φ.map_id, Category.comp_id]
  rw [← cancel_epi (Functor.LaxMonoidal.μ Φ V E ▷ Φ.obj W), slide, Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc, Functor.LaxMonoidal.associativity_assoc,
    ← Functor.LaxMonoidal.μ_natural_right_assoc, ← whiskerLeft_comp_assoc, hb,
    μ_associator_inv_evalAt, ← whiskerLeft_comp_assoc, Category.assoc, μ_evalAt,
    ← comp_whiskerRight_assoc, μ_evalAt,
    ← BraidedCategory.braiding_inv_naturality_left_assoc, braiding_inv_tensorUnit_right]
  monoidal

variable [MonObj E] [IsCommMonObj E]
  (he₁ : Functor.LaxMonoidal.ε Φ ≫ Φ.map η[E] ≫ e = 𝟙 (𝟙_ M))
  (he₂ : Functor.LaxMonoidal.μ Φ E E ≫ Φ.map μ[E] ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ M)).hom)

/-- The functor on free modules of a braided functor is monoidal. -/
@[instance_reducible]
def liftMonoidal : (lift Φ e he₁ he₂).Monoidal :=
  liftMonoidalOfSlide Φ e he₁ he₂ (μ_slide_evalAt Φ e)

end LiftBraided

end FreeMod

section Braided

attribute [local instance] Karoubi.monoidalCategory Karoubi.braidedCategory

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
  [HasCoequalizers P] [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M] [BraidedCategory M]
  (Φ : P ⥤ M) [Φ.Braided] {E : P} [MonObj E] [IsCommMonObj E] (e : Φ.obj E ⟶ 𝟙_ M)
  (he₁ : Functor.LaxMonoidal.ε Φ ≫ Φ.map η[E] ≫ e = 𝟙 (𝟙_ M))
  (he₂ : Functor.LaxMonoidal.μ Φ E E ≫ Φ.map μ[E] ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ M)).hom)

namespace LocalMod

/-- A monoidal functor `Φ` and an algebra map `Φ E ⟶ 𝟙` send a local module to the Karoubi
envelope of the target: the idempotent of the module is evaluated. -/
noncomputable def evalFunctor (hE : IsSeparableAlgebra E) : LocalMod E ⥤ Karoubi M :=
  toProjMod hE ⋙ (functorExtension₂ (FreeMod E) M).obj (FreeMod.lift Φ e he₁ he₂)

/-- The functor on local modules is monoidal. -/
@[instance_reducible]
noncomputable def evalFunctorMonoidal (hE : IsSeparableAlgebra E) :
    (evalFunctor Φ e he₁ he₂ hE).Monoidal :=
  letI := FreeMod.liftMonoidal Φ e he₁ he₂
  letI := Karoubi.functorExtensionMonoidal (FreeMod.lift Φ e he₁ he₂)
  inferInstanceAs
    (toProjMod hE ⋙ (functorExtension₂ (FreeMod E) M).obj (FreeMod.lift Φ e he₁ he₂)).Monoidal

/-- **The functor on local modules is braided.**  The braiding of `M ⊗_E N` is induced by that of
the underlying objects, and `Φ` preserves the latter. -/
@[instance_reducible]
noncomputable def evalFunctorBraided (hE : IsSeparableAlgebra E) :
    (evalFunctor Φ e he₁ he₂ hE).Braided :=
  letI := evalFunctorMonoidal Φ e he₁ he₂ hE
  { braided := fun X Y => by
      apply Karoubi.Hom.ext
      let K := FreeMod.lift Φ e he₁ he₂
      let g : ∀ U V : LocalMod E, (FreeMod.of (U.X ⊗ V.X) : FreeMod E) ⟶ FreeMod.of (U ⊗ V).X :=
        fun U V => ⟨tensorπ U V ≫ sec hE (U ⊗ V)⟩
      let b : (FreeMod.of (X ⊗ Y).X : FreeMod E) ⟶ FreeMod.of (Y ⊗ X).X :=
        ⟨(β_ X Y).hom.1 ≫ sec hE (Y ⊗ X)⟩
      let pI : ∀ U : LocalMod E, Φ.obj U.X ⟶ Φ.obj U.X := fun U => K.map (idem hE U)
      let q : ∀ U V : LocalMod E, Φ.obj (U.X ⊗ V.X) ⟶ Φ.obj (U ⊗ V).X := fun U V => K.map (g U V)
      let r : Φ.obj (X ⊗ Y).X ⟶ Φ.obj (Y ⊗ X).X := K.map b
      change (((pI X ⊗ₘ pI Y) ≫ Functor.LaxMonoidal.μ Φ X.X Y.X) ≫ q X Y) ≫ r =
        ((pI X ⊗ₘ pI Y) ≫ (β_ (Φ.obj X.X) (Φ.obj Y.X)).hom) ≫
          ((pI Y ⊗ₘ pI X) ≫ Functor.LaxMonoidal.μ Φ Y.X X.X) ≫ q Y X
      have h : g X Y ≫ b = FreeMod.inc (β_ X.X Y.X).hom ≫ g Y X := by
        ext
        rw [FreeMod.comp_hom, FreeMod.inc_comp_hom]
        change (tensorπ X Y ≫ sec hE (X ⊗ Y)) ≫
            ((β_ X Y).hom.1 ≫ sec hE (Y ⊗ X)) ▷ E ≫ FreeMod.act E (Y ⊗ X).X =
          (β_ X.X Y.X).hom ≫ tensorπ Y X ≫ sec hE (Y ⊗ X)
        rw [Category.assoc, comp_sec hE _ (β_ X Y).hom.2]
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sec hE (Y ⊗ X))
          (tensorπ_braiding X Y)).trans (Category.assoc _ _ _))
      have hq : q X Y ≫ r = Φ.map (β_ X.X Y.X).hom ≫ q Y X :=
        (K.map_comp (g X Y) b).symm.trans ((congrArg K.map h).trans ((K.map_comp _ _).trans
          (congrArg (· ≫ q Y X) (FreeMod.lift_map_inc Φ e he₁ he₂ (β_ X.X Y.X).hom))))
      have hidem : ∀ U : LocalMod E, pI U ≫ pI U = pI U := fun U =>
        (K.map_comp _ _).symm.trans (congrArg K.map (idem_comp_idem hE U))
      clear_value pI q r
      simp only [Category.assoc, hq]
      rw [Functor.LaxBraided.braided_assoc, ← BraidedCategory.braiding_naturality_assoc,
        tensorHom_comp_tensorHom_assoc, hidem, hidem] }

end LocalMod

end Braided

variable (k : Type w) [Field k] [IsAlgClosed k]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear k P] [IsFusion k P]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  [BraidedCategory M] [IsFusion k M]
  {E : P} [MonObj E] [IsCommMonObj E] [HasCoequalizers P]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- **Factorisation through local modules.**  A braided linear functor `Φ : P ⥤ M` with an algebra
map `Φ E ⟶ 𝟙` from the image of a transparent condensable algebra is, up to natural isomorphism,
the free module functor followed by a faithful braided linear functor on local modules; this
functor is full when `dim Hom (Φ V, Φ W) = dim Hom (V, W ⊗ E)` for all `V` and `W`. -/
theorem LocalMod.exists_braided_factorization (hE : IsCondensable k E)
    (hc : ∀ V : P, Centralize V E) (Φ : P ⥤ M) [Φ.Braided] [Φ.Additive] [Φ.Linear k]
    (e : Φ.obj E ⟶ 𝟙_ M) (he₁ : Functor.LaxMonoidal.ε Φ ≫ Φ.map η[E] ≫ e = 𝟙 (𝟙_ M))
    (he₂ : Functor.LaxMonoidal.μ Φ E E ≫ Φ.map μ[E] ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ M)).hom) :
    ∃ (Ψ : LocalMod E ⥤ M) (_ : Ψ.Braided), Ψ.Additive ∧ Ψ.Linear k ∧ Ψ.Faithful ∧
      Nonempty (LocalMod.freeFunctor (𝟭 P) hc ⋙ Ψ ≅ Φ) ∧
      ((∀ V W : P, Module.finrank k (Φ.obj V ⟶ Φ.obj W) = Module.finrank k (V ⟶ W ⊗ E)) →
        Ψ.Full) := by
  let _ : Linear k (Karoubi M) := Karoubi.linear k
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := M)
  have : IsIdempotentComplete M :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  have hA : IsSeparableAlgebra E := hE.2.1
  let K := FreeMod.lift Φ e he₁ he₂
  have : K.Linear k := FreeMod.lift_linear Φ e he₁ he₂ k
  let G := (functorExtension₂ (FreeMod E) M).obj K
  have : G.Additive := { map_add := fun {_ _ f g} => Karoubi.hom_ext _ _ K.map_add }
  have : G.Linear k :=
    { map_smul := fun f r => Karoubi.hom_ext _ _ (Functor.map_smul K r f.f) }
  -- the functor on retracts of free modules is faithful
  have : G.Faithful := by
    let _ := Karoubi.monoidalCategory (C := M)
    let _ := FreeMod.liftMonoidal Φ e he₁ he₂
    let _ : G.Monoidal := Karoubi.functorExtensionMonoidal K
    have : IsFusion k (ProjMod E) := ProjMod.isFusion k hE
    have hsimple : Simple (𝟙_ M) := simple_unit_of_isSemisimple k
    refine faithful_of_monoidal k G fun h => id_nonzero (𝟙_ M) ?_
    exact congrArg Karoubi.Hom.f h
  have : K.Faithful :=
    ⟨fun {V W} f g h => (toKaroubi (FreeMod E)).map_injective
      (G.map_injective (Karoubi.hom_ext _ _ h))⟩
  let H := LocalMod.evalFunctor Φ e he₁ he₂ hA
  have : H.Additive := inferInstanceAs (LocalMod.toProjMod hA ⋙ G).Additive
  have : H.Linear k := inferInstanceAs ((LocalMod.toProjMod hA ⋙ G).Linear k)
  have : H.Faithful := inferInstanceAs (LocalMod.toProjMod hA ⋙ G).Faithful
  let q : M ≌ Karoubi M := toKaroubiEquivalence M
  have : q.functor.Additive := inferInstanceAs (toKaroubi M).Additive
  have : q.functor.Linear k := { map_smul := fun _ _ => Karoubi.hom_ext _ _ rfl }
  let Ψ := H ⋙ q.inverse
  refine ⟨Ψ, ?_, inferInstance, inferInstance, inferInstance, ⟨?_⟩, fun hdim => ?_⟩
  · let _ := Karoubi.monoidalCategory (C := M)
    let _ := Karoubi.braidedCategory (C := M)
    let _ := LocalMod.evalFunctorBraided Φ e he₁ he₂ hA
    let _ : q.functor.Braided := Karoubi.toKaroubiBraided
    let _ := inverseBraided q
    exact inferInstanceAs (H ⋙ q.inverse).Braided
  · refine Functor.isoWhiskerRight
        (Functor.isoWhiskerRight (LocalMod.freeFunctorToProjModIso (𝟭 P) hc hA) G ≪≫
          Functor.isoWhiskerRight (Functor.leftUnitor _) G ≪≫ Functor.associator _ _ G ≪≫
            Functor.isoWhiskerLeft (FreeMod.free E)
              ((functorExtension₂CompWhiskeringLeftToKaroubiIso (FreeMod E) M).app K) ≪≫
            (Functor.associator (FreeMod.free E) K (toKaroubi M)).symm ≪≫
            Functor.isoWhiskerRight (FreeMod.freeLiftIso Φ e he₁ he₂) q.functor)
        q.inverse ≪≫ ?_
    exact Functor.associator Φ q.functor q.inverse ≪≫ Functor.isoWhiskerLeft Φ q.unitIso.symm ≪≫
      Φ.rightUnitor
  · have : K.Full := by
      refine ⟨fun {V W} => ?_⟩
      have := IsLocallyFinite.finite_hom (k := k) (C := M)
      have := IsLocallyFinite.finite_hom (k := k) (C := P)
      have : FiniteDimensional k (V ⟶ W) :=
        Module.Finite.equiv (FreeMod.homLinearEquiv k V W).symm
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := K.mapLinearMap k (X := V) (Y := W))
        ((FreeMod.homLinearEquiv k V W).finrank_eq.trans (hdim V.obj W.obj).symm)).1
          fun _ _ h => K.map_injective h
    have : G.Full := functorExtension₂_obj_full K
    have : H.Full := inferInstanceAs (LocalMod.toProjMod hA ⋙ G).Full
    exact inferInstanceAs (H ⋙ q.inverse).Full

end TensorCat
