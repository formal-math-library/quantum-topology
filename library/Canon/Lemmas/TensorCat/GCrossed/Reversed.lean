/-
Crossed categories with products reversed and degrees inverted.
-/
import Canon.Lemmas.ComplementaryLemmas.PivotalFunctor.MonoidalOpposite
import Canon.Lemmas.TensorCat.Dual.SeparableMop
import Canon.Lemmas.TensorCat.GCrossed.GBraiding
import Canon.Lemmas.TensorCat.Grading

/-!
# Crossed categories with products reversed

Turaev and Virelizier cross a `G`-graded category `C` with functors `φ_α` that compose in the
opposite order, and braid it by `τ_{X,Y} : X ⊗ Y ≅ Y ⊗ φ_β X` for `Y` of degree `β`.  In the
monoidal opposite `Cᴹᵒᵖ`, graded by the inverse degrees and acted on by `T_g = φ_{g⁻¹}`, the same
isomorphisms are a crossed braiding `X ⊗ Y ≅ T_g Y ⊗ X` for `X` of degree `g`.  Nothing is lost:
every braided `G`-crossed structure of `Cᴹᵒᵖ` comes from exactly one of theirs.

* `TensorCat.GBraiding.reversed`: the braided `G`-crossed category of the monoidal opposite.
* `TensorCat.GBraiding.bijective_reversed`: the two kinds of structures are in bijection.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite Limits MulOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal
open ComplementaryLemmas.PivotalFunctor (mopMap mopMapMonoidal)

universe w w' v u

noncomputable section

namespace TensorCat

attribute [local instance] mopPreadditiveStructure mopLinearStructure mopMapMonoidal

section Action

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C]

/-- The morphism of an equality of objects of the monoidal opposite is that of the equality in the
category. -/
theorem unmop_eqToHom {X Y : Cᴹᵒᵖ} (h : X = Y) :
    (eqToHom h).unmop = eqToHom (congrArg MonoidalOpposite.unmop h) := by
  subst h
  rfl

variable [MonoidalCategory C]

/-- A monoidal functor between the monoidal opposites is monoidal. -/
@[instance_reducible]
def unmopMapMonoidal (F : Cᴹᵒᵖ ⥤ Cᴹᵒᵖ) [F.Monoidal] :
    (mopFunctor C ⋙ F ⋙ unmopFunctor C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (Functor.Monoidal.εIso F).unmop
      μIso X Y := (Functor.Monoidal.μIso F (.mop Y) (.mop X)).unmop
      μIso_hom_natural_left f X' := congrArg Quiver.Hom.unmop
        (Functor.LaxMonoidal.μ_natural_right F (.mop X') f.mop)
      μIso_hom_natural_right X' f := congrArg Quiver.Hom.unmop
        (Functor.LaxMonoidal.μ_natural_left F f.mop (.mop X'))
      associativity X Y Z := congrArg Quiver.Hom.unmop
        (Functor.LaxMonoidal.associativity_inv F (.mop Z) (.mop Y) (.mop X))
      left_unitality X := congrArg Quiver.Hom.unmop
        (Functor.LaxMonoidal.right_unitality F (.mop X))
      right_unitality X := congrArg Quiver.Hom.unmop
        (Functor.LaxMonoidal.left_unitality F (.mop X)) }

attribute [local instance] unmopMapMonoidal

namespace GroupAction

/-- An action on a monoidal category is one on its monoidal opposite. -/
def mop (T : GroupAction G C) : GroupAction G Cᴹᵒᵖ where
  F g := mopMap (T.F g)
  monoidal _ := inferInstance
  isEquivalence _ :=
    have : (unmopFunctor C).IsEquivalence := (unmopEquiv C).isEquivalence_functor
    have : (mopFunctor C).IsEquivalence := (mopEquiv C).isEquivalence_functor
    inferInstance
  γ g h := NatIso.ofComponents (fun X => ((T.γ g h).app (unmop X)).mop)
    fun f => Quiver.Hom.unmop_inj ((T.γ g h).hom.naturality f.unmop)
  γ_monoidal g h :=
    { unit := Quiver.Hom.unmop_inj (NatTrans.IsMonoidal.unit (τ := (T.γ g h).hom))
      tensor := fun X Y => Quiver.Hom.unmop_inj
        (NatTrans.IsMonoidal.tensor (τ := (T.γ g h).hom) (unmop Y) (unmop X)) }
  assoc g h k X := Quiver.Hom.unmop_inj ((T.assoc g h k (unmop X)).trans
    (congrArg _ (congrArg _ (unmop_eqToHom _).symm)))

/-- An action on the monoidal opposite comes from one on the category. -/
def ofMop (T : GroupAction G Cᴹᵒᵖ) : GroupAction G C where
  F g := mopFunctor C ⋙ T.F g ⋙ unmopFunctor C
  monoidal _ := inferInstance
  isEquivalence _ :=
    have : (unmopFunctor C).IsEquivalence := (unmopEquiv C).isEquivalence_functor
    have : (mopFunctor C).IsEquivalence := (mopEquiv C).isEquivalence_functor
    inferInstance
  γ g h := NatIso.ofComponents (fun X => ((T.γ g h).app (.mop X)).unmop)
    fun f => congrArg Quiver.Hom.unmop ((T.γ g h).hom.naturality f.mop)
  γ_monoidal g h :=
    { unit := congrArg Quiver.Hom.unmop (NatTrans.IsMonoidal.unit (τ := (T.γ g h).hom))
      tensor := fun X Y => congrArg Quiver.Hom.unmop
        (NatTrans.IsMonoidal.tensor (τ := (T.γ g h).hom) (.mop Y) (.mop X)) }
  assoc g h k X := (congrArg Quiver.Hom.unmop (T.assoc g h k (.mop X))).trans
    (congrArg (((T.F g).map ((T.γ h k).hom.app (.mop X))).unmop ≫ ·)
      (congrArg (((T.γ g (h * k)).hom.app (.mop X)).unmop ≫ ·) (unmop_eqToHom _)))

/-- The actions on the monoidal opposite are the actions on the category. -/
theorem bijective_mop : Function.Bijective (mop : GroupAction G C → GroupAction G Cᴹᵒᵖ) :=
  Function.bijective_iff_has_inverse.2 ⟨ofMop, fun _ => rfl, fun _ => rfl⟩

end GroupAction

end Action

section Grading

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The tensor product of a category is additive in each variable when that of the monoidal opposite
is. -/
theorem monoidalPreadditive_of_mop (h : MonoidalPreadditive Cᴹᵒᵖ) : MonoidalPreadditive C := by
  have := mopFunctor_additive C
  refine ⟨fun {X Y Z} => ?_, fun {X Y Z} => ?_, fun {X Y Z} f g => ?_, fun {X Y Z} f g => ?_⟩ <;>
    apply (mopEquiv C).fullyFaithfulFunctor.map_injective
  · change (mopFunctor C).map (0 : Y ⟶ Z) ▷ .mop X = (mopFunctor C).map 0
    simp only [Functor.map_zero]
    exact h.zero_whiskerRight
  · change MonoidalOpposite.mop X ◁ (mopFunctor C).map (0 : Y ⟶ Z) = (mopFunctor C).map 0
    simp only [Functor.map_zero]
    exact h.whiskerLeft_zero
  · change (mopFunctor C).map (f + g) ▷ .mop X = (mopFunctor C).map (X ◁ f + X ◁ g)
    simp only [Functor.map_add]
    exact h.add_whiskerRight _ _
  · change MonoidalOpposite.mop X ◁ (mopFunctor C).map (f + g) = (mopFunctor C).map (f ▷ X + g ▷ X)
    simp only [Functor.map_add]
    exact h.whiskerLeft_add _ _

namespace Grading

/-- The monoidal opposite of a graded category, graded by the inverse degrees. -/
def reversed (γ : Grading G C) : Grading G Cᴹᵒᵖ :=
  have := mopFunctor_additive C
  have := unmopFunctor_additive C
  have := γ.monoidalPreadditive
  have := monoidalPreadditive_mop (C := C)
  ofTensorAdditive (fun g X => γ.component g⁻¹ (unmop X))
    (fun hX hY => by rw [mul_inv_rev]; exact γ.tensor_mem hY hX)
    (fun h _ _ hX hY f => Quiver.Hom.unmop_inj
      ((γ.eq_zero_of_ne (inv_injective.ne h) hX hY f.unmop).trans
        ((unmopFunctor C).map_zero _ _).symm))
    (fun X => by
      obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition (unmop X)
      exact ⟨n, fun i => (g i)⁻¹, fun i => .mop (Y i), (mopFunctor C).mapBicone b,
        fun i => by simpa using hY i, ⟨isBilimitOfPreserves (mopFunctor C) hb⟩, ⟨e.mop⟩⟩)
    (fun g _ _ b hb hY => γ.biproduct_mem g⁻¹ ((unmopFunctor C).mapBicone b)
      (isBilimitOfPreserves (unmopFunctor C) hb) hY)

/-- A grading of the monoidal opposite comes from one of the category. -/
def ofReversed (γ : Grading G Cᴹᵒᵖ) : Grading G C :=
  have := monoidalPreadditive_of_mop γ.monoidalPreadditive
  have := mopFunctor_additive C
  have := unmopFunctor_additive C
  ofTensorAdditive (fun g X => γ.component g⁻¹ (.mop X))
    (fun hX hY => by rw [mul_inv_rev]; exact γ.tensor_mem hY hX)
    (fun h _ _ hX hY f => congrArg Quiver.Hom.unmop
      ((γ.eq_zero_of_ne (inv_injective.ne h) hX hY f.mop).trans
        ((mopFunctor C).map_zero _ _).symm))
    (fun X => by
      obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition (.mop X)
      exact ⟨n, fun i => (g i)⁻¹, fun i => unmop (Y i), (unmopFunctor C).mapBicone b,
        fun i => by simpa using hY i, ⟨isBilimitOfPreserves (unmopFunctor C) hb⟩, ⟨e.unmop⟩⟩)
    (fun g _ _ b hb hY => γ.biproduct_mem g⁻¹ ((mopFunctor C).mapBicone b)
      (isBilimitOfPreserves (mopFunctor C) hb) hY)

/-- Two gradings with the same homogeneous objects are equal. -/
theorem ext_component {γ γ' : Grading G C} (h : γ.component = γ'.component) : γ = γ' := by
  cases γ
  cases γ'
  cases h
  rfl

/-- The gradings of the monoidal opposite are the gradings of the category with degrees inverted. -/
theorem reversed_bijective :
    Function.Bijective (reversed : Grading G C → Grading G Cᴹᵒᵖ) :=
  Function.bijective_iff_has_inverse.2 ⟨ofReversed,
    fun γ => ext_component (funext fun g => congrArg γ.component (inv_inv g)),
    fun γ => ext_component (funext fun g => congrArg γ.component (inv_inv g))⟩

end Grading

end Grading

section Crossed

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The action `T_g = φ_{g⁻¹}` of a crossing on the monoidal opposite. -/
def GroupAction.reversed (φ : GroupAction Gᵐᵒᵖ C) : GroupAction G Cᴹᵒᵖ :=
  (φ.comap (MulEquiv.inv' G).toMonoidHom).mop

namespace GBraiding

variable {γ : Grading G C} {φ : GroupAction Gᵐᵒᵖ C} (B : GBraiding k γ φ)

/-- The braiding with a tensor product in the second argument, with the product of the degrees
named. -/
theorem tensor_right' {β β' q : G} (hq : β * β' = q) (hq' : op β' * op β = op q) (X Y Z : C)
    (hY : γ.component β Y) (hZ : γ.component β' Z) (hYZ : γ.component q (Y ⊗ Z)) :
    (B.τ q X (Y ⊗ Z) hYZ).hom =
      (α_ X Y Z).inv ≫ (B.τ β X Y hY).hom ▷ Z ≫ (α_ Y _ Z).hom ≫
        Y ◁ (B.τ β' ((φ.F (op β)).obj X) Z hZ).hom ≫ (α_ Y Z _).inv ≫
          (Y ⊗ Z) ◁ (φ.mulIso hq').hom.app X := by
  subst hq
  rw [show φ.mulIso hq' = φ.γ (op β') (op β) from φ.mulIso_rfl _ _]
  exact B.tensor_right β β' X Y Z hY hZ

/-- The compatibility of the braiding with the crossing, with the products named. -/
theorem map_τ' {α β p q : G} (hp : α⁻¹ * β * α = p) (hq : op α * op β = op q)
    (hq' : op p * op α = op q) (X Y : C) (hY : γ.component β Y)
    (hY' : γ.component p ((φ.F (op α)).obj Y)) :
    μ (φ.F (op α)) X Y ≫ (φ.F (op α)).map (B.τ β X Y hY).hom ≫
        δ (φ.F (op α)) Y ((φ.F (op β)).obj X) ≫
          (φ.F (op α)).obj Y ◁ (φ.mulIso hq).hom.app X =
      (B.τ p ((φ.F (op α)).obj X) ((φ.F (op α)).obj Y) hY').hom ≫
        (φ.F (op α)).obj Y ◁ (φ.mulIso hq').hom.app X := by
  subst hp
  obtain rfl : β * α = q := op_injective hq
  rw [show φ.mulIso hq = φ.γ (op α) (op β) from φ.mulIso_rfl _ _]
  refine (B.map_τ α β X Y hY).trans (congrArg _ (congrArg _ ?_))
  rw [← φ.mulIso_rfl]
  exact φ.mulIso_comp_eqToHom rfl (congrArg op (by group : α * (α⁻¹ * β * α) = β * α)) hq' X

/-- **The crossed category with products reversed and degrees inverted** of a crossed category in
the form of Turaev and Virelizier: `X` has the degree inverse to its own, `T_g = φ_{g⁻¹}`, and the
crossed braiding of the monoidal opposite is the braiding `τ`. -/
def reversed : BraidedGCrossed k G Cᴹᵒᵖ where
  grading := γ.reversed
  action := φ.reversed
  braiding g X hX Y := (B.τ g⁻¹ (unmop Y) (unmop X) hX).mop
  map_add g X Y f f' := by
    have := unmopFunctor_additive C
    refine Quiver.Hom.unmop_inj ?_
    exact (congrArg (φ.F (op g⁻¹)).map ((unmopFunctor C).map_add (f := f) (g := f'))).trans
      ((B.map_add g⁻¹ f.unmop f'.unmop).trans ((unmopFunctor C).map_add).symm)
  map_smul g a X Y f := by
    have := unmopFunctor_additive C
    have := unmopFunctor_linear C k
    refine Quiver.Hom.unmop_inj ?_
    exact (congrArg (φ.F (op g⁻¹)).map ((unmopFunctor C).map_smul a f)).trans
      ((B.map_smul g⁻¹ a f.unmop).trans ((unmopFunctor C).map_smul a _).symm)
  map_component g h X hX := by
    have h₁ := B.map_component g⁻¹ h⁻¹ (unmop X) hX
    rwa [show g⁻¹⁻¹ * h⁻¹ * g⁻¹ = (g * h * g⁻¹)⁻¹ by group] at h₁
  braiding_naturality_left g X X' hX hX' f Y := Quiver.Hom.unmop_inj
    (B.naturality_right g⁻¹ (unmop Y) hX hX' f.unmop)
  braiding_naturality_right g X hX Y Y' f := Quiver.Hom.unmop_inj
    (B.naturality_left g⁻¹ f.unmop (unmop X) hX)
  hexagon_forward g X hX Y Z := by
    refine Quiver.Hom.unmop_inj ?_
    have h := B.tensor_left g⁻¹ (unmop Z) (unmop Y) (unmop X) hX
    change (α_ (unmop Z) (unmop Y) (unmop X)).inv ≫
        (B.τ g⁻¹ (unmop Z ⊗ unmop Y) (unmop X) hX).hom ≫
          unmop X ◁ δ (φ.F (op g⁻¹)) (unmop Z) (unmop Y) ≫ (α_ _ _ _).inv =
      unmop Z ◁ (B.τ g⁻¹ (unmop Y) (unmop X) hX).hom ≫ (α_ _ _ _).inv ≫
        (B.τ g⁻¹ (unmop Z) (unmop X) hX).hom ▷ _
    rw [h]
    simp [← MonoidalCategory.whiskerLeft_comp_assoc]
  hexagon_reverse g h X Y hX hY Z := by
    refine Quiver.Hom.unmop_inj ?_
    have hX' : γ.component g⁻¹ (unmop X) := hX
    have hY' : γ.component h⁻¹ (unmop Y) := hY
    have hXY : γ.component (g * h)⁻¹ (unmop Y ⊗ unmop X) := by
      rw [mul_inv_rev]; exact γ.tensor_mem hY' hX'
    have hq : op g⁻¹ * op h⁻¹ = op (g * h)⁻¹ := congrArg op (mul_inv_rev g h).symm
    have h₁ := B.tensor_right' (mul_inv_rev g h).symm hq (unmop Z) (unmop Y) (unmop X) hY' hX' hXY
    change (α_ (unmop Z) (unmop Y) (unmop X)).hom ≫
        (B.τ (g * h)⁻¹ (unmop Z) (unmop Y ⊗ unmop X) hXY).hom ≫
          (unmop Y ⊗ unmop X) ◁ (φ.mulIso hq).inv.app (unmop Z) ≫ (α_ _ _ _).hom =
      (B.τ h⁻¹ (unmop Z) (unmop Y) hY').hom ▷ unmop X ≫ (α_ _ _ _).hom ≫
        unmop Y ◁ (B.τ g⁻¹ ((φ.F (op h⁻¹)).obj (unmop Z)) (unmop X) hX').hom
    rw [h₁]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id_app]
    simp
  braiding_action g h X hX Y := by
    refine Quiver.Hom.unmop_inj ?_
    have hX₁ : γ.component h⁻¹ (unmop X) := hX
    have hp : g⁻¹⁻¹ * h⁻¹ * g⁻¹ = (g * h * g⁻¹)⁻¹ := by group
    have hX' := B.map_component g⁻¹ h⁻¹ (unmop X) hX₁
    rw [hp] at hX'
    have hq : op g⁻¹ * op h⁻¹ = op (g * h)⁻¹ := congrArg op (mul_inv_rev g h).symm
    have hq₁ : op (g * h * g⁻¹)⁻¹ * op g⁻¹ = op (g * h)⁻¹ :=
      congrArg op (by group : g⁻¹ * (g * h * g⁻¹)⁻¹ = (g * h)⁻¹)
    have h₁ := B.map_τ' hp hq hq₁ (unmop Y) (unmop X) hX₁ hX'
    have h₂ : ((φ.reversed.γ (g * h * g⁻¹) g).hom.app Y ≫ eqToHom
        (congrArg (fun m => (φ.reversed.F m).obj Y) (inv_mul_cancel_right (g * h) g))).unmop =
          (φ.mulIso hq₁).hom.app (unmop Y) :=
      (congrArg _ (unmop_eqToHom _)).trans (φ.mulIso_comp_eqToHom _
        (congrArg op (congrArg Inv.inv (inv_mul_cancel_right (g * h) g))) hq₁ (unmop Y))
    have h₃ : (φ.F (op g⁻¹)).map (B.τ h⁻¹ (unmop Y) (unmop X) hX₁).hom ≫
        δ (φ.F (op g⁻¹)) (unmop X) ((φ.F (op h⁻¹)).obj (unmop Y)) ≫
          (φ.F (op g⁻¹)).obj (unmop X) ◁ (φ.mulIso hq).hom.app (unmop Y) =
      δ (φ.F (op g⁻¹)) (unmop Y) (unmop X) ≫
        (B.τ (g * h * g⁻¹)⁻¹ ((φ.F (op g⁻¹)).obj (unmop Y)) ((φ.F (op g⁻¹)).obj (unmop X))
          hX').hom ≫ (φ.F (op g⁻¹)).obj (unmop X) ◁ (φ.mulIso hq₁).hom.app (unmop Y) := by
      rw [← h₁]
      simp
    exact h₃.trans (congrArg (fun t => δ (φ.F (op g⁻¹)) (unmop Y) (unmop X) ≫
      (B.τ _ _ ((φ.F (op g⁻¹)).obj (unmop X)) hX').hom ≫ _ ◁ t) h₂.symm)

end GBraiding

namespace GroupAction

omit [Preadditive C] in
/-- The action of a crossing of an action by the inverses is the action. -/
theorem crossing_comap_inv (T : GroupAction G C) :
    T.crossing.comap (MulEquiv.inv' G).toMonoidHom = T := by
  refine (T.comap_comap _ _).trans ?_
  convert T.comap_id
  ext
  simp

omit [Preadditive C] in
/-- The actions on the monoidal opposite are the crossings of the category. -/
theorem reversed_bijective :
    Function.Bijective (reversed : GroupAction Gᵐᵒᵖ C → GroupAction G Cᴹᵒᵖ) := by
  refine bijective_mop.comp (Function.bijective_iff_has_inverse.2 ⟨crossing, fun φ => ?_,
    crossing_comap_inv⟩)
  obtain ⟨T, rfl⟩ := bijective_crossing.2 φ
  exact congrArg crossing T.crossing_comap_inv

end GroupAction

omit [Preadditive C] in
/-- The product isomorphisms of an action on the monoidal opposite are those of the action on the
category. -/
theorem GroupAction.ofMop_mulIso (T : GroupAction G Cᴹᵒᵖ) {a b c : G} (h : a * b = c) (X : C) :
    ((T.mulIso h).hom.app (.mop X)).unmop = (T.ofMop.mulIso h).hom.app X := by
  subst h
  rw [mulIso_rfl, mulIso_rfl]
  rfl

omit [Preadditive C] in
/-- A hexagon of a braiding solved for the braiding with the tensor product. -/
theorem eq_of_hexagon {X Y Z A B D : C} {t : (X ⊗ Y) ⊗ Z ⟶ Z ⊗ D} {a : Y ⊗ Z ⟶ Z ⊗ B}
    {b : X ⊗ Z ⟶ Z ⊗ A} {d : D ⟶ A ⊗ B} {m : A ⊗ B ⟶ D}
    (h : (α_ X Y Z).inv ≫ t ≫ Z ◁ d ≫ (α_ Z A B).inv = X ◁ a ≫ (α_ X Z B).inv ≫ b ▷ B)
    (hd : d ≫ m = 𝟙 D) :
    t = (α_ X Y Z).hom ≫ X ◁ a ≫ (α_ X Z B).inv ≫ b ▷ B ≫ (α_ Z A B).hom ≫ Z ◁ m := by
  have h₂ : Z ◁ d ≫ Z ◁ m = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, hd, MonoidalCategory.whiskerLeft_id]
  rw [← reassoc_of% h]
  simp [h₂]

namespace BraidedGCrossed

/-- Two braided crossed categories with the same grading, action and braiding are equal. -/
theorem ext_braiding {S S' : BraidedGCrossed k G C} (h : S.grading = S'.grading)
    (h' : S.action = S'.action)
    (h'' : ∀ g X hX hX' Y, HEq (S.braiding g X hX Y) (S'.braiding g X hX' Y)) : S = S' := by
  cases S
  cases S'
  cases h
  cases h'
  congr
  funext g X hX Y
  exact eq_of_heq (h'' g X hX hX Y)

/-- The crossed braiding with a tensor product in the first argument, with the product of the
degrees named. -/
theorem hexagon_reverse' (S : BraidedGCrossed k G C) {g h q : G} (hq : g * h = q) (X Y : C)
    (hX : S.grading.component g X) (hY : S.grading.component h Y)
    (hXY : S.grading.component q (X ⊗ Y)) (Z : C) :
    (S.braiding q (X ⊗ Y) hXY Z).hom = (α_ X Y Z).hom ≫ X ◁ (S.braiding h Y hY Z).hom ≫
      (α_ X ((S.action.F h).obj Z) Y).inv ≫ (S.braiding g X hX ((S.action.F h).obj Z)).hom ▷ Y ≫
        (α_ _ X Y).hom ≫ (S.action.mulIso hq).hom.app Z ▷ (X ⊗ Y) := by
  subst hq
  have h₁ := S.hexagon_reverse g h X Y hX hY Z
  rw [← cancel_epi (α_ X Y Z).inv, ← cancel_mono ((S.action.γ g h).inv.app Z ▷ (X ⊗ Y)),
    ← cancel_mono (α_ _ X Y).inv, GroupAction.mulIso_rfl]
  have h₂ : (S.action.γ g h).hom.app Z ▷ (X ⊗ Y) ≫ (S.action.γ g h).inv.app Z ▷ (X ⊗ Y) = 𝟙 _ := by
    rw [← comp_whiskerRight, Iso.hom_inv_id_app, id_whiskerRight]
  simp only [Category.assoc, Functor.comp_obj] at h₁ h₂ ⊢
  rw [h₁, reassoc_of% h₂]
  simp

variable (S : BraidedGCrossed k G Cᴹᵒᵖ)

/-- The crossed category in the form of Turaev and Virelizier from which a braided crossed category
comes by reversing the products and inverting the degrees. -/
def ofReversed : GBraiding k (Grading.ofReversed S.grading) S.action.ofMop.crossing where
  map_add α X Y f f' := by
    have := mopFunctor_additive C
    have := unmopFunctor_additive C
    exact (congrArg (fun t => ((S.action.F α⁻¹).map t).unmop)
      ((mopFunctor C).map_add (f := f) (g := f'))).trans
        ((congrArg Quiver.Hom.unmop (S.map_add α⁻¹ f.mop f'.mop)).trans (unmopFunctor C).map_add)
  map_smul α a X Y f := by
    have := mopFunctor_additive C
    have := mopFunctor_linear C k
    have := unmopFunctor_additive C
    have := unmopFunctor_linear C k
    exact (congrArg (fun t => ((S.action.F α⁻¹).map t).unmop) ((mopFunctor C).map_smul a f)).trans
      ((congrArg Quiver.Hom.unmop (S.map_smul α⁻¹ a f.mop)).trans ((unmopFunctor C).map_smul a _))
  map_component α β X hX := by
    have h₁ := S.map_component α⁻¹ β⁻¹ (.mop X) hX
    rwa [show α⁻¹ * β⁻¹ * α⁻¹⁻¹ = (α⁻¹ * β * α)⁻¹ by group] at h₁
  τ β X Y hY := (S.braiding β⁻¹ (.mop Y) hY (.mop X)).unmop
  naturality_left β X X' f Y hY := congrArg Quiver.Hom.unmop
    (S.braiding_naturality_right β⁻¹ (.mop Y) hY f.mop)
  naturality_right β X Y Y' hY hY' f := congrArg Quiver.Hom.unmop
    (S.braiding_naturality_left β⁻¹ hY hY' f.mop (.mop X))
  tensor_left β X Y Z hZ := by
    have h := congrArg Quiver.Hom.unmop (S.hexagon_forward β⁻¹ (.mop Z) hZ (.mop Y) (.mop X))
    exact eq_of_hexagon h (Functor.Monoidal.δ_μ (S.action.ofMop.F β⁻¹) X Y)
  tensor_right β β' X Y Z hY hZ := by
    have hq : β'⁻¹ * β⁻¹ = (β * β')⁻¹ := (mul_inv_rev β β').symm
    have hYZ : S.grading.component (β * β')⁻¹ (.mop (Y ⊗ Z)) := by
      rw [← hq]; exact S.grading.tensor_mem hZ hY
    refine (congrArg Quiver.Hom.unmop
      (S.hexagon_reverse' hq (.mop Z) (.mop Y) hZ hY hYZ (.mop X))).trans ?_
    have h := S.action.ofMop_mulIso hq X
    exact congrArg (fun t => (α_ X Y Z).inv ≫ _ ▷ Z ≫ (α_ Y _ Z).hom ≫ Y ◁ _ ≫ (α_ Y Z _).inv ≫
      (Y ⊗ Z) ◁ t) h
  map_τ α β X Y hY := by
    have hq : α⁻¹ * β⁻¹ = (β * α)⁻¹ := (mul_inv_rev β α).symm
    have hp : (α⁻¹ * β * α)⁻¹ * α⁻¹ = (β * α)⁻¹ := by group
    have hY' : S.grading.component (α⁻¹ * β * α)⁻¹ ((S.action.F α⁻¹).obj (.mop Y)) := by
      have h := S.map_component α⁻¹ β⁻¹ (.mop Y) hY
      rwa [show α⁻¹ * β⁻¹ * α⁻¹⁻¹ = (α⁻¹ * β * α)⁻¹ by group] at h
    let T := S.action.ofMop
    have h : (T.F α⁻¹).map (S.braiding β⁻¹ (.mop Y) hY (.mop X)).hom.unmop ≫
        δ (T.F α⁻¹) Y ((T.F β⁻¹).obj X) ≫ (T.F α⁻¹).obj Y ◁ (T.mulIso hq).hom.app X =
      δ (T.F α⁻¹) X Y ≫ (S.braiding (α⁻¹ * β * α)⁻¹ ((S.action.F α⁻¹).obj (.mop Y)) hY'
        ((S.action.F α⁻¹).obj (.mop X))).hom.unmop ≫ (T.F α⁻¹).obj Y ◁ (T.mulIso hp).hom.app X := by
      rw [← GroupAction.ofMop_mulIso, ← GroupAction.ofMop_mulIso]
      exact congrArg Quiver.Hom.unmop (S.braiding_action' hq hp (.mop Y) hY hY' (.mop X))
    refine (congrArg (μ (T.F α⁻¹) X Y ≫ ·) h).trans
      ((Functor.Monoidal.μ_δ_assoc (T.F α⁻¹) X Y _).trans ?_)
    exact congrArg (fun t => (S.braiding (α⁻¹ * β * α)⁻¹ _ hY' _).hom.unmop ≫ _ ◁ t)
      (T.mulIso_comp_eqToHom _ (congrArg Inv.inv (by group : α * (α⁻¹ * β * α) = β * α)) hp X).symm

/-- Reversing the products of the crossed category of a braided crossed category of the monoidal
opposite gives it back. -/
theorem reversed_ofReversed : S.ofReversed.reversed = S :=
  ext_braiding (Grading.ext_component (funext fun g => congrArg S.grading.component (inv_inv g)))
    (congrArg GroupAction.mop S.action.ofMop.crossing_comap_inv) fun g X hX hX' Y => by
      have h : ∀ a (_ : a = g) hX, HEq (S.braiding a X hX Y) (S.braiding g X hX' Y) := by
        rintro _ rfl _
        rfl
      exact h _ (inv_inv g) hX

end BraidedGCrossed

/-- **The two kinds of crossed categories agree up to the order of the products**: the braided
`G`-crossed structures of the monoidal opposite are the crossed categories of Turaev and Virelizier
with products reversed and degrees inverted. -/
theorem GBraiding.bijective_reversed : Function.Bijective
    fun B : Σ (γ : Grading G C) (φ : GroupAction Gᵐᵒᵖ C), GBraiding k γ φ => B.2.2.reversed := by
  refine ⟨?_, fun S => ⟨⟨_, _, S.ofReversed⟩, S.reversed_ofReversed⟩⟩
  rintro ⟨γ, φ, B⟩ ⟨γ', φ', B'⟩ h
  obtain rfl : γ = γ' := Grading.reversed_bijective.1 (congrArg BraidedGCrossed.grading h)
  obtain rfl : φ = φ' := GroupAction.reversed_bijective.1 (congrArg BraidedGCrossed.action h)
  have key : ∀ S, B.reversed = S → HEq B.reversed.braiding S.braiding := by
    rintro _ rfl
    rfl
  have hb : B.reversed.braiding = B'.reversed.braiding := eq_of_heq (key _ h)
  have hτ : B.τ = B'.τ := by
    funext β X Y hY
    obtain ⟨g, rfl⟩ : ∃ g, β = g⁻¹ := ⟨β⁻¹, (inv_inv β).symm⟩
    exact congrArg Iso.unmop (congrFun (congrFun (congrFun (congrFun hb g) (.mop Y)) hY) (.mop X))
  cases B
  cases B'
  cases hτ
  rfl

end Crossed

end TensorCat
