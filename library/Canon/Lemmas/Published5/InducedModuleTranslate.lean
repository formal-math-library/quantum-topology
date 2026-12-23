/-
The functor of induced modules and the actions of the group.
-/
import Canon.Lemmas.Published5.InducedModuleEquivalence
import Canon.Lemmas.TensorCat.Gauging.EquivariantMap

/-!
# Modules induced by the translates of an object

Let a finite group `G` act on a linear monoidal category `C` by functors `T_g`. The object induced
by `T_g X` is the one induced by `X`, with the summand `T_h T_g X` as `T_{hg} X`. On the modules
over the functions on `G` this is the action of `g` by right translation.

* `Published5.inductionTranslate`: the isomorphism of the induced equivariant objects.
* `Published5.IsRepCentralFunctor.inducedTranslate`: the isomorphism of the induced modules, and
  `Published5.IsRepCentralFunctor.inducedTranslateIso`: the isomorphism of functors.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe w v u

section Ind

variable {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [HasFiniteBiproducts C] (T : GroupAction G C) [∀ g, (T.F g).Additive]

omit [∀ g, (T.F g).Additive] in
/-- The isomorphism that moves the summand `T_h T_g X` to the summand `T_{hg} X`. -/
theorem ι_whiskerEquiv_mulRight (g h : G) (X : C) :
    biproduct.ι (fun h => (T.F h).obj ((T.F g).obj X)) h ≫ (biproduct.whiskerEquiv
      (g := fun h => (T.F h).obj X) (Equiv.mulRight g) fun h => ((T.γ h g).app X).symm).hom =
      (T.γ h g).hom.app X ≫ biproduct.ι (fun g => (T.F g).obj X) (h * g) :=
  biproduct.ι_desc _ _

/-- The isomorphism of the object induced by a translate of `X` with the object induced by `X`,
which moves the summand `T_h T_g X` to the summand `T_{hg} X`. -/
def inductionTranslate (g : G) (X : C) : inductionObj T ((T.F g).obj X) ≅ inductionObj T X :=
  Equivariant.isoMk
    (biproduct.whiskerEquiv (Equiv.mulRight g) fun h => ((T.γ h g).app X).symm)
    (isHom_of_ι _ fun a h => by
      rw [ι_whiskerEquiv_mulRight, ι_whiskerEquiv_mulRight, Functor.map_comp_assoc]
      refine (congrArg ((T.F a).map _ ≫ ·) (map_ι_inductionShift T X a (h * g))).trans ?_
      rw [reassoc_of% T.assoc a h g X,
        biproduct.eqToHom_comp_ι (fun g => (T.F g).obj X) (mul_assoc a h g).symm])

/-- The isomorphism on the summand of `h`. -/
theorem ι_inductionTranslate (g h : G) (X : C) :
    biproduct.ι (fun h => (T.F h).obj ((T.F g).obj X)) h ≫ (inductionTranslate T g X).hom.1 =
      (T.γ h g).hom.app X ≫ biproduct.ι (fun g => (T.F g).obj X) (h * g) :=
  ι_whiskerEquiv_mulRight T g h X

/-- The component at `h` of the inverse isomorphism. -/
theorem inductionTranslate_inv_π (g h : G) (X : C) : (inductionTranslate T g X).inv.1 ≫
    biproduct.π (fun h => (T.F h).obj ((T.F g).obj X)) h =
      biproduct.π (fun g => (T.F g).obj X) (h * g) ≫ (T.γ h g).inv.app X := by
  refine (Iso.inv_comp_eq ((Equivariant.forget T).mapIso (inductionTranslate T g X))).2
    (biproduct.hom_ext' _ _ fun a => ?_)
  refine Eq.trans ?_ ((reassoc_of% ι_inductionTranslate T g a X) _).symm
  obtain rfl | ha := eq_or_ne a h
  · simp
  · rw [biproduct.ι_π_ne _ ha, biproduct.ι_π_ne_assoc _ (by simpa using ha)]
    simp

end Ind

section Mod

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {T : GroupAction G C} [Finite G]
  {Φ : CentralFunctor (Rep.FinDim k G) (Equivariant T)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)}
  (h : IsRepCentralFunctor Φ e)

omit [MonoidalCategory C] in
/-- Two composites agree when `a` and `b` are the multiplication with the same scalar after `i` and
`i'`. -/
theorem comp_comm_of_smul {X Y Z W : C} {i : X ⟶ Y} {j : Y ⟶ Z} {a : Y ⟶ Y} {b : Z ⟶ Z} {l : X ⟶ W}
    {i' : W ⟶ Z} {c : k} (h1 : i ≫ j = l ≫ i') (h2 : i ≫ a = c • i) (h3 : i' ≫ b = c • i') :
    i ≫ j ≫ b = i ≫ a ≫ j := by
  rw [reassoc_of% h1, h3, reassoc_of% h2, Linear.comp_smul, Linear.smul_comp, h1]

include h

/-- On the translate by `g` of a module, a function `f` acts as its translate does on the module. -/
theorem IsRepCentralFunctor.act_translationFunctor (M : Mod (Equivariant T) Φ.regularAlgebra.X)
    (g : G) (f : G → k) : act e ((Φ.translationFunctor g).obj M) f =
      act e M fun t => f (t * g⁻¹) := by
  have h1 : point (Φ := Φ) e (fun t => f (t * g⁻¹)) =
      point e f ≫ (Φ.regularTranslation g⁻¹).hom.1 :=
    h.isRepEmbeddingVia.1 _ _ (Rep.FinDim.regularAlgebraTranslation k G g⁻¹).hom f
  rw [act, act, h1, comp_whiskerRight_assoc]
  rfl

variable [HasFiniteBiproducts C] [∀ g, (T.F g).Additive] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The isomorphism of the module induced by a translate of `X` with the translate of the module
induced by `X`. -/
def IsRepCentralFunctor.inducedTranslate (g : G) (X : C) : h.inducedModule.obj ((T.F g).obj X) ≅
    (Φ.translationFunctor g).obj (h.inducedModule.obj X) :=
  modIsoMk (M := h.inducedModule.obj ((T.F g).obj X))
    (N := (Φ.translationFunctor g).obj (h.inducedModule.obj X)) (inductionTranslate T g X)
    (h.smul_comp_of_act (M := h.inducedModule.obj ((T.F g).obj X))
      (N := (Φ.translationFunctor g).obj (h.inducedModule.obj X)) (inductionTranslate T g X).hom
      fun f => biproduct.hom_ext' _ _ fun a => by
    have h1 := h.ι_act_inducedModule X (fun t => f (t * g⁻¹)) (a * g)
    rw [mul_inv_cancel_right] at h1
    rw [h.act_translationFunctor]
    exact comp_comm_of_smul (ι_whiskerEquiv_mulRight T g a X)
      (h.ι_act_inducedModule ((T.F g).obj X) f a) h1)

/-- The functor of induced modules commutes with the actions of the group, on `C` and on the
modules. -/
def IsRepCentralFunctor.inducedTranslateIso (g : G) :
    T.F g ⋙ h.inducedModule ≅ h.inducedModule ⋙ Φ.translationFunctor g :=
  NatIso.ofComponents (h.inducedTranslate g)
    fun {X Y} f => Mod.hom_ext _ _ (Equivariant.hom_ext (biproduct.hom_ext' _ _ fun a => by
      change biproduct.ι (fun h => (T.F h).obj ((T.F g).obj X)) a ≫
          (biproduct.map fun h => (T.F h).map ((T.F g).map f)) ≫ (inductionTranslate T g Y).hom.1 =
        biproduct.ι (fun h => (T.F h).obj ((T.F g).obj X)) a ≫ (inductionTranslate T g X).hom.1 ≫
          biproduct.map fun h => (T.F h).map f
      have h1 := (T.γ a g).hom.naturality f
      rw [biproduct.ι_map_assoc, ι_inductionTranslate, reassoc_of% ι_inductionTranslate T g a X,
        biproduct.ι_map, ← reassoc_of% h1]))

/-- The isomorphisms with the translated functors are compatible with the compositions of the two
actions. -/
theorem IsRepCentralFunctor.compatibleWithγ_inducedTranslateIso
    [IsIdempotentComplete (Equivariant T)] :
    letI := Φ.tensorCategory
    Equivariant.CompatibleWithγ (T' := Φ.deEquivAction) h.inducedModule h.inducedTranslateIso :=
  fun g g' X => Mod.hom_ext _ _ (Equivariant.hom_ext (biproduct.hom_ext' _ _ fun a => by
    change biproduct.ι (fun h => (T.F h).obj ((T.F g).obj ((T.F g').obj X))) a ≫
        (inductionTranslate T g _).hom.1 ≫ (inductionTranslate T g' X).hom.1 ≫ 𝟙 _ =
      biproduct.ι (fun h => (T.F h).obj ((T.F g).obj ((T.F g').obj X))) a ≫
        (biproduct.map fun h => (T.F h).map ((T.γ g g').hom.app X)) ≫
          (inductionTranslate T (g * g') X).hom.1
    rw [Category.comp_id, reassoc_of% ι_inductionTranslate T g a, ι_inductionTranslate,
      biproduct.ι_map_assoc, ι_inductionTranslate, reassoc_of% T.assoc a g g' X,
      biproduct.eqToHom_comp_ι (fun g => (T.F g).obj X) (mul_assoc a g g').symm]))

end Mod

end Published5

end
