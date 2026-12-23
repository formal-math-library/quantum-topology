/-
Eilenberg–Watts: right exact linear functors on finitely generated modules from objects
with an action of the ring.
-/
import Canon.Lemmas.CategoryTheory.RelativeLeftAdjoint
import Canon.Lemmas.TensorCat.FiniteModules.Presentation
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Functors on finitely generated modules from objects with an action

Let `R` be a Noetherian algebra over a field `k`, `L` a `k`-linear category with finite
colimits whose morphism sets live in the universe of `R`, and `Z` an object of `L` with a
right action of `R`, given as an algebra homomorphism `a : R → (End Z)ᵐᵒᵖ`.

* `homFunctor k Z a : L ⥤ ModuleCat R` sends `W` to the left `R`-module of morphisms
  `Z ⟶ W`.
* The ring `R`, free modules of finite rank and then all finitely generated modules lie in
  the domain of definition of its partial left adjoint (`leftAdjointObjIsDefined_ring`,
  `leftAdjointObjIsDefined_free`, `leftAdjointObjIsDefined_fgModuleCat`).
* `exists_functor_of_action`: the resulting relative left adjoint is an additive `k`-linear
  functor `G : FGModuleCat R ⥤ L` preserving finite colimits, with `G R ≅ Z` compatibly with
  the actions of `R`. This is the object part of the Eilenberg–Watts theorem; `G X` is the
  tensor product of `X` and `Z` over `R`.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe v u₂ w

namespace TensorCat.FiniteModules

section HomFunctor

variable (k : Type w) [Field k] {R : Type v} [Ring R] [Algebra k R]
variable {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L]
variable (Z : L) (a : R →ₐ[k] (End Z)ᵐᵒᵖ)

/-- For an object `Z` on which the algebra `R` acts from the right, `a : R → (End Z)ᵐᵒᵖ`,
the morphisms out of `Z` form a left `R`-module: `r • g` is the action of `r` followed by
`g`. -/
@[reducible]
def actionModule (W : L) : Module R (Z ⟶ W) where
  smul r g := (a r).unop ≫ g
  one_smul g := by
    change (a 1).unop ≫ g = g
    rw [map_one]
    exact Category.id_comp g
  mul_smul r s g := by
    change (a (r * s)).unop ≫ g = (a r).unop ≫ (a s).unop ≫ g
    rw [map_mul, ← Category.assoc]
    rfl
  smul_zero r := comp_zero
  smul_add r g g' := Preadditive.comp_add _ _ _ _ _ _
  add_smul r s g := by
    change (a (r + s)).unop ≫ g = (a r).unop ≫ g + (a s).unop ≫ g
    rw [map_add, ← Preadditive.add_comp]
    rfl
  zero_smul g := by
    change (a 0).unop ≫ g = 0
    rw [map_zero]
    exact zero_comp

/-- The left `R`-module of morphisms from `Z` to `W`, for an object `Z` with a right action
of `R`. -/
def homObj (W : L) : ModuleCat.{v} R :=
  @ModuleCat.of R _ (Z ⟶ W) _ (actionModule k Z a W)

/-- An element of the module of morphisms out of `Z`, as a morphism. -/
abbrev homObj.toHom {W : L} (g : homObj k Z a W) : Z ⟶ W := g

/-- A morphism out of `Z`, as an element of the module of morphisms out of `Z`. -/
abbrev homObj.ofHom {W : L} (g : Z ⟶ W) : homObj k Z a W := g

/-- The functor `W ↦ (Z ⟶ W)` from `L` to left `R`-modules, for an object `Z` with a right
action of `R`. -/
def homFunctor : L ⥤ ModuleCat.{v} R where
  obj W := homObj k Z a W
  map {W W'} u := ModuleCat.ofHom (X := homObj k Z a W) (Y := homObj k Z a W')
    { toFun := fun g => homObj.ofHom k Z a (homObj.toHom k Z a g ≫ u)
      map_add' := fun g g' => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun r g => Category.assoc _ _ _ }
  map_id W := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    exact Category.comp_id _
  map_comp u u' := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    exact (Category.assoc _ u u').symm

/-- The action of `R` on the module of morphisms out of `Z`. -/
theorem homFunctor_smul {W : L} (r : R) (g : homObj k Z a W) :
    r • g = homObj.ofHom k Z a ((a r).unop ≫ homObj.toHom k Z a g) := rfl

/-- The functor of morphisms out of `Z` acts on morphisms by composition. -/
theorem homFunctor_map_apply {W W' : L} (u : W ⟶ W') (g : homObj k Z a W) :
    ((homFunctor k Z a).map u).hom g = homObj.ofHom k Z a (homObj.toHom k Z a g ≫ u) := rfl

instance homFunctor_additive : (homFunctor k Z a).Additive where
  map_add {W W' u u'} := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    exact Preadditive.comp_add _ _ _ _ _ _

open ModuleCat in
theorem homFunctor_map_smul {W W' : L} (c : k) (u : W ⟶ W') :
    (homFunctor k Z a).map (c • u) = c • (homFunctor k Z a).map u := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro g
  obtain ⟨g', rfl⟩ : ∃ g' : Z ⟶ W, g' = g := ⟨g, rfl⟩
  change g' ≫ (c • u) = (a (algebraMap k R c)).unop ≫ g' ≫ u
  rw [AlgHom.commutes, Linear.comp_smul]
  change c • (g' ≫ u) = (c • 𝟙 Z) ≫ g' ≫ u
  rw [Linear.smul_comp, Category.id_comp]

/-- The morphisms out of `Z` are the module homomorphisms from the ring `R` to the module of
morphisms out of `Z`: evaluation at `1` is a bijection, natural in the target. -/
def corepresentableByRing :
    (homFunctor k Z a ⋙ coyoneda.obj (op (ModuleCat.of R R))).CorepresentableBy Z where
  homEquiv {W} :=
    { toFun := fun g => ModuleCat.ofHom (X := R) (Y := homObj k Z a W)
        (LinearMap.toSpanSingleton R (homObj k Z a W) (homObj.ofHom k Z a g))
      invFun := fun h => homObj.toHom k Z a (h.hom (1 : R))
      left_inv := fun g => one_smul R (homObj.ofHom k Z a g)
      right_inv := fun h => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        change r • h.hom (1 : R) = h.hom r
        rw [← map_smul, smul_eq_mul, mul_one] }
  homEquiv_comp {W W'} u g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    exact (Category.assoc _ _ _).symm

/-- The ring `R` lies in the domain of the partial left adjoint of the functor of morphisms
out of `Z`. -/
theorem leftAdjointObjIsDefined_ring :
    (homFunctor k Z a).leftAdjointObjIsDefined (ModuleCat.of R R) :=
  (corepresentableByRing k Z a).isCorepresentable

end HomFunctor

section FreeModuleCat

variable (R : Type v) [Ring R]

/-- The free module of rank `n` with its coordinates and coordinate inclusions, as a bicone
over `n` copies of the ring in the category of all modules. -/
def freeBicone (n : ℕ) : Bicone (fun _ : Fin n => ModuleCat.of R R) where
  pt := ModuleCat.of R (Fin n → R)
  π i := ModuleCat.ofHom (LinearMap.proj (R := R) (φ := fun _ : Fin n => R) i)
  ι i := ModuleCat.ofHom (LinearMap.single R (fun _ : Fin n => R) i)
  ι_π i j := by
    by_cases hij : i = j
    · subst hij
      rw [dif_pos rfl]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (Pi.single i (x : R) : Fin n → R) i = x
      rw [Pi.single_eq_same]
    · rw [dif_neg hij]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (Pi.single i (x : R) : Fin n → R) j = 0
      rw [Pi.single_eq_of_ne (Ne.symm hij)]

/-- The free module of rank `n` is a biproduct of `n` copies of the ring. -/
def freeBiconeIsBilimit (n : ℕ) : (freeBicone R n).IsBilimit :=
  isBilimitOfTotal _ (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    change ∑ i, (Pi.single i (x i) : Fin n → R) = x
    exact Finset.univ_sum_single x)

end FreeModuleCat

section Existence

variable (k : Type w) [Field k] {R : Type v} [Ring R] [Algebra k R]
variable {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L] [HasFiniteColimits L]
variable (Z : L) (a : R →ₐ[k] (End Z)ᵐᵒᵖ)

/-- Free modules of finite rank lie in the domain of the partial left adjoint of the functor
of morphisms out of `Z`. -/
theorem leftAdjointObjIsDefined_free (n : ℕ) :
    (homFunctor k Z a).leftAdjointObjIsDefined (ModuleCat.of R (Fin n → R)) :=
  Functor.leftAdjointObjIsDefined_of_isColimit (freeBiconeIsBilimit R n).isColimit
    fun _ => leftAdjointObjIsDefined_ring k Z a

variable [IsNoetherianRing R]

/-- Over a Noetherian ring, every finitely generated module lies in the domain of the
partial left adjoint of the functor of morphisms out of `Z`. -/
theorem leftAdjointObjIsDefined_fgModuleCat (X : FGModuleCat.{v} R) :
    (homFunctor k Z a).leftAdjointObjIsDefined
      ((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).obj X) := by
  obtain ⟨n, m, r, p, w, -, ⟨hc⟩⟩ := exists_presentation R X
  have hc' := isColimitCoforkMapOfIsColimit' (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)) w hc
  refine Functor.leftAdjointObjIsDefined_of_isColimit hc' ?_
  rintro (_ | _)
  · exact leftAdjointObjIsDefined_free k Z a m
  · exact leftAdjointObjIsDefined_free k Z a n

open ModuleCat in
/-- Eilenberg–Watts, object part: let `R` be a Noetherian algebra over a field `k` and `L` a
`k`-linear category with finite colimits. For every object `Z` of `L` with a right action
`a : R → (End Z)ᵐᵒᵖ` there is an additive, `k`-linear functor `G` from finitely generated
`R`-modules to `L` that preserves finite colimits, with an isomorphism `G R ≅ Z` carrying
right multiplication by `r` on `R` to the action of `r` on `Z`. (`G X` is the tensor product
of `X` with `Z` over `R`.) -/
theorem exists_functor_of_action :
    ∃ (G : FGModuleCat.{v} R ⥤ L) (e : G.obj (FGModuleCat.of R R) ≅ Z),
      G.Additive ∧ G.Linear k ∧ PreservesFiniteColimits G ∧
        ∀ r : R, G.map (mulRight r) ≫ e.hom = e.hom ≫ (a r).unop := by
  let S := forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)
  let H := homFunctor k Z a
  have hdef : ∀ X : FGModuleCat.{v} R, H.leftAdjointObjIsDefined (S.obj X) :=
    leftAdjointObjIsDefined_fgModuleCat k Z a
  let G := Functor.relativeLeftAdjoint H S hdef
  let P : FGModuleCat.{v} R := FGModuleCat.of R R
  let q := Functor.relativeHomEquiv H S hdef
  let c := corepresentableByRing k Z a
  -- the two universal elements
  let ζ : S.obj P ⟶ H.obj Z := c.homEquiv (𝟙 Z)
  let η : S.obj P ⟶ H.obj (G.obj P) := q P _ (𝟙 _)
  let eh : G.obj P ⟶ Z := (q P Z).symm ζ
  let ei : Z ⟶ G.obj P := c.homEquiv.symm η
  have h1 : eh ≫ ei = 𝟙 _ := by
    apply (q P _).injective
    rw [Functor.relativeHomEquiv_comp, Equiv.apply_symm_apply]
    exact (c.homEquiv_comp ei (𝟙 Z)).symm.trans
      ((congrArg c.homEquiv (Category.id_comp ei)).trans (Equiv.apply_symm_apply _ _))
  have h2 : ei ≫ eh = 𝟙 _ := by
    apply c.homEquiv.injective
    refine (c.homEquiv_comp eh ei).trans ?_
    refine (congrArg (fun t => t ≫ H.map eh) (Equiv.apply_symm_apply c.homEquiv η)).trans ?_
    refine (Functor.relativeHomEquiv_comp H S hdef (𝟙 _) eh).symm.trans ?_
    rw [Category.id_comp]
    exact Equiv.apply_symm_apply _ _
  have hSadd : S.Additive := ⟨rfl⟩
  have hS : S.Linear k := ⟨fun _ _ => rfl⟩
  have hH : H.Linear k := ⟨fun u c => homFunctor_map_smul k Z a c u⟩
  have hadd : G.Additive := Functor.additive_relativeLeftAdjoint H S hdef
  refine ⟨G, ⟨eh, ei, h1, h2⟩, hadd,
    ⟨fun f c => Functor.relativeLeftAdjoint_map_smul H S hdef k f c⟩,
    Functor.preservesFiniteColimits_relativeLeftAdjoint H S hdef, fun r => ?_⟩
  apply (q P Z).injective
  rw [Functor.relativeHomEquiv_map_comp, Functor.relativeHomEquiv_comp, Equiv.apply_symm_apply]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  obtain ⟨s', rfl⟩ : ∃ s' : R, s' = s := ⟨s, rfl⟩
  change homObj.ofHom k Z a ((a (s' * r)).unop ≫ 𝟙 Z) =
    homObj.ofHom k Z a (((a s').unop ≫ 𝟙 Z) ≫ (a r).unop)
  rw [map_mul]
  simp only [Category.comp_id]
  rfl


end Existence

end TensorCat.FiniteModules
