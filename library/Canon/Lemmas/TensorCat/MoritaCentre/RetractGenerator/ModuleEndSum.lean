/-
Direct sums and split idempotents in the dual category of a semisimple module category.
-/
import Canon.TensorCat.ModuleEnd
import Canon.Lemmas.TensorCat.AlphaInduction
import Canon.Lemmas.TensorCat.VecGForgetAction

/-!
# Retracts of sums of module endofunctors

Let `C` act bilinearly on a locally finite semisimple category `M`. Suppose given, objectwise,
an object `K m` with maps to and from the values `X j m` of finitely many module endofunctors,
`∑ j, i j ≫ q j = 𝟙`, such that every `q j ≫ i l` is the component of a morphism of module
endofunctors. Then `K` is a module endofunctor (`ModuleEnd.RetractSum.obj`) with the `i j` and
`q j` morphisms of module endofunctors.

* `TensorCat.ModuleEnd.hasFiniteBiproducts`: the dual category has finite biproducts.
* `TensorCat.ModuleEnd.isIdempotentComplete`: its idempotents split.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

noncomputable section

namespace TensorCat.ModuleEnd

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M]

/-- Objects with maps to and from the values of finitely many module endofunctors that present
them as retracts of the sum, by idempotent matrices of morphisms of module endofunctors. -/
structure RetractSum {J : Type} [Fintype J] (X : J → ModuleEnd k C M) where
  /-- The objects. -/
  K : M → M
  /-- The maps to the values. -/
  i (j : J) (m : M) : K m ⟶ (X j).toFunctor.obj m
  /-- The maps from the values. -/
  q (j : J) (m : M) : (X j).toFunctor.obj m ⟶ K m
  total (m : M) : ∑ j, i j m ≫ q j m = 𝟙 (K m)
  /-- The matrix of morphisms of module endofunctors. -/
  e (j l : J) : X j ⟶ X l
  q_i (j l : J) (m : M) : q j m ≫ i l m = (natTrans (e j l)).app m

namespace RetractSum

variable {J : Type} [Fintype J] {X : J → ModuleEnd k C M} (D : RetractSum X)

omit [Preadditive C] [Linear k C] in
/-- The maps to the values are jointly monic. -/
theorem ext_i {n m : M} {f g : n ⟶ D.K m} (h : ∀ j, f ≫ D.i j m = g ≫ D.i j m) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← D.total, Preadditive.comp_sum,
    Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← Category.assoc, h, Category.assoc]

omit [Preadditive C] [Linear k C] in
/-- The matrix fixes the maps to the values. -/
theorem sum_i_e (l : J) (m : M) :
    ∑ j, D.i j m ≫ (natTrans (D.e j l)).app m = D.i l m := by
  have h : ∀ j, D.i j m ≫ (natTrans (D.e j l)).app m = (D.i j m ≫ D.q j m) ≫ D.i l m :=
    fun j => by rw [← D.q_i, Category.assoc]
  rw [Finset.sum_congr rfl fun j _ => h j, ← Preadditive.sum_comp, D.total, Category.id_comp]

/-- The value on morphisms. -/
def map {m m' : M} (f : m ⟶ m') : D.K m ⟶ D.K m' :=
  ∑ j, D.i j m ≫ (X j).toFunctor.map f ≫ D.q j m'

omit [Preadditive C] [Linear k C] in
/-- The maps to the values are natural. -/
@[reassoc]
theorem map_i {m m' : M} (f : m ⟶ m') (l : J) :
    D.map f ≫ D.i l m' = D.i l m ≫ (X l).toFunctor.map f := by
  rw [map, Preadditive.sum_comp]
  conv_rhs => rw [← D.sum_i_e l m, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [Category.assoc, D.q_i, (natTrans (D.e j l)).naturality]

/-- The functor. -/
def functor : M ⥤ M where
  obj := D.K
  map := D.map
  map_id m := D.ext_i fun l => by rw [map_i, (X l).toFunctor.map_id]; simp
  map_comp f g := D.ext_i fun l => by
    rw [map_i, (X l).toFunctor.map_comp, Category.assoc, map_i, map_i_assoc]

instance : D.functor.Additive where
  map_add {m m' f g} := D.ext_i fun l => by
    change D.map (f + g) ≫ D.i l m' = (D.map f + D.map g) ≫ D.i l m'
    rw [Preadditive.add_comp, map_i, map_i, map_i, Functor.map_add, Preadditive.comp_add]

instance : D.functor.Linear k where
  map_smul {m m'} f r := D.ext_i fun l => by
    change D.map (r • f) ≫ D.i l m' = (r • D.map f) ≫ D.i l m'
    rw [Linear.smul_comp, map_i, map_i, Functor.map_smul, Linear.comp_smul]

variable [ActionLinear k C M]

variable (k) in
include k in
/-- The action distributes over finite sums of morphisms. -/
theorem actionHomRight_sum (c : C) {m m' : M} (f : J → (m ⟶ m')) :
    c ⊴ₗ (∑ j, f j) = ∑ j, c ⊴ₗ f j :=
  map_sum (AddMonoidHom.mk' (fun g : m ⟶ m' => c ⊴ₗ g) fun g g' =>
    ActionLinear.actionHomRight_add (k := k) c g g') f Finset.univ

/-- The maps to the values, acted on, are jointly monic. -/
theorem ext_action_i {c : C} {n m : M} {f g : n ⟶ c ⊙ₗ D.K m}
    (h : ∀ j, f ≫ c ⊴ₗ D.i j m = g ≫ c ⊴ₗ D.i j m) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← actionHomRight_id, ← D.total,
    actionHomRight_sum k, Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [actionHomRight_comp, ← Category.assoc, h, Category.assoc]

/-- The module structure. -/
def μ (c : C) (m : M) : c ⊙ₗ D.K m ⟶ D.K (c ⊙ₗ m) :=
  ∑ j, c ⊴ₗ D.i j m ≫ μₗ (X j).toFunctor c m ≫ D.q j (c ⊙ₗ m)

/-- The inverse module structure. -/
def δ (c : C) (m : M) : D.K (c ⊙ₗ m) ⟶ c ⊙ₗ D.K m :=
  ∑ j, D.i j (c ⊙ₗ m) ≫ δₗ (X j).toFunctor c m ≫ c ⊴ₗ D.q j m

/-- The maps to the values commute with the module structures. -/
@[reassoc]
theorem μ_i (c : C) (m : M) (l : J) :
    D.μ c m ≫ D.i l (c ⊙ₗ m) = c ⊴ₗ D.i l m ≫ μₗ (X l).toFunctor c m := by
  rw [μ, Preadditive.sum_comp]
  conv_rhs => rw [← D.sum_i_e l m, actionHomRight_sum k, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [Category.assoc, D.q_i, actionHomRight_comp, natTrans_μₗ]

omit [Preadditive C] [Linear k C] [ActionLinear k C M] in
/-- The maps to the values commute with the inverse module structures. -/
@[reassoc]
theorem δ_i (c : C) (m : M) (l : J) :
    D.δ c m ≫ c ⊴ₗ D.i l m = D.i l (c ⊙ₗ m) ≫ δₗ (X l).toFunctor c m := by
  rw [δ, Preadditive.sum_comp]
  conv_rhs => rw [← D.sum_i_e l (c ⊙ₗ m), Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [Category.assoc, ← actionHomRight_comp, D.q_i, δₗ_natTrans]

/-- The module structure, as an isomorphism. -/
def μIso (c : C) (m : M) : c ⊙ₗ D.functor.obj m ≅ D.functor.obj (c ⊙ₗ m) where
  hom := D.μ c m
  inv := D.δ c m
  hom_inv_id := D.ext_action_i fun l => by
    change (D.μ c m ≫ D.δ c m) ≫ c ⊴ₗ D.i l m = 𝟙 (c ⊙ₗ D.K m) ≫ c ⊴ₗ D.i l m
    simp [δ_i, μ_i_assoc]
  inv_hom_id := D.ext_i fun l => by
    change (D.δ c m ≫ D.μ c m) ≫ D.i l (c ⊙ₗ m) = 𝟙 (D.K (c ⊙ₗ m)) ≫ D.i l (c ⊙ₗ m)
    simp [μ_i, δ_i_assoc]

variable [IsLocallyFinite k M] [IsSemisimple M]

/-- The retract of the sum, as a module endofunctor. -/
def obj : ModuleEnd k C M where
  toFunctor := D.functor
  additive := inferInstance
  linear := inferInstance
  preservesFiniteColimits := by
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := M)
    subst ha
    exact preservesFiniteColimits_of_isSemisimple k _
  leftLinear := leftLinearOfIso _ D.μIso
    (fun {c c'} f m => D.ext_i fun l => by
      change (f ⊵ₗ D.K m ≫ D.μ c' m) ≫ D.i l _ = (D.μ c m ≫ D.map (f ⊵ₗ m)) ≫ D.i l _
      simp only [Category.assoc, μ_i, map_i, μ_i_assoc]
      rw [← action_exchange_assoc, μₗ_naturality_left])
    (fun c {m m'} f => D.ext_i fun l => by
      change (c ⊴ₗ D.map f ≫ D.μ c m') ≫ D.i l _ = (D.μ c m ≫ D.map (c ⊴ₗ f)) ≫ D.i l _
      simp only [Category.assoc, μ_i, map_i, μ_i_assoc]
      rw [← actionHomRight_comp_assoc, map_i, actionHomRight_comp_assoc, μₗ_naturality_right])
    (fun c c' m => D.ext_i fun l => by
      change (D.μ (c ⊗ c') m ≫ D.map (αₗ c c' m).hom) ≫ D.i l _ =
        ((αₗ c c' (D.K m)).hom ≫ c ⊴ₗ D.μ c' m ≫ D.μ c (c' ⊙ₗ m)) ≫ D.i l _
      simp only [Category.assoc, μ_i, map_i, μ_i_assoc]
      rw [μₗ_associativity, ← actionHomRight_comp_assoc, μ_i, actionHomRight_comp_assoc,
        tensor_actionHomRight]
      simp)
    (fun m => D.ext_i fun l => by
      change (λₗ (D.K m)).hom ≫ D.i l m = (D.μ (𝟙_ C) m ≫ D.map (λₗ m).hom) ≫ D.i l m
      simp only [Category.assoc, map_i, μ_i_assoc]
      rw [← μₗ_unitality, actionUnitIso_hom_naturality])

/-- The maps to the values, as morphisms of module endofunctors. -/
def inclHom (l : J) : D.obj ⟶ X l :=
  ⟨⟨fun m => D.i l m, fun _ _ f => D.map_i f l⟩, fun c m => D.δ_i c m l⟩

/-- The maps from the values, as morphisms of module endofunctors. -/
def projHom (j : J) : X j ⟶ D.obj :=
  ⟨⟨fun m => D.q j m, fun m m' f => D.ext_i fun l => by
      change ((X j).toFunctor.map f ≫ D.q j m') ≫ D.i l m' =
        (D.q j m ≫ D.map f) ≫ D.i l m'
      rw [Category.assoc, Category.assoc, map_i, D.q_i, ← Category.assoc, D.q_i,
        (natTrans (D.e j l)).naturality]⟩,
    fun c m => D.ext_action_i fun l => by
      change (δₗ (X j).toFunctor c m ≫ c ⊴ₗ D.q j m) ≫ c ⊴ₗ D.i l m =
        (D.q j (c ⊙ₗ m) ≫ D.δ c m) ≫ c ⊴ₗ D.i l m
      rw [Category.assoc, Category.assoc, ← actionHomRight_comp, D.q_i, δ_i, ← Category.assoc,
        δₗ_natTrans, D.q_i]⟩

/-- The composites are the entries of the matrix. -/
theorem projHom_inclHom (j l : J) : D.projHom j ≫ D.inclHom l = D.e j l :=
  ModuleEnd.hom_ext fun m => D.q_i j l m

/-- The composites the other way add up to the identity. -/
theorem sum_inclHom_projHom : ∑ j, D.inclHom j ≫ D.projHom j = 𝟙 D.obj := by
  let L (m : M) : (D.obj ⟶ D.obj) →+ (D.K m ⟶ D.K m) :=
    AddMonoidHom.mk' (fun ν => (natTrans ν).app m) fun _ _ => rfl
  refine ModuleEnd.hom_ext fun m => ?_
  change L m (∑ j, D.inclHom j ≫ D.projHom j) = 𝟙 (D.K m)
  rw [map_sum]
  exact D.total m

end RetractSum

variable [ActionLinear k C M] [IsLocallyFinite k M] [IsSemisimple M]

/-- The dual category of a semisimple module category has finite biproducts. -/
theorem hasFiniteBiproducts : HasFiniteBiproducts (ModuleEnd k C M) := by
  have := IsLocallyFinite.hasFiniteBiproducts k M
  refine ⟨fun n => ⟨fun X => ?_⟩⟩
  let D : RetractSum X :=
    { K := fun m => ⨁ fun j => (X j).toFunctor.obj m
      i := fun j m => biproduct.π (fun j => (X j).toFunctor.obj m) j
      q := fun j m => biproduct.ι (fun j => (X j).toFunctor.obj m) j
      total := fun m => biproduct.total
      e := fun j l => if h : j = l then eqToHom (congrArg X h) else 0
      q_i := fun j l m => by
        by_cases h : j = l
        · subst h
          simp
        · rw [biproduct.ι_π_ne _ h, dif_neg h]
          rfl }
  refine HasBiproduct.mk ⟨{ pt := D.obj, π := D.inclHom, ι := D.projHom, ι_π := fun j l => ?_ },
    isBilimitOfTotal _ D.sum_inclHom_projHom⟩
  refine (D.projHom_inclHom j l).trans ?_
  by_cases h : j = l <;> simp [D, h]

/-- Idempotents split in the dual category of a semisimple module category. -/
theorem isIdempotentComplete : IsIdempotentComplete (ModuleEnd k C M) := by
  refine ⟨fun X e he => ?_⟩
  have : IsIdempotentComplete M := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  choose K i q hiq hqi using fun m : M =>
    IsIdempotentComplete.idempotents_split (X.toFunctor.obj m) ((natTrans e).app m)
      (congrArg (fun ν : X ⟶ X => (natTrans ν).app m) he)
  let D : RetractSum (fun _ : Unit => X) :=
    { K := K
      i := fun _ => i
      q := fun _ => q
      total := fun m => by simp [hiq]
      e := fun _ _ => e
      q_i := fun _ _ m => hqi m }
  refine ⟨D.obj, D.inclHom (), D.projHom (), ?_, D.projHom_inclHom () ()⟩
  simpa using D.sum_inclHom_projHom

end TensorCat.ModuleEnd
