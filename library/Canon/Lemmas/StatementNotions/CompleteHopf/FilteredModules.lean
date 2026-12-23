/-
The category of complete filtered modules and the completed tensor product.
-/
import Canon.Lemmas.StatementNotions.CompleteHopf.TensorFiltration
import Mathlib.CategoryTheory.Category.Basic

/-!
# Complete filtered modules

A filtered module is complete if it is the inverse limit of its quotients by the steps of the
filtration.  The completed tensor product of two complete filtered modules is the completion of
their tensor product.  A map out of it that respects the filtrations is determined by its values on
the tensors `x ⊗ y`, and every map of the tensor product that respects the filtrations extends to
it.

## Main definitions

* `StatementNotions.CompleteFilteredModule k`: the category, with the linear maps that respect the
  filtrations.
* `StatementNotions.CompleteFilteredModule.tensor X Y`: the completed tensor product.

## Main results

* `StatementNotions.CompleteFilteredModule.tensor_hom_ext`: maps out of the completed tensor product.
* `StatementNotions.CompleteFilteredModule.lift`: their existence.
-/

universe u

noncomputable section

open CategoryTheory GoldmanTuraev
open scoped TensorProduct

namespace StatementNotions

/-- A **complete filtered module**: a module with a decreasing filtration, beginning with the whole
module, that is the inverse limit of its quotients by the steps of the filtration.

See more: massuyeau-formal-descriptions-turaev p.11 -/
structure CompleteFilteredModule (k : Type u) [CommRing k] where
  /-- The underlying type. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  /-- The filtration. -/
  filtration : ℕ → Submodule k carrier
  /-- The filtration begins with the whole module. -/
  filtration_zero : filtration 0 = ⊤
  /-- The filtration decreases. -/
  antitone : Antitone filtration
  /-- The module is its own completion. -/
  complete : Function.Bijective (filtrationCompletion.of filtration)

namespace CompleteFilteredModule

variable {k : Type u} [CommRing k]

instance : CoeSort (CompleteFilteredModule k) (Type u) := ⟨carrier⟩

instance (X : CompleteFilteredModule k) : AddCommGroup X := X.addCommGroup

instance (X : CompleteFilteredModule k) : Module k X := X.module

/-- A linear map that preserves the filtrations.

See more: massuyeau-formal-descriptions-turaev p.11 -/
@[ext]
structure Hom (X Y : CompleteFilteredModule k) where
  /-- The linear map. -/
  linearMap : X →ₗ[k] Y
  /-- It preserves the filtrations. -/
  le_comap : ∀ m, X.filtration m ≤ (Y.filtration m).comap linearMap

instance : Category (CompleteFilteredModule k) where
  Hom := Hom
  id X := ⟨.id, fun _ => le_rfl⟩
  comp f g := ⟨g.linearMap ∘ₗ f.linearMap, fun m _ hx => g.le_comap m (f.le_comap m hx)⟩

variable {X Y Z : CompleteFilteredModule k}

theorem mem_filtration_zero (x : X) : x ∈ X.filtration 0 := X.filtration_zero ▸ Submodule.mem_top

/-- The linear map of a morphism. -/
def app (f : X ⟶ Y) : X →ₗ[k] Y := Hom.linearMap f

theorem app_mem (f : X ⟶ Y) {m : ℕ} {x : X} (hx : x ∈ X.filtration m) : app f x ∈ Y.filtration m :=
  Hom.le_comap f m hx

@[simp]
theorem app_id (x : X) : app (𝟙 X) x = x := rfl

@[simp]
theorem app_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) : app (f ≫ g) x = app g (app f x) := rfl

theorem hom_ext {f g : X ⟶ Y} (h : ∀ x, app f x = app g x) : f = g :=
  Hom.ext (LinearMap.ext h)

theorem isCompletion (X : CompleteFilteredModule k) :
    IsCompletion X.filtration X.filtration LinearMap.id :=
  isCompletion_id_iff.2 X.complete

theorem eq_of_forall_sub_mem {x y : X} (h : ∀ m, x - y ∈ X.filtration m) : x = y :=
  sub_eq_zero.1 (X.isCompletion.eq_zero h)

/-- The completion of a filtered module. -/
theorem isCompletion_of {M : Type*} [AddCommGroup M] [Module k M] (F : ℕ → Submodule k M) :
    IsCompletion F (filtrationCompletion.filtration F) (filtrationCompletion.of F) :=
  ⟨.refl k _, fun _ => rfl, fun _ => Submodule.map_id _⟩

/-- The **completion** of a filtered module.

See more: massuyeau-formal-descriptions-turaev p.11 -/
def completion {M : Type u} [AddCommGroup M] [Module k M] (F : ℕ → Submodule k M) (h0 : F 0 = ⊤)
    (hF : Antitone F) : CompleteFilteredModule k where
  carrier := filtrationCompletion F
  filtration := filtrationCompletion.filtration F
  filtration_zero := (isCompletion_of F).zero_eq_top h0
  antitone := (isCompletion_of F).antitone hF
  complete := isCompletion_id_iff.1 ((isCompletion_of F).isCompletion_id hF)

variable (X Y) in
/-- The **completed tensor product**: the completion of the tensor product for the filtration by the
sums of the `X_i ⊗ Y_j` with `i + j = m`.

See more: massuyeau-formal-descriptions-turaev p.12 -/
def tensor : CompleteFilteredModule k :=
  completion (tensorFiltration X.filtration Y.filtration)
    (tensorFiltration_zero X.filtration_zero Y.filtration_zero)
    (antitone_tensorFiltration X.antitone Y.antitone)

variable (X Y) in
/-- The map of the tensor product to its completion. -/
def ofTensor : X ⊗[k] Y →ₗ[k] tensor X Y := filtrationCompletion.of _

theorem isCompletion_ofTensor : IsCompletion (tensorFiltration X.filtration Y.filtration)
    (tensor X Y).filtration (ofTensor X Y) :=
  isCompletion_of (tensorFiltration X.filtration Y.filtration)

/-- Morphisms that agree on the image of a completion are equal. -/
theorem hom_ext_of_isCompletion {M : Type*} [AddCommGroup M] [Module k M] {F : ℕ → Submodule k M}
    {i : M →ₗ[k] X} (h : IsCompletion F X.filtration i) {f g : X ⟶ Y}
    (hfg : ∀ x, app f (i x) = app g (i x)) : f = g :=
  hom_ext fun x => sub_eq_zero.1 <| h.eq_zero_of_forall (app f - app g)
    (fun _ _ hx => sub_mem (app_mem f hx) (app_mem g hx)) (fun _ hz => Y.isCompletion.eq_zero hz)
    (fun x => sub_eq_zero.2 (hfg x)) x

/-- A morphism out of the completed tensor product is determined by its values on tensors. -/
theorem tensor_hom_ext {f g : tensor X Y ⟶ Z}
    (h : ∀ x y, app f (ofTensor X Y (x ⊗ₜ y)) = app g (ofTensor X Y (x ⊗ₜ y))) : f = g :=
  hom_ext_of_isCompletion isCompletion_ofTensor fun t => LinearMap.congr_fun
    (TensorProduct.ext' h : app f ∘ₗ ofTensor X Y = app g ∘ₗ ofTensor X Y) t

/-- The extension of a map to a completion. -/
def extend {M : Type*} [AddCommGroup M] [Module k M] {F : ℕ → Submodule k M}
    {i : M →ₗ[k] X} (h : IsCompletion F X.filtration i) (f : M →ₗ[k] Y)
    (hf : ∀ m, F m ≤ (Y.filtration m).comap f) : X ⟶ Y :=
  ⟨_, (h.exists_extension Y.isCompletion f hf).choose_spec.2⟩

@[simp]
theorem app_extend {M : Type*} [AddCommGroup M] [Module k M] {F : ℕ → Submodule k M}
    {i : M →ₗ[k] X} (h : IsCompletion F X.filtration i) (f : M →ₗ[k] Y)
    (hf : ∀ m, F m ≤ (Y.filtration m).comap f) (x : M) : app (extend h f hf) (i x) = f x :=
  (h.exists_extension Y.isCompletion f hf).choose_spec.1 x

/-- The morphism out of the completed tensor product that extends a map of the tensor product. -/
def lift (f : X ⊗[k] Y →ₗ[k] Z)
    (hf : ∀ m, tensorFiltration X.filtration Y.filtration m ≤ (Z.filtration m).comap f) :
    tensor X Y ⟶ Z :=
  extend isCompletion_ofTensor f hf

@[simp]
theorem app_lift (f : X ⊗[k] Y →ₗ[k] Z)
    (hf : ∀ m, tensorFiltration X.filtration Y.filtration m ≤ (Z.filtration m).comap f)
    (t : X ⊗[k] Y) : app (lift f hf) (ofTensor X Y t) = f t :=
  app_extend ..

end CompleteFilteredModule

end StatementNotions
