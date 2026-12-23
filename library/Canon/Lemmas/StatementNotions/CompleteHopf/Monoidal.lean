/-
The symmetric monoidal category of complete filtered modules.
-/
import Canon.Lemmas.StatementNotions.CompleteHopf.FilteredModules
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetric monoidal category of complete filtered modules

The complete filtered modules over a commutative ring form a symmetric monoidal category with the
completed tensor product.  The unit is the ring with the filtration `k`, `0`, `0`, ….

## Main definitions

* `StatementNotions.CompleteFilteredModule.tmul x y`: the tensor `x ⊗ y` in the completed tensor
  product.
* The instances of `MonoidalCategory` and `SymmetricCategory`.
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory GoldmanTuraev
open scoped TensorProduct

namespace StatementNotions.CompleteFilteredModule

variable {k : Type u} [CommRing k] {X Y Z W X' Y' : CompleteFilteredModule k}

/-! ### Tensors -/

/-- The tensor `x ⊗ y` in the completed tensor product. -/
def tmul : X →ₗ[k] Y →ₗ[k] tensor X Y := (TensorProduct.mk k X Y).compr₂ (ofTensor X Y)

theorem tmul_mem {i j m : ℕ} (h : i + j = m) {x : X} {y : Y} (hx : x ∈ X.filtration i)
    (hy : y ∈ Y.filtration j) : tmul x y ∈ (tensor X Y).filtration m :=
  isCompletion_ofTensor.mem_iff.2 (tmul_mem_tensorFiltration h hx hy)

variable (X) in
/-- The morphism `x ↦ x ⊗ y`. -/
def tmulRight (y : Y) : X ⟶ tensor X Y :=
  ⟨tmul.flip y, fun _ _ hx => tmul_mem (add_zero _) hx (mem_filtration_zero y)⟩

variable (Y) in
/-- The morphism `y ↦ x ⊗ y`. -/
def tmulLeft (x : X) : Y ⟶ tensor X Y :=
  ⟨tmul x, fun _ _ hy => tmul_mem (zero_add _) (mem_filtration_zero x) hy⟩

@[simp]
theorem app_tmulRight (x : X) (y : Y) : app (tmulRight X y) x = tmul x y := rfl

@[simp]
theorem app_tmulLeft (x : X) (y : Y) : app (tmulLeft Y x) y = tmul x y := rfl

theorem hom_ext_tmul {f g : tensor X Y ⟶ Z} (h : ∀ x y, app f (tmul x y) = app g (tmul x y)) :
    f = g :=
  tensor_hom_ext h

theorem hom_ext_left {f g : tensor X Y ⟶ Z} (h : ∀ y, tmulRight X y ≫ f = tmulRight X y ≫ g) :
    f = g :=
  tensor_hom_ext fun x y => congrArg (app · x) (h y)

theorem hom_ext_right {f g : tensor X Y ⟶ Z} (h : ∀ x, tmulLeft Y x ≫ f = tmulLeft Y x ≫ g) :
    f = g :=
  tensor_hom_ext fun x y => congrArg (app · y) (h x)

/-- The completed tensor product of morphisms. -/
def tensorMap (f : X ⟶ X') (g : Y ⟶ Y') : tensor X Y ⟶ tensor X' Y' :=
  lift (ofTensor X' Y' ∘ₗ TensorProduct.map (app f) (app g)) fun _ _ ht =>
    isCompletion_ofTensor.mem_iff.2 (map_mem_tensorFiltration (F' := X'.filtration)
      (G' := Y'.filtration) (Hom.le_comap f) (Hom.le_comap g) ht)

@[simp]
theorem app_tensorMap (f : X ⟶ X') (g : Y ⟶ Y') (x : X) (y : Y) :
    app (tensorMap f g) (tmul x y) = tmul (app f x) (app g y) :=
  app_lift ..

/-! ### The associator -/

/-- Elements of the completed tensor product are near to elements of the tensor product. -/
theorem exists_rTensor_sub_mem (m : ℕ) (t : tensor X Y ⊗[k] Z) : ∃ s : (X ⊗[k] Y) ⊗[k] Z,
    t - (ofTensor X Y).rTensor Z s ∈ tensorFiltration (tensor X Y).filtration Z.filtration m := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero, sub_zero]; exact zero_mem _⟩
  | add t t' h h' =>
    obtain ⟨s, hs⟩ := h
    obtain ⟨s', hs'⟩ := h'
    exact ⟨s + s', by rw [map_add, add_sub_add_comm]; exact add_mem hs hs'⟩
  | tmul t z =>
    obtain ⟨s, hs⟩ := isCompletion_ofTensor.exists_sub_mem m t
    exact ⟨s ⊗ₜ z, by
      rw [LinearMap.rTensor_tmul, ← TensorProduct.sub_tmul]
      exact tmul_mem_tensorFiltration (add_zero m) hs (mem_filtration_zero z)⟩

/-- The completed tensor product of three modules is the completion of their tensor product. -/
theorem isCompletion_left :
    IsCompletion (tensorFiltration (tensorFiltration X.filtration Y.filtration) Z.filtration)
      (tensor (tensor X Y) Z).filtration (ofTensor (tensor X Y) Z ∘ₗ (ofTensor X Y).rTensor Z) :=
  isCompletion_ofTensor.comp (antitone_tensorFiltration (tensor X Y).antitone Z.antitone)
    (antitone_tensorFiltration (antitone_tensorFiltration X.antitone Y.antitone) Z.antitone)
    (j := (ofTensor X Y).rTensor Z) (fun _ => rfl)
    (fun _ _ => rTensor_mem_tensorFiltration_iff isCompletion_ofTensor Z.filtration_zero
      (antitone_tensorFiltration X.antitone Y.antitone)) exists_rTensor_sub_mem

theorem assoc_mem_tensorFiltration {m : ℕ} {t : (X ⊗[k] Y) ⊗[k] Z} (ht : t ∈ tensorFiltration
    (tensorFiltration X.filtration Y.filtration) Z.filtration m) :
    TensorProduct.assoc k X Y Z t ∈
      tensorFiltration X.filtration (tensorFiltration Y.filtration Z.filtration) m := by
  refine (tensorFiltration_le (S := (tensorFiltration X.filtration
    (tensorFiltration Y.filtration Z.filtration) m).comap
      (TensorProduct.assoc k X Y Z).toLinearMap)).2 (fun i j hij s hs z hz => ?_) ht
  refine (tensorFiltration_le (S := (tensorFiltration X.filtration
    (tensorFiltration Y.filtration Z.filtration) m).comap
      ((TensorProduct.assoc k X Y Z).toLinearMap ∘ₗ (TensorProduct.mk k _ Z).flip z))).2
    (fun a b hab u hu v hv => ?_) hs
  exact tmul_mem_tensorFiltration (j := b + j) (by omega) hu (tmul_mem_tensorFiltration rfl hv hz)

variable (X Y Z) in
/-- The associativity morphism. -/
def assocHom : tensor (tensor X Y) Z ⟶ tensor X (tensor Y Z) :=
  extend isCompletion_left (ofTensor X (tensor Y Z) ∘ₗ (ofTensor Y Z).lTensor X ∘ₗ
    (TensorProduct.assoc k X Y Z).toLinearMap) fun _ _ ht => isCompletion_ofTensor.mem_iff.2
      (lTensor_mem_tensorFiltration (G' := (tensor Y Z).filtration)
        (fun _ _ h => isCompletion_ofTensor.mem_iff.2 h) (assoc_mem_tensorFiltration ht))

@[simp]
theorem app_assocHom (x : X) (y : Y) (z : Z) :
    app (assocHom X Y Z) (tmul (tmul x y) z) = tmul x (tmul y z) :=
  app_extend isCompletion_left _ _ ((x ⊗ₜ y) ⊗ₜ z)

variable (X Y) in
/-- The exchange of the factors. -/
def braid : tensor X Y ⟶ tensor Y X :=
  lift (ofTensor Y X ∘ₗ (TensorProduct.comm k X Y).toLinearMap) fun _ _ ht =>
    isCompletion_ofTensor.mem_iff.2 (comm_mem_tensorFiltration ht)

@[simp]
theorem app_braid (x : X) (y : Y) : app (braid X Y) (tmul x y) = tmul y x :=
  app_lift ..

variable (X Y Z) in
/-- The inverse of the associativity morphism. -/
def assocInv : tensor X (tensor Y Z) ⟶ tensor (tensor X Y) Z :=
  braid X (tensor Y Z) ≫ tensorMap (braid Y Z) (𝟙 X) ≫ assocHom Z Y X ≫ braid Z (tensor Y X) ≫
    tensorMap (braid Y X) (𝟙 Z)

@[simp]
theorem app_assocInv (x : X) (y : Y) (z : Z) :
    app (assocInv X Y Z) (tmul x (tmul y z)) = tmul (tmul x y) z := by
  simp [assocInv]

variable (X Y Z) in
/-- The associativity isomorphism. -/
@[simps]
def assoc : tensor (tensor X Y) Z ≅ tensor X (tensor Y Z) where
  hom := assocHom X Y Z
  inv := assocInv X Y Z
  hom_inv_id := hom_ext_left fun z => tensor_hom_ext fun x y => by
    change app (assocInv X Y Z) (app (assocHom X Y Z) (tmul (tmul x y) z)) = tmul (tmul x y) z
    simp
  inv_hom_id := hom_ext_right fun x => tensor_hom_ext fun y z => by
    change app (assocHom X Y Z) (app (assocInv X Y Z) (tmul x (tmul y z))) = tmul x (tmul y z)
    simp

/-! ### The unit -/

variable (k) in
/-- The ring with the filtration `k`, `0`, `0`, …. -/
def unit : CompleteFilteredModule k where
  carrier := k
  filtration m := if m = 0 then ⊤ else ⊥
  filtration_zero := if_pos rfl
  antitone := antitone_discrete
  complete := isCompletion_id_iff.1 (isCompletion_discrete Function.bijective_id)

variable (k) in
/-- The ring as a module and as the unit. -/
def unitEquiv : k ≃ₗ[k] unit k := .refl k k

theorem unitEquiv_symm_eq_zero {m : ℕ} (hm : m ≠ 0) {r : unit k} (hr : r ∈ (unit k).filtration m) :
    (unitEquiv k).symm r = 0 := by
  have h : r ∈ (if m = 0 then ⊤ else ⊥ : Submodule k k) := hr
  rw [if_neg hm] at h
  exact h

variable (X) in
/-- The morphism `r ⊗ x ↦ r x`. -/
def leftUnitHom : tensor (unit k) X ⟶ X :=
  lift ((TensorProduct.lid k X).toLinearMap ∘ₗ (unitEquiv k).symm.toLinearMap.rTensor X)
    fun m => tensorFiltration_le.2 fun i j hij r hr x hx => by
      change (unitEquiv k).symm r • x ∈ X.filtration m
      rcases eq_or_ne i 0 with rfl | hi
      · obtain rfl : j = m := by omega
        exact Submodule.smul_mem _ _ hx
      · rw [unitEquiv_symm_eq_zero hi hr, zero_smul]
        exact zero_mem _

@[simp]
theorem app_leftUnitHom (r : unit k) (x : X) :
    app (leftUnitHom X) (tmul r x) = (unitEquiv k).symm r • x :=
  app_lift ..

variable (X) in
/-- The left unit isomorphism `r ⊗ x ↦ r x`. -/
@[simps]
def leftUnit : tensor (unit k) X ≅ X where
  hom := leftUnitHom X
  inv := tmulLeft X (unitEquiv k 1)
  hom_inv_id := tensor_hom_ext fun r x => by
    change tmul (unitEquiv k 1) (app (leftUnitHom X) (tmul r x)) = tmul r x
    rw [app_leftUnitHom, map_smul, ← LinearMap.smul_apply, ← map_smul, ← map_smul, smul_eq_mul,
      mul_one, LinearEquiv.apply_symm_apply]
  inv_hom_id := hom_ext fun x => by
    change app (leftUnitHom X) (tmul (unitEquiv k 1) x) = x
    rw [app_leftUnitHom, LinearEquiv.symm_apply_apply, one_smul]

variable (X Y) in
/-- The exchange of the factors is an isomorphism. -/
@[simps]
def braidIso : tensor X Y ≅ tensor Y X where
  hom := braid X Y
  inv := braid Y X
  hom_inv_id := tensor_hom_ext fun x y => by
    change app (braid Y X) (app (braid X Y) (tmul x y)) = tmul x y
    simp
  inv_hom_id := tensor_hom_ext fun x y => by
    change app (braid X Y) (app (braid Y X) (tmul x y)) = tmul x y
    simp

theorem tensorMap_id : tensorMap (𝟙 X) (𝟙 Y) = 𝟙 (tensor X Y) :=
  hom_ext_tmul fun x y => by simp

theorem tensorMap_comp {X'' Y'' : CompleteFilteredModule k} (f : X ⟶ X') (f' : X' ⟶ X'')
    (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    tensorMap f g ≫ tensorMap f' g' = tensorMap (f ≫ f') (g ≫ g') :=
  hom_ext_tmul fun x y => by simp

theorem tensorMap_braid (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap f g ≫ braid X' Y' = braid X Y ≫ tensorMap g f :=
  hom_ext_tmul fun x y => by simp

theorem hexagon : assocHom X Y Z ≫ braid X (tensor Y Z) ≫ assocHom Y Z X =
    tensorMap (braid X Y) (𝟙 Z) ≫ assocHom Y X Z ≫ tensorMap (𝟙 Y) (braid X Z) :=
  hom_ext_left fun z => hom_ext_tmul fun x y => by simp

theorem hexagon_inv : assocInv X Y Z ≫ braid (tensor X Y) Z ≫ assocInv Z X Y =
    tensorMap (𝟙 X) (braid Y Z) ≫ assocInv X Z Y ≫ tensorMap (braid X Z) (𝟙 Y) :=
  hom_ext_right fun x => hom_ext_tmul fun y z => by simp

instance : MonoidalCategory (CompleteFilteredModule k) where
  tensorObj := tensor
  whiskerLeft X _ _ f := tensorMap (𝟙 X) f
  whiskerRight f Y := tensorMap f (𝟙 Y)
  tensorHom f g := tensorMap f g
  tensorUnit := unit k
  associator := assoc
  leftUnitor := leftUnit
  rightUnitor X := braidIso X (unit k) ≪≫ leftUnit X
  tensorHom_def f g := (tensorMap_comp f (𝟙 _) (𝟙 _) g).symm
  id_tensorHom_id _ _ := tensorMap_id
  tensorHom_comp_tensorHom f f' g g' := tensorMap_comp f g f' g'
  whiskerLeft_id _ _ := tensorMap_id
  id_whiskerRight _ _ := tensorMap_id
  associator_naturality f g h := hom_ext_left fun z => hom_ext_tmul fun x y => by simp
  leftUnitor_naturality f := hom_ext_tmul fun r x => by simp
  rightUnitor_naturality f := hom_ext_tmul fun x r => by simp
  pentagon _ _ _ _ := hom_ext_left fun z => hom_ext_left fun y => hom_ext_tmul fun w x => by simp
  triangle _ _ := hom_ext_left fun y => hom_ext_tmul fun x r => by simp

instance : SymmetricCategory (CompleteFilteredModule k) where
  braiding := braidIso
  braiding_naturality_right _ _ _ f := tensorMap_braid (𝟙 _) f
  braiding_naturality_left f _ := tensorMap_braid f (𝟙 _)
  hexagon_forward _ _ _ := hexagon
  hexagon_reverse _ _ _ := hexagon_inv
  symmetry X Y := (braidIso X Y).hom_inv_id

/-! ### Values -/

/-- Isomorphisms carry the filtration onto the filtration. -/
theorem app_hom_mem_iff (i : X ≅ Y) {m : ℕ} {x : X} :
    app i.hom x ∈ Y.filtration m ↔ x ∈ X.filtration m := by
  refine ⟨fun h => ?_, app_mem i.hom⟩
  rw [← app_id x, ← i.hom_inv_id]
  exact app_mem i.inv h

/-- The tensor `x ⊗ y` in the tensor product of the monoidal category. -/
def pure : X →ₗ[k] Y →ₗ[k] (X ⊗ Y : CompleteFilteredModule k) := tmul

@[ext]
theorem hom_ext_pure {f g : X ⊗ Y ⟶ Z} (h : ∀ x y, app f (pure x y) = app g (pure x y)) : f = g :=
  hom_ext_tmul h

theorem hom_ext_pure₃ {f g : (X ⊗ Y) ⊗ Z ⟶ W}
    (h : ∀ x y z, app f (pure (pure x y) z) = app g (pure (pure x y) z)) : f = g :=
  hom_ext_left fun z => hom_ext_tmul fun x y => h x y z

theorem hom_ext_pure₄ {f g : (X ⊗ Y) ⊗ (Z ⊗ W) ⟶ X'}
    (h : ∀ x y z w, app f (pure (pure x y) (pure z w)) = app g (pure (pure x y) (pure z w))) :
    f = g :=
  hom_ext_right fun t => hom_ext_tmul fun z w => congrArg (app · t) <|
    hom_ext_tmul (f := tmulRight _ (pure z w) ≫ f) (g := tmulRight _ (pure z w) ≫ g)
      fun x y => h x y z w

variable (k) in
/-- The ring as the unit of the monoidal category. -/
def unitIso : k ≃ₗ[k] (𝟙_ (CompleteFilteredModule k) : CompleteFilteredModule k) := unitEquiv k

theorem pure_mem {i j m : ℕ} (h : i + j = m) {x : X} {y : Y} (hx : x ∈ X.filtration i)
    (hy : y ∈ Y.filtration j) : pure x y ∈ (X ⊗ Y : CompleteFilteredModule k).filtration m :=
  tmul_mem h hx hy

theorem unitIso_eq_smul (r : k) : unitIso k r = r • unitIso k 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]

@[simp]
theorem app_tensorHom (f : X ⟶ X') (g : Y ⟶ Y') (x : X) (y : Y) :
    app (f ⊗ₘ g) (pure x y) = pure (app f x) (app g y) := app_tensorMap ..

@[simp]
theorem app_whiskerLeft (f : X ⟶ Y) (z : Z) (x : X) : app (Z ◁ f) (pure z x) = pure z (app f x) :=
  app_tensorMap ..

@[simp]
theorem app_whiskerRight (f : X ⟶ Y) (x : X) (z : Z) : app (f ▷ Z) (pure x z) = pure (app f x) z :=
  app_tensorMap ..

@[simp]
theorem app_associator_hom (x : X) (y : Y) (z : Z) :
    app (α_ X Y Z).hom (pure (pure x y) z) = pure x (pure y z) := app_assocHom ..

@[simp]
theorem app_associator_inv (x : X) (y : Y) (z : Z) :
    app (α_ X Y Z).inv (pure x (pure y z)) = pure (pure x y) z := app_assocInv ..

@[simp]
theorem app_leftUnitor_hom (r : k) (x : X) : app (λ_ X).hom (pure (unitIso k r) x) = r • x :=
  app_leftUnitHom ..

@[simp]
theorem app_leftUnitor_inv (x : X) : app (λ_ X).inv x = pure (unitIso k 1) x := rfl

@[simp]
theorem app_rightUnitor_hom (r : k) (x : X) : app (ρ_ X).hom (pure x (unitIso k r)) = r • x := by
  change app (leftUnitHom X) (app (braid X (unit k)) (tmul x (unitEquiv k r))) = _
  rw [app_braid]
  exact app_leftUnitHom ..

@[simp]
theorem app_rightUnitor_inv (x : X) : app (ρ_ X).inv x = pure x (unitIso k 1) :=
  app_braid ..

@[simp]
theorem app_braiding_hom (x : X) (y : Y) : app (β_ X Y).hom (pure x y) = pure y x := app_braid ..

@[simp]
theorem app_tensorμ (x : X) (y : Y) (z : Z) (w : W) :
    app (tensorμ X Y Z W) (pure (pure x y) (pure z w)) = pure (pure x z) (pure y w) := by
  simp [tensorμ]

end StatementNotions.CompleteFilteredModule
