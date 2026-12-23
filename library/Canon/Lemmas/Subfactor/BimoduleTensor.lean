import Canon.Subfactor.BimoduleTensor
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Lemmas on the tensor product of bimodules

The working theory of `Subfactor.bimodTensor X Y`, the tensor product `X ⊗_B Y` of an
`A`-`B`-bimodule and a `B`-`C`-bimodule over a commutative ring `k`.

## Main definitions and results

* `Subfactor.bimodTensor.tmul_balanced`: `(x b) ⊗ y = x ⊗ (b y)` in `X ⊗_B Y`.
* `Subfactor.bimodTensor.liftK`, `Subfactor.bimodTensor.homMk`, `Subfactor.bimodTensor.hom_ext`:
  maps out of `X ⊗_B Y` are balanced bilinear maps.
* `Subfactor.bimodTensor.mk`: the class map `X ⊗[k] Y →ₗ[k] X ⊗_B Y`, which is surjective.
* `Subfactor.bimodTensor.map`, `Subfactor.bimodTensor.assocIso`,
  `Subfactor.bimodTensor.leftUnitorIso`, `Subfactor.bimodTensor.rightUnitorIso`: functoriality,
  associativity and the two unit isomorphisms, with the pentagon and the triangle identity.
* `Subfactor.regularBimod k A`: the algebra `A` as a bimodule over itself.
* `Subfactor.restrictBimod f g`: restriction of the two actions along algebra maps.
* `Subfactor.algBimod f g`: an algebra `R` as an `A`-`B`-bimodule along algebra maps `f : A → R`
  and `g : B → R`; `Subfactor.algBimod.twistIso`: for `A` with its right action twisted by
  endomorphisms, `A_σ ⊗_A A_τ ≅ A_{σ ∘ τ}`.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe w u

namespace Subfactor

variable {k : Type w} [CommRing k]

namespace bimodTensor

variable {A B C D : Type u} [Ring A] [Ring B] [Ring C] [Ring D]
  [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D]

variable {X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)} {Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)}

/-- The balancing relation: `(x b) ⊗ y = x ⊗ (b y)` in `X ⊗_B Y`. -/
theorem tmul_balanced (x : X) (b : B) (y : Y) :
    tmul (((1 : A) ⊗ₜ[k] op b) • x) y = tmul x ((b ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • y) :=
  (Submodule.Quotient.eq (balanced X Y)).mpr (Submodule.subset_span ⟨x, b, y, rfl⟩)

/-- The balancing relations span the same subgroup over `k` as over `A ⊗[k] Cᵐᵒᵖ`. -/
theorem balanced_le_span (t : PreTensor X Y) (ht : t ∈ balanced X Y) :
    (show X ⊗[k] Y from t) ∈ Submodule.span k (balancingSet X Y) := by
  induction ht using Submodule.span_induction with
  | mem t h => exact Submodule.subset_span h
  | zero => exact zero_mem _
  | add s t _ _ hs ht => exact add_mem hs ht
  | smul r t _ ht =>
    change preAct X Y r t ∈ _
    induction r using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul a c =>
      have key : Submodule.span k (balancingSet X Y) ≤
          (Submodule.span k (balancingSet X Y)).comap (preAct X Y (a ⊗ₜ[k] c)) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, b, y, rfl⟩
        refine Submodule.subset_span ⟨(a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • x, b, ((1 : B) ⊗ₜ[k] c) • y, ?_⟩
        simp only [map_sub, preAct_tmul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul]
      exact key ht
    | add r s hr hs =>
      rw [map_add]
      exact add_mem hr hs

section LiftAddHom

variable {P : Type u} [AddCommGroup P]

theorem liftAddHom_aux (f : X →+ Y →+ P)
    (hk : ∀ (c : k) (x : X) (y : Y), f (c • x) y = f x (c • y))
    (hf : ∀ (x : X) (b : B) (y : Y),
      f (((1 : A) ⊗ₜ[k] op b) • x) y = f x ((b ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • y))
    (t : X ⊗[k] Y) (ht : t ∈ Submodule.span k (balancingSet X Y)) (c : k) :
    TensorProduct.liftAddHom f hk (c • t) = 0 := by
  induction ht using Submodule.span_induction generalizing c with
  | mem t h =>
    obtain ⟨x, b, y, rfl⟩ := h
    rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', map_sub,
      TensorProduct.liftAddHom_tmul, TensorProduct.liftAddHom_tmul, hk, hf, hk, smul_comm c,
      sub_self]
  | zero => rw [smul_zero, map_zero]
  | add s t _ _ hs ht => rw [smul_add, map_add, hs, ht, add_zero]
  | smul c' t _ ht => rw [smul_smul, ht]

/-- The additive map out of `X ⊗_B Y` induced by a biadditive map that is balanced over the
ground ring and over `B`. -/
def liftAddHom (f : X →+ Y →+ P)
    (hk : ∀ (c : k) (x : X) (y : Y), f (c • x) y = f x (c • y))
    (hf : ∀ (x : X) (b : B) (y : Y),
      f (((1 : A) ⊗ₜ[k] op b) • x) y = f x ((b ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • y)) :
    bimodTensor X Y →+ P :=
  QuotientAddGroup.lift (balanced X Y).toAddSubgroup
    (show PreTensor X Y →+ P from TensorProduct.liftAddHom f hk) (fun t ht =>
      (congrArg (TensorProduct.liftAddHom f hk) (one_smul k (show X ⊗[k] Y from t)).symm).trans
        (liftAddHom_aux f hk hf t (balanced_le_span t ht) 1))

@[simp] theorem liftAddHom_tmul (f : X →+ Y →+ P)
    (hk : ∀ (c : k) (x : X) (y : Y), f (c • x) y = f x (c • y))
    (hf : ∀ (x : X) (b : B) (y : Y),
      f (((1 : A) ⊗ₜ[k] op b) • x) y = f x ((b ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • y)) (x : X) (y : Y) :
    liftAddHom f hk hf (tmul x y) = f x y :=
  TensorProduct.liftAddHom_tmul f hk x y

/-- Two additive maps on `X ⊗_B Y` are equal when they agree on classes of pure tensors. -/
theorem addHom_ext {g h : bimodTensor X Y →+ P} (H : ∀ x y, g (tmul x y) = h (tmul x y)) :
    g = h := by
  ext t
  induction t using induction with
  | h x y => exact H x y
  | hadd s t hs ht => rw [map_add, map_add, hs, ht]

end LiftAddHom

section Lift

variable {P : Type u} [AddCommGroup P] [Module k P]

/-- The additive map out of `X ⊗_B Y` induced by a balanced bilinear map. -/
def liftAdd (f : X →ₗ[k] Y →ₗ[k] P)
    (hf : ∀ (x : X) (b : B) (y : Y),
      f (((1 : A) ⊗ₜ[k] op b) • x) y = f x ((b ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • y)) :
    bimodTensor X Y →+ P :=
  QuotientAddGroup.lift (balanced X Y).toAddSubgroup
    (show PreTensor X Y →+ P from (TensorProduct.lift f).toAddMonoidHom) (fun t ht => by
      have h := balanced_le_span t ht
      have key : Submodule.span k (balancingSet X Y) ≤ LinearMap.ker (TensorProduct.lift f) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, b, y, rfl⟩
        simp [hf]
      exact key h)

theorem liftAdd_tmul (f : X →ₗ[k] Y →ₗ[k] P)
    (hf : ∀ (x : X) (b : B) (y : Y),
      f (((1 : A) ⊗ₜ[k] op b) • x) y = f x ((b ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • y)) (x : X) (y : Y) :
    liftAdd f hf (tmul x y) = f x y := by
  show TensorProduct.lift f (x ⊗ₜ[k] y) = _
  simp

theorem liftAdd_smul (f : X →ₗ[k] Y →ₗ[k] P)
    (hf : ∀ (x : X) (b : B) (y : Y),
      f (((1 : A) ⊗ₜ[k] op b) • x) y = f x ((b ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • y)) (c : k)
    (t : bimodTensor X Y) : liftAdd f hf (c • t) = c • liftAdd f hf t := by
  induction t using induction with
  | h x y => rw [base_smul_tmul, liftAdd_tmul, liftAdd_tmul, map_smul, LinearMap.smul_apply]
  | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]

/-- The universal property of `X ⊗_B Y` over the ground ring: a `k`-bilinear map `f` on
`X × Y` with `f (x b) y = f x (b y)` induces a `k`-linear map on `X ⊗_B Y`. -/
def liftK (f : X →ₗ[k] Y →ₗ[k] P)
    (hf : ∀ (x : X) (b : B) (y : Y),
      f (((1 : A) ⊗ₜ[k] op b) • x) y = f x ((b ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • y)) :
    bimodTensor X Y →ₗ[k] P where
  toFun := liftAdd f hf
  map_add' := map_add _
  map_smul' := liftAdd_smul f hf

@[simp] theorem liftK_tmul (f : X →ₗ[k] Y →ₗ[k] P)
    (hf : ∀ (x : X) (b : B) (y : Y),
      f (((1 : A) ⊗ₜ[k] op b) • x) y = f x ((b ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • y)) (x : X) (y : Y) :
    liftK f hf (tmul x y) = f x y :=
  liftAdd_tmul f hf x y

/-- Two `k`-linear maps on `X ⊗_B Y` are equal when they agree on classes of pure tensors. -/
theorem ext_k {g h : bimodTensor X Y →ₗ[k] P} (H : ∀ x y, g (tmul x y) = h (tmul x y)) :
    g = h := by
  ext t
  induction t using induction with
  | h x y => exact H x y
  | hadd s t hs ht => rw [map_add, map_add, hs, ht]

end Lift

/-- The `k`-bilinear map `(x, y) ↦ [x ⊗ y]` into `X ⊗_B Y`. -/
def tmulₗ (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)) :
    X →ₗ[k] Y →ₗ[k] bimodTensor X Y :=
  LinearMap.mk₂ k tmul add_tmul (fun c x y => (base_smul_tmul c x y).symm) tmul_add
    (fun c x y => tmul_base_smul c x y)

@[simp] theorem tmulₗ_apply (x : X) (y : Y) : tmulₗ X Y x y = tmul x y := rfl

/-- The class map from the tensor product over the ground ring onto `X ⊗_B Y`. -/
def mk (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)) :
    X ⊗[k] Y →ₗ[k] bimodTensor X Y :=
  TensorProduct.lift (tmulₗ X Y)

@[simp] theorem mk_tmul (x : X) (y : Y) : mk X Y (x ⊗ₜ[k] y) = tmul x y := by
  simp [mk]

/-- Every element of `X ⊗_B Y` is the class of an element of `X ⊗[k] Y`. -/
theorem mk_surjective : Function.Surjective (mk X Y) := by
  intro t
  induction t using induction with
  | h x y => exact ⟨x ⊗ₜ[k] y, mk_tmul x y⟩
  | hadd s t hs ht =>
    obtain ⟨s', rfl⟩ := hs
    obtain ⟨t', rfl⟩ := ht
    exact ⟨s' + t', _root_.map_add _ _ _⟩

theorem homMk_aux {Z : ModuleCat.{u} (A ⊗[k] Cᵐᵒᵖ)} (g : bimodTensor X Y →ₗ[k] Z)
    (hg : ∀ (a : A) (c : Cᵐᵒᵖ) (x : X) (y : Y),
      g (tmul ((a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • x) (((1 : B) ⊗ₜ[k] c) • y)) = (a ⊗ₜ[k] c) • g (tmul x y))
    (r : A ⊗[k] Cᵐᵒᵖ) (t : bimodTensor X Y) : g (r • t) = r • g t := by
  induction r using TensorProduct.induction_on with
  | zero =>
    exact (congrArg g (zero_smul (A ⊗[k] Cᵐᵒᵖ) t)).trans
      ((map_zero g).trans (zero_smul (A ⊗[k] Cᵐᵒᵖ) (g t)).symm)
  | tmul a c =>
    induction t using induction with
    | h x y => rw [smul_tmul, hg]
    | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]
  | add r s hr hs => rw [add_smul, map_add, hr, hs, add_smul]

/-- A `k`-linear map out of `X ⊗_B Y` that respects the two actions on classes of pure tensors
is a morphism of bimodules. -/
def homMk {Z : ModuleCat.{u} (A ⊗[k] Cᵐᵒᵖ)} (g : bimodTensor X Y →ₗ[k] Z)
    (hg : ∀ (a : A) (c : Cᵐᵒᵖ) (x : X) (y : Y),
      g (tmul ((a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • x) (((1 : B) ⊗ₜ[k] c) • y)) = (a ⊗ₜ[k] c) • g (tmul x y)) :
    bimodTensor X Y ⟶ Z :=
  ModuleCat.ofHom
    { toFun := g
      map_add' := map_add g
      map_smul' := homMk_aux g hg }

@[simp] theorem homMk_tmul {Z : ModuleCat.{u} (A ⊗[k] Cᵐᵒᵖ)} (g : bimodTensor X Y →ₗ[k] Z)
    (hg : ∀ (a : A) (c : Cᵐᵒᵖ) (x : X) (y : Y),
      g (tmul ((a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • x) (((1 : B) ⊗ₜ[k] c) • y)) = (a ⊗ₜ[k] c) • g (tmul x y))
    (x : X) (y : Y) : (homMk g hg).hom (tmul x y) = g (tmul x y) := rfl

/-- Two morphisms of bimodules on `X ⊗_B Y` are equal when they agree on classes of pure
tensors. -/
theorem hom_ext {Z : ModuleCat.{u} (A ⊗[k] Cᵐᵒᵖ)} {g h : bimodTensor X Y ⟶ Z}
    (H : ∀ x y, g.hom (tmul x y) = h.hom (tmul x y)) : g = h := by
  ext t
  induction t using induction with
  | h x y => exact H x y
  | hadd s t hs ht => rw [map_add, map_add, hs, ht]

/-- A morphism of modules over a `k`-algebra, as a `k`-linear map. -/
abbrev homK {R : Type u} [Ring R] [Algebra k R] {X X' : ModuleCat.{u} R} (f : X ⟶ X') :
    X →ₗ[k] X' :=
  f.hom.restrictScalars k

/-- The morphism `f ⊗_B g` induced by morphisms of bimodules `f` and `g`: it sends the class of
`x ⊗ y` to the class of `f x ⊗ g y`. -/
def map {X X' : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)} {Y Y' : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)}
    (f : X ⟶ X') (g : Y ⟶ Y') : bimodTensor X Y ⟶ bimodTensor X' Y' :=
  homMk (liftK ((tmulₗ X' Y').compl₁₂ (homK f) (homK g)) (fun x b y => by
      simp only [LinearMap.compl₁₂_apply, LinearMap.restrictScalars_apply, map_smul]
      exact tmul_balanced _ _ _))
    (fun a c x y => by
      simp only [liftK_tmul, LinearMap.compl₁₂_apply, LinearMap.restrictScalars_apply, map_smul]
      exact (smul_tmul _ _ _ _).symm)

@[simp] theorem map_tmul {X X' : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)}
    {Y Y' : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)} (f : X ⟶ X') (g : Y ⟶ Y') (x : X) (y : Y) :
    (map f g).hom (tmul x y) = tmul (f.hom x) (g.hom y) := by
  simp [map]

theorem map_id (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)) :
    map (𝟙 X) (𝟙 Y) = 𝟙 (bimodTensor X Y) :=
  hom_ext fun x y => by simp

theorem map_comp {X X' X'' : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)}
    {Y Y' Y'' : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)} (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'')
    (g' : Y' ⟶ Y'') : map f g ≫ map f' g' = map (f ≫ f') (g ≫ g') :=
  hom_ext fun x y => by simp

theorem map_eq_comp {X X' : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)}
    {Y Y' : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)} (f : X ⟶ X') (g : Y ⟶ Y') :
    map f g = map f (𝟙 Y) ≫ map (𝟙 X') g := by
  rw [map_comp, Category.comp_id, Category.id_comp]

theorem map_zero_right {X X' : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)}
    {Y Y' : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)} (f : X ⟶ X') : map f (0 : Y ⟶ Y') = 0 :=
  hom_ext fun x y => by simp [tmul_zero]

theorem map_zero_left {X X' : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)}
    {Y Y' : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)} (g : Y ⟶ Y') : map (0 : X ⟶ X') g = 0 :=
  hom_ext fun x y => by simp [zero_tmul]

theorem map_add_right {X X' : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)}
    {Y Y' : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)} (f : X ⟶ X') (g g' : Y ⟶ Y') :
    map f (g + g') = map f g + map f g' :=
  hom_ext fun x y => by simp [tmul_add]

theorem map_add_left {X X' : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)}
    {Y Y' : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)} (f f' : X ⟶ X') (g : Y ⟶ Y') :
    map (f + f') g = map f g + map f' g :=
  hom_ext fun x y => by simp [add_tmul]

theorem map_smul_right {X X' : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)}
    {Y Y' : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)} (c : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    map f (c • g) = c • map f g :=
  hom_ext fun x y => by simp [tmul_base_smul]

theorem map_smul_left {X X' : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)}
    {Y Y' : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)} (c : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    map (c • f) g = c • map f g :=
  hom_ext fun x y => by simp [base_smul_tmul]

section Associator

variable (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ))
  (Z : ModuleCat.{u} (C ⊗[k] Dᵐᵒᵖ))

/-- The trilinear map `(x, y, z) ↦ [x ⊗ [y ⊗ z]]`. -/
def assocAux₁ : X →ₗ[k] Y →ₗ[k] Z →ₗ[k] bimodTensor X (bimodTensor Y Z) :=
  ((LinearMap.llcomp k Z (bimodTensor Y Z) (bimodTensor X (bimodTensor Y Z))).comp
    (tmulₗ X (bimodTensor Y Z))).compl₂ (tmulₗ Y Z)

@[simp] theorem assocAux₁_apply (x : X) (y : Y) (z : Z) :
    assocAux₁ X Y Z x y z = tmul x (tmul y z) := rfl

/-- The bilinear map `([x ⊗ y], z) ↦ [x ⊗ [y ⊗ z]]`. -/
def assocAux₂ : bimodTensor X Y →ₗ[k] Z →ₗ[k] bimodTensor X (bimodTensor Y Z) :=
  liftK (assocAux₁ X Y Z) (fun x b y => by
    ext z
    rw [assocAux₁_apply, assocAux₁_apply, tmul_balanced, left_smul_tmul])

@[simp] theorem assocAux₂_tmul (x : X) (y : Y) (z : Z) :
    assocAux₂ X Y Z (tmul x y) z = tmul x (tmul y z) := by
  simp [assocAux₂]

theorem assocAux₂_balanced (t : bimodTensor X Y) (c : C) (z : Z) :
    assocAux₂ X Y Z (((1 : A) ⊗ₜ[k] op c) • t) z =
      assocAux₂ X Y Z t ((c ⊗ₜ[k] (1 : Dᵐᵒᵖ)) • z) := by
  induction t using induction with
  | h x y => rw [right_smul_tmul, assocAux₂_tmul, assocAux₂_tmul, tmul_balanced]
  | hadd s t hs ht =>
    rw [smul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hs, ht]

theorem assocAux₂_equivariant (a : A) (d : Dᵐᵒᵖ) (t : bimodTensor X Y) (z : Z) :
    assocAux₂ X Y Z ((a ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • t) (((1 : C) ⊗ₜ[k] d) • z) =
      (a ⊗ₜ[k] d) • assocAux₂ X Y Z t z := by
  induction t using induction with
  | h x y =>
    rw [left_smul_tmul, assocAux₂_tmul, assocAux₂_tmul, smul_tmul, right_smul_tmul]
  | hadd s t hs ht =>
    rw [smul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hs, ht, smul_add]

/-- The associativity map `(X ⊗_B Y) ⊗_C Z ⟶ X ⊗_B (Y ⊗_C Z)`, `[[x ⊗ y] ⊗ z] ↦ [x ⊗ [y ⊗ z]]`. -/
def assocHom : bimodTensor (bimodTensor X Y) Z ⟶ bimodTensor X (bimodTensor Y Z) :=
  homMk (liftK (assocAux₂ X Y Z) (assocAux₂_balanced X Y Z))
    (fun a d t z => by
      rw [liftK_tmul, liftK_tmul]
      exact assocAux₂_equivariant X Y Z a d t z)

@[simp] theorem assocHom_tmul (x : X) (y : Y) (z : Z) :
    (assocHom X Y Z).hom (tmul (tmul x y) z) = tmul x (tmul y z) := by
  simp [assocHom]

/-- The trilinear map `(y, z, x) ↦ [[x ⊗ y] ⊗ z]`. -/
def assocInvAux₁ : Y →ₗ[k] Z →ₗ[k] X →ₗ[k] bimodTensor (bimodTensor X Y) Z :=
  ((LinearMap.llcomp k X (bimodTensor X Y) (bimodTensor (bimodTensor X Y) Z)).flip.comp
    (tmulₗ X Y).flip).compl₂ (tmulₗ (bimodTensor X Y) Z).flip

@[simp] theorem assocInvAux₁_apply (x : X) (y : Y) (z : Z) :
    assocInvAux₁ X Y Z y z x = tmul (tmul x y) z := rfl

/-- The bilinear map `([y ⊗ z], x) ↦ [[x ⊗ y] ⊗ z]`. -/
def assocInvAux₂ : bimodTensor Y Z →ₗ[k] X →ₗ[k] bimodTensor (bimodTensor X Y) Z :=
  liftK (assocInvAux₁ X Y Z) (fun y c z => by
    ext x
    rw [assocInvAux₁_apply, assocInvAux₁_apply, ← tmul_balanced, right_smul_tmul])

@[simp] theorem assocInvAux₂_tmul (x : X) (y : Y) (z : Z) :
    assocInvAux₂ X Y Z (tmul y z) x = tmul (tmul x y) z := by
  simp [assocInvAux₂]

theorem assocInvAux₂_balanced (x : X) (b : B) (s : bimodTensor Y Z) :
    (assocInvAux₂ X Y Z).flip (((1 : A) ⊗ₜ[k] op b) • x) s =
      (assocInvAux₂ X Y Z).flip x ((b ⊗ₜ[k] (1 : Dᵐᵒᵖ)) • s) := by
  induction s using induction with
  | h y z =>
    rw [left_smul_tmul, LinearMap.flip_apply, LinearMap.flip_apply, assocInvAux₂_tmul,
      assocInvAux₂_tmul, tmul_balanced]
  | hadd s t hs ht => rw [smul_add, map_add, map_add, hs, ht]

theorem assocInvAux₂_equivariant (a : A) (d : Dᵐᵒᵖ) (x : X) (s : bimodTensor Y Z) :
    (assocInvAux₂ X Y Z).flip ((a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • x) (((1 : B) ⊗ₜ[k] d) • s) =
      (a ⊗ₜ[k] d) • (assocInvAux₂ X Y Z).flip x s := by
  induction s using induction with
  | h y z =>
    rw [right_smul_tmul, LinearMap.flip_apply, LinearMap.flip_apply, assocInvAux₂_tmul,
      assocInvAux₂_tmul, smul_tmul, left_smul_tmul]
  | hadd s t hs ht => rw [smul_add, map_add, map_add, hs, ht, smul_add]

/-- The inverse associativity map `X ⊗_B (Y ⊗_C Z) ⟶ (X ⊗_B Y) ⊗_C Z`,
`[x ⊗ [y ⊗ z]] ↦ [[x ⊗ y] ⊗ z]`. -/
def assocInv : bimodTensor X (bimodTensor Y Z) ⟶ bimodTensor (bimodTensor X Y) Z :=
  homMk (liftK (assocInvAux₂ X Y Z).flip (assocInvAux₂_balanced X Y Z))
    (fun a d x s => by
      rw [liftK_tmul, liftK_tmul]
      exact assocInvAux₂_equivariant X Y Z a d x s)

@[simp] theorem assocInv_tmul (x : X) (y : Y) (z : Z) :
    (assocInv X Y Z).hom (tmul x (tmul y z)) = tmul (tmul x y) z := by
  simp [assocInv]

/-- Morphisms on `(X ⊗_B Y) ⊗_C Z` are equal when they agree on the classes `[[x ⊗ y] ⊗ z]`. -/
theorem hom_ext₃ {W : ModuleCat.{u} (A ⊗[k] Dᵐᵒᵖ)} {g h : bimodTensor (bimodTensor X Y) Z ⟶ W}
    (H : ∀ x y z, g.hom (tmul (tmul x y) z) = h.hom (tmul (tmul x y) z)) : g = h := by
  refine hom_ext fun t z => ?_
  induction t using induction with
  | h x y => exact H x y z
  | hadd s t hs ht => rw [add_tmul, map_add, map_add, hs, ht]

/-- Morphisms on `X ⊗_B (Y ⊗_C Z)` are equal when they agree on the classes `[x ⊗ [y ⊗ z]]`. -/
theorem hom_ext₃' {W : ModuleCat.{u} (A ⊗[k] Dᵐᵒᵖ)} {g h : bimodTensor X (bimodTensor Y Z) ⟶ W}
    (H : ∀ x y z, g.hom (tmul x (tmul y z)) = h.hom (tmul x (tmul y z))) : g = h := by
  refine hom_ext fun x s => ?_
  induction s using induction with
  | h y z => exact H x y z
  | hadd s t hs ht => rw [tmul_add, map_add, map_add, hs, ht]

/-- The associativity isomorphism `(X ⊗_B Y) ⊗_C Z ≅ X ⊗_B (Y ⊗_C Z)`. -/
def assocIso : bimodTensor (bimodTensor X Y) Z ≅ bimodTensor X (bimodTensor Y Z) where
  hom := assocHom X Y Z
  inv := assocInv X Y Z
  hom_inv_id := hom_ext₃ X Y Z fun x y z => by simp
  inv_hom_id := hom_ext₃' X Y Z fun x y z => by simp

end Associator

end bimodTensor

section Regular

variable (k : Type w) [CommRing k] (A : Type u) [Ring A] [Algebra k A]

/-- The algebra `A` as a bimodule over itself: the module over `A ⊗[k] Aᵐᵒᵖ` on the additive
group of `A` in which `a ⊗ₜ op b` acts as `c ↦ a * c * b`. -/
def regularBimod : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ) :=
  @ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) _ A _ TensorProduct.Algebra.module

/-- The identification of `A` with the underlying additive group of its regular bimodule. -/
def regularBimod.equiv : A ≃+ regularBimod k A :=
  AddEquiv.refl A

variable {k A}

theorem regularBimod.smul_equiv (a : A) (b : Aᵐᵒᵖ) (c : A) :
    (a ⊗ₜ[k] b) • regularBimod.equiv k A c = regularBimod.equiv k A (a * c * b.unop) := by
  show a • b • c = a * c * b.unop
  rw [smul_eq_mul, MulOpposite.smul_eq_mul_unop, mul_assoc]

theorem regularBimod.equiv_symm_smul (a : A) (b : Aᵐᵒᵖ) (c : regularBimod k A) :
    (regularBimod.equiv k A).symm ((a ⊗ₜ[k] b) • c) =
      a * (regularBimod.equiv k A).symm c * b.unop := by
  obtain ⟨c, rfl⟩ := (regularBimod.equiv k A).surjective c
  rw [regularBimod.smul_equiv, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

theorem regularBimod.equiv_symm_base_smul (c : k) (a : regularBimod k A) :
    (regularBimod.equiv k A).symm (c • a) = c • (regularBimod.equiv k A).symm a := by
  rw [bimodTensor.base_smul_def, Algebra.TensorProduct.algebraMap_apply,
    regularBimod.equiv_symm_smul, MulOpposite.unop_one, mul_one, Algebra.smul_def]

end Regular

namespace bimodTensor

variable {A B C D : Type u} [Ring A] [Ring B] [Ring C] [Ring D]
  [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D]

section Unitors

variable (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ))

/-- The bilinear map `(a, x) ↦ a x` on `A × X`. -/
def leftUnitorAux : regularBimod k A →ₗ[k] X →ₗ[k] X :=
  LinearMap.mk₂ k (fun a x => ((regularBimod.equiv k A).symm a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • x)
    (fun a a' x => by rw [_root_.map_add, TensorProduct.add_tmul, add_smul])
    (fun c a x => by
      rw [regularBimod.equiv_symm_base_smul, ← TensorProduct.smul_tmul', smul_assoc])
    (fun a x x' => smul_add _ _ _)
    (fun c a x => smul_comm _ _ _)

@[simp] theorem leftUnitorAux_apply (a : regularBimod k A) (x : X) :
    leftUnitorAux X a x = ((regularBimod.equiv k A).symm a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • x := rfl

/-- The map `A ⊗_A X ⟶ X`, `[a ⊗ x] ↦ a x`. -/
def leftUnitorHom : bimodTensor (regularBimod k A) X ⟶ X :=
  homMk (liftK (leftUnitorAux X) (fun a b x => by
      rw [leftUnitorAux_apply, leftUnitorAux_apply, regularBimod.equiv_symm_smul, one_mul,
        MulOpposite.unop_op, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]))
    (fun a c a' x => by
      rw [liftK_tmul, liftK_tmul, leftUnitorAux_apply, leftUnitorAux_apply,
        regularBimod.equiv_symm_smul, MulOpposite.unop_one, mul_one, ← mul_smul, ← mul_smul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul, mul_one])

@[simp] theorem leftUnitorHom_tmul (a : regularBimod k A) (x : X) :
    (leftUnitorHom X).hom (tmul a x) =
      ((regularBimod.equiv k A).symm a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • x := by
  simp [leftUnitorHom]

theorem linear_of_pure {X Z : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)} (g : X →+ Z)
    (h : ∀ (a : A) (b : Bᵐᵒᵖ) (x : X), g ((a ⊗ₜ[k] b) • x) = (a ⊗ₜ[k] b) • g x)
    (r : A ⊗[k] Bᵐᵒᵖ) (x : X) : g (r • x) = r • g x := by
  induction r using TensorProduct.induction_on with
  | zero =>
    exact (congrArg g (zero_smul (A ⊗[k] Bᵐᵒᵖ) x)).trans
      ((map_zero g).trans (zero_smul (A ⊗[k] Bᵐᵒᵖ) (g x)).symm)
  | tmul a b => exact h a b x
  | add r s hr hs => rw [add_smul, _root_.map_add, hr, hs, add_smul]

/-- An additive map between bimodules that respects the action of the elements `a ⊗ₜ op b` is
a morphism of bimodules. -/
def homOfPure {X Z : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)} (g : X →+ Z)
    (h : ∀ (a : A) (b : Bᵐᵒᵖ) (x : X), g ((a ⊗ₜ[k] b) • x) = (a ⊗ₜ[k] b) • g x) : X ⟶ Z :=
  ModuleCat.ofHom
    { toFun := g
      map_add' := _root_.map_add g
      map_smul' := linear_of_pure g h }

theorem tmul_regular_left {X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)} (a : A) (x : X) :
    tmul (regularBimod.equiv k A a) x =
      tmul (regularBimod.equiv k A 1) ((a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • x) := by
  rw [← tmul_balanced, regularBimod.smul_equiv, one_mul, one_mul, MulOpposite.unop_op]

/-- The map `X ⟶ A ⊗_A X`, `x ↦ [1 ⊗ x]`. -/
def leftUnitorInv : X ⟶ bimodTensor (regularBimod k A) X :=
  homOfPure (AddMonoidHom.mk' (fun x => tmul (regularBimod.equiv k A 1) x) (tmul_add _))
    (fun a b x => by
      simp only [AddMonoidHom.mk'_apply]
      rw [smul_tmul, regularBimod.smul_equiv, mul_one, MulOpposite.unop_one, mul_one,
        tmul_regular_left a, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])

@[simp] theorem leftUnitorInv_apply (x : X) :
    (leftUnitorInv X).hom x = tmul (regularBimod.equiv k A 1) x := rfl

/-- The left unit isomorphism `A ⊗_A X ≅ X`, `[a ⊗ x] ↦ a x`. -/
def leftUnitorIso : bimodTensor (regularBimod k A) X ≅ X where
  hom := leftUnitorHom X
  inv := leftUnitorInv X
  hom_inv_id := hom_ext fun a x => by
    obtain ⟨a, rfl⟩ := (regularBimod.equiv k A).surjective a
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, leftUnitorHom_tmul, leftUnitorInv_apply,
      AddEquiv.symm_apply_apply, ← tmul_regular_left, ModuleCat.hom_id, LinearMap.id_apply]
  inv_hom_id := by
    ext x
    simp [← Algebra.TensorProduct.one_def]

/-- The bilinear map `(x, b) ↦ x b` on `X × B`. -/
def rightUnitorAux : X →ₗ[k] regularBimod k B →ₗ[k] X :=
  LinearMap.mk₂ k (fun x b => ((1 : A) ⊗ₜ[k] op ((regularBimod.equiv k B).symm b)) • x)
    (fun x x' b => smul_add _ _ _)
    (fun c x b => smul_comm _ _ _)
    (fun x b b' => by
      rw [_root_.map_add, MulOpposite.op_add, TensorProduct.tmul_add, add_smul])
    (fun c x b => by
      rw [regularBimod.equiv_symm_base_smul, MulOpposite.op_smul, TensorProduct.tmul_smul,
        smul_assoc])

@[simp] theorem rightUnitorAux_apply (x : X) (b : regularBimod k B) :
    rightUnitorAux X x b = ((1 : A) ⊗ₜ[k] op ((regularBimod.equiv k B).symm b)) • x := rfl

/-- The map `X ⊗_B B ⟶ X`, `[x ⊗ b] ↦ x b`. -/
def rightUnitorHom : bimodTensor X (regularBimod k B) ⟶ X :=
  homMk (liftK (rightUnitorAux X) (fun x b b' => by
      rw [rightUnitorAux_apply, rightUnitorAux_apply, regularBimod.equiv_symm_smul,
        MulOpposite.unop_one, mul_one, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        ← MulOpposite.op_mul]))
    (fun a c x b => by
      rw [liftK_tmul, liftK_tmul, rightUnitorAux_apply, rightUnitorAux_apply,
        regularBimod.equiv_symm_smul, one_mul, ← mul_smul, ← mul_smul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul, MulOpposite.op_mul, MulOpposite.op_unop, mul_one])

@[simp] theorem rightUnitorHom_tmul (x : X) (b : regularBimod k B) :
    (rightUnitorHom X).hom (tmul x b) =
      ((1 : A) ⊗ₜ[k] op ((regularBimod.equiv k B).symm b)) • x := by
  simp [rightUnitorHom]

theorem tmul_regular_right {X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)} (x : X) (b : B) :
    tmul x (regularBimod.equiv k B b) =
      tmul (((1 : A) ⊗ₜ[k] op b) • x) (regularBimod.equiv k B 1) := by
  rw [tmul_balanced, regularBimod.smul_equiv, mul_one, MulOpposite.unop_one, mul_one]

/-- The map `X ⟶ X ⊗_B B`, `x ↦ [x ⊗ 1]`. -/
def rightUnitorInv : X ⟶ bimodTensor X (regularBimod k B) :=
  homOfPure
    (AddMonoidHom.mk' (fun x => tmul x (regularBimod.equiv k B 1)) (fun x x' => add_tmul _ _ _))
    (fun a b x => by
      simp only [AddMonoidHom.mk'_apply]
      rw [smul_tmul, regularBimod.smul_equiv, one_mul, one_mul, tmul_regular_right _ (unop b),
        ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, MulOpposite.op_unop])

@[simp] theorem rightUnitorInv_apply (x : X) :
    (rightUnitorInv X).hom x = tmul x (regularBimod.equiv k B 1) := rfl

/-- The right unit isomorphism `X ⊗_B B ≅ X`, `[x ⊗ b] ↦ x b`. -/
def rightUnitorIso : bimodTensor X (regularBimod k B) ≅ X where
  hom := rightUnitorHom X
  inv := rightUnitorInv X
  hom_inv_id := hom_ext fun x b => by
    obtain ⟨b, rfl⟩ := (regularBimod.equiv k B).surjective b
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, rightUnitorHom_tmul, rightUnitorInv_apply,
      AddEquiv.symm_apply_apply, ← tmul_regular_right, ModuleCat.hom_id, LinearMap.id_apply]
  inv_hom_id := by
    ext x
    simp [← Algebra.TensorProduct.one_def]

end Unitors

section Coherence

theorem assocHom_naturality {X X' : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)}
    {Y Y' : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)} {Z Z' : ModuleCat.{u} (C ⊗[k] Dᵐᵒᵖ)}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    map (map f g) h ≫ assocHom X' Y' Z' = assocHom X Y Z ≫ map f (map g h) :=
  hom_ext₃ X Y Z fun x y z => by simp

theorem leftUnitorHom_naturality {X X' : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)} (f : X ⟶ X') :
    map (𝟙 (regularBimod k A)) f ≫ leftUnitorHom X' = leftUnitorHom X ≫ f :=
  hom_ext fun a x => by simp

theorem rightUnitorHom_naturality {X X' : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)} (f : X ⟶ X') :
    map f (𝟙 (regularBimod k B)) ≫ rightUnitorHom X' = rightUnitorHom X ≫ f :=
  hom_ext fun x b => by simp

variable {E : Type u} [Ring E] [Algebra k E]

/-- The pentagon identity for the associativity maps. -/
theorem pentagon (W : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (X : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ))
    (Y : ModuleCat.{u} (C ⊗[k] Dᵐᵒᵖ)) (Z : ModuleCat.{u} (D ⊗[k] Eᵐᵒᵖ)) :
    map (assocHom W X Y) (𝟙 Z) ≫ assocHom W (bimodTensor X Y) Z ≫
        map (𝟙 W) (assocHom X Y Z) =
      assocHom (bimodTensor W X) Y Z ≫ assocHom W X (bimodTensor Y Z) := by
  refine hom_ext₃ (bimodTensor W X) Y Z fun t y z => ?_
  induction t using induction with
  | h w x => simp
  | hadd s t hs ht => rw [add_tmul, add_tmul, _root_.map_add, _root_.map_add, hs, ht]

/-- The triangle identity for the associativity and unit maps. -/
theorem triangle (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)) :
    assocHom X (regularBimod k B) Y ≫ map (𝟙 X) (leftUnitorHom Y) =
      map (rightUnitorHom X) (𝟙 Y) := by
  refine hom_ext₃ X (regularBimod k B) Y fun x b y => ?_
  obtain ⟨b, rfl⟩ := (regularBimod.equiv k B).surjective b
  simp [tmul_balanced]

end Coherence

end bimodTensor

section BaseRing

variable {k : Type u} [CommRing k] {A C : Type u} [Ring A] [Ring C] [Algebra k A] [Algebra k C]

/-- On a bimodule whose right algebra is the ground ring, the right action of a scalar is its
action as a scalar. -/
theorem bimodTensor.op_base_smul (X : ModuleCat.{u} (A ⊗[k] kᵐᵒᵖ)) (c : k) (x : X) :
    ((1 : A) ⊗ₜ[k] op c) • x = c • x := by
  rw [bimodTensor.base_smul_def, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  congr 2
  rw [← MulOpposite.op_one, ← MulOpposite.op_smul, smul_eq_mul, mul_one]

/-- On a bimodule whose left algebra is the ground ring, the left action of a scalar is its
action as a scalar. -/
theorem bimodTensor.base_tmul_one_smul (Y : ModuleCat.{u} (k ⊗[k] Cᵐᵒᵖ)) (c : k) (y : Y) :
    (c ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • y = c • y := by
  rw [bimodTensor.base_smul_def, Algebra.TensorProduct.algebraMap_apply]
  rfl

/-- When the middle algebra is the ground ring, the tensor product of bimodules is the tensor
product of modules over that ring: `[x ⊗ y] ↦ x ⊗ₜ y`. -/
noncomputable def bimodTensor.baseEquiv (X : ModuleCat.{u} (A ⊗[k] kᵐᵒᵖ))
    (Y : ModuleCat.{u} (k ⊗[k] Cᵐᵒᵖ)) : bimodTensor X Y ≃ₗ[k] X ⊗[k] Y :=
  LinearEquiv.ofLinearMap
    (bimodTensor.liftK (TensorProduct.mk k X Y) (fun x b y => by
      rw [bimodTensor.op_base_smul, bimodTensor.base_tmul_one_smul, TensorProduct.mk_apply,
        TensorProduct.mk_apply, TensorProduct.smul_tmul]))
    (bimodTensor.mk X Y)
    (by
      ext x y
      simp)
    (bimodTensor.ext_k fun x y => by simp)

@[simp] theorem bimodTensor.baseEquiv_tmul (X : ModuleCat.{u} (A ⊗[k] kᵐᵒᵖ))
    (Y : ModuleCat.{u} (k ⊗[k] Cᵐᵒᵖ)) (x : X) (y : Y) :
    bimodTensor.baseEquiv X Y (bimodTensor.tmul x y) = x ⊗ₜ[k] y :=
  bimodTensor.liftK_tmul _ _ x y

end BaseRing

section Restrict

variable {A A' B B' : Type u} [Ring A] [Ring A'] [Ring B] [Ring B']
  [Algebra k A] [Algebra k A'] [Algebra k B] [Algebra k B']

/-- Restriction of bimodules along algebra maps `f : A → A'` and `g : B → B'`: an
`A'`-`B'`-bimodule becomes an `A`-`B`-bimodule on which `a ⊗ₜ op b` acts as `f a ⊗ₜ op (g b)`. -/
noncomputable def restrictBimod (f : A →ₐ[k] A') (g : B →ₐ[k] B') :
    ModuleCat.{u} (A' ⊗[k] B'ᵐᵒᵖ) ⥤ ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ) :=
  ModuleCat.restrictScalars (Algebra.TensorProduct.map f (AlgHom.op g)).toRingHom

end Restrict

section AlgBimod

variable {A B R : Type u} [Ring A] [Ring B] [Ring R] [Algebra k A] [Algebra k B] [Algebra k R]

/-- An algebra `R` as an `A`-`B`-bimodule along algebra maps `f : A → R` and `g : B → R`: the
element `a ⊗ₜ op b` acts as `c ↦ f a * c * g b`. -/
noncomputable def algBimod (f : A →ₐ[k] R) (g : B →ₐ[k] R) : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ) :=
  (restrictBimod f g).obj (regularBimod k R)

/-- The identification of `R` with the underlying additive group of the bimodule `R`. -/
def algBimod.equiv (f : A →ₐ[k] R) (g : B →ₐ[k] R) : R ≃+ algBimod f g :=
  AddEquiv.refl R

theorem algBimod.smul_equiv (f : A →ₐ[k] R) (g : B →ₐ[k] R) (a : A) (b : Bᵐᵒᵖ) (c : R) :
    (a ⊗ₜ[k] b) • algBimod.equiv f g c = algBimod.equiv f g (f a * c * g b.unop) :=
  regularBimod.smul_equiv (k := k) (f a) (op (g b.unop)) c

theorem algBimod.equiv_symm_smul (f : A →ₐ[k] R) (g : B →ₐ[k] R) (a : A) (b : Bᵐᵒᵖ)
    (c : algBimod f g) :
    (algBimod.equiv f g).symm ((a ⊗ₜ[k] b) • c) =
      f a * (algBimod.equiv f g).symm c * g b.unop := by
  obtain ⟨c, rfl⟩ := (algBimod.equiv f g).surjective c
  rw [algBimod.smul_equiv, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

theorem algBimod.equiv_symm_base_smul (f : A →ₐ[k] R) (g : B →ₐ[k] R) (c : k)
    (a : algBimod f g) :
    (algBimod.equiv f g).symm (c • a) = c • (algBimod.equiv f g).symm a := by
  rw [bimodTensor.base_smul_def, Algebra.TensorProduct.algebraMap_apply,
    algBimod.equiv_symm_smul, MulOpposite.unop_one, map_one g, mul_one, AlgHom.commutes,
    Algebra.smul_def]

theorem algBimod.equiv_base_smul (f : A →ₐ[k] R) (g : B →ₐ[k] R) (c : k) (a : R) :
    algBimod.equiv f g (c • a) = c • algBimod.equiv f g a := by
  apply (algBimod.equiv f g).symm.injective
  rw [algBimod.equiv_symm_base_smul, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

/-- A morphism between two such bimodules vanishes when some element of `B` acts on the right
as the identity on the source and as zero on the target. -/
theorem algBimod.hom_eq_zero {R' : Type u} [Ring R'] [Algebra k R'] {f : A →ₐ[k] R}
    {g : B →ₐ[k] R} {f' : A →ₐ[k] R'} {g' : B →ₐ[k] R'} (b : B) (hb : g b = 1)
    (hb' : g' b = 0) (φ : algBimod f g ⟶ algBimod f' g') : φ = 0 := by
  ext x
  obtain ⟨x, rfl⟩ := (algBimod.equiv f g).surjective x
  have h1 : algBimod.equiv f g x = ((1 : A) ⊗ₜ[k] op b) • algBimod.equiv f g x := by
    rw [algBimod.smul_equiv, map_one f, one_mul, MulOpposite.unop_op, hb, mul_one]
  obtain ⟨y, hy⟩ := (algBimod.equiv f' g').surjective (φ.hom (algBimod.equiv f g x))
  rw [h1, map_smul, ← hy, algBimod.smul_equiv, MulOpposite.unop_op, hb', mul_zero, map_zero]
  rfl

end AlgBimod

section Twisted

variable {A : Type u} [Ring A] [Algebra k A]

/-- In `A_σ ⊗_A A_τ` a factor moves across the tensor sign through `σ`. Here `A_σ` is `A` as a
bimodule over itself with the right action twisted by the endomorphism `σ`. -/
theorem algBimod.twist_tmul (σ τ : A →ₐ[k] A) (w t s : A) :
    bimodTensor.tmul (algBimod.equiv (AlgHom.id k A) σ (w * σ t))
        (algBimod.equiv (AlgHom.id k A) τ s) =
      bimodTensor.tmul (algBimod.equiv (AlgHom.id k A) σ w)
        (algBimod.equiv (AlgHom.id k A) τ (t * s)) := by
  have h1 : algBimod.equiv (AlgHom.id k A) σ (w * σ t) =
      ((1 : A) ⊗ₜ[k] op t) • algBimod.equiv (AlgHom.id k A) σ w := by
    rw [algBimod.smul_equiv, map_one (AlgHom.id k A), one_mul, MulOpposite.unop_op]
  have h2 : algBimod.equiv (AlgHom.id k A) τ (t * s) =
      (t ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • algBimod.equiv (AlgHom.id k A) τ s := by
    rw [algBimod.smul_equiv, MulOpposite.unop_one, map_one τ, mul_one, AlgHom.id_apply]
  rw [h1, h2, bimodTensor.tmul_balanced]

/-- The bilinear map `(x, y) ↦ x * σ y` on `A_σ × A_τ`. -/
noncomputable def algBimod.twistAux (σ τ : A →ₐ[k] A) :
    algBimod (AlgHom.id k A) σ →ₗ[k] algBimod (AlgHom.id k A) τ →ₗ[k]
      algBimod (AlgHom.id k A) (σ.comp τ) :=
  LinearMap.mk₂ k
    (fun x y => algBimod.equiv (AlgHom.id k A) (σ.comp τ)
      ((algBimod.equiv (AlgHom.id k A) σ).symm x * σ ((algBimod.equiv (AlgHom.id k A) τ).symm y)))
    (fun x x' y => by rw [map_add, add_mul, map_add])
    (fun c x y => by
      rw [algBimod.equiv_symm_base_smul, smul_mul_assoc, algBimod.equiv_base_smul])
    (fun x y y' => by rw [map_add, map_add, mul_add, map_add])
    (fun c x y => by
      rw [algBimod.equiv_symm_base_smul, map_smul, mul_smul_comm, algBimod.equiv_base_smul])

@[simp] theorem algBimod.twistAux_apply (σ τ : A →ₐ[k] A) (x : algBimod (AlgHom.id k A) σ)
    (y : algBimod (AlgHom.id k A) τ) :
    algBimod.twistAux σ τ x y = algBimod.equiv (AlgHom.id k A) (σ.comp τ)
      ((algBimod.equiv (AlgHom.id k A) σ).symm x *
        σ ((algBimod.equiv (AlgHom.id k A) τ).symm y)) := rfl

/-- The map `A_σ ⊗_A A_τ ⟶ A_{σ ∘ τ}`, `[x ⊗ y] ↦ x * σ y`. -/
noncomputable def algBimod.twistHom (σ τ : A →ₐ[k] A) :
    bimodTensor (algBimod (AlgHom.id k A) σ) (algBimod (AlgHom.id k A) τ) ⟶
      algBimod (AlgHom.id k A) (σ.comp τ) :=
  bimodTensor.homMk (bimodTensor.liftK (algBimod.twistAux σ τ) (fun x b y => by
      simp only [algBimod.twistAux_apply, algBimod.equiv_symm_smul, AlgHom.id_apply, one_mul,
        MulOpposite.unop_op, MulOpposite.unop_one, map_one, mul_one, map_mul, mul_assoc]))
    (fun a c x y => by
      simp only [bimodTensor.liftK_tmul, algBimod.twistAux_apply, algBimod.equiv_symm_smul,
        algBimod.smul_equiv, AlgHom.id_apply, one_mul, MulOpposite.unop_one, map_one, mul_one,
        map_mul, mul_assoc, AlgHom.comp_apply])

@[simp] theorem algBimod.twistHom_tmul (σ τ : A →ₐ[k] A) (x : algBimod (AlgHom.id k A) σ)
    (y : algBimod (AlgHom.id k A) τ) :
    (algBimod.twistHom σ τ).hom (bimodTensor.tmul x y) =
      algBimod.equiv (AlgHom.id k A) (σ.comp τ)
        ((algBimod.equiv (AlgHom.id k A) σ).symm x *
          σ ((algBimod.equiv (AlgHom.id k A) τ).symm y)) := by
  simp [algBimod.twistHom]

/-- The map `A_{σ ∘ τ} ⟶ A_σ ⊗_A A_τ`, `z ↦ [z ⊗ 1]`. -/
noncomputable def algBimod.twistInv (σ τ : A →ₐ[k] A) :
    algBimod (AlgHom.id k A) (σ.comp τ) ⟶
      bimodTensor (algBimod (AlgHom.id k A) σ) (algBimod (AlgHom.id k A) τ) :=
  bimodTensor.homOfPure
    (AddMonoidHom.mk' (fun z => bimodTensor.tmul
        (algBimod.equiv (AlgHom.id k A) σ
          ((algBimod.equiv (AlgHom.id k A) (σ.comp τ)).symm z))
        (algBimod.equiv (AlgHom.id k A) τ 1))
      (fun z z' => by rw [map_add, map_add, bimodTensor.add_tmul]))
    (fun a b z => by
      simp only [AddMonoidHom.mk'_apply]
      rw [bimodTensor.smul_tmul, algBimod.equiv_symm_smul, algBimod.smul_equiv,
        algBimod.smul_equiv, MulOpposite.unop_one, map_one σ, mul_one, map_one (AlgHom.id k A),
        one_mul, one_mul, AlgHom.id_apply, AlgHom.comp_apply, algBimod.twist_tmul, mul_one])

@[simp] theorem algBimod.twistInv_apply (σ τ : A →ₐ[k] A)
    (z : algBimod (AlgHom.id k A) (σ.comp τ)) :
    (algBimod.twistInv σ τ).hom z = bimodTensor.tmul
      (algBimod.equiv (AlgHom.id k A) σ ((algBimod.equiv (AlgHom.id k A) (σ.comp τ)).symm z))
      (algBimod.equiv (AlgHom.id k A) τ 1) :=
  rfl

/-- Twisted bimodules multiply like the endomorphisms that twist them:
`A_σ ⊗_A A_τ ≅ A_{σ ∘ τ}`. -/
noncomputable def algBimod.twistIso (σ τ : A →ₐ[k] A) :
    bimodTensor (algBimod (AlgHom.id k A) σ) (algBimod (AlgHom.id k A) τ) ≅
      algBimod (AlgHom.id k A) (σ.comp τ) where
  hom := algBimod.twistHom σ τ
  inv := algBimod.twistInv σ τ
  hom_inv_id := bimodTensor.hom_ext fun x y => by
    obtain ⟨x, rfl⟩ := (algBimod.equiv (AlgHom.id k A) σ).surjective x
    obtain ⟨y, rfl⟩ := (algBimod.equiv (AlgHom.id k A) τ).surjective y
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, algBimod.twistHom_tmul,
      algBimod.twistInv_apply, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
      AddEquiv.symm_apply_apply, algBimod.twist_tmul, mul_one, ModuleCat.hom_id,
      LinearMap.id_apply]
  inv_hom_id := by
    ext z
    obtain ⟨z, rfl⟩ := (algBimod.equiv (AlgHom.id k A) (σ.comp τ)).surjective z
    simp

end Twisted

section Integers

variable {A B C : Type u} [Ring A] [Ring B] [Ring C]

/-- Over the integers, the universal property of `X ⊗_B Y` for biadditive maps: a biadditive
map `f` on `X × Y` with `f (x b) y = f x (b y)` factors through `X ⊗_B Y` by exactly one
additive map. -/
theorem bimodTensor.existsUnique_addHom_int (X : ModuleCat.{u} (A ⊗[ℤ] Bᵐᵒᵖ))
    (Y : ModuleCat.{u} (B ⊗[ℤ] Cᵐᵒᵖ)) (P : Type u) [AddCommGroup P] (f : X →+ Y →+ P)
    (hf : ∀ (x : X) (b : B) (y : Y),
      f (((1 : A) ⊗ₜ[ℤ] op b) • x) y = f x ((b ⊗ₜ[ℤ] (1 : Cᵐᵒᵖ)) • y)) :
    ∃! g : bimodTensor X Y →+ P, ∀ x y, g (bimodTensor.tmul x y) = f x y := by
  refine ⟨bimodTensor.liftAddHom f (fun c x y => ?_) hf,
    fun x y => bimodTensor.liftAddHom_tmul f _ hf x y, fun g hg =>
      bimodTensor.addHom_ext fun x y =>
        (hg x y).trans (bimodTensor.liftAddHom_tmul f _ hf x y).symm⟩
  rw [bimodTensor.base_smul_def, bimodTensor.base_smul_def, eq_intCast, eq_intCast,
    Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul, map_zsmul,
    AddMonoidHom.zsmul_apply]

/-- Over the integers, abelian groups `M` and `N` with commuting actions of `A` and `Bᵐᵒᵖ`, and
of `B` and `Cᵐᵒᵖ`, are bimodules `X` and `Y`, on which `a ⊗ₜ b` acts as `m ↦ a • b • m`, and
`X ⊗_B Y` is the universal target of the biadditive maps `f` on `M × N` with
`f (m b) n = f m (b n)`. -/
theorem bimodTensor.exists_of_actions_int (M N : Type u) [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [Module B N] [Module Cᵐᵒᵖ N]
    [SMulCommClass B Cᵐᵒᵖ N] :
    ∃ (X : ModuleCat.{u} (A ⊗[ℤ] Bᵐᵒᵖ)) (Y : ModuleCat.{u} (B ⊗[ℤ] Cᵐᵒᵖ)) (eX : M ≃+ X)
      (eY : N ≃+ Y),
      (∀ (a : A) (b : Bᵐᵒᵖ) (m : M), (a ⊗ₜ[ℤ] b) • eX m = eX (a • b • m)) ∧
      (∀ (b : B) (c : Cᵐᵒᵖ) (n : N), (b ⊗ₜ[ℤ] c) • eY n = eY (b • c • n)) ∧
      ∀ (P : Type u) [AddCommGroup P] (f : M →+ N →+ P),
        (∀ (m : M) (b : B) (n : N), f (op b • m) n = f m (b • n)) →
        ∃! g : bimodTensor X Y →+ P, ∀ m n, g (bimodTensor.tmul (eX m) (eY n)) = f m n := by
  let iM : Module (A ⊗[ℤ] Bᵐᵒᵖ) M := TensorProduct.Algebra.module
  let iN : Module (B ⊗[ℤ] Cᵐᵒᵖ) N := TensorProduct.Algebra.module
  refine ⟨ModuleCat.of (A ⊗[ℤ] Bᵐᵒᵖ) M, ModuleCat.of (B ⊗[ℤ] Cᵐᵒᵖ) N, AddEquiv.refl M,
    AddEquiv.refl N, fun a b m => TensorProduct.Algebra.smul_def a b m,
    fun b c n => TensorProduct.Algebra.smul_def b c n, fun P _ f hf => ?_⟩
  refine bimodTensor.existsUnique_addHom_int (ModuleCat.of (A ⊗[ℤ] Bᵐᵒᵖ) M)
    (ModuleCat.of (B ⊗[ℤ] Cᵐᵒᵖ) N) P f (fun m b n => ?_)
  have h1 : ((1 : A) ⊗ₜ[ℤ] op b) • (show M from m) = op b • (show M from m) :=
    (TensorProduct.Algebra.smul_def (1 : A) (op b) (show M from m)).trans (one_smul A _)
  have h2 : (b ⊗ₜ[ℤ] (1 : Cᵐᵒᵖ)) • (show N from n) = b • (show N from n) :=
    (TensorProduct.Algebra.smul_def b (1 : Cᵐᵒᵖ) (show N from n)).trans (by rw [one_smul])
  exact (congrArg (fun t => f t n) h1).trans ((hf m b n).trans (congrArg (f m) h2.symm))

end Integers

end Subfactor
