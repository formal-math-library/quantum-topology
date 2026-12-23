/-
An intertwiner for a generating object makes a functor a functor of module categories.
-/
import Canon.Lemmas.Ostrik.Uniqueness.Powers

/-!
# A functor that commutes with a generating object is a module functor

Let a linear monoidal category `C` act on `M` and `N`, let `X` be an object of `C` such that
every object of `C` is a retract of a finite direct sum of tensor powers of `X`, and let
`θ : X ⊙ₗ Φ p ≅ Φ (X ⊙ₗ p)` be an intertwiner whose extensions to the powers of `X` are natural
in all morphisms between powers.

* `TensorCat.Ostrik.PowerSplitting`: a choice, for every object, of powers of which it is a
  retract of the sum.
* `TensorCat.Ostrik.leftLinearOfPowers`: the extensions make `Φ` a functor of module categories.
-/

universe w v u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction BraidRep

namespace TensorCat.Ostrik

/-- A choice, for an object `Z`, of tensor powers of `X` of which it is a retract of the sum. -/
structure PowerSplitting {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
    (X Z : C) where
  /-- The number of powers. -/
  card : ℕ
  /-- The exponents. -/
  deg : Fin card → ℕ
  /-- The components of the section. -/
  incl : ∀ i, Z ⟶ tensorPow X (deg i)
  /-- The components of the retraction. -/
  proj : ∀ i, tensorPow X (deg i) ⟶ Z
  /-- They compose to the identity. -/
  total : ∑ i, incl i ≫ proj i = 𝟙 Z

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C]
  {M : Type u₁} [Category.{v₁} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {N : Type u₂} [Category.{v₂} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  [ActionLinear k C M] [ActionLinear k C N] {X : C} {Φ : M ⥤ N} [Φ.Additive]

variable (k) in
include k in
/-- The action takes finite sums of morphisms of `C` to sums. -/
theorem sum_actionHomLeft {c c' : C} {J : Type*} (t : Finset J) (f : J → (c ⟶ c')) (p : M) :
    (∑ j ∈ t, f j) ⊵ₗ p = ∑ j ∈ t, f j ⊵ₗ p :=
  map_sum ({ toFun := fun g => g ⊵ₗ p
             map_zero' := by
              simpa using ActionLinear.smul_actionHomLeft (k := k) (C := C) (0 : k)
                (0 : c ⟶ c') p
             map_add' := fun g g' => ActionLinear.add_actionHomLeft (k := k) g g' p } :
    (c ⟶ c') →+ (c ⊙ₗ p ⟶ c' ⊙ₗ p)) f t

variable (k) in
include k in
/-- The action takes finite sums of morphisms of the module category to sums. -/
theorem sum_actionHomRight (c : C) {p q : M} {J : Type*} (t : Finset J) (f : J → (p ⟶ q)) :
    c ⊴ₗ (∑ j ∈ t, f j) = ∑ j ∈ t, c ⊴ₗ f j :=
  map_sum ({ toFun := fun g => c ⊴ₗ g
             map_zero' := by
              simpa using ActionLinear.actionHomRight_smul (k := k) (C := C) (0 : k) c
                (0 : p ⟶ q)
             map_add' := fun g g' => ActionLinear.actionHomRight_add (k := k) c g g' } :
    (p ⟶ q) →+ (c ⊙ₗ p ⟶ c ⊙ₗ q)) f t

variable (θ : Intertwiner X Φ) (S : ∀ Z : C, PowerSplitting X Z)
  (hcomp : ∀ {m n : ℕ} (f : tensorPow X m ⟶ tensorPow X n), Compatible θ f)

/-- The morphism `Z ⊙ₗ Φ p ⟶ Φ (Z ⊙ₗ p)` assembled from the powers. -/
def extHom (Z : C) (p : M) : Z ⊙ₗ Φ.obj p ⟶ Φ.obj (Z ⊙ₗ p) :=
  ∑ i, (S Z).incl i ⊵ₗ Φ.obj p ≫ (powIso θ ((S Z).deg i) p).hom ≫ Φ.map ((S Z).proj i ⊵ₗ p)

/-- The morphism `Φ (Z ⊙ₗ p) ⟶ Z ⊙ₗ Φ p` assembled from the powers. -/
def extInv (Z : C) (p : M) : Φ.obj (Z ⊙ₗ p) ⟶ Z ⊙ₗ Φ.obj p :=
  ∑ i, Φ.map ((S Z).incl i ⊵ₗ p) ≫ (powIso θ ((S Z).deg i) p).inv ≫ (S Z).proj i ⊵ₗ Φ.obj p

include k hcomp

omit [Preadditive M] [Linear k M] [ActionLinear k C M] [Φ.Additive] in
/-- The assembled morphism commutes with morphisms into a power. -/
theorem extHom_comp_power (Z : C) {n : ℕ} (g : Z ⟶ tensorPow X n) (p : M) :
    extHom θ S Z p ≫ Φ.map (g ⊵ₗ p) = g ⊵ₗ Φ.obj p ≫ (powIso θ n p).hom := by
  conv_rhs => rw [← Category.id_comp g, ← (S Z).total, Preadditive.sum_comp,
    sum_actionHomLeft k, Preadditive.sum_comp]
  rw [extHom, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Category.assoc, ← Φ.map_comp, ← comp_actionHomLeft]
  rw [← hcomp ((S Z).proj i ≫ g) p, ← comp_actionHomLeft_assoc]

omit [Linear k N] [ActionLinear k C N] in
/-- The assembled morphism commutes with morphisms out of a power. -/
theorem power_comp_extHom {n : ℕ} (Z : C) (g : tensorPow X n ⟶ Z) (p : M) :
    g ⊵ₗ Φ.obj p ≫ extHom θ S Z p = (powIso θ n p).hom ≫ Φ.map (g ⊵ₗ p) := by
  conv_rhs => rw [← Category.comp_id g, ← (S Z).total, Preadditive.comp_sum,
    sum_actionHomLeft k, Φ.map_sum, Preadditive.comp_sum]
  rw [extHom, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← comp_actionHomLeft_assoc, reassoc_of% hcomp (g ≫ (S Z).incl i) p]
  simp only [← Φ.map_comp, ← comp_actionHomLeft, Category.assoc]

omit [Preadditive M] [Linear k M] [ActionLinear k C M] [Φ.Additive] in
/-- The assembled morphism of a power is the isomorphism of the power. -/
theorem extHom_power (n : ℕ) (p : M) :
    extHom θ S (tensorPow X n) p = (powIso θ n p).hom := by
  have h := extHom_comp_power (k := k) θ S hcomp (tensorPow X n) (𝟙 _) p
  simpa using h

omit [Preadditive M] [Linear k M] [ActionLinear k C M] [Φ.Additive] in
/-- The assembled morphism of the unit object. -/
theorem extHom_unit (p : M) :
    extHom θ S (𝟙_ C) p = (λₗ (Φ.obj p)).hom ≫ Φ.map (λₗ p).inv :=
  extHom_power (k := k) θ S hcomp 0 p

omit hcomp [Preadditive M] [Linear k M] [ActionLinear k C M] [Φ.Additive] in
/-- Two families of morphisms `Z ⊙ₗ a ⟶ Φ (Z ⊙ₗ p)` that are natural in `Z` agree when they
agree on the powers. -/
theorem eq_of_eq_on_powers (a : N) (p : M) (S : ∀ Z : C, PowerSplitting X Z)
    (A B : ∀ Z : C, Z ⊙ₗ a ⟶ Φ.obj (Z ⊙ₗ p))
    (hA : ∀ {Z W : C} (g : Z ⟶ W), g ⊵ₗ a ≫ A W = A Z ≫ Φ.map (g ⊵ₗ p))
    (hB : ∀ {Z W : C} (g : Z ⟶ W), g ⊵ₗ a ≫ B W = B Z ≫ Φ.map (g ⊵ₗ p))
    (h : ∀ n, A (tensorPow X n) = B (tensorPow X n)) (Z : C) : A Z = B Z := by
  have key : ∀ T : ∀ Z : C, Z ⊙ₗ a ⟶ Φ.obj (Z ⊙ₗ p),
      (∀ {Z W : C} (g : Z ⟶ W), g ⊵ₗ a ≫ T W = T Z ≫ Φ.map (g ⊵ₗ p)) →
      T Z = ∑ i, (S Z).incl i ⊵ₗ a ≫ T _ ≫ Φ.map ((S Z).proj i ⊵ₗ p) := fun T hT => by
    conv_lhs => rw [← Category.id_comp (T Z), ← id_actionHomLeft, ← (S Z).total,
      sum_actionHomLeft k, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by
      rw [comp_actionHomLeft, Category.assoc, hT]
  rw [key A hA, key B hB]
  simp only [h]

/-- The assembled morphism is natural in the object of `C`. -/
theorem extHom_naturality_left {Z W : C} (f : Z ⟶ W) (p : M) :
    f ⊵ₗ Φ.obj p ≫ extHom θ S W p = extHom θ S Z p ≫ Φ.map (f ⊵ₗ p) := by
  conv_lhs => rw [← Category.id_comp f, ← (S Z).total, Preadditive.sum_comp,
    sum_actionHomLeft k, Preadditive.sum_comp]
  conv_rhs => rw [extHom, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.assoc, comp_actionHomLeft, Category.assoc,
    power_comp_extHom (k := k) θ S hcomp]
  simp only [Category.assoc, ← Φ.map_comp, ← comp_actionHomLeft]

omit hcomp k [Preadditive M] [Φ.Additive] in
/-- The assembled morphism is natural in the object acted on. -/
theorem extHom_naturality_right (Z : C) {p q : M} (f : p ⟶ q) :
    Z ⊴ₗ Φ.map f ≫ extHom θ S Z q = extHom θ S Z p ≫ Φ.map (Z ⊴ₗ f) := by
  rw [extHom, extHom, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [action_exchange_assoc, reassoc_of% powIso_naturality θ _ f]
  simp only [Category.assoc, ← Φ.map_comp, action_exchange]

omit [Preadditive M] [Linear k M] [ActionLinear k C M] [Φ.Additive] in
/-- The assembled morphisms are inverse to each other. -/
theorem extHom_comp_extInv (Z : C) (p : M) : extHom θ S Z p ≫ extInv θ S Z p = 𝟙 _ := by
  rw [extInv, Preadditive.comp_sum]
  conv_rhs => rw [← id_actionHomLeft, ← (S Z).total, sum_actionHomLeft k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reassoc_of% extHom_comp_power (k := k) θ S hcomp Z ((S Z).incl i) p, Iso.hom_inv_id_assoc,
    comp_actionHomLeft]

omit [Linear k N] [ActionLinear k C N] in
/-- The assembled morphisms are inverse to each other, in the other order. -/
theorem extInv_comp_extHom (Z : C) (p : M) : extInv θ S Z p ≫ extHom θ S Z p = 𝟙 _ := by
  rw [extInv, Preadditive.sum_comp]
  conv_rhs => rw [← Φ.map_id, ← id_actionHomLeft, ← (S Z).total, sum_actionHomLeft k, Φ.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.assoc, Category.assoc, power_comp_extHom (k := k) θ S hcomp, Iso.inv_hom_id_assoc,
    ← Φ.map_comp, comp_actionHomLeft]

/-- The assembled morphism of `X ⊗ Z` is that of `Z` followed by the intertwiner. -/
theorem extHom_tensor_left (Z : C) (p : M) :
    extHom θ S (X ⊗ Z) p = (αₗ X Z (Φ.obj p)).hom ≫ X ⊴ₗ extHom θ S Z p ≫
      (θ.app (Z ⊙ₗ p)).hom ≫ Φ.map (αₗ X Z p).inv := by
  have key : ∀ (T : ∀ Z : C, Z ⊙ₗ Φ.obj p ⟶ Φ.obj (Z ⊙ₗ p)),
      T = (fun Z => extHom θ S Z p) →
      ∀ Z : C, (αₗ X Z (Φ.obj p)).inv ≫ extHom θ S (X ⊗ Z) p ≫ Φ.map (αₗ X Z p).hom =
        X ⊴ₗ T Z ≫ (θ.app (Z ⊙ₗ p)).hom := by
    rintro _ rfl Z
    have hnat : ∀ {Z W : C} (g : Z ⟶ W),
        X ⊴ₗ g ⊵ₗ Φ.obj p ≫ (αₗ X W (Φ.obj p)).inv ≫ extHom θ S (X ⊗ W) p ≫
            Φ.map (αₗ X W p).hom =
          ((αₗ X Z (Φ.obj p)).inv ≫ extHom θ S (X ⊗ Z) p ≫ Φ.map (αₗ X Z p).hom) ≫
            Φ.map (X ⊴ₗ g ⊵ₗ p) := fun {Z W} g => by
      have h := extHom_naturality_left (k := k) θ S hcomp (X ◁ g) p
      rw [whiskerLeft_actionHomLeft, whiskerLeft_actionHomLeft, Category.assoc, Category.assoc,
        ← Iso.eq_inv_comp] at h
      rw [reassoc_of% h]
      simp only [Category.assoc, ← Φ.map_comp, Iso.inv_hom_id, Category.comp_id]
    calc _ = ∑ i, X ⊴ₗ ((S Z).incl i ⊵ₗ Φ.obj p) ≫ ((αₗ X _ (Φ.obj p)).inv ≫
            extHom θ S (X ⊗ tensorPow X ((S Z).deg i)) p ≫ Φ.map (αₗ X _ p).hom) ≫
            Φ.map (X ⊴ₗ ((S Z).proj i ⊵ₗ p)) := by
          rw [← Category.id_comp ((αₗ X Z (Φ.obj p)).inv ≫ _), ← actionHomRight_id,
            ← id_actionHomLeft, ← (S Z).total, sum_actionHomLeft k,
            sum_actionHomRight k, Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun i _ => by
            rw [comp_actionHomLeft, actionHomRight_comp, Category.assoc, hnat]
      _ = ∑ i, X ⊴ₗ ((S Z).incl i ⊵ₗ Φ.obj p) ≫ (X ⊴ₗ (powIso θ ((S Z).deg i) p).hom ≫
            (θ.app _).hom) ≫ Φ.map (X ⊴ₗ ((S Z).proj i ⊵ₗ p)) :=
          Finset.sum_congr rfl fun i _ => by
            have e : (αₗ X _ (Φ.obj p)).inv ≫
                extHom θ S (X ⊗ tensorPow X ((S Z).deg i)) p ≫ Φ.map (αₗ X _ p).hom =
                  X ⊴ₗ (powIso θ ((S Z).deg i) p).hom ≫ (θ.app _).hom := by
              rw [Iso.inv_comp_eq]
              refine ((congrArg (· ≫ Φ.map (αₗ X _ p).hom)
                (extHom_power (k := k) θ S hcomp ((S Z).deg i + 1) p)) :).trans ?_
              rw [powIso_succ_hom]
              simp [← Φ.map_comp]
            rw [e]
      _ = _ := by
          simp only [extHom, sum_actionHomRight k, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [actionHomRight_comp, Category.assoc]
          rw [θ.naturality]
  have h := key _ rfl Z
  rw [Iso.inv_comp_eq] at h
  rw [← reassoc_of% h, ← Φ.map_comp, Iso.hom_inv_id, Φ.map_id, Category.comp_id]

/-- The associativity of the assembled morphisms. -/
theorem extHom_associativity (c d : C) (p : M) :
    extHom θ S (c ⊗ d) p ≫ Φ.map (αₗ c d p).hom =
      (αₗ c d (Φ.obj p)).hom ≫ c ⊴ₗ extHom θ S d p ≫ extHom θ S c (d ⊙ₗ p) := by
  rw [← Iso.inv_comp_eq]
  refine eq_of_eq_on_powers (k := k) (Φ := Φ) (d ⊙ₗ Φ.obj p) (d ⊙ₗ p) S
    (fun c => (αₗ c d (Φ.obj p)).inv ≫ extHom θ S (c ⊗ d) p ≫ Φ.map (αₗ c d p).hom)
    (fun c => c ⊴ₗ extHom θ S d p ≫ extHom θ S c (d ⊙ₗ p)) ?_ ?_ ?_ c
  · intro Z W g
    have h := extHom_naturality_left (k := k) θ S hcomp (g ▷ d) p
    simp only [actionHomLeft_action, Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% h]
    simp only [← Φ.map_comp, Iso.hom_inv_id_assoc]
  · intro Z W g
    rw [← action_exchange_assoc, extHom_naturality_left (k := k) θ S hcomp g, Category.assoc]
  intro n
  induction n with
  | zero =>
    change (αₗ (𝟙_ C) d (Φ.obj p)).inv ≫ extHom θ S (𝟙_ C ⊗ d) p ≫ Φ.map (αₗ (𝟙_ C) d p).hom =
      𝟙_ C ⊴ₗ extHom θ S d p ≫ extHom θ S (tensorPow X 0) (d ⊙ₗ p)
    change _ = 𝟙_ C ⊴ₗ extHom θ S d p ≫ extHom θ S (𝟙_ C) (d ⊙ₗ p)
    rw [extHom_unit (k := k) θ S hcomp]
    have h := extHom_naturality_left (k := k) θ S hcomp (λ_ d).hom p
    simp only [leftUnitor_actionHom] at h
    rw [Category.assoc, Φ.map_comp, ← Category.assoc (extHom θ S (𝟙_ C ⊗ d) p)] at h
    rw [← cancel_mono (Φ.map (λₗ (d ⊙ₗ p)).hom)]
    simp only [Category.assoc] at h ⊢
    rw [← h]
    simp [← Φ.map_comp]
  | succ n ih =>
    set A := tensorPow X n with hA
    change (αₗ (X ⊗ A) d (Φ.obj p)).inv ≫ extHom θ S ((X ⊗ A) ⊗ d) p ≫
        Φ.map (αₗ (X ⊗ A) d p).hom =
      (X ⊗ A) ⊴ₗ extHom θ S d p ≫ extHom θ S (X ⊗ A) (d ⊙ₗ p)
    have h1 := extHom_naturality_left (k := k) θ S hcomp (α_ X A d).hom p
    rw [extHom_tensor_left (k := k) θ S hcomp (A ⊗ d)] at h1
    rw [extHom_tensor_left (k := k) θ S hcomp A]
    rw [Iso.inv_comp_eq] at ih ⊢
    have h2 : extHom θ S ((X ⊗ A) ⊗ d) p = ((α_ X A d).hom ⊵ₗ Φ.obj p ≫
        (αₗ X (A ⊗ d) (Φ.obj p)).hom ≫ X ⊴ₗ extHom θ S (A ⊗ d) p ≫
          (θ.app ((A ⊗ d) ⊙ₗ p)).hom ≫ Φ.map (αₗ X (A ⊗ d) p).inv) ≫
        Φ.map ((α_ X A d).inv ⊵ₗ p) := by
      rw [h1, Category.assoc, ← Φ.map_comp, hom_inv_actionHomLeft, Φ.map_id, Category.comp_id]
    have e : (αₗ X (A ⊗ d) p).inv ≫ (α_ X A d).inv ⊵ₗ p ≫ (αₗ (X ⊗ A) d p).hom =
        X ⊴ₗ (αₗ A d p).hom ≫ (αₗ X A (d ⊙ₗ p)).inv := by
      rw [Iso.eq_comp_inv, Category.assoc, Category.assoc, Iso.inv_comp_eq,
        ← associator_actionHom, inv_hom_actionHomLeft_assoc]
    have e2 : (α_ X A d).hom ⊵ₗ Φ.obj p ≫ (αₗ X (A ⊗ d) (Φ.obj p)).hom ≫
        X ⊴ₗ (αₗ A d (Φ.obj p)).hom = (αₗ (X ⊗ A) d (Φ.obj p)).hom ≫ (αₗ X A _).hom :=
      associator_actionHom X A d (Φ.obj p)
    rw [h2]
    simp only [Category.assoc, ← Φ.map_comp, e]
    rw [Φ.map_comp, ← reassoc_of% θ.naturality, ← actionHomRight_comp_assoc, ih,
      actionHomRight_comp_assoc, reassoc_of% e2, tensor_actionHomRight]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, actionHomRight_comp]

/-- **Extension to a module functor**: if the extensions of an intertwiner to the powers of `X`
are natural in all morphisms between powers, and every object of `C` is a retract of a finite
sum of powers, the functor is a functor of module categories. -/
@[instance_reducible]
def leftLinearOfPowers : Φ.LeftLinear C where
  μₗ Z p := extHom θ S Z p
  δₗ Z p := extInv θ S Z p
  μₗ_naturality_left f p := extHom_naturality_left (k := k) θ S hcomp f p
  μₗ_naturality_right Z _ _ f := extHom_naturality_right θ S Z f
  μₗ_associativity c c' p := extHom_associativity (k := k) θ S hcomp c c' p
  μₗ_unitality p := by
    rw [extHom_unit (k := k) θ S hcomp]
    simp [← Φ.map_comp]
  δₗ_naturality_left {c c'} f p := by
    rw [← Category.id_comp (Φ.map (f ⊵ₗ p) ≫ _), ← extInv_comp_extHom (k := k) θ S hcomp,
      Category.assoc, ← reassoc_of% extHom_naturality_left (k := k) θ S hcomp f p,
      extHom_comp_extInv (k := k) θ S hcomp, Category.comp_id]
  δₗ_naturality_right c {p q} f := by
    rw [← Category.id_comp (Φ.map (c ⊴ₗ f) ≫ _), ← extInv_comp_extHom (k := k) θ S hcomp,
      Category.assoc, ← reassoc_of% extHom_naturality_right θ S c f,
      extHom_comp_extInv (k := k) θ S hcomp, Category.comp_id]
  δₗ_associativity c c' p := by
    have h := extHom_associativity (k := k) θ S hcomp c c' p
    let e : ∀ Z q, Z ⊙ₗ Φ.obj q ≅ Φ.obj (Z ⊙ₗ q) := fun Z q =>
      ⟨extHom θ S Z q, extInv θ S Z q, extHom_comp_extInv (k := k) θ S hcomp Z q,
        extInv_comp_extHom (k := k) θ S hcomp Z q⟩
    change (e (c ⊗ c') p).inv ≫ _ = _ ≫ (e c (c' ⊙ₗ p)).inv ≫ c ⊴ₗ (e c' p).inv
    rw [Iso.inv_comp_eq]
    change _ = extHom θ S (c ⊗ c') p ≫ _
    rw [reassoc_of% h]
    change _ = _ ≫ c ⊴ₗ (e c' p).hom ≫ (e c (c' ⊙ₗ p)).hom ≫ _
    simp
  δₗ_unitality_inv p := by
    rw [← Category.id_comp (λₗ (Φ.obj p)).inv, ← Category.comp_id (Φ.map (λₗ p).inv ≫ _)]
    have h := extInv_comp_extHom (k := k) θ S hcomp (𝟙_ C) p
    rw [extHom_unit (k := k) θ S hcomp] at h
    have h2 : extInv θ S (𝟙_ C) p = Φ.map (λₗ p).hom ≫ (λₗ (Φ.obj p)).inv := by
      rw [← Category.comp_id (extInv θ S (𝟙_ C) p), ← Iso.hom_inv_id (λₗ (Φ.obj p))]
      have e : extInv θ S (𝟙_ C) p ≫ (λₗ (Φ.obj p)).hom = Φ.map (λₗ p).hom := by
        have := congrArg (· ≫ Φ.map (λₗ p).hom) h
        simpa [← Φ.map_comp] using this
      rw [reassoc_of% e]
    simp [h2, ← Φ.map_comp_assoc]
  μₗ_comp_δₗ Z p := extHom_comp_extInv (k := k) θ S hcomp Z p
  δₗ_comp_μₗ Z p := extInv_comp_extHom (k := k) θ S hcomp Z p

end TensorCat.Ostrik
