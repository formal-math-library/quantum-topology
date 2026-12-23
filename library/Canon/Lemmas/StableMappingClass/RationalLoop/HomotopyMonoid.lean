import Canon.Lemmas.StableMappingClass.RationalLoop.Connectivity
import Canon.Lemmas.StableMappingClass.RationalLoop.FreeChains
import Mathlib.Algebra.Group.ForwardDiff

/-!
# Homotopy monoids and the multiples of the identity

For a homotopy monoid with one component the maps on rational homology in degree `d` of the
multiples of the identity have vanishing differences of order `d + 1`.

## Main definitions

* `StableMappingClass.RationalLoop.HMonoid`: a commutative monoid up to homotopy.

## Main results

* `StableMappingClass.RationalLoop.HMonoid.difference_eq_zero`: the vanishing of the differences.
-/

open CategoryTheory Limits AlgebraicTopology Opposite Simplicial MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace StableMappingClass.RationalLoop

/-- A commutative monoid up to homotopy in simplicial sets. -/
structure HMonoid (X : SSet.{0}) where
  /-- The multiplication. -/
  mul : X ⊗ X ⟶ X
  /-- The unit vertex. -/
  one : X _⦋0⦌
  one_mul : Homotopic (lift (SSet.const one) (𝟙 X) ≫ mul) (𝟙 X)
  mul_assoc : Homotopic ((α_ X X X).hom ≫ X ◁ mul ≫ mul) (mul ▷ X ≫ mul)
  mul_comm : Homotopic ((β_ X X).hom ≫ mul) mul

/-- In a space with one component every class of degree zero is a multiple of the class of a
vertex, by its augmentation. -/
theorem zeroClass_eq_smul {X : SSet.{0}} {v : X _⦋0⦌}
    (hv : ∀ u : X _⦋0⦌, zeroClass (simplexElt u) = zeroClass (simplexElt v))
    (z : (freeS.obj X).obj (op ⦋0⦌)) :
    zeroClass z =
      (show ℚ from ((augment X).app (op ⦋0⦌)).hom z) • zeroClass (simplexElt v) := by
  have key : (ModuleCat.ofHom (zeroClass (M := freeS.obj X)) :
      (freeS.obj X).obj (op ⦋0⦌) ⟶ homol (freeS.obj X) 0) = ModuleCat.ofHom (LinearMap.smulRight
      (show (freeS.obj X).obj (op ⦋0⦌) →ₗ[ℚ] ℚ from ((augment X).app (op ⦋0⦌)).hom)
      (zeroClass (simplexElt v))) := by
    refine freeS_ext fun u => ?_
    refine (hv u).trans ?_
    show zeroClass (simplexElt v) =
      (show ℚ from ((augment X).app (op ⦋0⦌)).hom (simplexElt u)) • zeroClass (simplexElt v)
    rw [augment_simplexElt]
    exact (one_smul _ _).symm
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key) z

namespace HMonoid

variable {L L' X : SSet.{0}} (A : HMonoid X)

/-- The product of two maps. -/
def prod (f g : L ⟶ X) : L ⟶ X := lift f g ≫ A.mul

/-- The constant map at the unit. -/
def unit (L : SSet.{0}) : L ⟶ X := SSet.const A.one

/-- The multiples of a map. -/
def multiple (f : L ⟶ X) : ℕ → (L ⟶ X)
  | 0 => A.unit L
  | n + 1 => A.prod f (multiple f n)

/-- The multiples of the identity. -/
abbrev power (n : ℕ) : X ⟶ X := A.multiple (𝟙 X) n

/-- Products respect homotopy. -/
theorem prod_congr {f f' g g' : L ⟶ X} (hf : Homotopic f f') (hg : Homotopic g g') :
    Homotopic (A.prod f g) (A.prod f' g') :=
  ((hf.lift_left g).trans (Homotopic.lift_right f' hg)).comp_right _

/-- Composing before a product composes both factors. -/
theorem comp_prod (k : L' ⟶ L) (f g : L ⟶ X) : k ≫ A.prod f g = A.prod (k ≫ f) (k ≫ g) := by
  simp [prod, ← Category.assoc]

/-- Composing before the unit gives the unit. -/
theorem comp_unit (k : L' ⟶ L) : k ≫ A.unit L = A.unit L' := rfl

/-- The unit is neutral on the left. -/
theorem unit_prod (f : L ⟶ X) : Homotopic (A.prod (A.unit L) f) f := by
  have h := A.one_mul.comp_left f
  rw [Category.comp_id, ← Category.assoc] at h
  have e : f ≫ lift (SSet.const A.one) (𝟙 X) = lift (A.unit L) f := by
    ext <;> simp [unit]
  rw [e] at h
  exact h

/-- The product is commutative. -/
theorem prod_comm (f g : L ⟶ X) : Homotopic (A.prod f g) (A.prod g f) := by
  have h := A.mul_comm.comp_left (lift g f)
  have e : lift g f ≫ (β_ X X).hom = lift f g := by
    ext <;> simp
  rw [← Category.assoc, e] at h
  exact h

/-- The product is associative. -/
theorem prod_assoc (f g k : L ⟶ X) :
    Homotopic (A.prod (A.prod f g) k) (A.prod f (A.prod g k)) := by
  have h := A.mul_assoc.comp_left (lift (lift f g) k)
  have e1 : lift (lift f g) k ≫ (α_ X X X).hom ≫ X ◁ A.mul = lift f (lift g k ≫ A.mul) := by
    ext <;> simp
  have e2 : lift (lift f g) k ≫ A.mul ▷ X = lift (lift f g ≫ A.mul) k := by
    ext <;> simp
  simp only [← Category.assoc] at h e1
  rw [e1, e2] at h
  exact h.symm

/-- The unit is neutral on the right. -/
theorem prod_unit (f : L ⟶ X) : Homotopic (A.prod f (A.unit L)) f :=
  (A.prod_comm f _).trans (A.unit_prod f)

/-- A multiple is the composite with the multiple of the identity. -/
theorem comp_power (f : L ⟶ X) : ∀ n, f ≫ A.power n = A.multiple f n
  | 0 => rfl
  | n + 1 => by
    rw [power, multiple, A.comp_prod, Category.comp_id]
    exact congrArg (A.prod f) (comp_power f n)

/-- The space has one component, as seen by homology of degree zero. -/
def IsConnected : Prop :=
  ∀ v : X _⦋0⦌, zeroClass (simplexElt v) = zeroClass (simplexElt A.one)

/-- The reduced free vector space of a connected space has no homology in degree zero. -/
theorem homol_reduced_zero (hA : A.IsConnected) (c : homol (reduced X) 0) : c = 0 := by
  have hsur : ∀ n, Function.Surjective ((augment X).app (op ⦋n⦌)).hom := fun n q => by
    let r : ℚ := q
    refine ⟨r • simplexElt (X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op A.one), ?_⟩
    exact (map_smul _ _ _).trans ((congrArg (fun t : ℚ => r • t) (augment_simplexElt _ _)).trans
      (mul_one r))
  have hinj : Function.Injective (homolMap (kerIncl (augment X)) 0) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨d, rfl⟩ := (kerSES (augment X) hsur).exists_δ_eq x hx
    rw [show d = 0 from homol_const_succ_eq_zero _ 0 d, map_zero]
    rfl
  apply hinj
  rw [map_zero]
  obtain ⟨z, rfl⟩ := zeroClass_surjective c
  rw [homolMap_zeroClass]
  let y : (freeS.obj X).obj (op ⦋0⦌) := ((kerIncl (augment X)).app (op ⦋0⦌)).hom z
  have hy : ((augment X).app (op ⦋0⦌)).hom y = 0 := z.2
  refine (zeroClass_eq_smul hA y).trans ?_
  rw [hy]
  exact zero_smul _ _

variable (X) in
/-- Tensor powers of the reduced free vector space. -/
def tensorPower : ℕ → SMod
  | 0 => 𝟙_ SMod
  | m + 1 => tensorPower m ⊗ reduced X

/-- Multiplying the factors of a tensor power into a last one. -/
def collapse : ∀ m, tensorPower X m ⊗ freeS.obj X ⟶ freeS.obj X
  | 0 => (λ_ (freeS.obj X)).hom
  | m + 1 => (α_ (tensorPower X m) (reduced X) (freeS.obj X)).hom ≫
      tensorPower X m ◁ (kerIncl (augment X) ▷ freeS.obj X ≫ (freeTensor X X).hom ≫
        freeS.map A.mul) ≫ collapse m

/-- The diagonal of a free vector space. -/
def diagonal (L : SSet.{0}) : freeS.obj L ⟶ freeS.obj L ⊗ freeS.obj L :=
  freeS.map (lift (𝟙 L) (𝟙 L)) ≫ (freeTensor L L).inv

/-- The powers of a map minus the unit, into the tensor powers. -/
def spread (f : L ⟶ X) : ∀ m, freeS.obj L ⟶ tensorPower X m
  | 0 => augment L
  | m + 1 => diagonal L ≫ (spread f m ⊗ₘ reduce f (A.unit L))

/-- The difference of order `m` along `f` at a map `a`. -/
def difference (f : L ⟶ X) (m : ℕ) (a : L ⟶ X) : freeS.obj L ⟶ freeS.obj X :=
  diagonal L ≫ (A.spread f m ⊗ₘ freeS.map a) ≫ A.collapse m

/-- The diagonal on a simplex. -/
theorem diagonal_simplexElt (n : SimplexCategoryᵒᵖ) (x : L.obj n) :
    ((diagonal L).app n).hom (simplexElt x) = simplexElt x ⊗ₜ[ℚ] simplexElt x :=
  (congrArg _ (map_simplexElt (lift (𝟙 L) (𝟙 L)) n x)).trans (freeTensor_inv_simplexElt n x x)

/-- The difference on a simplex. -/
theorem difference_simplexElt (f : L ⟶ X) (m : ℕ) (b : L ⟶ X) (n : SimplexCategoryᵒᵖ)
    (x : L.obj n) :
    ((A.difference f m b).app n).hom (simplexElt x) =
      ((A.collapse m).app n).hom
        (((A.spread f m).app n).hom (simplexElt x) ⊗ₜ[ℚ] simplexElt (b.app n x)) :=
  (congrArg (fun t => ((A.collapse m).app n).hom (((A.spread f m ⊗ₘ freeS.map b).app n).hom t))
    (diagonal_simplexElt n x)).trans (congrArg ((A.collapse m).app n).hom
      ((tensorHom_app_tmul _ _ n _ _).trans (congrArg _ (map_simplexElt b n x))))

/-- The difference of order zero is the map itself. -/
theorem difference_zero (f a : L ⟶ X) : A.difference f 0 a = freeS.map a := by
  refine NatTrans.ext (funext fun n => freeS_ext fun x => ?_)
  rw [difference_simplexElt, map_simplexElt]
  show (show ℚ from ((augment L).app n).hom (simplexElt x)) • simplexElt (a.app n x) = _
  rw [augment_simplexElt, one_smul]

/-- The recursion for the differences. -/
theorem difference_succ (f : L ⟶ X) (m : ℕ) (a : L ⟶ X) :
    A.difference f (m + 1) a =
      A.difference f m (A.prod f a) - A.difference f m (A.prod (A.unit L) a) := by
  refine NatTrans.ext (funext fun n => freeS_ext fun x => ?_)
  show ((A.difference f (m + 1) a).app n).hom (simplexElt x) =
    ((A.difference f m (A.prod f a)).app n).hom (simplexElt x) -
      ((A.difference f m (A.prod (A.unit L) a)).app n).hom (simplexElt x)
  simp only [difference_simplexElt]
  have hs : ((A.spread f (m + 1)).app n).hom (simplexElt x) =
      ((A.spread f m).app n).hom (simplexElt x) ⊗ₜ[ℚ]
        ((reduce f (A.unit L)).app n).hom (simplexElt x) :=
    (congrArg ((A.spread f m ⊗ₘ reduce f (A.unit L)).app n).hom
      (diagonal_simplexElt n x)).trans (tensorHom_app_tmul _ _ n _ _)
  rw [hs]
  refine Eq.trans ?_ ((congrArg _ (TensorProduct.tmul_sub _ _ _)).trans (map_sub _ _ _))
  refine congrArg ((A.collapse m).app n).hom (congrArg (fun t =>
    ((A.spread f m).app n).hom (simplexElt x) ⊗ₜ[ℚ] t) ?_)
  show ((freeS.map A.mul).app n).hom (((freeTensor X X).hom.app n).hom
    (((kerIncl (augment X)).app n).hom (((reduce f (A.unit L)).app n).hom (simplexElt x))
      ⊗ₜ[ℚ] simplexElt (a.app n x))) = _
  rw [incl_reduce_simplexElt]
  refine ((congrArg _ ((congrArg _ (TensorProduct.sub_tmul _ _ _)).trans (map_sub _ _ _))).trans
    (map_sub _ _ _)).trans (congrArg₂ (· - ·) ?_ ?_) <;>
  exact (congrArg _ (freeTensor_hom_tmul n _ _)).trans (map_simplexElt A.mul n _)

/-- The tensor powers are connected up to their exponent. -/
theorem homol_tensorPower (hA : A.IsConnected) :
    ∀ m, ∀ i < m, ∀ c : homol (tensorPower X m) i, c = 0
  | 0, i, hi => absurd hi (Nat.not_lt_zero i)
  | m + 1, i, hi => fun c =>
    homol_tensor_eq_zero i (fun j hj => homol_tensorPower hA m j (by omega))
      (A.homol_reduced_zero hA) c

/-- Sums of maps go to differences on homology. -/
theorem homolMap_sub {M N : SMod} (f g : M ⟶ N) (n : ℕ) :
    homolMap (f - g) n = homolMap f n - homolMap g n := by
  rw [eq_sub_iff_add_eq, ← homolMap_add, sub_add_cancel]

/-- The difference of order `m` along `f`, on homology. -/
theorem homolMap_difference (d m : ℕ) {f g : L ⟶ X} : ∀ {a : L ⟶ X} {n : ℕ},
    Homotopic a (A.prod (A.multiple f n) g) → homolMap (A.difference f m a) d =
      (fwdDiff 1)^[m] (fun n => mapH (A.prod (A.multiple f n) g) d) n := by
  induction m with
  | zero =>
    intro a n h
    rw [difference_zero]
    exact h.mapH_eq d
  | succ m ih =>
    intro a n h
    rw [difference_succ, homolMap_sub, ih (a := A.prod f a) (n := n + 1)
      ((A.prod_congr (Homotopic.refl _) h).trans (A.prod_assoc _ _ _).symm),
      ih (a := A.prod (A.unit L) a) (n := n) ((A.unit_prod a).trans h),
      Function.iterate_succ_apply']
    rfl

/-- The differences of order `d + 1` along a map, of the maps on homology in degree `d`, vanish for
a connected homotopy monoid. -/
theorem difference_eq_zero (hA : A.IsConnected) (d n : ℕ) (f g : L ⟶ X) :
    (fwdDiff 1)^[d + 1] (fun n => mapH (A.prod (A.multiple f n) g) d) n = 0 := by
  rw [← A.homolMap_difference d (d + 1) (Homotopic.refl (A.prod (A.multiple f n) g))]
  refine LinearMap.ext fun x => ?_
  have h : ∀ z : homol (tensorPower X (d + 1) ⊗ freeS.obj X) d, z = 0 := fun z =>
    homol_tensor_left_eq_zero d (fun j hj => A.homol_tensorPower hA (d + 1) j (by omega)) z
  rw [difference, ← Category.assoc, homolMap_comp]
  show homolMap (A.collapse (d + 1)) d _ = 0
  rw [h (homolMap (diagonal L ≫ (A.spread f (d + 1) ⊗ₘ
    freeS.map (A.prod (A.multiple f n) g))) d x), map_zero]

end HMonoid

end StableMappingClass.RationalLoop
