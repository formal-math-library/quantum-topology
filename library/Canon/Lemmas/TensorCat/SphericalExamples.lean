import Canon.Lemmas.TensorCat.HomSystemPivotal
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Lemmas.TensorCat.PointedFunctor
import Canon.Lemmas.TensorCat.SplittingFamily
import Canon.Lemmas.TensorCat.Vec
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Examples of linear and spherical categories split by a family of objects

Three families of examples, stated in terms of Mathlib and of the pivotal layer.

* Finite-dimensional vector spaces `FGModuleCat k`: the endomorphisms of a space are the
  scalars exactly when it is a line, the ground field alone splits the category, and the
  family consisting of the ground field and the plane does not.
* The pointed category `TensorCat.Pointed c` of an abelian group `G` over a field `k`, with the
  pivotal structure of a character `κ : G → kˣ`: the left trace of a scalar `f` at an object
  of degree `g` is `(κ g)⁻¹ f` and the right trace is `f (κ g)`, so the category is spherical
  when `κ` takes the values `±1`; the trace pairing is non-degenerate and every object has the
  scalars as endomorphisms.
* The category `H.Cat` of a system `H` of morphism spaces in a commutative algebra `S` over a
  field `k`, with its standard pivotal structure, for which the trace of a morphism is its
  value in `S`: the scalars are the endomorphisms of every object when `S = k`, the morphism
  spaces are finite-dimensional when `S` is, the trace pairing of the discrete system is
  non-degenerate, and the trace pairing of the system of the order of the integers is
  degenerate, although it is non-degenerate on the endomorphisms of every object.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory Module

section Vec

variable {k : Type u} [Field k]

/-- The dimension of the space of morphisms between two finite-dimensional vector spaces is the
product of their dimensions. -/
theorem fgModuleCat_finrank_hom (V W : FGModuleCat.{u} k) :
    finrank k (V ⟶ W) = finrank k V * finrank k W := by
  have e : (V ⟶ W) ≃ₗ[k] (V →ₗ[k] W) :=
    InducedCategory.homLinearEquiv.trans ModuleCat.homLinearEquiv
  rw [e.finrank_eq]
  exact Module.finrank_linearMap k k V W

/-- The endomorphisms of a finite-dimensional vector space are the scalars exactly when the
space has dimension one. -/
theorem fgModuleCat_bijective_algebraMap_end_iff (V : FGModuleCat.{u} k) :
    Function.Bijective (algebraMap k (End V)) ↔ finrank k V = 1 := by
  rw [bijective_algebraMap_end_iff_finrank, fgModuleCat_finrank_hom]
  exact ⟨fun h => Nat.eq_one_of_mul_eq_one_left h, fun h => by rw [h]⟩

/-- The identity of a finite-dimensional vector space is a finite sum of composites through
the ground field. -/
theorem fgModuleCat_exists_sum_comp_eq_id {J : Type*} (S : J → FGModuleCat.{u} k) (j₀ : J)
    (e : S j₀ ≅ FGModuleCat.of k k) (X : FGModuleCat.{u} k) :
    ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X := by
  refine ⟨finrank k X, fun m => ⟨j₀, (fgModuleCatBasisBicone X).π m ≫ e.inv,
    e.hom ≫ (fgModuleCatBasisBicone X).ι m⟩, ?_⟩
  rw [← fgModuleCatBasisBicone_total X]
  refine Finset.sum_congr rfl fun m _ => ?_
  change ((fgModuleCatBasisBicone X).π m ≫ e.inv) ≫ e.hom ≫ (fgModuleCatBasisBicone X).ι m = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]

variable (k) in
/-- The family of two finite-dimensional vector spaces: the ground field and the plane. -/
def fgModuleCatPair : Bool → FGModuleCat.{u} k
  | true => FGModuleCat.of k k
  | false => FGModuleCat.of k (Fin 2 → k)

/-- The two members of the pair are not zero objects. -/
theorem fgModuleCatPair_id_ne_zero (b : Bool) : 𝟙 (fgModuleCatPair k b) ≠ 0 := by
  intro h
  have h1 : ∀ x : fgModuleCatPair k b, x = 0 := fun x => by
    have h2 := congrArg (fun f : fgModuleCatPair k b ⟶ fgModuleCatPair k b => f.hom.hom x) h
    exact h2
  cases b
  · exact one_ne_zero (α := k) (congrFun (h1 (fun _ => (1 : k))) 0)
  · exact one_ne_zero (α := k) (h1 (1 : k))

/-- The two members of the pair are not isomorphic. -/
theorem fgModuleCatPair_injective (a b : Bool)
    (h : Nonempty (fgModuleCatPair k a ≅ fgModuleCatPair k b)) : a = b := by
  obtain ⟨e⟩ := h
  have h1 := (FGModuleCat.isoToLinearEquiv e).finrank_eq
  cases a <;> cases b
  · rfl
  · exact absurd h1 (by
      change finrank k (Fin 2 → k) ≠ finrank k k
      rw [Module.finrank_fin_fun, Module.finrank_self]
      decide)
  · exact absurd h1 (by
      change finrank k k ≠ finrank k (Fin 2 → k)
      rw [Module.finrank_fin_fun, Module.finrank_self]
      decide)
  · rfl

/-- The identity of the ground field factors through both members of the pair. -/
theorem fgModuleCatPair_comp_eq :
    ∃ (p : FGModuleCat.of k k ⟶ fgModuleCatPair k true)
      (q : fgModuleCatPair k true ⟶ FGModuleCat.of k k)
      (p' : FGModuleCat.of k k ⟶ fgModuleCatPair k false)
      (q' : fgModuleCatPair k false ⟶ FGModuleCat.of k k), p ≫ q = p' ≫ q' ∧ p ≫ q ≠ 0 := by
  refine ⟨𝟙 _, 𝟙 _, FGModuleCat.ofHom (LinearMap.pi fun _ => LinearMap.id),
    FGModuleCat.ofHom (LinearMap.proj 0), ?_, ?_⟩
  · ext
    rfl
  · exact fun h => fgModuleCatPair_id_ne_zero true
      ((Category.comp_id (𝟙 (fgModuleCatPair k true))).symm.trans h)

end Vec

namespace Pointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {c : Bicharacter G k}

section Linear

/-- The endomorphisms of every object of the pointed category over a field are the scalars. -/
theorem bijective_algebraMap_end (x : Pointed c) : Function.Bijective (algebraMap k (End x)) :=
  bijective_algebraMap_end_of_forall_exists_smul (id_ne_zero x)
    fun f => ⟨scalar f, (eq_scalar_smul_id f).symm⟩

/-- The spaces of morphisms of the pointed category over a field are finite-dimensional. -/
theorem finite_hom (x y : Pointed c) : Module.Finite k (x ⟶ y) := by
  classical
  by_cases h : x.deg = y.deg
  · exact Module.Finite.equiv (homEquiv h).symm
  · have : Subsingleton (x ⟶ y) :=
      ⟨fun f g => by rw [eq_zero_of_deg_ne f h, eq_zero_of_deg_ne g h]⟩
    infer_instance

end Linear

section Pivotal

variable (κ : G → kˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)

/-- The left trace of an endomorphism `f` of an object of degree `g`, for the pivotal structure
of the character `κ`, is the scalar `(κ g)⁻¹ f`. -/
theorem scalar_leftTrace {x : Pointed c} (f : x ⟶ x) :
    scalar (@PivotalCategoryB.leftTrace _ _ _ _ (pivotalOfCharacter κ hκ) x f) =
      ↑(κ x.deg)⁻¹ * scalar f := by
  simp [PivotalCategoryB.leftTrace]

/-- The right trace of an endomorphism `f` of an object of degree `g`, for the pivotal structure
of the character `κ`, is the scalar `f (κ g)`. -/
theorem scalar_rightTrace {x : Pointed c} (f : x ⟶ x) :
    scalar (@PivotalCategoryB.rightTrace _ _ _ _ (pivotalOfCharacter κ hκ) x f) =
      scalar f * κ x.deg := by
  simp [PivotalCategoryB.rightTrace]

/-- The pivotal structure of a character with values `±1` is spherical. -/
theorem isSpherical_pivotalOfCharacter (h2 : ∀ g, κ g * κ g = 1) :
    @IsSpherical (Pointed c) _ _ _ (pivotalOfCharacter κ hκ) :=
  @IsSpherical.mk _ _ _ _ (pivotalOfCharacter κ hκ) fun {x} f => hom_ext (by
    rw [scalar_leftTrace, scalar_rightTrace, inv_eq_of_mul_eq_one_left (h2 x.deg), mul_comm])

/-- If the pivotal structure of a character is spherical, the character takes the values
`±1`. -/
theorem mul_self_eq_one_of_isSpherical
    (h : @IsSpherical (Pointed c) _ _ _ (pivotalOfCharacter κ hκ)) (g : G) : κ g * κ g = 1 := by
  have h1 := congrArg scalar
    (@IsSpherical.leftTrace_eq_rightTrace _ _ _ _ (pivotalOfCharacter κ hκ) h _
      (𝟙 (⟨g⟩ : Pointed c)))
  rw [scalar_leftTrace, scalar_rightTrace, scalar_id, mul_one, one_mul] at h1
  have h2 : (κ g)⁻¹ = κ g := Units.ext h1
  calc κ g * κ g = κ g * (κ g)⁻¹ := by rw [h2]
    _ = 1 := mul_inv_cancel _

/-- For the pivotal structure of any character, a morphism of the pointed category over a field
whose composites with all morphisms in the opposite direction have left trace zero is zero. -/
theorem eq_zero_of_forall_leftTrace_comp_eq_zero {x y : Pointed c} (f : x ⟶ y)
    (hf : ∀ g : y ⟶ x,
      @PivotalCategoryB.leftTrace _ _ _ _ (pivotalOfCharacter κ hκ) x (f ≫ g) = 0) : f = 0 := by
  by_cases h : x.deg = y.deg
  · have h1 := congrArg scalar (hf (ofScalar 1 h.symm))
    rw [scalar_leftTrace, scalar_zero, scalar_comp, scalar_ofScalar, mul_one] at h1
    exact hom_ext ((mul_eq_zero.mp h1).resolve_left (Units.ne_zero _))
  · exact eq_zero_of_deg_ne f h

/-- For the pivotal structure of any character, a morphism of the pointed category over a field
is zero when all its composites after morphisms in the opposite direction have left trace
zero. -/
theorem eq_zero_of_forall_leftTrace_comp_eq_zero' {x y : Pointed c} (g : y ⟶ x)
    (hg : ∀ f : x ⟶ y,
      @PivotalCategoryB.leftTrace _ _ _ _ (pivotalOfCharacter κ hκ) x (f ≫ g) = 0) : g = 0 := by
  by_cases h : x.deg = y.deg
  · have h1 := congrArg scalar (hg (ofScalar 1 h))
    rw [scalar_leftTrace, scalar_zero, scalar_comp, scalar_ofScalar, one_mul] at h1
    exact hom_ext ((mul_eq_zero.mp h1).resolve_left (Units.ne_zero _))
  · exact eq_zero_of_deg_ne g (Ne.symm h)

/-- The dimension of an object of degree `g`, for the pivotal structure of the character `κ`,
is the scalar `(κ g)⁻¹`. -/
theorem scalarDim_pivotalOfCharacter (x : Pointed c) :
    @PivotalCategoryB.scalarDim _ _ _ _ k _ _ _ (pivotalOfCharacter κ hκ) x = ↑(κ x.deg)⁻¹ := by
  have h : @PivotalCategoryB.dim _ _ _ _ (pivotalOfCharacter κ hκ) x =
      ((↑(κ x.deg)⁻¹ : k)) • 𝟙 (𝟙_ (Pointed c)) :=
    hom_ext (by unfold PivotalCategoryB.dim; rw [scalar_leftTrace]; simp)
  unfold PivotalCategoryB.scalarDim
  rw [h]
  exact endScalar_smul_id k (id_ne_zero _) _

end Pivotal

section Characters

/-- The sign character of `ZMod 2` with values in the units of `ℚ`: `0 ↦ 1` and `1 ↦ -1`. -/
def signCharacter (x : ZMod 2) : ℚˣ :=
  if x = 0 then 1 else -1

theorem signCharacter_zero : signCharacter 0 = 1 :=
  if_pos rfl

theorem signCharacter_one : signCharacter 1 = -1 :=
  if_neg (by decide)

theorem signCharacter_add (x y : ZMod 2) :
    signCharacter (x + y) = signCharacter x * signCharacter y := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl
  · rw [add_zero, signCharacter_zero, one_mul]
  · rw [zero_add, signCharacter_zero, one_mul]
  · rw [add_zero, signCharacter_zero, mul_one]
  · rw [show (1 : ZMod 2) + 1 = 0 from by decide, signCharacter_zero, signCharacter_one,
      neg_mul_neg, one_mul]

theorem signCharacter_mul_self (x : ZMod 2) : signCharacter x * signCharacter x = 1 := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h x with rfl | rfl
  · rw [signCharacter_zero, one_mul]
  · rw [signCharacter_one, neg_mul_neg, one_mul]

/-- The character `n ↦ 2 ^ n` of `ℤ` with values in the units of `ℚ`. -/
def twoPowCharacter (n : ℤ) : ℚˣ :=
  Units.mk0 2 two_ne_zero ^ n

theorem twoPowCharacter_add (m n : ℤ) :
    twoPowCharacter (m + n) = twoPowCharacter m * twoPowCharacter n :=
  zpow_add _ m n

theorem twoPowCharacter_one_mul_self : twoPowCharacter 1 * twoPowCharacter 1 ≠ 1 := by
  intro h
  have h1 := congrArg (fun a : ℚˣ => (a : ℚ)) h
  simp only [twoPowCharacter, zpow_one, Units.val_mul, Units.val_mk0, Units.val_one] at h1
  norm_num at h1

end Characters

end Pointed

namespace HomSystem

universe u₁ u₂ u₃

variable {k : Type u₁} [Field k] {S : Type u₂} [CommRing S] [Algebra k S]

section Monoid

variable {A : Type u₃} [AddMonoid A]

/-- In the category of a system of morphism spaces inside the ground field itself, every
endomorphism is a scalar multiple of the identity by exactly one scalar. -/
theorem bijective_algebraMap_end (H : HomSystem k k A) (X : H.Cat) :
    Function.Bijective (algebraMap k (End X)) := by
  refine ⟨fun a b h => ?_, fun f => ⟨f.1, hom_ext ?_⟩⟩
  · have h1 := congrArg Subtype.val h
    rwa [algebraMap_end_val, algebraMap_end_val] at h1
  · rw [algebraMap_end_val]
    rfl

/-- The scalars embed into the endomorphisms of every object when they embed into `S`. -/
theorem injective_algebraMap_end (H : HomSystem k S A) (X : H.Cat)
    (h : Function.Injective (algebraMap k S)) : Function.Injective (algebraMap k (End X)) := by
  intro a b hab
  have h1 := congrArg Subtype.val hab
  rw [algebraMap_end_val, algebraMap_end_val] at h1
  exact h h1

/-- The spaces of morphisms of the category of a system of morphism spaces in a
finite-dimensional algebra are finite-dimensional. -/
theorem finite_hom [Module.Finite k S] (H : HomSystem k S A) (X Y : H.Cat) :
    Module.Finite k (X ⟶ Y) :=
  inferInstanceAs (Module.Finite k (H.hom X.as Y.as))

/-- In the discrete category every element of `S` is the value of an endomorphism, so the
scalars are not all the endomorphisms of an object unless they are all of `S`. -/
theorem not_surjective_algebraMap_end_discrete (X : (discrete k S A).Cat)
    (h : ¬ Function.Surjective (algebraMap k S)) :
    ¬ Function.Surjective (algebraMap k (End X)) := by
  intro hs
  refine h fun x => ?_
  obtain ⟨a, ha⟩ := hs (homMk x fun hne => absurd rfl hne)
  refine ⟨a, ?_⟩
  have h1 := congrArg Subtype.val ha
  rwa [algebraMap_end_val] at h1

/-- In the cone category the morphisms from the object `0` to the object `1` are all of `S`,
so they do not form a finite-dimensional space unless `S` is finite-dimensional. -/
theorem not_finite_hom_cone (h : ¬ Module.Finite k S) :
    ¬ Module.Finite k ((⟨0⟩ : (cone k S).Cat) ⟶ ⟨1⟩) := by
  intro hf
  refine h (Module.Finite.of_surjective (valHom (⟨0⟩ : (cone k S).Cat) ⟨1⟩) fun x => ?_)
  exact ⟨homMk x ⟨fun h01 => absurd h01 (by norm_num : ¬ ((1 : ℤ) < 0)),
    fun h01 => absurd h01 (by norm_num : ¬ ((1 : ℤ) ≤ 0))⟩, rfl⟩

/-- The endomorphisms of every object of the cone category are the scalars. -/
theorem bijective_algebraMap_end_cone [Nontrivial S] (X : (cone k S).Cat) :
    Function.Bijective (algebraMap k (End X)) := by
  refine ⟨injective_algebraMap_end _ X (algebraMap k S).injective, fun f => ?_⟩
  obtain ⟨a, ha⟩ := Algebra.mem_bot.mp (f.2.2 le_rfl)
  exact ⟨a, hom_ext (by rw [algebraMap_end_val]; exact ha)⟩

end Monoid

section Group

variable {A : Type u₃} [AddGroup A]

/-- For the standard pivotal structure an endomorphism with left trace zero is zero. -/
theorem eq_zero_of_leftTrace_eq_zero {H : HomSystem k S A} {X : H.Cat} (f : X ⟶ X)
    (h : PivotalCategoryB.leftTrace f = 0) : f = 0 :=
  hom_ext (by rw [← leftTrace_val f, h]; rfl)

/-- In the discrete category a morphism whose composites with all morphisms in the opposite
direction have left trace zero is zero. -/
theorem eq_zero_of_forall_leftTrace_comp_eq_zero {X Y : (discrete k S A).Cat} (f : X ⟶ Y)
    (hf : ∀ g : Y ⟶ X, PivotalCategoryB.leftTrace (f ≫ g) = 0) : f = 0 := by
  by_cases h : X.as = Y.as
  · have h1 : (f ≫ homMk 1 (mem_discrete_iff.mpr fun hne => absurd h.symm hne) : X ⟶ X).1 = 0 := by
      rw [← leftTrace_val, hf]
      rfl
    rw [comp_val, homMk_val, mul_one] at h1
    exact hom_ext h1
  · exact eq_zero_of_ne f h

/-- In the discrete category a morphism is zero when all its composites after morphisms in the
opposite direction have left trace zero. -/
theorem eq_zero_of_forall_leftTrace_comp_eq_zero' {X Y : (discrete k S A).Cat} (g : Y ⟶ X)
    (hg : ∀ f : X ⟶ Y, PivotalCategoryB.leftTrace (f ≫ g) = 0) : g = 0 := by
  by_cases h : X.as = Y.as
  · have h1 : (homMk 1 (mem_discrete_iff.mpr fun hne => absurd h hne) ≫ g : X ⟶ X).1 = 0 := by
      rw [← leftTrace_val, hg]
      rfl
    rw [comp_val, homMk_val, one_mul] at h1
    exact hom_ext h1
  · exact eq_zero_of_ne g (Ne.symm h)

/-- In the category of the order of the integers the morphism with value `1` from the object
`0` to the object `1` is not zero, but its composite with every morphism back has left trace
zero: there is no non-zero morphism back. -/
theorem exists_ne_zero_forall_leftTrace_comp_eq_zero_ofLE [Nontrivial S] :
    ∃ f : (⟨0⟩ : (ofLE k S ℤ).Cat) ⟶ ⟨1⟩,
      f ≠ 0 ∧ ∀ g : (⟨1⟩ : (ofLE k S ℤ).Cat) ⟶ ⟨0⟩, PivotalCategoryB.leftTrace (f ≫ g) = 0 := by
  refine ⟨homMk 1 (mem_ofLE_of_le (by norm_num : (0 : ℤ) ≤ 1) 1), fun h => ?_, fun g => ?_⟩
  · exact one_ne_zero (congrArg Subtype.val h)
  · rw [eq_zero_of_not_le g (by norm_num : ¬ ((1 : ℤ) ≤ 0)), Limits.comp_zero]
    exact hom_ext (leftTrace_val _)

end Group

end HomSystem

end TensorCat
