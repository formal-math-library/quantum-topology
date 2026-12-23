/-
The functor from representations to equivariant vector spaces with a twisted tensor structure.
-/
import Canon.Lemmas.TensorCat.Gauging.RepVectFunctor
import Mathlib.Data.Rat.Init
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-!
# A twisted tensor structure on the space of a representation

For the group `ℤˣ × ℤˣ` over the rationals let `a = (-1, 1)` and `b = (1, -1)`. The automorphisms
`½ (1 ⊗ 1 + a ⊗ 1 + 1 ⊗ b - a ⊗ b)` of `V ⊗ W` form a two-cocycle that is not symmetric: they
multiply a pair of characters by `-1` exactly when `a` acts by `-1` on the first and `b` by `-1`
on the second. So the functor sending a representation to its space with its action has a second
monoidal structure, with the same unit, that does not respect the braidings.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal
open scoped TensorProduct

namespace TensorCat.Equivariant.Twisted

/-- The group of two commuting involutions. -/
abbrev Klein : Type := ℤˣ × ℤˣ

/-- The first involution. -/
def a : Klein := (-1, 1)

/-- The second involution. -/
def b : Klein := (1, -1)

/-- The element `a` squares to one. -/
theorem a_mul_a : a * a = 1 := by decide

/-- The element `b` squares to one. -/
theorem b_mul_b : b * b = 1 := by decide

/-- Two successive elements act as their product. -/
theorem rho_rho (V : Rep.FinDim ℚ Klein) (g h : Klein) (x : V.obj.V) :
    V.obj.ρ g (V.obj.ρ h x) = V.obj.ρ (g * h) x := by
  rw [map_mul]
  rfl

/-- The element `1` acts as the identity. -/
theorem rho_one (V : Rep.FinDim ℚ Klein) (x : V.obj.V) : V.obj.ρ 1 x = x := by
  rw [map_one]
  rfl

/-- The first involution acts as an involution. -/
theorem rho_a_a (V : Rep.FinDim ℚ Klein) (x : V.obj.V) : V.obj.ρ a (V.obj.ρ a x) = x := by
  rw [rho_rho, a_mul_a, rho_one]

/-- The second involution acts as an involution. -/
theorem rho_b_b (V : Rep.FinDim ℚ Klein) (x : V.obj.V) : V.obj.ρ b (V.obj.ρ b x) = x := by
  rw [rho_rho, b_mul_b, rho_one]

/-- The operators of two elements commute. -/
theorem rho_comm (V : Rep.FinDim ℚ Klein) (g h : Klein) (x : V.obj.V) :
    V.obj.ρ g (V.obj.ρ h x) = V.obj.ρ h (V.obj.ρ g x) := by
  rw [rho_rho, rho_rho, mul_comm]

section Modules

variable {P Q R : Type*} [AddCommGroup P] [Module ℚ P] [AddCommGroup Q] [Module ℚ Q]
  [AddCommGroup R] [Module ℚ R]

/-- For an endomorphism of each factor, `½ (1 ⊗ 1 + A ⊗ 1 + 1 ⊗ B - A ⊗ B)`. -/
def pairTwist (A : P →ₗ[ℚ] P) (B : Q →ₗ[ℚ] Q) : P ⊗[ℚ] Q →ₗ[ℚ] P ⊗[ℚ] Q :=
  (1 / 2 : ℚ) • (LinearMap.id + TensorProduct.map A LinearMap.id +
    TensorProduct.map LinearMap.id B - TensorProduct.map A B)

/-- The twist of a pair evaluated on a simple tensor. -/
theorem pairTwist_tmul (A : P →ₗ[ℚ] P) (B : Q →ₗ[ℚ] Q) (x : P) (y : Q) :
    pairTwist A B (x ⊗ₜ[ℚ] y) =
      (1 / 2 : ℚ) • (x ⊗ₜ[ℚ] y + A x ⊗ₜ[ℚ] y + x ⊗ₜ[ℚ] B y - A x ⊗ₜ[ℚ] B y) :=
  rfl

/-- On two eigenvectors it is a scalar. -/
theorem pairTwist_eigen {A : P →ₗ[ℚ] P} {B : Q →ₗ[ℚ] Q} {x : P} {y : Q} {c d : ℚ}
    (hx : A x = c • x) (hy : B y = d • y) :
    pairTwist A B (x ⊗ₜ[ℚ] y) = ((1 + c + d - c * d) / 2) • (x ⊗ₜ[ℚ] y) := by
  rw [pairTwist_tmul, hx, hy]
  simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  module

/-- Exchanging two eigenvectors on which the twists differ by a sign does not commute with the
twists. -/
theorem comm_pairTwist_ne {A B : P →ₗ[ℚ] P} {A' B' : Q →ₗ[ℚ] Q} {x : P} {y : Q}
    (hxA : A x = (-1 : ℚ) • x) (hxB : B x = (1 : ℚ) • x) (hyA : A' y = (1 : ℚ) • y)
    (hyB : B' y = (-1 : ℚ) • y) (hxy : y ⊗ₜ[ℚ] x ≠ (0 : Q ⊗[ℚ] P)) :
    TensorProduct.comm ℚ P Q (pairTwist A B' (x ⊗ₜ[ℚ] y)) ≠ pairTwist A' B (y ⊗ₜ[ℚ] x) := by
  rw [pairTwist_eigen hxA hyB, pairTwist_eigen hyA hxB, map_smul, TensorProduct.comm_tmul]
  intro h
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h
  rcases h with h | h
  · norm_num at h
  · exact hxy h

/-- For two involutions it is an involution. -/
theorem pairTwist_pairTwist {A : P →ₗ[ℚ] P} {B : Q →ₗ[ℚ] Q} (hA : ∀ x, A (A x) = x)
    (hB : ∀ y, B (B y) = y) (t : P ⊗[ℚ] Q) : pairTwist A B (pairTwist A B t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' h h' => rw [map_add, map_add, h, h']
  | tmul x y =>
    simp only [pairTwist_tmul, map_smul, map_add, map_sub, hA, hB]
    module

/-- It commutes with what commutes with both endomorphisms. -/
theorem pairTwist_map {P' Q' : Type*} [AddCommGroup P'] [Module ℚ P'] [AddCommGroup Q']
    [Module ℚ Q'] {A : P →ₗ[ℚ] P} {B : Q →ₗ[ℚ] Q} {A' : P' →ₗ[ℚ] P'} {B' : Q' →ₗ[ℚ] Q'}
    (f : P →ₗ[ℚ] P') (f' : Q →ₗ[ℚ] Q') (hf : ∀ x, f (A x) = A' (f x))
    (hf' : ∀ y, f' (B y) = B' (f' y)) (t : P ⊗[ℚ] Q) :
    pairTwist A' B' (TensorProduct.map f f' t) = TensorProduct.map f f' (pairTwist A B t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' h h' => simp only [map_add, h, h']
  | tmul x y =>
    simp only [TensorProduct.map_tmul, pairTwist_tmul, map_smul, map_add, map_sub, hf, hf']

/-- The cocycle identity for two commuting involutions of the middle factor. -/
theorem pairTwist_assoc {A : P →ₗ[ℚ] P} {A' B : Q →ₗ[ℚ] Q} {B' : R →ₗ[ℚ] R}
    (hA : ∀ x, A (A x) = x) (hB' : ∀ z, B' (B' z) = z) (hc : ∀ y, B (A' y) = A' (B y))
    (x : P) (y : Q) (z : R) :
    TensorProduct.assoc ℚ P Q R
        (pairTwist (TensorProduct.map A A') B' (pairTwist A B (x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] z)) =
      pairTwist A (TensorProduct.map B B') (x ⊗ₜ[ℚ] pairTwist A' B' (y ⊗ₜ[ℚ] z)) := by
  simp only [pairTwist_tmul, TensorProduct.add_tmul, TensorProduct.sub_tmul,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_add, TensorProduct.tmul_sub,
    TensorProduct.tmul_smul, map_smul, map_add, map_sub, TensorProduct.map_tmul,
    TensorProduct.assoc_tmul, hA, hB', hc]
  module

/-- The identity on the left gives the identity. -/
theorem pairTwist_id_left (B : Q →ₗ[ℚ] Q) (c : ℚ) (y : Q) :
    TensorProduct.lid ℚ Q (pairTwist LinearMap.id B (c ⊗ₜ[ℚ] y)) = c • y := by
  simp only [pairTwist_tmul, map_smul, map_add, map_sub, TensorProduct.lid_tmul,
    LinearMap.id_apply]
  module

/-- The identity on the right gives the identity. -/
theorem pairTwist_id_right (A : P →ₗ[ℚ] P) (x : P) (c : ℚ) :
    TensorProduct.rid ℚ P (pairTwist A LinearMap.id (x ⊗ₜ[ℚ] c)) = c • x := by
  simp only [pairTwist_tmul, map_smul, map_add, map_sub, TensorProduct.rid_tmul,
    LinearMap.id_apply]
  module

end Modules

/-- The twisting automorphism of the tensor product of two representations. -/
abbrev twist (V W : Rep.FinDim ℚ Klein) : V.obj.V ⊗[ℚ] W.obj.V →ₗ[ℚ] V.obj.V ⊗[ℚ] W.obj.V :=
  pairTwist (V.obj.ρ a) (W.obj.ρ b)

/-- The twist is an involution. -/
theorem twist_twist (V W : Rep.FinDim ℚ Klein) (t : V.obj.V ⊗[ℚ] W.obj.V) :
    twist V W (twist V W t) = t :=
  pairTwist_pairTwist (rho_a_a V) (rho_b_b W) t

/-- The twist commutes with the group. -/
theorem twist_rho (V W : Rep.FinDim ℚ Klein) (g : Klein) (t : V.obj.V ⊗[ℚ] W.obj.V) :
    twist V W (TensorProduct.map (V.obj.ρ g) (W.obj.ρ g) t) =
      TensorProduct.map (V.obj.ρ g) (W.obj.ρ g) (twist V W t) :=
  pairTwist_map _ _ (rho_comm V g a) (rho_comm W g b) t

/-- The twist is natural in both variables. -/
theorem twist_natural {V V' W W' : Rep.FinDim ℚ Klein} (f : V ⟶ V') (f' : W ⟶ W')
    (t : V.obj.V ⊗[ℚ] W.obj.V) :
    twist V' W' (TensorProduct.map f.hom.hom.toLinearMap f'.hom.hom.toLinearMap t) =
      TensorProduct.map f.hom.hom.toLinearMap f'.hom.hom.toLinearMap (twist V W t) :=
  pairTwist_map _ _ (fun x => LinearMap.congr_fun (f.hom.hom.isIntertwining' a) x)
    (fun y => LinearMap.congr_fun (f'.hom.hom.isIntertwining' b) y) t

/-- The twist as an automorphism of the tensor product of the spaces. -/
def twistAut (V W : Rep.FinDim ℚ Klein) :
    FGModuleCat.of ℚ (V.obj.V ⊗[ℚ] W.obj.V) ≅ FGModuleCat.of ℚ (V.obj.V ⊗[ℚ] W.obj.V) where
  hom := FGModuleCat.ofHom (twist V W)
  inv := FGModuleCat.ofHom (twist V W)
  hom_inv_id := FGModuleCat.hom_ext (LinearMap.ext (twist_twist V W))
  inv_hom_id := FGModuleCat.hom_ext (LinearMap.ext (twist_twist V W))

/-- The twist, read from the tensor product of the spaces to the space of the tensor product. -/
def twistIso (V W : Rep.FinDim ℚ Klein) :
    (FGModuleCat.of ℚ V.obj.V ⊗ FGModuleCat.of ℚ W.obj.V : FGModuleCat ℚ) ≅
      FGModuleCat.of ℚ (V ⊗ W).obj.V :=
  twistAut V W

/-- The twist of two representations is equivariant. -/
theorem twistIso_isHom (V W : Rep.FinDim ℚ Klein) :
    IsHom (vectObj ℚ Klein V ⊗ vectObj ℚ Klein W) (vectObj ℚ Klein (V ⊗ W)) (twistIso V W).hom :=
  fun g => FGModuleCat.hom_ext (LinearMap.ext fun t => (twist_rho V W g t).symm)

/-- The functor sending a representation to its space with its action, to carry the twisted
monoidal structure. -/
def twistedFunctor : Rep.FinDim ℚ Klein ⥤ Equivariant (GroupAction.trivial Klein (FGModuleCat ℚ)) :=
  vectFunctor ℚ Klein

/-- The twisted functor is monoidal. -/
instance twistedFunctor_monoidal : twistedFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoMk (unitSpaceIso ℚ Klein) (vectUnit_isHom ℚ Klein)
      μIso := fun V W => isoMk (twistIso V W) (twistIso_isHom V W)
      μIso_hom_natural_left := fun f W => Equivariant.hom_ext (FGModuleCat.hom_ext
        (LinearMap.ext fun t => twist_natural f (𝟙 W) t))
      μIso_hom_natural_right := fun V f => Equivariant.hom_ext (FGModuleCat.hom_ext
        (LinearMap.ext fun t => twist_natural (𝟙 V) f t))
      associativity := fun U V W => Equivariant.hom_ext (FGModuleCat.hom_ext
        (TensorProduct.ext_threefold fun x y z => pairTwist_assoc
          (rho_a_a U) (rho_b_b W) (rho_comm V b a) x y z))
      left_unitality := fun V => Equivariant.hom_ext (FGModuleCat.hom_ext
        (TensorProduct.ext' fun c x => (pairTwist_id_left (V.obj.ρ b) c x).symm))
      right_unitality := fun V => Equivariant.hom_ext (FGModuleCat.hom_ext
        (TensorProduct.ext' fun x c => (pairTwist_id_right (V.obj.ρ a) x c).symm)) }

/-- The vectors of a representation as morphisms out of the unit space. -/
def vectors (V : Rep.FinDim ℚ Klein) :
    V.obj.V →ₗ[ℚ] (𝟙_ (FGModuleCat ℚ) ⟶ (twistedFunctor.obj V).obj) where
  toFun x := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V.obj.V x)
  map_add' x y := FGModuleCat.hom_ext (LinearMap.ext_ring (by
    change (1 : ℚ) • (x + y) = (1 : ℚ) • x + (1 : ℚ) • y
    rw [smul_add]))
  map_smul' c x := FGModuleCat.hom_ext (LinearMap.ext_ring (by
    change (1 : ℚ) • c • x = c • (1 : ℚ) • x
    rw [one_smul, one_smul]))

/-- The vectors are natural. -/
theorem vectors_natural {V V' : Rep.FinDim ℚ Klein} (f : V ⟶ V') (x : V.obj.V) :
    vectors V' (f.hom.hom x) = vectors V x ≫ (twistedFunctor.map f).1 := by
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change (1 : ℚ) • f.hom.hom x = f.hom.hom ((1 : ℚ) • x)
  rw [one_smul, one_smul]

/-- The vectors identify the morphisms out of a space with the linear maps out of it. -/
theorem vectors_bijective (V : Rep.FinDim ℚ Klein) (X : FGModuleCat ℚ) :
    Function.Bijective fun h : (twistedFunctor.obj V).obj ⟶ X =>
      (Linear.rightComp ℚ (𝟙_ (FGModuleCat ℚ)) h).comp (vectors V) := by
  constructor
  · intro f f' h
    refine FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have := congrArg (fun t => t.hom.hom (1 : ℚ)) (LinearMap.congr_fun h x)
    change f.hom.hom ((1 : ℚ) • x) = f'.hom.hom ((1 : ℚ) • x) at this
    exact (congrArg f.hom.hom (one_smul ℚ x).symm).trans
      (this.trans (congrArg f'.hom.hom (one_smul ℚ x)))
  · intro l
    refine ⟨FGModuleCat.ofHom
      { toFun := fun x => (l x).hom.hom (1 : ℚ)
        map_add' := fun x y => by rw [map_add]; rfl
        map_smul' := fun c x => by rw [map_smul]; rfl }, LinearMap.ext fun x => ?_⟩
    refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change (l ((1 : ℚ) • x)).hom.hom (1 : ℚ) = (l x).hom.hom (1 : ℚ)
    rw [one_smul]

/-- The vectors are equivariant. -/
theorem vectors_equivariant (V : Rep.FinDim ℚ Klein) (g : Klein) (x : V.obj.V) :
    ε ((GroupAction.trivial Klein (FGModuleCat ℚ)).F g) ≫
        ((GroupAction.trivial Klein (FGModuleCat ℚ)).F g).map (vectors V x) ≫
          ((twistedFunctor.obj V).u g).hom =
      vectors V (V.obj.ρ g x) := by
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change V.obj.ρ g ((1 : ℚ) • x) = (1 : ℚ) • V.obj.ρ g x
  rw [one_smul, one_smul]

/-- The unit map is the vector `1`. -/
theorem vectors_unit :
    vectors (𝟙_ (Rep.FinDim ℚ Klein)) (1 : ℚ) = (ε twistedFunctor).1 := by
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change (1 : ℚ) • (1 : ℚ) = (1 : ℚ)
  rw [one_smul]

/-- The rational line on which a pair acts by the sign given by a character to the signs. -/
def signLine (χ : Klein →* ℤˣ) : Rep.FinDim ℚ Klein :=
  ⟨Rep.of (X := ℚ)
    { toFun := fun g => ((χ g : ℤ) : ℚ) • LinearMap.id
      map_one' := by ext; simp
      map_mul' := fun g h => by ext; simp [mul_comm] },
    Module.Finite.self ℚ⟩

/-- The twisted tensor structure does not respect the braidings: on the two lines on which only
`a`, respectively only `b`, acts by `-1` the two sides differ by a sign. -/
theorem not_respects_braiding :
    ¬ ∀ V W : Rep.FinDim ℚ Klein,
      (μ twistedFunctor V W).1 ≫ (twistedFunctor.map (β_ V W).hom).1 =
        (β_ (twistedFunctor.obj V).obj (twistedFunctor.obj W).obj).hom ≫
          (μ twistedFunctor W V).1 := by
  intro h
  let L := signLine (MonoidHom.fst ℤˣ ℤˣ)
  let M := signLine (MonoidHom.snd ℤˣ ℤˣ)
  have h' := congrArg (fun t => t.hom.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) (h L M)
  have h1 : TensorProduct.comm ℚ L.obj.V M.obj.V (twist L M ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) =
      twist M L ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := h'
  refine comm_pairTwist_ne ?_ ?_ ?_ ?_ ?_ h1
  · change (((-1 : ℤˣ) : ℤ) : ℚ) • (1 : ℚ) = (-1 : ℚ) • (1 : ℚ)
    norm_num
  · change (((1 : ℤˣ) : ℤ) : ℚ) • (1 : ℚ) = (1 : ℚ) • (1 : ℚ)
    norm_num
  · change (((1 : ℤˣ) : ℤ) : ℚ) • (1 : ℚ) = (1 : ℚ) • (1 : ℚ)
    norm_num
  · change (((-1 : ℤˣ) : ℤ) : ℚ) • (1 : ℚ) = (-1 : ℚ) • (1 : ℚ)
    norm_num
  · intro h0
    have h2 : (1 : ℚ) • (1 : ℚ) = 0 :=
      (congrArg (TensorProduct.lid ℚ ℚ) h0).trans (map_zero _)
    norm_num at h2

end TensorCat.Equivariant.Twisted
