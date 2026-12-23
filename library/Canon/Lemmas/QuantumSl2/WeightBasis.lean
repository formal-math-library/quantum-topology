/-
Weight modules of quantum `sl₂` in a weight basis, and its finite-dimensional modules of type 1.
-/
import Canon.Lemmas.QuantumGroup.KBinomial
import Canon.Lemmas.QuantumGroup.RootLatticeGenerators
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.Lemmas.QuantumSl2.RMatrix
import Canon.QuantumGroup.CartanSlTwo
import Canon.QuantumGroup.WeightModule
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Weight modules in a weight basis and modules of type 1

A weight module of quantum `sl₂` in a weight basis consists of matrices.  When `q` is not a root of
unity these are the same as the finite-dimensional modules over the algebra `U_q(sl₂)`, given by
generators and relations, that are of type 1: spanned by weight vectors of integral weight.

## Main definitions

* `QuantumSl2.WeightModuleB.toUqModule`: the functor from weight modules in a weight basis to
  modules over `U_q(sl₂)`.

## Main results

* `QuantumSl2.WeightModuleB.exists_functor_isTypeOne`: **this functor** is an equivalence onto the
  finite-dimensional modules of type 1.
-/

namespace QuantumSl2.WeightModuleB

open CategoryTheory QuantumGroup

open scoped ModuleCat

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- The algebra `U_q(sl₂)` by generators and relations. -/
abbrev UqSlTwo (q : kˣ) : Type u :=
  Uq k q (RootDatum.rootLattice CartanDatum.slTwo)

/-- The matrix of `K` on a weight module, as a unit. -/
def KUnit (X : WeightModuleB q) : (Matrix X.ι X.ι k)ˣ :=
  ⟨X.K, X.Kinv, X.K_mul_Kinv, X.Kinv_mul_K⟩

/-- The parameter of the relations between `K` and `E`. -/
theorem slTwo_parameter (i j : Fin 1) :
    (q ^ CartanDatum.slTwo.d i) ^ CartanDatum.slTwo.cartan i j = q ^ (2 : ℤ) := by
  rw [show CartanDatum.slTwo.d i = 1 from Uq.slTwo_d i,
    show CartanDatum.slTwo.cartan i j = 2 from Uq.slTwo_cartan i j, pow_one]

/-- The matrices of a weight module are a representation of `U_q(sl₂)`. -/
noncomputable def uqMatrix (hq : lam q ≠ 0) (X : WeightModuleB q) :
    UqSlTwo q →ₐ[k] Matrix X.ι X.ι k :=
  Uq.liftRootLattice (fun _ => X.E) (fun _ => X.F) (fun _ => X.KUnit)
    (fun _ _ => rfl)
    (fun i j => by
      rw [slTwo_parameter]
      change X.K * X.E * X.Kinv = _
      rw [K_mul_E, Matrix.smul_mul, Matrix.mul_assoc, K_mul_Kinv, Matrix.mul_one])
    (fun i j => by
      rw [zpow_neg, slTwo_parameter, ← zpow_neg]
      change X.K * X.F * X.Kinv = _
      rw [K_mul_F, Matrix.smul_mul, Matrix.mul_assoc, K_mul_Kinv, Matrix.mul_one])
    (fun i => by
      rw [show CartanDatum.slTwo.d i = 1 from Uq.slTwo_d i, pow_one]
      change X.E * X.F - X.F * X.E = (lam q)⁻¹ • (X.K - X.Kinv)
      rw [← lam_smul_comm, inv_smul_smul₀ hq])
    (fun i j h => absurd (Subsingleton.elim i j) h)
    (fun i j h => absurd (Subsingleton.elim i j) h)
    (fun i j h => absurd (Subsingleton.elim i j) h)

theorem uqMatrix_E (hq : lam q ≠ 0) (X : WeightModuleB q) :
    uqMatrix hq X (Uq.E k q _ 0) = X.E :=
  Uq.liftRootLattice_E ..

theorem uqMatrix_F (hq : lam q ≠ 0) (X : WeightModuleB q) :
    uqMatrix hq X (Uq.F k q _ 0) = X.F :=
  Uq.liftRootLattice_F ..

theorem uqMatrix_K (hq : lam q ≠ 0) (X : WeightModuleB q) :
    uqMatrix hq X (Uq.K k q _ (Finsupp.single 0 1)) = X.K :=
  Uq.liftRootLattice_K_single ..

theorem uqMatrix_algebraMap_mulVec (hq : lam q ≠ 0) (X : WeightModuleB q) (c : k) (v : X.ι → k) :
    (uqMatrix hq X (algebraMap k (UqSlTwo q) c)).mulVec v = c • v := by
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The coordinate vectors of a weight module, as a module over `U_q(sl₂)`. -/
noncomputable def uqModule (hq : lam q ≠ 0) (X : WeightModuleB q) :
    ModuleCat.{u} (UqSlTwo q) :=
  letI := Module.compHom (X.ι → k)
    ((Matrix.toLinAlgEquiv' (R := k) (n := X.ι)).toAlgHom.comp (uqMatrix hq X)).toRingHom
  ModuleCat.of (UqSlTwo q) (X.ι → k)

/-- Reading off the coordinates. -/
noncomputable def coordinates (hq : lam q ≠ 0) (X : WeightModuleB q) :
    uqModule hq X ≃ₗ[k] (X.ι → k) where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c v := uqMatrix_algebraMap_mulVec hq X c v

theorem coordinates_smul (hq : lam q ≠ 0) (X : WeightModuleB q) (a : UqSlTwo q)
    (v : uqModule hq X) :
    coordinates hq X (a • v) = (uqMatrix hq X a).mulVec (coordinates hq X v) :=
  rfl

section Generators

variable {V W : Type*} [AddCommGroup V] [Module k V] [Module (UqSlTwo q) V]
  [IsScalarTower k (UqSlTwo q) V] [AddCommGroup W] [Module k W] [Module (UqSlTwo q) W]
  [IsScalarTower k (UqSlTwo q) W]

/-- A linear map that commutes with `E`, `F` and `K` commutes with `U_q(sl₂)`. -/
theorem map_smul_of_generators (f : V →ₗ[k] W)
    (hE : ∀ v, f (Uq.E k q (RootDatum.rootLattice CartanDatum.slTwo) 0 • v) =
      Uq.E k q (RootDatum.rootLattice CartanDatum.slTwo) 0 • f v)
    (hF : ∀ v, f (Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 • v) =
      Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 • f v)
    (hK : ∀ v, f (Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) • v) =
      Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) • f v)
    (a : UqSlTwo q) (v : V) : f (a • v) = a • f v := by
  revert v
  refine Uq.induction_on (P := fun a => ∀ v, f (a • v) = a • f v) a (fun r v => ?_)
    (fun i => ?_) (fun i => ?_) (fun μ => ?_)
    (fun x y hx hy v => ?_) fun x y hx hy v => ?_
  · rw [algebraMap_smul, algebraMap_smul, map_smul]
  · rwa [Subsingleton.elim i 0]
  · rwa [Subsingleton.elim i 0]
  · obtain ⟨n, rfl⟩ : ∃ n : ℤ, μ = n • Finsupp.single 0 1 :=
      ⟨μ 0, Finsupp.ext fun i => by simp [Subsingleton.elim i 0]⟩
    induction n with
    | zero => intro v; rw [zero_smul, Uq.K_zero, one_smul, one_smul]
    | succ n ih =>
      intro v
      rw [add_smul, one_smul, ← Uq.K_mul_K, mul_smul, mul_smul, ih, hK]
    | pred n ih =>
      intro v
      have h := hK (Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo)
        ((-(n : ℤ) - 1) • Finsupp.single 0 1) • v)
      rw [← mul_smul, Uq.K_mul_K, sub_smul, one_smul, add_sub_cancel, ih] at h
      have h2 := congrArg
        (Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (-Finsupp.single 0 1) • ·) h
      rw [← mul_smul, ← mul_smul, Uq.K_neg_mul_K, one_smul, Uq.K_mul_K, neg_add_eq_sub] at h2
      rw [sub_smul, one_smul, h2]
  · rw [add_smul, add_smul, map_add, hx, hy]
  · rw [mul_smul, mul_smul, hx, hy]

end Generators

/-- A matrix that intertwines two matrices intertwines their actions on vectors. -/
theorem mulVec_comm {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m m k} {B : Matrix n n k}
    {f : Matrix n m k} (h : f * A = B * f) (v : m → k) :
    f.mulVec (A.mulVec v) = B.mulVec (f.mulVec v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]

/-- The linear map of a morphism of weight modules. -/
noncomputable def uqHom (hq : lam q ≠ 0) {X Y : WeightModuleB q} (f : X ⟶ Y) :
    uqModule hq X →ₗ[UqSlTwo q] uqModule hq Y :=
  let g : uqModule hq X →ₗ[k] uqModule hq Y :=
    (coordinates hq Y).symm.toLinearMap ∘ₗ f.1.mulVecLin ∘ₗ (coordinates hq X).toLinearMap
  { toFun := g
    map_add' := g.map_add
    map_smul' := map_smul_of_generators g
      (mulVec_comm (A := uqMatrix hq X _) (B := uqMatrix hq Y _)
        (by rw [uqMatrix_E, uqMatrix_E, hom_mul_E]))
      (mulVec_comm (A := uqMatrix hq X _) (B := uqMatrix hq Y _)
        (by rw [uqMatrix_F, uqMatrix_F, hom_mul_F]))
      (mulVec_comm (A := uqMatrix hq X _) (B := uqMatrix hq Y _)
        (by rw [uqMatrix_K, uqMatrix_K, hom_mul_K])) }

/-- The functor from weight modules in a weight basis to modules over `U_q(sl₂)`. -/
noncomputable def toUqModule (hq : lam q ≠ 0) :
    WeightModuleB q ⥤ ModuleCat.{u} (UqSlTwo q) where
  obj X := uqModule hq X
  map {X Y} f := ModuleCat.ofHom (X := uqModule hq X) (Y := uqModule hq Y) (uqHom hq f)
  map_id X := ModuleCat.hom_ext <| LinearMap.ext fun v => Matrix.one_mulVec (coordinates hq X v)
  map_comp {X _ _} f g := ModuleCat.hom_ext <| LinearMap.ext fun v =>
    (Matrix.mulVec_mulVec (coordinates hq X v) g.1 f.1).symm

/-- The basis of the coordinate vectors. -/
noncomputable def uqBasis (hq : lam q ≠ 0) (X : WeightModuleB q) :
    Module.Basis X.ι k (uqModule hq X) :=
  Module.Basis.ofEquivFun (coordinates hq X)

theorem eq_sum_uqBasis (hq : lam q ≠ 0) (X : WeightModuleB q) (v : uqModule hq X) :
    v = ∑ i, coordinates hq X v i • uqBasis hq X i := by
  conv_lhs => rw [← (uqBasis hq X).sum_equivFun v]
  rw [uqBasis, Module.Basis.equivFun_ofEquivFun]

theorem coordinates_uqBasis (hq : lam q ≠ 0) (X : WeightModuleB q) (j : X.ι) :
    coordinates hq X (uqBasis hq X j) = Pi.single j 1 := by
  rw [uqBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]

theorem smul_uqBasis (hq : lam q ≠ 0) (X : WeightModuleB q) (a : UqSlTwo q) (j : X.ι) :
    a • uqBasis hq X j = ∑ i, uqMatrix hq X a i j • uqBasis hq X i := by
  refine (eq_sum_uqBasis hq X _).trans (Finset.sum_congr rfl fun i _ => ?_)
  congr 1
  refine (congrFun (coordinates_smul hq X a (uqBasis hq X j)) i).trans ?_
  rw [coordinates_uqBasis, Matrix.mulVec_single_one, Matrix.col_apply]

theorem uqHom_uqBasis (hq : lam q ≠ 0) {X Y : WeightModuleB q} (f : X ⟶ Y) (j : X.ι) :
    uqHom hq f (uqBasis hq X j) = ∑ i, f.1 i j • uqBasis hq Y i := by
  refine (eq_sum_uqBasis hq Y _).trans (Finset.sum_congr rfl fun i _ => ?_)
  congr 1
  change f.1.mulVec (coordinates hq X (uqBasis hq X j)) i = _
  rw [coordinates_uqBasis, Matrix.mulVec_single_one, Matrix.col_apply]

section TypeOne

variable {V : Type u} [AddCommGroup V] [Module k V] [Module (UqSlTwo q) V]
  [IsScalarTower k (UqSlTwo q) V]

/-- A vector that `K` multiplies by `q ^ m` is a weight vector of weight `m`. -/
theorem mem_weightSpace_of_K_smul {m : ℤ} {v : V}
    (h : Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) • v =
      ((q ^ m : kˣ) : k) • v) :
    v ∈ weightSpace q (RootDatum.rootLattice CartanDatum.slTwo) V
      (CartanDatum.slTwo.weight fun _ => m) := by
  intro μ
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, μ = n • Finsupp.single 0 1 :=
    ⟨μ 0, Finsupp.ext fun i => by simp [Subsingleton.elim i 0]⟩
  have hw : CartanDatum.slTwo.weight (fun _ => m) (Finsupp.single 0 1) = m := by
    simp [CartanDatum.weight, show CartanDatum.slTwo.d 0 = 1 from Uq.slTwo_d 0]
  have hneg : Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (-Finsupp.single 0 1) • v =
      ((q ^ (-m) : kˣ) : k) • v := by
    conv_rhs => rw [← one_smul (UqSlTwo q) v, ← Uq.K_neg_mul_K (Finsupp.single 0 1), mul_smul,
      h, smul_comm, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_smul]
  rw [map_zsmul, hw, smul_eq_mul]
  induction n with
  | zero => rw [zero_smul, Uq.K_zero, one_smul, zero_mul, zpow_zero, Units.val_one, one_smul]
  | succ n ih =>
    rw [add_smul, one_smul, ← Uq.K_mul_K, mul_smul, h, smul_comm, ih, smul_smul, ← Units.val_mul,
      ← zpow_add]
    ring_nf
  | pred n ih =>
    rw [sub_smul, one_smul, sub_eq_add_neg, ← Uq.K_mul_K, mul_smul, hneg, smul_comm, ih, smul_smul,
      ← Units.val_mul, ← zpow_add]
    ring_nf

/-- A module with a basis of weight vectors is of type 1. -/
theorem isTypeOne_of_basis {ι : Type*} (b : Module.Basis ι k V) (m : ι → ℤ)
    (hb : ∀ j, Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) • b j =
      ((q ^ m j : kˣ) : k) • b j) :
    IsTypeOne q (RootDatum.rootLattice CartanDatum.slTwo) V := by
  refine top_unique (b.span_eq.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨j, rfl⟩
  refine ⟨_, fun i => ?_, mem_weightSpace_of_K_smul (hb j)⟩
  rw [show CartanDatum.slTwo.d i = 1 from Uq.slTwo_d i, Nat.cast_one]
  exact one_dvd _

end TypeOne

section Generic

variable (hq : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1)

include hq

/-- If `q` is not a root of unity then `q - q⁻¹` does not vanish. -/
theorem lam_ne_zero : lam q ≠ 0 := by
  rw [lam, Units.val_inv_eq_inv_val]
  exact KBinomial.sub_inv_ne_zero fun n hn => by
    simpa using hq n (by exact_mod_cast hn)

theorem eq_of_zpow_mul_eq {a b : ℤ} {c : k} (hc : c ≠ 0)
    (h : ((q ^ a : kˣ) : k) * c = ((q ^ b : kˣ) : k) * c) : a = b := by
  by_contra hab
  refine hq (a - b) (sub_ne_zero.2 hab) ?_
  rw [zpow_sub, Units.ext (mul_right_cancel₀ hc h), mul_inv_cancel]

/-- Every linear map over `U_q(sl₂)` comes from a morphism. -/
theorem exists_uqHom_eq (hl : lam q ≠ 0) {X Y : WeightModuleB q}
    (φ : uqModule hl X →ₗ[UqSlTwo q] uqModule hl Y) : ∃ f : X ⟶ Y, uqHom hl f = φ := by
  set f : Matrix Y.ι X.ι k := LinearMap.toMatrix' ((coordinates hl Y).toLinearMap ∘ₗ
    φ.restrictScalars k ∘ₗ (coordinates hl X).symm.toLinearMap) with hf
  have h1 (v : uqModule hl X) : coordinates hl Y (φ v) = f.mulVec (coordinates hl X v) := by
    rw [hf, LinearMap.toMatrix'_mulVec]
    simp
  have h2 (a : UqSlTwo q) : f * uqMatrix hl X a = uqMatrix hl Y a * f := by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h := congrArg (coordinates hl Y) (φ.map_smul a ((coordinates hl X).symm (Pi.single j 1)))
    rw [h1, coordinates_smul, coordinates_smul, h1, LinearEquiv.apply_symm_apply] at h
    exact h
  have hE := h2 (Uq.E k q _ 0)
  have hF := h2 (Uq.F k q _ 0)
  have hK := h2 (Uq.K k q _ (Finsupp.single 0 1))
  rw [uqMatrix_E, uqMatrix_E] at hE
  rw [uqMatrix_F, uqMatrix_F] at hF
  rw [uqMatrix_K, uqMatrix_K] at hK
  refine ⟨⟨f, hE, hF, fun i j hij => eq_of_zpow_mul_eq hq hij ?_⟩,
    LinearMap.ext fun v => (coordinates hl Y).injective (h1 v).symm⟩
  have h := congrFun (congrFun hK i) j
  rw [K, K, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  rw [← h, mul_comm]

variable {V : Type u} [AddCommGroup V] [Module k V] [Module (UqSlTwo q) V]
  [IsScalarTower k (UqSlTwo q) V]

/-- A basis of weight vectors of a module over `U_q(sl₂)` gives a weight module. -/
theorem exists_of_basis {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k V) (m : ι → ℤ)
    (hb : ∀ j, Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) • b j =
      ((q ^ m j : kˣ) : k) • b j) (hl : lam q ≠ 0) :
    ∃ X : WeightModuleB q, Nonempty (V ≃ₗ[UqSlTwo q] uqModule hl X) := by
  let ρ : UqSlTwo q →ₐ[k] Matrix ι ι k :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lsmul k k V)
  have hρ (a : UqSlTwo q) (v : V) : b.equivFun (a • v) = (ρ a).mulVec (b.equivFun v) :=
    (LinearMap.toMatrix_mulVec_repr b b (Algebra.lsmul k k V a) v).symm
  have hρb (a : UqSlTwo q) (i j : ι) : ρ a i j = b.repr (a • b j) i :=
    LinearMap.toMatrixAlgEquiv_apply b (Algebra.lsmul k k V a) i j
  have hK : ρ (Uq.K k q _ (Finsupp.single 0 1)) =
      Matrix.diagonal fun i => ((q ^ m i : kˣ) : k) := by
    ext i j
    rw [hρb, hb, map_smul, b.repr_self, Matrix.diagonal_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  have hK' : ρ (Uq.K k q _ (-Finsupp.single 0 1)) =
      Matrix.diagonal fun i => ((q ^ (-m i) : kˣ) : k) := by
    have h := congrArg ρ (Uq.K_neg_mul_K (k := k) (q := q)
      (R := RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1))
    rw [map_mul, map_one, hK] at h
    have h2 := congrArg (· * Matrix.diagonal fun i => ((q ^ (-m i) : kˣ) : k)) h
    rw [mul_assoc, Matrix.diagonal_mul_diagonal, one_mul] at h2
    simp only [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
      Matrix.diagonal_one, mul_one] at h2
    exact h2
  have hE : ρ (Uq.K k q _ (Finsupp.single 0 1)) * ρ (Uq.E k q _ 0) =
      ((q ^ (2 : ℤ) : kˣ) : k) • (ρ (Uq.E k q _ 0) * ρ (Uq.K k q _ (Finsupp.single 0 1))) := by
    have h := congrArg ρ (Uq.slTwo_K_mul_E (k := k) q (Finsupp.single 0 1))
    rw [Finsupp.single_eq_same, mul_one] at h
    rw [← map_mul, ← map_mul, ← map_smul]
    exact h
  have hF : ρ (Uq.K k q _ (Finsupp.single 0 1)) * ρ (Uq.F k q _ 0) =
      ((q ^ (-2 : ℤ) : kˣ) : k) • (ρ (Uq.F k q _ 0) * ρ (Uq.K k q _ (Finsupp.single 0 1))) := by
    have h := congrArg ρ (Uq.slTwo_K_mul_F (k := k) q (Finsupp.single 0 1))
    rw [Finsupp.single_eq_same, mul_one] at h
    rw [← map_mul, ← map_mul, ← map_smul]
    exact h
  have hEF : ρ (Uq.E k q _ 0) * ρ (Uq.F k q _ 0) - ρ (Uq.F k q _ 0) * ρ (Uq.E k q _ 0) =
      (lam q)⁻¹ • (ρ (Uq.K k q _ (Finsupp.single 0 1)) - ρ (Uq.K k q _ (-Finsupp.single 0 1))) := by
    have h := congrArg ρ (Uq.slTwo_E_mul_F_sub (k := k) q)
    rw [← map_mul, ← map_mul, ← map_sub, ← map_sub, ← map_smul]
    exact h
  have hEwt (i j : ι) (hij : ρ (Uq.E k q _ 0) i j ≠ 0) : m i = m j + 2 := by
    refine eq_of_zpow_mul_eq hq hij ?_
    have h := congrFun (congrFun hE i) j
    rw [hK, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul] at h
    rw [h, add_comm, zpow_add, Units.val_mul, mul_comm (ρ _ i j), mul_assoc]
  have hFwt (i j : ι) (hij : ρ (Uq.F k q _ 0) i j ≠ 0) : m i = m j - 2 := by
    refine eq_of_zpow_mul_eq hq hij ?_
    have h := congrFun (congrFun hF i) j
    rw [hK, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul] at h
    rw [h, sub_eq_neg_add, zpow_add, Units.val_mul, mul_comm (ρ _ i j), mul_assoc]
  let X : WeightModuleB q :=
    { ι := ι
      wt := m
      E := ρ (Uq.E k q _ 0)
      F := ρ (Uq.F k q _ 0)
      E_wt := hEwt
      F_wt := hFwt
      comm := by
        rw [hEF, hK, hK', Matrix.diagonal_sub, ← Matrix.diagonal_smul]
        congr 1
        funext i
        rw [Pi.smul_apply, ← sub_inv_mul_qInt, smul_eq_mul]
        exact inv_mul_cancel_left₀ hl _ }
  let e : V ≃ₗ[k] uqModule hl X := b.equivFun.trans (coordinates hl X).symm
  have he (a : UqSlTwo q) (ha : ρ a = uqMatrix hl X a) (v : V) : e (a • v) = a • e v := by
    refine (coordinates hl X).injective ?_
    rw [coordinates_smul, ← ha]
    exact hρ a v
  exact ⟨X, ⟨{ e with
    map_smul' := map_smul_of_generators e.toLinearMap (he _ (uqMatrix_E hl X).symm)
      (he _ (uqMatrix_F hl X).symm) (he _ (hK.trans (uqMatrix_K hl X).symm)) }⟩⟩

/-- A finite-dimensional module of type 1 comes from a weight module. -/
theorem exists_of_isTypeOne [Module.Finite k V]
    (hV : IsTypeOne q (RootDatum.rootLattice CartanDatum.slTwo) V) (hl : lam q ≠ 0) :
    ∃ X : WeightModuleB q, Nonempty (V ≃ₗ[UqSlTwo q] uqModule hl X) := by
  have key {κ : Type u} (b : Module.Basis κ k V) (hb : ∀ j, ∃ m : ℤ,
      Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) • b j =
        ((q ^ m : kˣ) : k) • b j) :
      ∃ X : WeightModuleB q, Nonempty (V ≃ₗ[UqSlTwo q] uqModule hl X) := by
    have := Module.Finite.finite_basis b
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
    choose m hm using hb
    refine exists_of_basis hq (b.reindex e) (m ∘ e.symm) (fun j => ?_) hl
    rw [b.reindex_apply]
    exact hm _
  refine key (Module.Basis.ofSpan (K := k) hV.ge) fun j => ?_
  obtain ⟨wt, -, h⟩ := Module.Basis.ofSpan_subset (K := k) hV.ge ⟨j, rfl⟩
  exact ⟨_, h (Finsupp.single 0 1)⟩

end Generic

/-- **Weight modules in a weight basis are the finite-dimensional modules of type 1.**  When `q` is
not a root of unity there is a functor from weight modules in a weight basis to modules over
`U_q(sl₂)` which is fully faithful, and whose values are, up to isomorphism, the finite-dimensional
modules of type 1.  It takes a weight module to a module with a basis on which `E` and `F` act by
its matrices and `K` by the powers `q ^ wt`, and a morphism to the linear map with its matrix. -/
theorem exists_functor_isTypeOne (hq : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1) :
    ∃ (G : WeightModuleB q ⥤ ModuleCat.{u} (Uq k q (RootDatum.rootLattice CartanDatum.slTwo)))
      (b : ∀ X, Module.Basis X.ι k (G.obj X)),
      (∀ X j, Uq.E k q (RootDatum.rootLattice CartanDatum.slTwo) 0 • b X j =
        ∑ i, X.E i j • b X i) ∧
      (∀ X j, Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 • b X j =
        ∑ i, X.F i j • b X i) ∧
      (∀ X j, Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) • b X j =
        ((q ^ X.wt j : kˣ) : k) • b X j) ∧
      (∀ {X Y} (f : X ⟶ Y) j, G.map f (b X j) = ∑ i, f.1 i j • b Y i) ∧
      G.Full ∧ G.Faithful ∧
      ∀ M, G.essImage M ↔
        Module.Finite k M ∧ IsTypeOne q (RootDatum.rootLattice CartanDatum.slTwo) M := by
  have hl := lam_ne_zero hq
  have hK (X : WeightModuleB q) (j : X.ι) :
      Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) • uqBasis hl X j =
        ((q ^ X.wt j : kˣ) : k) • uqBasis hl X j := by
    rw [smul_uqBasis, uqMatrix_K, Finset.sum_eq_single j]
    · rw [K_apply, if_pos rfl]
    · intro i _ hij
      rw [K_apply, if_neg hij, zero_smul]
    · exact fun h => absurd (Finset.mem_univ j) h
  refine ⟨toUqModule hl, uqBasis hl, fun X j => ?_, fun X j => ?_, hK, uqHom_uqBasis hl, ?_, ?_,
    fun M => ⟨?_, ?_⟩⟩
  · exact (smul_uqBasis hl X _ j).trans (by rw [uqMatrix_E]; rfl)
  · exact (smul_uqBasis hl X _ j).trans (by rw [uqMatrix_F]; rfl)
  · refine ⟨fun {X Y} φ => ?_⟩
    obtain ⟨f, hf⟩ := exists_uqHom_eq hq hl φ.hom
    exact ⟨f, ModuleCat.hom_ext hf⟩
  · exact ⟨fun {X Y} f g hfg => hom_ext (Matrix.ext_of_mulVec_single fun j =>
      congrArg (coordinates hl Y) (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hfg)
        ((coordinates hl X).symm (Pi.single j 1))))⟩
  · rintro ⟨X, ⟨e⟩⟩
    let e' : uqModule hl X ≃ₗ[k] M := e.toLinearEquiv.restrictScalars k
    exact ⟨Module.Finite.of_basis ((uqBasis hl X).map e'),
      isTypeOne_of_basis ((uqBasis hl X).map e') X.wt fun j =>
        (e.toLinearEquiv.map_smul _ _).symm.trans
          ((congrArg e' (hK X j)).trans (e'.map_smul _ _))⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨X, ⟨e⟩⟩ := exists_of_isTypeOne hq h2 hl
    exact ⟨X, ⟨e.symm.toModuleIso⟩⟩

end QuantumSl2.WeightModuleB
