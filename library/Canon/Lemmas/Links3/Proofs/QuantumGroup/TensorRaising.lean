import Canon.Lemmas.QuantumGroup.LusztigRep.Fraction
import Canon.Lemmas.QuantumGroup.TensorAction
import Canon.Lemmas.QuantumGroup.TorusTensor
import Mathlib.LinearAlgebra.PiTensorProduct.Generators

/-!
# The action of `E_i` on a tensor product of two modules

Let `D` be the determinant of the Cartan matrix. Some proofs use the operator
`QuantumGroup.tensorActE`, the action of `E_i` on the tensor product of two modules over the quantum
group over a field `k` at `q = s ^ D`. It is the action of `E_i` in the official tensor product
`Hopf.tensorRep` of the two representations, through the coproduct of the quantum group.

The official operator `QuantumGroup.IntegrableModule.piTensorE` is the action of `E_i` on a tensor
product of integrable highest weight modules over `ℚ(q)`. With two factors it is the operator of the
proofs, once the scalars are extended from `ℚ(q)` to `k` and the factors are exchanged: the
coproduct of the proofs is `E_i ⊗ K_i + 1 ⊗ E_i`, and the one of `piTensorE` is
`E_i ⊗ 1 + K_i ⊗ E_i`.

## Main results

* `Published3.Links.QuantumGroup.tensorActE_eq_tensorRep`: the comparison for any two modules.
* `Published3.Links.QuantumGroup.exists_tensorActE_eq`: the comparison for highest weight modules.
-/

noncomputable section

open QuantumGroup
open scoped TensorProduct

namespace Published3.Links.QuantumGroup

section Coproduct

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {s : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]

/-- **The operator of the proofs is the action of `E_i`** on the tensor product of any two
representations of the quantum group. -/
theorem tensorActE_eq_tensorRep (i : I) :
    tensorActE C s V W i =
      Hopf.tensorRep (A := Uq k (s ^ C.index) (RootDatum.rootLattice C)) (Algebra.lsmul k k V)
        (Algebra.lsmul k k W) (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i) :=
  (tensorRep_E C s V W i).symm

end Coproduct

section Pair

variable (R : Type*) [CommSemiring R] (M : Fin 2 → Type*) [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)]

/-- The tensor product of a family of two modules is the tensor product of the second and the first
one. -/
theorem exists_pairEquiv :
    ∃ e : (⨂[R] i, M i) ≃ₗ[R] M 1 ⊗[R] M 0,
      ∀ x : ∀ i, M i, e (PiTensorProduct.tprod R x) = x 1 ⊗ₜ x 0 := by
  have : Subsingleton ({0}ᶜ : Set (Fin 2)) := ⟨fun a b => Subtype.ext (by
    have ha := a.2
    have hb := b.2
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ha hb
    omega)⟩
  refine ⟨(PiTensorProduct.equivPiTensorComplSingletonTensor R M 0).trans
    (TensorProduct.congr (PiTensorProduct.subsingletonEquiv (⟨1, by simp⟩ : ({0}ᶜ : Set (Fin 2))))
      (LinearEquiv.refl R _)), fun x => ?_⟩
  refine (congrArg (TensorProduct.congr _ _)
    (PiTensorProduct.equivPiTensorComplSingletonTensor_tprod R M 0 x)).trans ?_
  refine (TensorProduct.congr_tmul ..).trans ?_
  exact congrArg (· ⊗ₜ[R] x 0) (PiTensorProduct.subsingletonEquiv_apply_tprod ..)

end Pair

section Lift

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  {K₀ K : Type*} [Field K₀] [Field K] [Algebra K₀ K] {q₀ : K₀ˣ} {q : Kˣ}
  {T : Type*} [Ring T] [Algebra K₀ T] [Algebra K T] [IsScalarTower K₀ K T]

/-- An algebra map from the quantum group over a field `K₀` at `q₀` to an algebra over a larger
field `K` extends to the quantum group over `K` at the image of `q₀`. -/
def extendScalars (hq : (q : K) = algebraMap K₀ K q₀) (φ : Uq K₀ q₀ R →ₐ[K₀] T) :
    Uq K q R →ₐ[K] T :=
  Uq.lift (fun i => φ (Uq.E K₀ q₀ R i)) (fun i => φ (Uq.F K₀ q₀ R i))
    (fun μ => φ (Uq.K K₀ q₀ R μ))
    (by rw [Uq.K_zero, map_one])
    (fun μ ν => by rw [← map_mul, Uq.K_mul_K])
    (fun μ i => by
      rw [← map_mul, Uq.K_mul_E, map_smul, map_mul, ← algebraMap_smul K,
        RestrictedUq.algebraMap_val_zpow q₀ hq])
    (fun μ i => by
      rw [← map_mul, Uq.K_mul_F, map_smul, map_mul, ← algebraMap_smul K,
        RestrictedUq.algebraMap_val_zpow q₀ hq])
    (fun i => by
      have h1 := RestrictedUq.algebraMap_val_zpow q₀ hq (C.d i)
      have h2 := RestrictedUq.algebraMap_val_zpow q₀ hq (-(C.d i : ℤ))
      simp only [zpow_natCast, zpow_neg] at h1 h2
      rw [← map_mul, ← map_mul, ← map_sub, Uq.E_mul_F_sub, map_smul, map_sub,
        ← algebraMap_smul K, map_inv₀, map_sub, h1, h2])
    (fun i j hij => by rw [← map_mul, Uq.E_mul_F_comm hij, map_mul])
    (fun i j hij => by
      rw [← RestrictedUq.qSerre_eq_of_tower q₀ hq, ← map_qSerre, Uq.qSerre_E hij, map_zero])
    (fun i j hij => by
      rw [← RestrictedUq.qSerre_eq_of_tower q₀ hq, ← map_qSerre, Uq.qSerre_F hij, map_zero])

variable {V : Type*} [AddCommGroup V] [Module K₀ V]

/-- The representation of the quantum group over a field `K` on `K ⊗ V`, for a representation `V` of
the quantum group over a subfield `K₀`. -/
def extendRep (hq : (q : K) = algebraMap K₀ K q₀) (ρ : Uq K₀ q₀ R →ₐ[K₀] Module.End K₀ V) :
    Uq K q R →ₐ[K] Module.End K (K ⊗[K₀] V) :=
  extendScalars (T := Module.End K (K ⊗[K₀] V)) R hq ((Module.End.baseChangeHom K₀ K V).comp ρ)

/-- `E_i` acts on `K ⊗ V` by the extension of scalars of its action on `V`. -/
theorem extendRep_E (hq : (q : K) = algebraMap K₀ K q₀) (ρ : Uq K₀ q₀ R →ₐ[K₀] Module.End K₀ V)
    (i : I) : extendRep R hq ρ (Uq.E K q R i) = (ρ (Uq.E K₀ q₀ R i)).baseChange K :=
  Uq.lift_E ..

/-- `K_μ` acts on `K ⊗ V` by the extension of scalars of its action on `V`. -/
theorem extendRep_K (hq : (q : K) = algebraMap K₀ K q₀) (ρ : Uq K₀ q₀ R →ₐ[K₀] Module.End K₀ V)
    (μ : Λ) : extendRep R hq ρ (Uq.K K q R μ) = (ρ (Uq.K K₀ q₀ R μ)).baseChange K :=
  Uq.lift_K ..

end Lift

section Compare

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {P : Type*} [AddCommGroup P]
  (W : WeightLattice C P) {k : Type*} [Field k] [Algebra (RatFunc ℚ) k] {s : kˣ}
  (hs : ((s ^ C.index : kˣ) : k) = algebraMap (RatFunc ℚ) k RatFunc.X)

/-- The integrable highest weight module `V(lam)` with scalars extended from `ℚ(q)` to a field `k`
in which `q = s ^ D`, where `D` is the determinant of the Cartan matrix. -/
@[nolint unusedArguments]
def ExtendedModule (_ : ((s ^ C.index : kˣ) : k) = algebraMap (RatFunc ℚ) k RatFunc.X) (lam : P)
    (hlam : W.IsDominant lam) : Type _ :=
  k ⊗[RatFunc ℚ] IntegrableModule W lam hlam

variable (lam : P) (hlam : W.IsDominant lam)

instance : AddCommGroup (ExtendedModule W hs lam hlam) :=
  inferInstanceAs (AddCommGroup (k ⊗[RatFunc ℚ] IntegrableModule W lam hlam))

instance : Module k (ExtendedModule W hs lam hlam) :=
  inferInstanceAs (Module k (k ⊗[RatFunc ℚ] IntegrableModule W lam hlam))

/-- The action of the quantum group over `k` on `k ⊗ V(lam)`: the generators act by the extensions
of scalars of their actions on `V(lam)`. -/
def extendedRep : Uq k (s ^ C.index) (RootDatum.rootLattice C) →ₐ[k]
    Module.End k (ExtendedModule W hs lam hlam) :=
  extendRep (RootDatum.rootLattice C) (q₀ := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) hs
    (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W lam hlam))

instance : Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) (ExtendedModule W hs lam hlam) :=
  Module.compHom _ (extendedRep W hs lam hlam).toRingHom

instance : IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C))
    (ExtendedModule W hs lam hlam) :=
  IntegrableModule.isScalarTower_compHom (extendedRep W hs lam hlam)

/-- The space `k ⊗ V(lam)` of the module `ExtendedModule W hs lam hlam`. -/
def ofTensor : k ⊗[RatFunc ℚ] IntegrableModule W lam hlam ≃ₗ[k] ExtendedModule W hs lam hlam :=
  LinearEquiv.refl k _

/-- `E_i` acts on `k ⊗ V(lam)` by its action on `V(lam)`. -/
theorem uqE_smul_ofTensor (i : I) (a : k) (x : IntegrableModule W lam hlam) :
    Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i • ofTensor W hs lam hlam (a ⊗ₜ x) =
      ofTensor W hs lam hlam (a ⊗ₜ (Uq.E (RatFunc ℚ)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i • x)) := by
  refine (LinearMap.congr_fun (extendRep_E (RootDatum.rootLattice C) hs _ i) _).trans ?_
  refine (LinearMap.baseChange_tmul ..).trans (congrArg (a ⊗ₜ[RatFunc ℚ] ·) ?_)
  exact (LinearMap.congr_fun
    (IntegrableModule.RootForm.lsmul_E C (IntegrableModule.labels W lam) i) x).trans
      (LinearMap.congr_fun (IntegrableModule.lsmul_uq_E W lam hlam i) x).symm

/-- `K_i` acts on `k ⊗ V(lam)` by its action on `V(lam)`. -/
theorem uqK_smul_ofTensor (i : I) (a : k) (x : IntegrableModule W lam hlam) :
    Uq.K k (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1) •
        ofTensor W hs lam hlam (a ⊗ₜ x) =
      ofTensor W hs lam hlam (a ⊗ₜ (Uq.K (RatFunc ℚ)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
          (W.torusDatum.root i) • x)) := by
  refine (LinearMap.congr_fun (extendRep_K (RootDatum.rootLattice C) hs _ _) _).trans ?_
  refine (LinearMap.baseChange_tmul ..).trans (congrArg (a ⊗ₜ[RatFunc ℚ] ·) ?_)
  exact (LinearMap.congr_fun
    (IntegrableModule.RootForm.lsmul_K_root C (IntegrableModule.labels W lam) i) x).trans
      (LinearMap.congr_fun (IntegrableModule.lsmul_uq_K_root W lam hlam i) x).symm

variable (lam : Fin 2 → P) (hlam : ∀ m, W.IsDominant (lam m))

/-- **The two actions of `E_i` on a tensor product of two modules agree**: let `k` be a field over
`ℚ(q)` in which `q = s ^ D`. The operator of the proofs on the tensor product of `k ⊗ V(λ₁)` and
`k ⊗ V(λ₀)` is the extension of scalars of the official operator on `V(λ₀) ⊗ V(λ₁)`. -/
theorem exists_tensorActE_eq :
    ∃ e : k ⊗[RatFunc ℚ] (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) ≃ₗ[k]
        ExtendedModule W hs (lam 1) (hlam 1) ⊗[k] ExtendedModule W hs (lam 0) (hlam 0),
      (∀ (a : k) (x : ∀ m, IntegrableModule W (lam m) (hlam m)),
        e (a ⊗ₜ PiTensorProduct.tprod (RatFunc ℚ) x) =
          ofTensor W hs (lam 1) (hlam 1) (a ⊗ₜ x 1) ⊗ₜ ofTensor W hs (lam 0) (hlam 0) (1 ⊗ₜ x 0)) ∧
      ∀ i x, tensorActE C s _ _ i (e x) =
        e ((IntegrableModule.piTensorE W lam hlam i).baseChange k x) := by
  obtain ⟨e₀, he₀⟩ := exists_pairEquiv (RatFunc ℚ) fun m => IntegrableModule W (lam m) (hlam m)
  let e : k ⊗[RatFunc ℚ] (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) ≃ₗ[k]
      ExtendedModule W hs (lam 1) (hlam 1) ⊗[k] ExtendedModule W hs (lam 0) (hlam 0) :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl k k) e₀).trans
      (TensorProduct.AlgebraTensorModule.distribBaseChange (RatFunc ℚ) k
        (IntegrableModule W (lam 1) (hlam 1)) (IntegrableModule W (lam 0) (hlam 0)))
  have he (a : k) (x : ∀ m, IntegrableModule W (lam m) (hlam m)) :
      e (a ⊗ₜ PiTensorProduct.tprod (RatFunc ℚ) x) =
        ofTensor W hs (lam 1) (hlam 1) (a ⊗ₜ x 1) ⊗ₜ
          ofTensor W hs (lam 0) (hlam 0) (1 ⊗ₜ x 0) := by
    refine (congrArg (fun y => TensorProduct.AlgebraTensorModule.distribBaseChange (RatFunc ℚ) k
        (IntegrableModule W (lam 1) (hlam 1)) (IntegrableModule W (lam 0) (hlam 0)) (a ⊗ₜ y))
          (he₀ x)).trans ?_
    rfl
  refine ⟨e, he, fun i x => ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | smul_tprod r x =>
  rw [← TensorProduct.smul_tmul]
  have hE : IntegrableModule.piTensorE W lam hlam i (PiTensorProduct.tprod (RatFunc ℚ) x) =
      PiTensorProduct.tprod (RatFunc ℚ) (fun m => (if m = 0 then Uq.E (RatFunc ℚ)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i else 1) • x m) +
      PiTensorProduct.tprod (RatFunc ℚ) (fun m => (if m = 0 then Uq.K (RatFunc ℚ)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum (W.torusDatum.root i)
          else Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            W.torusDatum i) • x m) := by
    rw [IntegrableModule.piTensorE_eq_sum_lsmul, LinearMap.sum_apply, Fin.sum_univ_two,
      PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
    congr 2
    funext m
    fin_cases m <;> rfl
  rw [LinearMap.baseChange_tmul, hE, TensorProduct.tmul_add, map_add, he, he, he, tensorActE_tmul,
    uqE_smul_ofTensor, uqK_smul_ofTensor, uqE_smul_ofTensor]
  simp only [if_true, one_smul, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
  exact add_comm _ _

end Compare

end Published3.Links.QuantumGroup
