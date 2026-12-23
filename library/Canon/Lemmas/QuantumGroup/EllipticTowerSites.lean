/-
The operators of the elliptic braid group on the tensor powers of a module times another one.
-/
import Canon.Lemmas.QuantumGroup.EllipticLegOperators
import Canon.Lemmas.BraidGroup.PuncturedTorus.Generators
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Braidings and loops on `V^{⊗ n} ⊗ M`

A *tower* is a family of modules `P n` with isomorphisms `e n : P (n + 1) ≃ P n ⊗ V`, such as the
tensor powers of `V` bracketed to the left. For an algebra `D` acting on `M`, an endomorphism of
`V ⊗ V` acts on two neighbouring factors of `P (m + 1) ⊗ M` (`braidSite`) and an element of
`End V ⊗ D` on the last factor and `M` (`loopSite`).

The Yang–Baxter equation of `c = τ R`, the reflection equations of `A`, `B` and their cross
relation give the relations `PuncturedTorusBraid.GenRel` of these operators (`genRel`); a
subspace that all of them keep, such as the invariants, carries the relations as well
(`genRel_restrict`).
-/

open TensorProduct

namespace EllipticTower

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
  {P : ℕ → Type*} [∀ n, AddCommGroup (P n)] [∀ n, Module k (P n)]
  (e : ∀ n, P (n + 1) ≃ₗ[k] P n ⊗[k] V)
  {D : Type*} [Ring D] [Algebra k D] {M : Type*} [AddCommGroup M] [Module k M]
  (ρ : D →ₐ[k] Module.End k M)

/-- `id ⊗ X` on `(V ⊗ V) ⊗ V`. -/
noncomputable def shiftPair (X : Module.End k (V ⊗[k] V)) :
    Module.End k ((V ⊗[k] V) ⊗[k] V) :=
  ((TensorProduct.assoc k V V V).symm.conjAlgEquiv k) (LinearMap.lTensor V X)

/-- An endomorphism of `P n` acting on `P (n + 1)`, by the identity on the last factor. -/
noncomputable def raise (n : ℕ) : Module.End k (P n) →ₐ[k] Module.End k (P (n + 1)) :=
  ((e n).symm.conjAlgEquiv k).toAlgHom.comp (Module.End.rTensorAlgHom k (P n) V)

/-- `P (n + 2) ≃ P n ⊗ (V ⊗ V)`. -/
noncomputable def split₂ (n : ℕ) : P (n + 2) ≃ₗ[k] P n ⊗[k] (V ⊗[k] V) :=
  e (n + 1) ≪≫ₗ LinearEquiv.rTensor V (e n) ≪≫ₗ TensorProduct.assoc k (P n) V V

/-- `P (n + 3) ≃ P n ⊗ ((V ⊗ V) ⊗ V)`. -/
noncomputable def split₃ (n : ℕ) : P (n + 3) ≃ₗ[k] P n ⊗[k] ((V ⊗[k] V) ⊗[k] V) :=
  e (n + 2) ≪≫ₗ LinearEquiv.rTensor V (split₂ e n) ≪≫ₗ TensorProduct.assoc k (P n) (V ⊗[k] V) V

/-- An endomorphism of `V ⊗ V` on the last two factors of `P (n + 2)`. -/
noncomputable def lastPair (n : ℕ) :
    Module.End k (V ⊗[k] V) →ₐ[k] Module.End k (P (n + 2)) :=
  ((split₂ e n).symm.conjAlgEquiv k).toAlgHom.comp
    (Module.End.lTensorAlgHom k (V ⊗[k] V) (P n))

/-- An endomorphism of `(V ⊗ V) ⊗ V` on the last three factors of `P (n + 3)`. -/
noncomputable def lastTriple (n : ℕ) :
    Module.End k ((V ⊗[k] V) ⊗[k] V) →ₐ[k] Module.End k (P (n + 3)) :=
  ((split₃ e n).symm.conjAlgEquiv k).toAlgHom.comp
    (Module.End.lTensorAlgHom k ((V ⊗[k] V) ⊗[k] V) (P n))

/-- An endomorphism of `V ⊗ V` on the factors `i` and `i + 1` of `P (m + 1)`, counted from `0`. -/
noncomputable def braidSite :
    (m : ℕ) → Fin m → Module.End k (V ⊗[k] V) →ₐ[k] Module.End k (P (m + 1))
  | 0, i => i.elim0
  | m + 1, i => Fin.lastCases (lastPair e m) (fun j => (raise e (m + 1)).comp (braidSite m j)) i

/-- The action of an element of `End V ⊗ D` on `V ⊗ M`. -/
noncomputable def legAction : Module.End k V ⊗[k] D →ₐ[k] Module.End k (V ⊗[k] M) :=
  Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V)) ρ)

/-- An element of `End V ⊗ D` on the last factor of `P (n + 1) ⊗ M` and on `M`. -/
noncomputable def loopSite (n : ℕ) :
    Module.End k V ⊗[k] D →ₐ[k] Module.End k (P (n + 1) ⊗[k] M) :=
  ((LinearEquiv.rTensor M (e n) ≪≫ₗ TensorProduct.assoc k (P n) V M).symm.conjAlgEquiv
    k).toAlgHom.comp ((Module.End.lTensorAlgHom k (V ⊗[k] M) (P n)).comp (legAction ρ))

/-- An element of `End (V ⊗ V) ⊗ D` on the last two factors of `P (n + 2) ⊗ M` and on `M`. -/
noncomputable def pairLoopSite (n : ℕ) :
    Module.End k (V ⊗[k] V) ⊗[k] D →ₐ[k] Module.End k (P (n + 2) ⊗[k] M) :=
  Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map (lastPair e n) ρ)

/-- `Module.End.rTensorAlgHom` is `LinearMap.rTensor`. -/
theorem rTensorAlgHom_eq {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (f : Module.End k A) : Module.End.rTensorAlgHom k A B f = LinearMap.rTensor B f := rfl

/-- `Module.End.lTensorAlgHom` is `LinearMap.lTensor`. -/
theorem lTensorAlgHom_eq {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (f : Module.End k A) : Module.End.lTensorAlgHom k A B f = LinearMap.lTensor B f := rfl

/-- The last site is the last pair. -/
theorem braidSite_last (m : ℕ) : braidSite e (m + 1) (Fin.last m) = lastPair e m := by
  simp [braidSite]

/-- A lower site is a site of the lower factors. -/
theorem braidSite_castSucc (m : ℕ) (j : Fin m) :
    braidSite e (m + 1) j.castSucc = (raise e (m + 1)).comp (braidSite e m j) := by
  simp [braidSite]

/-- The pair below the last one inside the last three factors. -/
theorem raise_lastPair (n : ℕ) (X : Module.End k (V ⊗[k] V)) :
    raise e (n + 2) (lastPair e n X) = lastTriple e n (LinearMap.rTensor V X) := by
  refine LinearMap.ext fun t => ?_
  obtain ⟨t, rfl⟩ := (e (n + 2)).symm.surjective t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p v =>
    obtain ⟨p, rfl⟩ := (split₂ e n).symm.surjective p
    induction p using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp [raise, lastPair, lastTriple, split₃, rTensorAlgHom_eq, lTensorAlgHom_eq, LinearEquiv.conjAlgEquiv_apply_apply,
        LinearEquiv.trans_apply]
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The last pair inside the last three factors. -/
theorem lastPair_succ (n : ℕ) (X : Module.End k (V ⊗[k] V)) :
    lastPair e (n + 1) X = lastTriple e n (shiftPair X) := by
  refine LinearMap.ext fun t => ?_
  obtain ⟨t, rfl⟩ := (split₂ e (n + 1)).symm.surjective t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p u =>
    obtain ⟨p, rfl⟩ := (e n).symm.surjective p
    induction p using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul v w =>
        simp [lastPair, lastTriple, split₂, split₃, shiftPair, lTensorAlgHom_eq, LinearEquiv.conjAlgEquiv_apply_apply,
          LinearEquiv.trans_apply]
        induction X (v ⊗ₜ[k] w) using TensorProduct.induction_on with
        | zero => simp
        | tmul v' w' => simp
        | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
      | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The last pair commutes with an endomorphism of the factors below it. -/
theorem commute_lastPair_raise (n : ℕ) (f : Module.End k (P n)) (X : Module.End k (V ⊗[k] V)) :
    Commute (lastPair e n X) (raise e (n + 1) (raise e n f)) := by
  have h : raise e (n + 1) (raise e n f) =
      ((split₂ e n).symm.conjAlgEquiv k) (LinearMap.rTensor (V ⊗[k] V) f) := by
    refine LinearMap.ext fun t => ?_
    obtain ⟨t, rfl⟩ := (split₂ e n).symm.surjective t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a u =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul v w =>
        simp [raise, split₂, rTensorAlgHom_eq, LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.trans_apply]
      | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [h]
  have hc : Commute (LinearMap.lTensor (P n) X) (LinearMap.rTensor (V ⊗[k] V) f) :=
    TensorProduct.ext' fun _ _ => rfl
  exact hc.map ((split₂ e n).symm.conjAlgEquiv k).toAlgHom

/-- Far sites commute. -/
theorem commute_braidSite : ∀ {m : ℕ} {i j : Fin m}, (i : ℕ) + 2 ≤ j →
    ∀ X Y : Module.End k (V ⊗[k] V), Commute (braidSite e m i X) (braidSite e m j Y)
  | 0, i, _, _, _, _ => i.elim0
  | m + 1, i, j, hij, X, Y => by
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2
      (show i ≠ Fin.last m from fun h => by subst h; simp at hij; omega)
    rw [braidSite_castSucc]
    induction j using Fin.lastCases with
    | last =>
      rw [braidSite_last]
      cases m with
      | zero => exact i.elim0
      | succ m =>
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2
          (show i ≠ Fin.last m from fun h => by subst h; simp at hij)
        rw [AlgHom.comp_apply, braidSite_castSucc, AlgHom.comp_apply]
        exact (commute_lastPair_raise e (m + 1) _ Y).symm
    | cast j =>
      rw [braidSite_castSucc]
      exact (commute_braidSite (by simpa using hij) X Y).map (raise e (m + 1))

/-- Neighbouring sites satisfy the braid relation of a solution of the Yang–Baxter equation. -/
theorem braid_braidSite (X : Module.End k (V ⊗[k] V))
    (hX : LinearMap.rTensor V X * shiftPair X * LinearMap.rTensor V X =
      shiftPair X * LinearMap.rTensor V X * shiftPair X) :
    ∀ {m : ℕ} {i j : Fin m}, (j : ℕ) = i + 1 →
      braidSite e m i X * braidSite e m j X * braidSite e m i X =
        braidSite e m j X * braidSite e m i X * braidSite e m j X
  | 0, i, _, _ => i.elim0
  | m + 1, i, j, hij => by
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2
      (show i ≠ Fin.last m from fun h => by subst h; simp at hij; omega)
    simp only [braidSite_castSucc, AlgHom.comp_apply]
    induction j using Fin.lastCases with
    | last =>
      rw [braidSite_last]
      cases m with
      | zero => exact i.elim0
      | succ m =>
        obtain rfl : i = Fin.last m := Fin.ext (by simp at hij ⊢; omega)
        rw [braidSite_last, raise_lastPair, lastPair_succ, ← map_mul, ← map_mul, hX, map_mul,
          map_mul]
    | cast j =>
      rw [braidSite_castSucc, AlgHom.comp_apply, ← map_mul, ← map_mul,
        braid_braidSite X hX (by simpa using hij), map_mul, map_mul]

/-- Without `D`-part, an element acts through the last pair alone. -/
theorem pairLoopSite_tmul_one (n : ℕ) (X : Module.End k (V ⊗[k] V)) :
    pairLoopSite e ρ n (X ⊗ₜ[k] 1) = LinearMap.rTensor M (lastPair e n X) := by
  refine TensorProduct.ext' fun p u => ?_
  simp [pairLoopSite, Module.endTensorEndAlgHom_apply]

/-- The second leg of the last pair is the last factor. -/
theorem pairLoopSite_secondLeg (n : ℕ) (a : Module.End k V ⊗[k] D) :
    pairLoopSite e ρ n (EllipticLeg.secondLeg k V D a) = loopSite e ρ (n + 1) a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul f d =>
    refine TensorProduct.ext' fun p u => ?_
    obtain ⟨p, rfl⟩ := (e (n + 1)).symm.surjective p
    induction p using TensorProduct.induction_on with
    | zero => simp
    | tmul p v =>
      obtain ⟨p, rfl⟩ := (e n).symm.surjective p
      induction p using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp [pairLoopSite, loopSite, legAction, lastPair, split₂, EllipticLeg.secondLeg,
          lTensorAlgHom_eq,
          Module.endTensorEndAlgHom_apply, LinearEquiv.conjAlgEquiv_apply_apply,
          LinearEquiv.trans_apply]
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- An endomorphism of the lower factors commutes with the loop at the last factor. -/
theorem commute_raise_loopSite (n : ℕ) (f : Module.End k (P n)) (a : Module.End k V ⊗[k] D) :
    Commute (LinearMap.rTensor M (raise e n f)) (loopSite e ρ n a) := by
  let E : P (n + 1) ⊗[k] M ≃ₗ[k] P n ⊗[k] (V ⊗[k] M) :=
    LinearEquiv.rTensor M (e n) ≪≫ₗ TensorProduct.assoc k (P n) V M
  have h : LinearMap.rTensor M (raise e n f) =
      (E.symm.conjAlgEquiv k) (LinearMap.rTensor (V ⊗[k] M) f) := by
    refine TensorProduct.ext' fun p u => ?_
    obtain ⟨p, rfl⟩ := (e n).symm.surjective p
    induction p using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => simp [raise, E, rTensorAlgHom_eq, LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.trans_apply]
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
  rw [h]
  have hc : Commute (LinearMap.rTensor (V ⊗[k] M) f) (LinearMap.lTensor (P n) (legAction ρ a)) :=
    TensorProduct.ext' fun _ _ => rfl
  exact hc.map (E.symm.conjAlgEquiv k).toAlgHom

/-- The braiding at the sites `i`, `i + 1` of `P (m + 1) ⊗ M`, as a unit. -/
noncomputable def braidUnit (c : (Module.End k (V ⊗[k] V))ˣ) (m : ℕ) (i : Fin m) :
    (Module.End k (P (m + 1) ⊗[k] M))ˣ :=
  Units.map (((Module.End.rTensorAlgHom k (P (m + 1)) M).comp (braidSite e m i) :
    Module.End k (V ⊗[k] V) →ₐ[k] Module.End k (P (m + 1) ⊗[k] M)) :
      Module.End k (V ⊗[k] V) →* Module.End k (P (m + 1) ⊗[k] M)) c

/-- A loop at the last factor of `P (m + 1) ⊗ M`, as a unit. -/
noncomputable def loopUnit (A : (Module.End k V ⊗[k] D)ˣ) (m : ℕ) :
    (Module.End k (P (m + 1) ⊗[k] M))ˣ :=
  Units.map (loopSite e ρ m : Module.End k V ⊗[k] D →* Module.End k (P (m + 1) ⊗[k] M)) A

/-- **The punctured torus relations on `P (m + 1) ⊗ M`**, from the Yang–Baxter equation of
`c = τ R`, the reflection equations of `A` and `B` and their cross relation. -/
theorem genRel (c : (Module.End k (V ⊗[k] V))ˣ) (R R' : Module.End k (V ⊗[k] V))
    (hc : (c : Module.End k (V ⊗[k] V)) = (TensorProduct.comm k V V).toLinearMap * R)
    (hR : R * R' = 1)
    (hYB : LinearMap.rTensor V c.val * shiftPair c.val * LinearMap.rTensor V c.val =
      shiftPair c.val * LinearMap.rTensor V c.val * shiftPair c.val)
    (A B : (Module.End k V ⊗[k] D)ˣ)
    (hA : ((TensorProduct.comm k V V).toLinearMap * R *
        (TensorProduct.comm k V V).toLinearMap) ⊗ₜ[k] (1 : D) *
          EllipticLeg.firstLeg k V D A.val * R ⊗ₜ[k] 1 * EllipticLeg.secondLeg k V D A.val =
      EllipticLeg.secondLeg k V D A.val * ((TensorProduct.comm k V V).toLinearMap * R *
        (TensorProduct.comm k V V).toLinearMap) ⊗ₜ[k] 1 *
          EllipticLeg.firstLeg k V D A.val * R ⊗ₜ[k] 1)
    (hB : ((TensorProduct.comm k V V).toLinearMap * R *
        (TensorProduct.comm k V V).toLinearMap) ⊗ₜ[k] (1 : D) *
          EllipticLeg.firstLeg k V D B.val * R ⊗ₜ[k] 1 * EllipticLeg.secondLeg k V D B.val =
      EllipticLeg.secondLeg k V D B.val * ((TensorProduct.comm k V V).toLinearMap * R *
        (TensorProduct.comm k V V).toLinearMap) ⊗ₜ[k] 1 *
          EllipticLeg.firstLeg k V D B.val * R ⊗ₜ[k] 1)
    (hAB : ((TensorProduct.comm k V V).toLinearMap * R *
        (TensorProduct.comm k V V).toLinearMap) ⊗ₜ[k] (1 : D) *
          EllipticLeg.firstLeg k V D B.val * R ⊗ₜ[k] 1 * EllipticLeg.secondLeg k V D A.val =
      EllipticLeg.secondLeg k V D A.val * ((TensorProduct.comm k V V).toLinearMap * R *
        (TensorProduct.comm k V V).toLinearMap) ⊗ₜ[k] 1 * EllipticLeg.firstLeg k V D B.val *
          ((TensorProduct.comm k V V).toLinearMap * R' *
            (TensorProduct.comm k V V).toLinearMap) ⊗ₜ[k] 1)
    (m : ℕ) :
    PuncturedTorusBraid.GenRel (braidUnit e c m (M := M)) (loopUnit e ρ A m)
      (loopUnit e ρ B m) := by
  have hτ := EllipticLeg.flip_mul_flip (k := k) (V := V)
  have hcinv : ((c⁻¹ : (Module.End k (V ⊗[k] V))ˣ) : Module.End k (V ⊗[k] V)) =
      R' * (TensorProduct.comm k V V).toLinearMap := by
    refine c.inv_eq_of_mul_eq_one_right ?_
    rw [hc, mul_assoc, ← mul_assoc R, hR, one_mul, hτ]
  have hsite : ∀ (n : ℕ) (X : Module.End k (V ⊗[k] V)),
      Module.End.rTensorAlgHom k (P (n + 2)) M (braidSite e (n + 1) (Fin.last n) X) =
        pairLoopSite e ρ n (X ⊗ₜ[k] 1) := fun n X => by
    rw [braidSite_last, pairLoopSite_tmul_one]
    rfl
  have hcomm : ∀ (a : Module.End k V ⊗[k] D) (i : Fin m), (i : ℕ) + 1 < m →
      Commute (Module.End.rTensorAlgHom k (P (m + 1)) M (braidSite e m i c.val))
        (loopSite e ρ m a) := fun a i hi => by
    cases m with
    | zero => exact i.elim0
    | succ m =>
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2
        (show i ≠ Fin.last m from fun h => by subst h; simp at hi)
      rw [braidSite_castSucc]
      exact commute_raise_loopSite e ρ (m + 1) _ a
  refine ⟨⟨fun i j hij => ?_, fun i j hij => ?_⟩, fun i hi => Units.ext (hcomm A i hi),
    fun i hi => Units.ext (hcomm B i hi), fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · exact Units.ext (((commute_braidSite e hij c.val c.val).map
      (Module.End.rTensorAlgHom k (P (m + 1)) M)).eq)
  · refine Units.ext ?_
    simpa [braidUnit] using congrArg (Module.End.rTensorAlgHom k (P (m + 1)) M)
      (braid_braidSite e c.val hYB hij.symm)
  all_goals
    cases m with
    | zero => exact i.elim0
    | succ m => ?_
    obtain rfl : i = Fin.last m := Fin.ext (by simp at hi ⊢; omega)
    refine Units.ext ?_
    simp only [braidUnit, loopUnit, Units.val_mul, ← map_inv, Units.coe_map, MonoidHom.coe_coe,
      AlgHom.comp_apply, hsite, hcinv, hc, ← pairLoopSite_secondLeg]
  · exact EllipticLeg.map_reflection _ R A.val hA
  · exact EllipticLeg.map_reflection _ R B.val hB
  · exact EllipticLeg.map_cross _ R R' A.val B.val hAB

/-- The relations pass to a subspace kept by all the operators. -/
theorem genRel_restrict {N : Type*} [AddCommGroup N] [Module k N] {m : ℕ}
    {c : Fin m → (Module.End k N)ˣ} {x y : (Module.End k N)ˣ}
    (h : PuncturedTorusBraid.GenRel c x y) (W : Submodule k N)
    (hc : ∀ i, c i ∈ EllipticLeg.unitsStabilizer W) (hx : x ∈ EllipticLeg.unitsStabilizer W)
    (hy : y ∈ EllipticLeg.unitsStabilizer W) :
    PuncturedTorusBraid.GenRel
      (fun i => EllipticLeg.unitsRestrict W ⟨c i, hc i⟩)
      (EllipticLeg.unitsRestrict W ⟨x, hx⟩) (EllipticLeg.unitsRestrict W ⟨y, hy⟩) := by
  refine ⟨⟨fun i j hij => ?_, fun i j hij => ?_⟩, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_⟩
  all_goals simp only [commute_iff_eq, ← map_inv, ← map_mul]
  all_goals refine congrArg (EllipticLeg.unitsRestrict W) (Subtype.ext ?_)
  · exact h.braid.comm i j hij
  · exact h.braid.braid i j hij
  · exact (h.comm_x i hi).eq
  · exact (h.comm_y i hi).eq
  · exact h.refl_x i hi
  · exact h.refl_y i hi
  · exact h.cross i hi

end EllipticTower
