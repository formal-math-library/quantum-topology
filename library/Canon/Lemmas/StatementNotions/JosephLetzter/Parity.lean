/-
The grading of the quantum group of the weight lattice by the weights modulo two.
-/
import Canon.Lemmas.QuantumGroup.AdjointAction
import Canon.Lemmas.QuantumGroup.CartanDatum
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Mathlib.Data.ZMod.Basic

/-!
# The parity of the elements of a quantum group

The quantum group of the weight lattice `Λ` is graded by `Λ / 2Λ`: the degree of `K_μ` is the class
of `μ`, that of `E_i` the class of `α_i` and that of `F_i` is zero. The adjoint action preserves
this grading (`StatementNotions.parityProj_adjoint`).
-/

universe u

open QuantumGroup AddMonoidAlgebra
open QuantumGroup.LatticeDatum (weightLattice)

noncomputable section

namespace StatementNotions

variable {I : Type} (C : CartanDatum I) (k : Type u) [Field k] (t : kˣ)

/-- The class of a weight modulo two. -/
def parity (I : Type) : (I → ℤ) →+ (I → ZMod 2) :=
  (Int.castAddHom (ZMod 2)).compLeft I

/-- A weight and its negative have the same class. -/
theorem parity_neg (μ : I → ℤ) : parity I (-μ) = parity I μ := by
  rw [map_neg]
  exact funext fun i => ZMod.neg_eq_self_mod_two _

/-- Every class is the class of a weight. -/
theorem exists_parity_eq (w : I → ZMod 2) : ∃ μ, parity I μ = w :=
  ⟨fun i => (w i).cast, funext fun i => by simp [parity]⟩

/-- The algebra map that records the parity of the generators. -/
def parityHom : Uq k t (weightLattice C) →ₐ[k]
    AddMonoidAlgebra (Uq k t (weightLattice C)) (I → ZMod 2) :=
  Uq.lift (fun i => single (parity I ((weightLattice C).root i)) (Uq.E k t _ i))
    (fun i => single 0 (Uq.F k t _ i))
    (fun μ => single (parity I μ) (Uq.K k t _ μ))
    (by rw [map_zero, Uq.K_zero, one_def])
    (fun μ ν => by rw [single_mul_single, ← map_add, Uq.K_mul_K])
    (fun μ i => by
      rw [single_mul_single, single_mul_single, smul_single, add_comm, Uq.K_mul_E])
    (fun μ i => by
      rw [single_mul_single, single_mul_single, smul_single, add_comm, Uq.K_mul_F])
    (fun i => by
      rw [single_mul_single, single_mul_single, parity_neg, add_zero, zero_add, ← single_sub,
        ← single_sub, smul_single, Uq.E_mul_F_sub])
    (fun i j hij => by rw [single_mul_single, single_mul_single, add_comm, Uq.E_mul_F_comm hij])
    (fun i j hij => by rw [qSerre_single, Uq.qSerre_E hij, single_zero])
    (fun i j hij => by rw [qSerre_single, Uq.qSerre_F hij, single_zero])

/-- The parity map on the generator `E i`. -/
@[simp]
theorem parityHom_E (i : I) : parityHom C k t (Uq.E k t _ i) =
    single (parity I ((weightLattice C).root i)) (Uq.E k t _ i) :=
  Uq.lift_E ..

/-- The parity map on the generator `F i`. -/
@[simp]
theorem parityHom_F (i : I) : parityHom C k t (Uq.F k t _ i) = single 0 (Uq.F k t _ i) :=
  Uq.lift_F ..

/-- The parity map on the generator `K μ`. -/
@[simp]
theorem parityHom_K (μ : I → ℤ) :
    parityHom C k t (Uq.K k t _ μ) = single (parity I μ) (Uq.K k t _ μ) :=
  Uq.lift_K ..

/-- Forgetting the parities gives back the element. -/
theorem sum_coeff_parityHom (x : Uq k t (weightLattice C)) :
    ((parityHom C k t x).coeff.sum fun _ y => y) = x := by
  have h : (mapDomainAlgHom k (Uq k t (weightLattice C)) (0 : (I → ZMod 2) →+ (I → ZMod 2))).comp
      (parityHom C k t) = singleZeroAlgHom :=
    Uq.hom_ext (fun i => by simp [mapDomainAlgHom_apply, mapDomain_single])
      (fun i => by simp [mapDomainAlgHom_apply, mapDomain_single])
      fun μ => by simp [mapDomainAlgHom_apply, mapDomain_single]
  have h1 := congrArg (fun f : AddMonoidAlgebra _ (I → ZMod 2) => f.coeff 0)
    (DFunLike.congr_fun h x)
  simp only [AlgHom.comp_apply, mapDomainAlgHom_apply, mapDomain, singleZeroAlgHom] at h1
  refine Eq.trans ?_ (h1.trans (by simp))
  simp [Finsupp.mapDomain, Finsupp.sum_apply]

/-- The component of parity `w`. -/
def parityProj (w : I → ZMod 2) : Uq k t (weightLattice C) →ₗ[k] Uq k t (weightLattice C) where
  toFun x := (parityHom C k t x).coeff w
  map_add' x y := by rw [map_add, coeff_add, Finsupp.add_apply]
  map_smul' c x := by rw [map_smul, coeff_smul, Finsupp.smul_apply, RingHom.id_apply]

variable {C k t}

/-- The components of a homogeneous element. -/
theorem parityProj_of_eq_single [DecidableEq (I → ZMod 2)] {a : Uq k t (weightLattice C)}
    {v : I → ZMod 2} (ha : parityHom C k t a = single v a) (w : I → ZMod 2) :
    parityProj C k t w a = if v = w then a else 0 := by
  change (parityHom C k t a).coeff w = _
  rw [ha, coeff_single, Finsupp.single_apply]

/-- The components of an element all of whose non-zero components have one parity. -/
theorem eq_parityProj_of_forall {x : Uq k t (weightLattice C)} {v : I → ZMod 2}
    (h : ∀ w, w ≠ v → parityProj C k t w x = 0) : parityProj C k t v x = x := by
  conv_rhs => rw [← sum_coeff_parityHom C k t x]
  rw [Finsupp.sum_of_support_subset (s := {v}) _ (fun w hw => ?_) _ fun _ _ => rfl,
    Finset.sum_singleton]
  · rfl
  · by_contra hv
    exact (Finsupp.mem_support_iff.mp hw) (h w fun e => hv (Finset.mem_singleton.mpr e))

/-- Homogeneous elements on the left shift the parity. -/
theorem parityProj_mul_left {a : Uq k t (weightLattice C)} {v : I → ZMod 2}
    (ha : parityHom C k t a = single v a) (w : I → ZMod 2) (x : Uq k t (weightLattice C)) :
    parityProj C k t w (a * x) = a * parityProj C k t (w - v) x := by
  change (parityHom C k t (a * x)).coeff w = _
  rw [map_mul, ha]
  exact coeff_single_mul_eq_mul_coeff _ fun _ _ => eq_sub_iff_add_eq'.symm

/-- Homogeneous elements on the right shift the parity. -/
theorem parityProj_mul_right {a : Uq k t (weightLattice C)} {v : I → ZMod 2}
    (ha : parityHom C k t a = single v a) (w : I → ZMod 2) (x : Uq k t (weightLattice C)) :
    parityProj C k t w (x * a) = parityProj C k t (w - v) x * a := by
  change (parityHom C k t (x * a)).coeff w = _
  rw [map_mul, ha]
  exact coeff_mul_single_eq_coeff_mul _ fun _ _ => eq_sub_iff_add_eq.symm

/-- **The adjoint action preserves the parity.** -/
theorem parityProj_adjoint (w : I → ZMod 2) (a x : Uq k t (weightLattice C)) :
    parityProj C k t w (Hopf.adjoint k a x) = Hopf.adjoint k a (parityProj C k t w x) := by
  have hK (μ : I → ℤ) : parityHom C k t (Uq.K k t _ (-μ)) = single (parity I μ) (Uq.K k t _ (-μ)) :=
    parity_neg μ ▸ parityHom_K C k t (-μ)
  have h2 (w v : I → ZMod 2) : w - v - v = w := by
    rw [sub_sub, (funext fun i => CharTwo.add_self_eq_zero (v i) : v + v = 0), sub_zero]
  induction a using Uq.induction_on generalizing x with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [map_smul, LinearMap.smul_apply, Hopf.adjoint_one_left]
  | E i =>
    rw [Uq.adjoint_E, Uq.adjoint_E, parityProj_mul_right (hK _), map_sub,
      parityProj_mul_left (parityHom_E C k t i), parityProj_mul_right (parityHom_E C k t i), h2]
  | F i =>
    rw [Uq.adjoint_F, Uq.adjoint_F, map_sub, parityProj_mul_left (parityHom_F C k t i), sub_zero,
      ← mul_assoc, parityProj_mul_right (parityHom_F C k t i), sub_zero,
      parityProj_mul_right (parityHom_K C k t _), parityProj_mul_left (hK _), h2, mul_assoc]
  | K μ =>
    rw [Uq.adjoint_K, Uq.adjoint_K, parityProj_mul_right (hK _),
      parityProj_mul_left (parityHom_K C k t _), h2]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | mul a b ha hb => rw [Hopf.adjoint_mul_left, Hopf.adjoint_mul_left, ha, hb]

end StatementNotions
