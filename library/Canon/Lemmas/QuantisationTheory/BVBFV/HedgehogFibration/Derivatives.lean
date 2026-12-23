/-
Partial derivatives of functions on superdomains.
-/
import Canon.Lemmas.ComplementaryLemmas.ExteriorContraction
import Canon.Lemmas.OblomkovRozansky.ExteriorDerivation
import Canon.Lemmas.Supergeometry.DomainPoints
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Partial derivatives on superdomains

The functions on an open set of `ℝ^{p|q}` have partial derivatives in the even and in the odd
coordinates.  The former are derivations, the latter odd derivations, acting from the left.

## Main definitions

* `QuantisationTheory.BVBFV.evenDeriv i`, `QuantisationTheory.BVBFV.oddDeriv j`: the derivatives.
-/

open TensorProduct TopologicalSpace Supermanifold
open CliffordAlgebra (contractLeft involute)
open scoped Manifold ContDiff

noncomputable section

namespace QuantisationTheory.BVBFV

variable {p q : ℕ} {V V' : Opens (EuclideanSpace ℝ (Fin p))}

variable (q) in
/-- The smooth functions as functions on a superdomain. -/
def smoothHom : smoothFunctions V →ₐ[ℝ] domainAlgebra p q V :=
  ofSmooth q

variable (V) in
/-- The elements of the exterior algebra as functions on a superdomain. -/
def grassmannHom : ExteriorAlgebra ℝ (Fin q → ℝ) →ₐ[ℝ] domainAlgebra p q V :=
  ofGrassmann V

/-- Every function on a superdomain is a sum of products of a smooth function and an element of the
exterior algebra. -/
theorem domain_induction {P : domainAlgebra p q V → Prop}
    (h : ∀ f w, P (smoothHom q f * grassmannHom V w)) (hadd : ∀ a b, P a → P b → P (a + b))
    (a : domainAlgebra p q V) : P a := by
  obtain ⟨t, rfl⟩ := (tensorEquiv q V).surjective a
  induction t with
  | zero => exact (map_zero (tensorEquiv q V)).symm ▸ (zero_mul (grassmannHom V 0)) ▸
      (map_zero (smoothHom q)) ▸ h 0 0
  | tmul f w => exact tensorEquiv_tmul f w ▸ h f w
  | add s t hs ht => exact map_add (tensorEquiv q V) s t ▸ hadd _ _ hs ht

theorem mul_mul_mul_domain (f g : smoothFunctions V) (v w : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    smoothHom q f * grassmannHom V v * (smoothHom q g * grassmannHom V w) =
      smoothHom q (f * g) * grassmannHom V (v * w) := by
  have h : smoothHom q g * grassmannHom V v = grassmannHom V v * smoothHom q g :=
    commute_ofSmooth_ofGrassmann g v
  rw [map_mul, map_mul, mul_assoc, ← mul_assoc _ (smoothHom q g), ← h, mul_assoc, mul_assoc]

/-- The operator on the functions that is given by operators on the smooth functions and on the
exterior algebra. -/
def tensorOperator (D : smoothFunctions V →ₗ[ℝ] smoothFunctions V)
    (d : ExteriorAlgebra ℝ (Fin q → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin q → ℝ)) :
    domainAlgebra p q V →ₗ[ℝ] domainAlgebra p q V :=
  (tensorEquiv q V).toLinearMap ∘ₗ TensorProduct.map D d ∘ₗ (tensorEquiv q V).symm.toLinearMap

theorem tensorOperator_mul (D : smoothFunctions V →ₗ[ℝ] smoothFunctions V)
    (d : ExteriorAlgebra ℝ (Fin q → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin q → ℝ)) (f w) :
    tensorOperator D d (smoothHom q f * grassmannHom V w) =
      smoothHom q (D f) * grassmannHom V (d w) := by
  have h (f w) : smoothHom q f * grassmannHom V w = tensorEquiv q V (f ⊗ₜ w) :=
    (tensorEquiv_tmul f w).symm
  rw [h, h]
  exact congrArg (fun t => tensorEquiv q V (TensorProduct.map D d t))
    ((tensorEquiv q V).symm_apply_apply _)

/-- The derivative in an even coordinate. -/
def evenDeriv (i : Fin p) : domainAlgebra p q V →ₗ[ℝ] domainAlgebra p q V :=
  tensorOperator (partialDeriv i) .id

/-- The derivative from the left in an odd coordinate. -/
def oddDeriv (j : Fin q) : domainAlgebra p q V →ₗ[ℝ] domainAlgebra p q V :=
  tensorOperator .id (contractLeft (LinearMap.proj j))

theorem evenDeriv_apply (i : Fin p) (f : smoothFunctions V) (w : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    evenDeriv i (smoothHom q f * grassmannHom V w) =
      smoothHom q (partialDeriv i f) * grassmannHom V w :=
  tensorOperator_mul _ _ f w

theorem oddDeriv_apply (j : Fin q) (f : smoothFunctions V) (w : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    oddDeriv j (smoothHom q f * grassmannHom V w) =
      smoothHom q f * grassmannHom V (contractLeft (LinearMap.proj j) w) :=
  tensorOperator_mul _ _ f w

theorem parity_mul (f : smoothFunctions V) (w : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    (domainAlgebra p q V).parity (smoothHom q f * grassmannHom V w) =
      smoothHom q f * grassmannHom V (involute w) := by
  rw [map_mul]
  congr 1
  exact Subtype.ext (funext fun x => AlgHom.commutes _ _)

theorem parity_smoothHom (f : smoothFunctions V) :
    (domainAlgebra p q V).parity (smoothHom q f) = smoothHom q f := by
  have h := parity_mul (q := q) f 1
  rwa [map_one, map_one, map_one, mul_one] at h

theorem evenDeriv_mul (i : Fin p) (a b : domainAlgebra p q V) :
    evenDeriv i (a * b) = evenDeriv i a * b + a * evenDeriv i b := by
  induction a using domain_induction with
  | hadd a a' ha ha' =>
    rw [add_mul, map_add, ha, ha', map_add]
    noncomm_ring
  | h f v =>
    induction b using domain_induction with
    | hadd b b' hb hb' =>
      rw [mul_add, map_add, hb, hb', map_add]
      noncomm_ring
    | h g w =>
      rw [mul_mul_mul_domain, evenDeriv_apply, evenDeriv_apply, evenDeriv_apply,
        mul_mul_mul_domain, mul_mul_mul_domain, partialDeriv_mul, map_add, add_mul]

theorem oddDeriv_mul (j : Fin q) (a b : domainAlgebra p q V) :
    oddDeriv j (a * b) = oddDeriv j a * b + (domainAlgebra p q V).parity a * oddDeriv j b := by
  induction a using domain_induction with
  | hadd a a' ha ha' =>
    rw [add_mul, map_add, ha, ha', map_add, map_add]
    noncomm_ring
  | h f v =>
    induction b using domain_induction with
    | hadd b b' hb hb' =>
      rw [mul_add, map_add, hb, hb', map_add]
      noncomm_ring
    | h g w =>
      rw [mul_mul_mul_domain, parity_mul, oddDeriv_apply, oddDeriv_apply, oddDeriv_apply,
        mul_mul_mul_domain, mul_mul_mul_domain,
        OblomkovRozansky.ExteriorDerivation.contractLeft_mul, map_add, mul_add]

theorem parity_evenDeriv (i : Fin p) (a : domainAlgebra p q V) :
    (domainAlgebra p q V).parity (evenDeriv i a) =
      evenDeriv i ((domainAlgebra p q V).parity a) := by
  induction a using domain_induction with
  | hadd a a' ha ha' => simp only [map_add, ha, ha']
  | h f v => rw [parity_mul, evenDeriv_apply, evenDeriv_apply, parity_mul]

theorem parity_oddDeriv (j : Fin q) (a : domainAlgebra p q V) :
    (domainAlgebra p q V).parity (oddDeriv j a) = -oddDeriv j ((domainAlgebra p q V).parity a) := by
  induction a using domain_induction with
  | hadd a a' ha ha' => simp only [map_add, ha, ha', neg_add]
  | h f v =>
    rw [parity_mul, oddDeriv_apply, oddDeriv_apply, parity_mul, ComplementaryLemmas.contractLeft_involute,
      map_neg, mul_neg, neg_neg]

/-! ### Derivatives commute -/

theorem partialDeriv_comm (i j : Fin p) (f : smoothFunctions V) :
    partialDeriv i (partialDeriv j f) = partialDeriv j (partialDeriv i f) := by
  refine Subtype.ext (funext fun x => ?_)
  have hd : DifferentiableAt ℝ (fderiv ℝ (extendByZero f.1)) x.1 :=
    ((contDiffAt_extendByZero f x).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h (k l : Fin p) : (partialDeriv k (partialDeriv l f)).1 x =
      fderiv ℝ (fderiv ℝ (extendByZero f.1)) x.1 (EuclideanSpace.single k 1)
        (EuclideanSpace.single l 1) := by
    have e := extendByZero_eventuallyEq
      (fun y => fderiv ℝ (extendByZero f.1) y (EuclideanSpace.single l 1)) x
    change fderiv ℝ (extendByZero (partialDeriv l f).1) x _ = _
    refine (congrArg (fun L : _ →L[ℝ] ℝ => L _) e.fderiv_eq).trans ?_
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]
  exact (contDiffAt_extendByZero f x).isSymmSndFDerivAt
    (by simpa using (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞)) _ _

theorem evenDeriv_comm (i j : Fin p) (a : domainAlgebra p q V) :
    evenDeriv i (evenDeriv j a) = evenDeriv j (evenDeriv i a) := by
  induction a using domain_induction with
  | hadd a a' ha ha' => simp only [map_add, ha, ha']
  | h f v =>
    rw [evenDeriv_apply, evenDeriv_apply, evenDeriv_apply, evenDeriv_apply, partialDeriv_comm]

theorem evenDeriv_oddDeriv (i : Fin p) (j : Fin q) (a : domainAlgebra p q V) :
    evenDeriv i (oddDeriv j a) = oddDeriv j (evenDeriv i a) := by
  induction a using domain_induction with
  | hadd a a' ha ha' => simp only [map_add, ha, ha']
  | h f v => rw [oddDeriv_apply, evenDeriv_apply, evenDeriv_apply, oddDeriv_apply]

theorem oddDeriv_comm (i j : Fin q) (a : domainAlgebra p q V) :
    oddDeriv i (oddDeriv j a) = -oddDeriv j (oddDeriv i a) := by
  induction a using domain_induction with
  | hadd a a' ha ha' => simp only [map_add, ha, ha', neg_add]
  | h f v =>
    rw [oddDeriv_apply, oddDeriv_apply, oddDeriv_apply, oddDeriv_apply,
      CliffordAlgebra.contractLeft_comm, map_neg, mul_neg]

/-! ### Restriction -/

/-- The restriction of a smooth function. -/
def restrictSmooth (h : V ≤ V') (f : smoothFunctions V') : smoothFunctions V :=
  ⟨fun x => f.1 (Opens.inclusion h x), f.2.comp (contMDiff_inclusion h)⟩

theorem partialDeriv_restrict (h : V ≤ V') (i : Fin p) (f : smoothFunctions V') :
    partialDeriv i (restrictSmooth h f) = restrictSmooth h (partialDeriv i f) := by
  refine Subtype.ext (funext fun x => ?_)
  change fderiv ℝ (extendByZero (restrictSmooth h f).1) x _ = fderiv ℝ (extendByZero f.1) x _
  refine congrArg (fun L : _ →L[ℝ] ℝ => L _) (Filter.EventuallyEq.fderiv_eq ?_)
  filter_upwards [V.2.mem_nhds x.2] with y hy
  exact (extendByZero_apply (restrictSmooth h f).1 ⟨y, hy⟩).trans
    (extendByZero_apply f.1 ⟨y, h hy⟩).symm

theorem restrict_mul (h : V ≤ V') (f : smoothFunctions V') (w : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    domainRestrict h (smoothHom q f * grassmannHom V' w) =
      smoothHom q (restrictSmooth h f) * grassmannHom V w :=
  rfl

theorem evenDeriv_restrict (h : V ≤ V') (i : Fin p) (a : domainAlgebra p q V') :
    evenDeriv i (domainRestrict h a) = domainRestrict h (evenDeriv i a) := by
  induction a using domain_induction with
  | hadd a a' ha ha' => simp only [map_add, ha, ha']
  | h f v =>
    rw [restrict_mul, evenDeriv_apply, evenDeriv_apply, restrict_mul, partialDeriv_restrict]

theorem oddDeriv_restrict (h : V ≤ V') (j : Fin q) (a : domainAlgebra p q V') :
    oddDeriv j (domainRestrict h a) = domainRestrict h (oddDeriv j a) := by
  induction a using domain_induction with
  | hadd a a' ha ha' => simp only [map_add, ha, ha']
  | h f v => rw [restrict_mul, oddDeriv_apply, oddDeriv_apply, restrict_mul]

/-! ### Values on the coordinates -/

theorem evenDeriv_smoothHom (i : Fin p) (f : smoothFunctions V) :
    evenDeriv i (smoothHom q f) = smoothHom q (partialDeriv i f) := by
  have h := evenDeriv_apply (q := q) i f 1
  rwa [map_one, mul_one, mul_one] at h

theorem evenDeriv_grassmannHom (i : Fin p) (w : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    evenDeriv i (grassmannHom V w) = 0 := by
  have h := evenDeriv_apply (V := V) i 1 w
  rwa [map_one, one_mul, partialDeriv_one, map_zero, zero_mul] at h

theorem oddDeriv_smoothHom (j : Fin q) (f : smoothFunctions V) :
    oddDeriv j (smoothHom q f) = 0 := by
  have h := oddDeriv_apply j f 1
  rwa [map_one, mul_one, CliffordAlgebra.contractLeft_one, map_zero, mul_zero] at h

theorem oddDeriv_grassmannHom (j : Fin q) (w : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    oddDeriv j (grassmannHom V w) = grassmannHom V (contractLeft (LinearMap.proj j) w) := by
  have h := oddDeriv_apply (V := V) j 1 w
  rwa [map_one, one_mul, one_mul] at h

end QuantisationTheory.BVBFV
