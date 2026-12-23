/-
The Laurent polynomial model of the noncommutative torus at a real parameter inside the rotation
algebra.
-/
import Canon.Lemmas.NoncommutativeTorus.Laurent
import Canon.RingTheory.NoncommutativeTorus.Basic

/-!
# The Laurent algebra at a real parameter inside the rotation algebra

For real `θ` the parameter `t = exp (π i θ)` lies on the unit circle, and Rieffel's operators
`RotationAlgebra.regularUnitary θ p q` on `ℓ²(ℤ × ℤ)` multiply by the rule of the vectors `e p q` of
the Laurent algebra `NoncommutativeTorus.LaurentAlgebra θ`.  This file constructs the
representation of the Laurent algebra that sends `e p q` to Rieffel's operator of `(p, q)`, and
proves that it is injective and that the closure of its image is the rotation algebra
`regularRotationAlgebra θ`: the Laurent algebra is the dense subalgebra of Laurent polynomials in `A_θ`.

## Main results

* `NoncommutativeTorus.LaurentAlgebra.regularUnitary_mul`: Rieffel's rule for the operators.
* `NoncommutativeTorus.LaurentAlgebra.regularRep`: the representation on `ℓ²(ℤ × ℤ)`.
* `NoncommutativeTorus.LaurentAlgebra.regularRep_injective`: it is injective.
* `NoncommutativeTorus.LaurentAlgebra.closure_range_regularRep`: the closure of its image is the
  rotation algebra.
-/

open scoped lp
open RotationAlgebra

namespace NoncommutativeTorus

namespace LaurentAlgebra

/-- For real `θ` the parameter is the point `exp (i π θ)` of the unit circle. -/
theorem coe_circle_exp (θ : ℝ) : ((Circle.exp (Real.pi * θ) : Circle) : ℂ) = parameter θ := by
  rw [Circle.coe_exp, parameter]
  push_cast
  ring_nf

/-- The value of a twisted shift operator on a square summable function. -/
theorem phaseShift_apply (a : ℤ × ℤ) (w : ℤ × ℤ → Circle) (f : ℓ²(ℤ × ℤ, ℂ)) (x : ℤ × ℤ) :
    phaseShift a w f x = w x * f (x - a) :=
  rfl

/-- The product of two twisted shift operators is a twisted shift operator. -/
theorem phaseShift_mul (a b : ℤ × ℤ) (w w' : ℤ × ℤ → Circle) :
    phaseShift a w * phaseShift b w' = phaseShift (a + b) fun x => w x * w' (x - a) := by
  ext f x
  simp [phaseShift, sub_sub, mul_assoc]

/-- A scalar of the unit circle times a twisted shift operator multiplies the weight. -/
theorem smul_phaseShift (c : Circle) (a : ℤ × ℤ) (w : ℤ × ℤ → Circle) :
    (c : ℂ) • phaseShift a w = phaseShift a fun x => c * w x := by
  ext f x
  simp [phaseShift, mul_assoc]

/-- Rieffel's operators on `ℓ²(ℤ × ℤ)` multiply by Rieffel's rule. -/
theorem regularUnitary_mul (θ : ℝ) (a b : ℤ × ℤ) :
    regularUnitary θ a.1 a.2 * regularUnitary θ b.1 b.2 =
      ((parameterUnit θ ^ Skein.detForm a b : ℂˣ) : ℂ) • regularUnitary θ (a + b).1 (a + b).2 := by
  rw [coe_parameterUnit_zpow, ← coe_circle_exp, ← Circle.coe_zpow, regularUnitary, regularUnitary, regularUnitary,
    phaseShift_mul, smul_phaseShift]
  congr 1
  funext x
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Skein.detForm_apply]
  rw [← zpow_add, ← zpow_add]
  congr 1
  ring

/-- Rieffel's operator of `(0, 0)` is the identity. -/
theorem regularUnitary_zero (θ : ℝ) : regularUnitary θ 0 0 = 1 := by
  ext f x
  simp [regularUnitary, phaseShift_apply, show ((0 : ℤ), (0 : ℤ)) = 0 from rfl]

/-- The regular representation of the Laurent algebra at a real `θ` on `ℓ²(ℤ × ℤ)`: the algebra
map that sends `e p q` to Rieffel's operator of `(p, q)`. -/
noncomputable def regularRep (θ : ℝ) :
    LaurentAlgebra θ →ₐ[ℂ] (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) :=
  (Skein.QuantumTorus.lift (fun a : ℤ × ℤ => regularUnitary θ a.1 a.2) (regularUnitary_mul θ)
    (regularUnitary_zero θ)).comp (equivQuantumTorus θ).toAlgHom

/-- The regular representation sends `e p q` to Rieffel's operator of `(p, q)`. -/
theorem regularRep_e (θ : ℝ) (p q : ℤ) : regularRep θ (e θ p q) = regularUnitary θ p q := by
  rw [regularRep, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, equivQuantumTorus_e,
    Skein.QuantumTorus.lift_e]

/-- Rieffel's operator of `a` sends the basis vector of `ℓ²(ℤ × ℤ)` at the origin to the basis
vector at `a`. -/
theorem regularUnitary_single (θ : ℝ) (a x : ℤ × ℤ) :
    regularUnitary θ a.1 a.2 (lp.single 2 (0 : ℤ × ℤ) (1 : ℂ)) x = if x = a then 1 else 0 := by
  rw [regularUnitary, phaseShift_apply, lp.single_apply]
  by_cases h : x = a
  · subst h
    simp [mul_comm]
  · have h' : ¬ x - a = 0 := fun h0 => h (sub_eq_zero.mp h0)
    simp [h, h']

/-- The values of an operator on `ℓ²(ℤ × ℤ)` at the basis vector at the origin, as a linear map
to the functions on `ℤ × ℤ`. -/
noncomputable def originCoeff :
    (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) →ₗ[ℂ] (ℤ × ℤ → ℂ) where
  toFun T := fun x => T (lp.single 2 (0 : ℤ × ℤ) (1 : ℂ)) x
  map_add' S T := by
    funext x
    simp
  map_smul' c T := by
    funext x
    simp

/-- The coordinates of `e p q` in the basis of the vectors `e p q`. -/
theorem basis_repr_e (θ : ℂ) (a : ℤ × ℤ) :
    (basis θ).repr (e θ a.1 a.2) = Finsupp.single a 1 := by
  rw [← basis_apply, Module.Basis.repr_self]

/-- The regular representation of the Laurent algebra at a real `θ` is injective: the image of
an element, applied to the basis vector at the origin, has the coordinates of the element in the
basis `e p q` as its values. -/
theorem regularRep_injective (θ : ℝ) : Function.Injective (regularRep θ) := by
  have h : originCoeff ∘ₗ (regularRep θ).toLinearMap =
      Finsupp.lcoeFun ∘ₗ ((basis θ).repr : LaurentAlgebra θ →ₗ[ℂ] (ℤ × ℤ →₀ ℂ)) := by
    apply (basis θ).ext
    intro a
    funext x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, basis_apply,
      regularRep_e, LinearEquiv.coe_coe, basis_repr_e, originCoeff, LinearMap.coe_mk,
      AddHom.coe_mk, regularUnitary_single, Finsupp.lcoeFun_apply, Finsupp.single_apply]
    simp only [eq_comm]
  have hinj : Function.Injective (originCoeff ∘ₗ (regularRep θ).toLinearMap) := by
    rw [h]
    exact DFunLike.coe_injective.comp (basis θ).repr.injective
  exact fun x y hxy => hinj (congrArg originCoeff hxy)

/-- The adjoint of Rieffel's operator of `(p, q)` is Rieffel's operator of `(-p, -q)`. -/
theorem regularUnitary_star (θ : ℝ) (p q : ℤ) : star (regularUnitary θ p q) = regularUnitary θ (-p) (-q) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← (Equiv.subRight ((p, q) : ℤ × ℤ)).tsum_eq]
  congr 1
  funext x
  have hx : x - (p, q) - (-p, -q) = x := by ext <;> simp
  have he : -(-p * (x - (p, q)).2 - -q * (x - (p, q)).1) = p * x.2 - q * x.1 := by
    simp only [Prod.snd_sub, Prod.fst_sub]; ring
  simp only [regularUnitary, phaseShift_apply, Equiv.subRight_apply, RCLike.inner_apply, map_mul, hx]
  rw [← Circle.coe_inv_eq_conj, ← zpow_neg, he]
  ring

/-- The regular representation takes its values in the star subalgebra generated by Rieffel's
operators. -/
theorem regularRep_mem_adjoin (θ : ℝ) (x : LaurentAlgebra θ) :
    regularRep θ x ∈ StarAlgebra.adjoin ℂ (Set.range fun a : ℤ × ℤ => regularUnitary θ a.1 a.2) := by
  have hx : x ∈ Submodule.span ℂ (Set.range fun a : ℤ × ℤ => e (θ : ℂ) a.1 a.2) := by
    rw [span_e]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    rw [regularRep_e]
    exact StarAlgebra.subset_adjoin ℂ _ ⟨a, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy => rw [map_smul]; exact SMulMemClass.smul_mem c hy

/-- The adjoint of an operator in the range of the regular representation is in the range. -/
theorem exists_regularRep_eq_star (θ : ℝ) (x : LaurentAlgebra θ) :
    ∃ y, regularRep θ y = star (regularRep θ x) := by
  have hx : x ∈ Submodule.span ℂ (Set.range fun a : ℤ × ℤ => e (θ : ℂ) a.1 a.2) := by
    rw [span_e]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact ⟨e θ (-a.1) (-a.2), by rw [regularRep_e, regularRep_e, regularUnitary_star]⟩
  | zero => exact ⟨0, by rw [map_zero, star_zero]⟩
  | add y z _ _ hy hz =>
    obtain ⟨y', hy'⟩ := hy
    obtain ⟨z', hz'⟩ := hz
    exact ⟨y' + z', by rw [map_add, map_add, star_add, hy', hz']⟩
  | smul c y _ hy =>
    obtain ⟨y', hy'⟩ := hy
    exact ⟨star c • y', by rw [map_smul, map_smul, star_smul, hy']⟩

/-- The range of the regular representation is the star subalgebra generated by Rieffel's
operators. -/
theorem coe_range_regularRep (θ : ℝ) :
    (Set.range (regularRep θ) : Set (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ))) =
      StarAlgebra.adjoin ℂ (Set.range fun a : ℤ × ℤ => regularUnitary θ a.1 a.2) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact regularRep_mem_adjoin θ x
  · intro T hT
    induction hT using StarAlgebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      exact ⟨e θ a.1 a.2, regularRep_e θ a.1 a.2⟩
    | algebraMap c => exact ⟨algebraMap ℂ _ c, AlgHom.commutes _ c⟩
    | add y z _ _ hy hz =>
      obtain ⟨y', rfl⟩ := hy
      obtain ⟨z', rfl⟩ := hz
      exact ⟨y' + z', map_add _ _ _⟩
    | mul y z _ _ hy hz =>
      obtain ⟨y', rfl⟩ := hy
      obtain ⟨z', rfl⟩ := hz
      exact ⟨y' * z', map_mul _ _ _⟩
    | star y _ hy =>
      obtain ⟨y', rfl⟩ := hy
      exact exists_regularRep_eq_star θ y'

/-- For real `θ` the regular representation maps the Laurent algebra into the rotation algebra
`A_θ`. -/
theorem regularRep_mem_regularRotationAlgebra (θ : ℝ) (x : LaurentAlgebra θ) :
    regularRep θ x ∈ regularRotationAlgebra θ :=
  StarSubalgebra.le_topologicalClosure _ (regularRep_mem_adjoin θ x)

/-- For real `θ` the image of the Laurent algebra under the regular representation is dense in
the rotation algebra `A_θ`: the rotation algebra is the closure of the image. -/
theorem closure_range_regularRep (θ : ℝ) :
    closure (Set.range (regularRep θ)) = (regularRotationAlgebra θ : Set _) := by
  rw [coe_range_regularRep, regularRotationAlgebra, StarSubalgebra.topologicalClosure_coe]

end LaurentAlgebra

end NoncommutativeTorus
