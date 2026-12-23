import Canon.RingTheory.NoncommutativeTorus.RotationAlgebra
import Canon.Lemmas.NoncommutativeTorus.RotationUniversal

/-!
# The rotation algebra as a completion

Let `θ` be real and `t = exp (π i θ)`.  The rotation algebra
`NoncommutativeTorus.RotationAlgebra θ` is the completion of the Laurent algebra on `l`, `m` with
`l * m = t ^ 2 • (m * l)` in its universal C*-seminorm.  This file proves that

* the representations of the Laurent algebra on Hilbert spaces are the maps that send `l`, `m`
  to unitary operators `U`, `V` with `U * V = t ^ 2 • (V * U)`, and each is dominated in norm
  by the regular representation on `ℓ²(ℤ × ℤ)`, so that the universal C*-seminorm is the norm
  of the regular representation (`universalNorm_eq_norm_regularRep`) and is a norm;
* `A_θ` is generated as a C*-algebra by two unitary elements `l`, `m` with
  `l * m = t ^ 2 • (m * l)` (`RotationAlgebra.topologicalClosure_adjoin`), and unitary operators
  `U`, `V` of a Hilbert space with `U * V = t ^ 2 • (V * U)` are the images of `l`, `m` under
  exactly one star algebra map from `A_θ` (`RotationAlgebra.existsUnique_starAlgHom`);
* `A_θ` is carried isometrically onto the norm closure `regularRotationAlgebra θ` of the algebra of
  Rieffel's operators on `ℓ²(ℤ × ℤ)` (`RotationAlgebra.isometry_regular`,
  `RotationAlgebra.range_regular`, `RotationAlgebra.equivClosure`);
* for irrational `θ` the algebra `A_θ` has no representation on a finite dimensional Hilbert
  space other than zero (`RotationAlgebra.subsingleton_of_irrational`).

## Main definitions

* `NoncommutativeTorus.LaurentAlgebra.regularStarRep`,
  `NoncommutativeTorus.LaurentAlgebra.unitaryStarRep`: the regular representation and the
  representation attached to `U`, `V`, as star algebra maps.
* `NoncommutativeTorus.RotationAlgebra.extend`: the star algebra map out of `A_θ` that extends a
  representation of the Laurent algebra.
* `NoncommutativeTorus.RotationAlgebra.lift`: the star algebra map out of `A_θ` attached to
  `U`, `V`.
* `NoncommutativeTorus.RotationAlgebra.regular`: the representation of `A_θ` on `ℓ²(ℤ × ℤ)`.
* `NoncommutativeTorus.RotationAlgebra.equivClosure`: the isomorphism of `A_θ` with
  `regularRotationAlgebra θ`.
-/

namespace NoncommutativeTorus

namespace LaurentAlgebra

open scoped lp

/-- The star of the generator `l` is its inverse. -/
theorem star_l (θ : ℝ) : star (l (θ : ℂ)) = lInv (θ : ℂ) := by
  rw [← e_one_zero, star_e, neg_zero, e_neg_one_zero]

/-- The star of the generator `m` is its inverse. -/
theorem star_m (θ : ℝ) : star (m (θ : ℂ)) = mInv (θ : ℂ) := by
  rw [← e_zero_one, star_e, neg_zero, e_zero_neg_one]

/-- The vectors `e p q` are unitary. -/
theorem e_mem_unitary (θ : ℝ) (p q : ℤ) : e (θ : ℂ) p q ∈ unitary (LaurentAlgebra (θ : ℂ)) := by
  have h := e_mul_e_neg (θ : ℂ) (-p) (-q)
  rw [neg_neg, neg_neg] at h
  rw [Unitary.mem_iff, star_e]
  exact ⟨h, e_mul_e_neg (θ : ℂ) p q⟩

/-- The generator `l` is unitary. -/
theorem l_mem_unitary (θ : ℝ) : l (θ : ℂ) ∈ unitary (LaurentAlgebra (θ : ℂ)) := by
  rw [← e_one_zero]
  exact e_mem_unitary θ 1 0

/-- The generator `m` is unitary. -/
theorem m_mem_unitary (θ : ℝ) : m (θ : ℂ) ∈ unitary (LaurentAlgebra (θ : ℂ)) := by
  rw [← e_zero_one]
  exact e_mem_unitary θ 0 1

/-- An algebra map from the Laurent algebra at a real `θ` to a star algebra commutes with the
stars as soon as it sends `e (-p) (-q)` to the star of the image of `e p q`, for all `p`, `q`. -/
theorem map_star_of_map_e {θ : ℝ} {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (f : LaurentAlgebra (θ : ℂ) →ₐ[ℂ] A)
    (hf : ∀ p q : ℤ, f (e (θ : ℂ) (-p) (-q)) = star (f (e (θ : ℂ) p q)))
    (x : LaurentAlgebra (θ : ℂ)) : f (star x) = star (f x) := by
  have hx : x ∈ Submodule.span ℂ (Set.range fun a : ℤ × ℤ => e (θ : ℂ) a.1 a.2) := by
    rw [span_e]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    rw [star_e, hf]
  | zero => rw [star_zero, map_zero, star_zero]
  | add y z _ _ hy hz => rw [star_add, map_add, map_add, star_add, hy, hz]
  | smul c y _ hy => rw [star_smul, map_smul, map_smul, star_smul, hy]

/-- The regular representation of the Laurent algebra at a real `θ` on `ℓ²(ℤ × ℤ)`, as a star
algebra map: it sends `e p q` to Rieffel's operator of `(p, q)`. -/
noncomputable def regularStarRep (θ : ℝ) :
    LaurentAlgebra (θ : ℂ) →⋆ₐ[ℂ] (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) :=
  { regularRep θ with
    map_star' := map_star_of_map_e (regularRep θ) fun p q => by
      rw [regularRep_e, regularRep_e, regularUnitary_star] }

/-- The regular representation as a star algebra map is the regular representation. -/
@[simp]
theorem regularStarRep_apply (θ : ℝ) (x : LaurentAlgebra (θ : ℂ)) :
    regularStarRep θ x = regularRep θ x :=
  rfl

section Unitary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {θ : ℝ}

/-- The representation of the Laurent algebra at a real `θ` attached to two unitary operators
`U`, `V` of a Hilbert space with `U * V = t ^ 2 • (V * U)`, as a star algebra map: it sends `l`
to `U` and `m` to `V`. -/
noncomputable def unitaryStarRep (θ : ℝ) (U V : unitary (H →L[ℂ] H))
    (h : (U : H →L[ℂ] H) * V =
      ((Circle.exp (Real.pi * θ) : Circle) : ℂ) ^ 2 • ((V : H →L[ℂ] H) * U)) :
    LaurentAlgebra (θ : ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  { unitaryRep θ U V h with
    map_star' := map_star_of_map_e (unitaryRep θ U V h) fun p q =>
      (star_unitaryRep_e h p q).symm }

/-- The representation attached to `U`, `V` as a star algebra map is the representation attached
to `U`, `V`. -/
@[simp]
theorem unitaryStarRep_apply {U V : unitary (H →L[ℂ] H)}
    (h : (U : H →L[ℂ] H) * V =
      ((Circle.exp (Real.pi * θ) : Circle) : ℂ) ^ 2 • ((V : H →L[ℂ] H) * U))
    (x : LaurentAlgebra (θ : ℂ)) : unitaryStarRep θ U V h x = unitaryRep θ U V h x :=
  rfl

variable (π : LaurentAlgebra (θ : ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))

/-- A representation of the Laurent algebra at a real `θ` on a Hilbert space sends `l`, `m` to
operators `U`, `V` with `U * V = t ^ 2 • (V * U)`. -/
theorem map_l_mul_map_m :
    π (l (θ : ℂ)) * π (m (θ : ℂ)) =
      ((Circle.exp (Real.pi * θ) : Circle) : ℂ) ^ 2 • (π (m (θ : ℂ)) * π (l (θ : ℂ))) := by
  rw [← map_mul, l_mul_m, map_smul, map_mul, commFactor, coe_circle_exp]

/-- A representation of the Laurent algebra at a real `θ` on a Hilbert space is the
representation attached to the unitary operators of `l` and `m`. -/
theorem eq_unitaryRep :
    (π : LaurentAlgebra (θ : ℂ) →ₐ[ℂ] (H →L[ℂ] H)) =
      unitaryRep θ ⟨π (l (θ : ℂ)), Unitary.map_mem π (l_mem_unitary θ)⟩
        ⟨π (m (θ : ℂ)), Unitary.map_mem π (m_mem_unitary θ)⟩ (map_l_mul_map_m π) := by
  refine algHom_ext ?_ ?_
  · rw [unitaryRep_l]
    rfl
  · rw [unitaryRep_m]
    rfl

/-- The regular representation dominates every representation of the Laurent algebra at a real
`θ` on a Hilbert space. -/
theorem norm_map_le_norm_regularRep (x : LaurentAlgebra (θ : ℂ)) :
    ‖π x‖ ≤ ‖regularRep θ x‖ := by
  have h := norm_unitaryRep_le (map_l_mul_map_m π) (U := ⟨π (l (θ : ℂ)),
    Unitary.map_mem π (l_mem_unitary θ)⟩) (V := ⟨π (m (θ : ℂ)),
    Unitary.map_mem π (m_mem_unitary θ)⟩) x
  rw [← eq_unitaryRep π] at h
  exact h

end Unitary

end LaurentAlgebra

end NoncommutativeTorus

namespace NoncommutativeTorus

open scoped lp
open LaurentAlgebra

/-- The universal C*-seminorm of the Laurent algebra at a real `θ` is the norm of the regular
representation on `ℓ²(ℤ × ℤ)`. -/
theorem universalNorm_eq_norm_regularRep (θ : ℝ) (x : LaurentAlgebra (θ : ℂ)) :
    universalNorm θ x = ‖regularRep θ x‖ :=
  le_antisymm
    (universalNorm_le (norm_nonneg _) fun _ _ _ _ π => norm_map_le_norm_regularRep π x)
    (norm_map_le_universalNorm (regularStarRep θ) x)

/-- The universal C*-seminorm dominates the operator norm in every representation of the Laurent
algebra on a Hilbert space, of any universe. -/
theorem norm_starAlgHom_apply_le_universalNorm {θ : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : LaurentAlgebra (θ : ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))
    (x : LaurentAlgebra (θ : ℂ)) : ‖π x‖ ≤ universalNorm θ x := by
  rw [universalNorm_eq_norm_regularRep]
  exact norm_map_le_norm_regularRep π x

/-- The universal C*-seminorm of the Laurent algebra at a real `θ` is a norm. -/
theorem universalNorm_eq_zero_iff {θ : ℝ} {x : LaurentAlgebra (θ : ℂ)} :
    universalNorm θ x = 0 ↔ x = 0 := by
  rw [universalNorm_eq_norm_regularRep, norm_eq_zero, map_eq_zero_iff _ (regularRep_injective θ)]

namespace RotationAlgebra

open UniformSpace

variable (θ : ℝ)

/-- The norm in `A_θ` of the class of an element of the Laurent algebra is its universal
C*-seminorm. -/
theorem norm_of (x : LaurentAlgebra (θ : ℂ)) : ‖of θ x‖ = universalNorm θ x :=
  Completion.norm_coe (E := NormedLaurentAlgebra θ) x

/-- The norm in `A_θ` of the class of an element of the Laurent algebra is the norm of its
operator in the regular representation. -/
theorem norm_of_eq_norm_regularRep (x : LaurentAlgebra (θ : ℂ)) :
    ‖of θ x‖ = ‖regularRep θ x‖ := by
  rw [norm_of, universalNorm_eq_norm_regularRep]

/-- The Laurent algebra embeds in `A_θ`. -/
theorem of_injective : Function.Injective (of θ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [← universalNorm_eq_zero_iff, ← norm_of, hx, norm_zero]

/-- The Laurent algebra is dense in `A_θ`. -/
theorem denseRange_of : DenseRange (of θ) :=
  Completion.denseRange_coe (α := NormedLaurentAlgebra θ)

/-- The rotation algebra is not the zero algebra. -/
instance instNontrivial : Nontrivial (RotationAlgebra θ) :=
  have := LaurentAlgebra.nontrivial (θ : ℂ)
  (of_injective θ).nontrivial

/-- The generator `l` of `A_θ` is unitary. -/
theorem l_mem_unitary : l θ ∈ unitary (RotationAlgebra θ) :=
  Unitary.map_mem (of θ) (LaurentAlgebra.l_mem_unitary θ)

/-- The generator `m` of `A_θ` is unitary. -/
theorem m_mem_unitary : m θ ∈ unitary (RotationAlgebra θ) :=
  Unitary.map_mem (of θ) (LaurentAlgebra.m_mem_unitary θ)

/-- The relation `l * m = t ^ 2 • (m * l)` in `A_θ`, with `t = exp (π i θ)`. -/
theorem l_mul_m : l θ * m θ = parameter θ ^ 2 • (m θ * l θ) := by
  rw [l, m, ← map_mul, LaurentAlgebra.l_mul_m, map_smul, map_mul, commFactor]

/-- The rotation algebra `A_θ` is generated as a C*-algebra by `l` and `m`: the closed star
subalgebra generated by them is all of `A_θ`. -/
theorem topologicalClosure_adjoin :
    (StarAlgebra.adjoin ℂ ({l θ, m θ} : Set (RotationAlgebra θ))).topologicalClosure = ⊤ := by
  have hl : l θ ∈ StarAlgebra.adjoin ℂ ({l θ, m θ} : Set (RotationAlgebra θ)) :=
    StarAlgebra.subset_adjoin ℂ _ (Or.inl rfl)
  have hm : m θ ∈ StarAlgebra.adjoin ℂ ({l θ, m θ} : Set (RotationAlgebra θ)) :=
    StarAlgebra.subset_adjoin ℂ _ (Or.inr rfl)
  have hof : ∀ x : LaurentAlgebra (θ : ℂ),
      of θ x ∈ StarAlgebra.adjoin ℂ ({l θ, m θ} : Set (RotationAlgebra θ)) := by
    intro x
    have hx : x ∈ Algebra.adjoin ℂ ({LaurentAlgebra.l (θ : ℂ), lInv (θ : ℂ),
        LaurentAlgebra.m (θ : ℂ), mInv (θ : ℂ)} : Set (LaurentAlgebra (θ : ℂ))) := by
      rw [adjoin_generators]
      exact Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | rfl | rfl
      · exact hl
      · rw [← star_l, map_star]
        exact star_mem hl
      · exact hm
      · rw [← star_m, map_star]
        exact star_mem hm
    | algebraMap c =>
      rw [AlgHomClass.commutes]
      exact algebraMap_mem _ c
    | add y z _ _ hy hz =>
      rw [map_add]
      exact add_mem hy hz
    | mul y z _ _ hy hz =>
      rw [map_mul]
      exact mul_mem hy hz
  rw [eq_top_iff]
  intro a _
  rw [← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe]
  exact closure_mono (Set.range_subset_iff.2 hof) (denseRange_of θ a)

section Extend

variable {θ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : LaurentAlgebra (θ : ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))

/-- The bound that makes the extension of a representation to `A_θ` possible. -/
theorem norm_map_le_norm_of (x : LaurentAlgebra (θ : ℂ)) :
    ‖π.toAlgHom.toLinearMap x‖ ≤ 1 * ‖(of θ).toAlgHom.toLinearMap x‖ := by
  rw [one_mul]
  exact (norm_starAlgHom_apply_le_universalNorm π x).trans_eq (norm_of θ x).symm

/-- The continuous linear map out of `A_θ` that extends a representation of the Laurent
algebra on a Hilbert space. -/
noncomputable def extendCLM : RotationAlgebra θ →L[ℂ] (H →L[ℂ] H) :=
  π.toAlgHom.toLinearMap.extendOfNorm (of θ).toAlgHom.toLinearMap

/-- The extension restricts on the Laurent algebra to the representation. -/
theorem extendCLM_of (x : LaurentAlgebra (θ : ℂ)) : extendCLM π (of θ x) = π x :=
  LinearMap.extendOfNorm_eq (denseRange_of θ) ⟨1, norm_map_le_norm_of π⟩ x

/-- The extension is multiplicative. -/
theorem extendCLM_mul (a b : RotationAlgebra θ) :
    extendCLM π (a * b) = extendCLM π a * extendCLM π b := by
  refine (denseRange_of θ).induction_on₂ ?_ (fun x y => ?_) a b
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [← map_mul, extendCLM_of, extendCLM_of, extendCLM_of, map_mul]

/-- The extension commutes with the stars. -/
theorem extendCLM_star (a : RotationAlgebra θ) :
    extendCLM π (star a) = star (extendCLM π a) := by
  refine (denseRange_of θ).induction_on a ?_ fun x => ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [← map_star, extendCLM_of, extendCLM_of, map_star]

/-- The star algebra map from `A_θ` to the operators of a Hilbert space that extends a
representation of the Laurent algebra. -/
noncomputable def extend : RotationAlgebra θ →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun := extendCLM π
  map_one' := by
    rw [← map_one (of θ), extendCLM_of, map_one]
  map_mul' := extendCLM_mul π
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := by
    rw [← AlgHomClass.commutes (of θ) c, extendCLM_of, AlgHomClass.commutes]
  map_star' := extendCLM_star π

/-- The extension to `A_θ` of a representation of the Laurent algebra restricts to it. -/
@[simp]
theorem extend_of (x : LaurentAlgebra (θ : ℂ)) : extend π (of θ x) = π x :=
  extendCLM_of π x

/-- The extension to `A_θ` of a representation of the Laurent algebra does not increase the
norm. -/
theorem norm_extend_apply_le (a : RotationAlgebra θ) : ‖extend π a‖ ≤ ‖a‖ := by
  have h := LinearMap.norm_extendOfNorm_apply_le (denseRange_of θ) 1 (norm_map_le_norm_of π) a
  rwa [one_mul] at h

end Extend

section Lift

variable {θ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U V : unitary (H →L[ℂ] H)}
  (h : (U : H →L[ℂ] H) * V =
    ((Circle.exp (Real.pi * θ) : Circle) : ℂ) ^ 2 • ((V : H →L[ℂ] H) * U))

/-- The star algebra map out of `A_θ` attached to two unitary operators `U`, `V` of a Hilbert
space with `U * V = t ^ 2 • (V * U)`, `t = exp (π i θ)`: it sends the generators `l`, `m` to
`U`, `V`. -/
noncomputable def lift (θ : ℝ) (U V : unitary (H →L[ℂ] H))
    (h : (U : H →L[ℂ] H) * V =
      ((Circle.exp (Real.pi * θ) : Circle) : ℂ) ^ 2 • ((V : H →L[ℂ] H) * U)) :
    RotationAlgebra θ →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  extend (unitaryStarRep θ U V h)

/-- The star algebra map attached to `U`, `V` sends `l` to `U`. -/
@[simp]
theorem lift_l : lift θ U V h (l θ) = U := by
  rw [lift, l, extend_of, unitaryStarRep_apply, unitaryRep_l]

/-- The star algebra map attached to `U`, `V` sends `m` to `V`. -/
@[simp]
theorem lift_m : lift θ U V h (m θ) = V := by
  rw [lift, m, extend_of, unitaryStarRep_apply, unitaryRep_m]

/-- Star algebra maps from `A_θ` to a C*-algebra are determined by their values on the
generators `l` and `m`. -/
theorem starAlgHom_ext {B : Type*} [CStarAlgebra B] {φ ψ : RotationAlgebra θ →⋆ₐ[ℂ] B}
    (hl : φ (l θ) = ψ (l θ)) (hm : φ (m θ) = ψ (m θ)) : φ = ψ := by
  have hcont : ∀ χ : RotationAlgebra θ →⋆ₐ[ℂ] B, Continuous χ := fun χ =>
    AddMonoidHomClass.continuous_of_bound χ 1 fun x => by
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le χ x
  have hcomp : (φ : RotationAlgebra θ →ₐ[ℂ] B).comp (of θ).toAlgHom =
      (ψ : RotationAlgebra θ →ₐ[ℂ] B).comp (of θ).toAlgHom :=
    algHom_ext hl hm
  have hfun : (φ : RotationAlgebra θ → B) = ψ :=
    (denseRange_of θ).equalizer (hcont φ) (hcont ψ)
      (funext fun x => DFunLike.congr_fun hcomp x)
  exact DFunLike.coe_injective hfun

include h in
/-- The universal property of the rotation algebra `A_θ`: for unitary operators `U`, `V` of a
Hilbert space with `U * V = t ^ 2 • (V * U)`, `t = exp (π i θ)`, there is exactly one star
algebra map from `A_θ` to the operators of the Hilbert space that sends the generators `l`, `m`
to `U`, `V`. -/
theorem existsUnique_starAlgHom :
    ∃! φ : RotationAlgebra θ →⋆ₐ[ℂ] (H →L[ℂ] H), φ (l θ) = U ∧ φ (m θ) = V :=
  ⟨lift θ U V h, ⟨lift_l h, lift_m h⟩, fun _ hφ =>
    starAlgHom_ext (hφ.1.trans (lift_l h).symm) (hφ.2.trans (lift_m h).symm)⟩

end Lift

section Regular

/-- The representation of `A_θ` on `ℓ²(ℤ × ℤ)` that extends the regular representation of the
Laurent algebra: it sends `l`, `m` to Rieffel's operators of `(1, 0)`, `(0, 1)`. -/
noncomputable def regular : RotationAlgebra θ →⋆ₐ[ℂ] (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) :=
  extend (regularStarRep θ)

/-- The representation of `A_θ` on `ℓ²(ℤ × ℤ)` restricts on the Laurent algebra to the regular
representation. -/
@[simp]
theorem regular_of (x : LaurentAlgebra (θ : ℂ)) : regular θ (of θ x) = regularRep θ x := by
  rw [regular, extend_of, regularStarRep_apply]

/-- The representation of `A_θ` on `ℓ²(ℤ × ℤ)` sends `l` to Rieffel's operator of `(1, 0)`. -/
theorem regular_l : regular θ (l θ) = _root_.RotationAlgebra.regularUnitary θ 1 0 := by
  rw [l, regular_of, ← e_one_zero, regularRep_e]

/-- The representation of `A_θ` on `ℓ²(ℤ × ℤ)` sends `m` to Rieffel's operator of `(0, 1)`. -/
theorem regular_m : regular θ (m θ) = _root_.RotationAlgebra.regularUnitary θ 0 1 := by
  rw [m, regular_of, ← e_zero_one, regularRep_e]

/-- The representation of `A_θ` on `ℓ²(ℤ × ℤ)` preserves the norm. -/
theorem norm_regular (a : RotationAlgebra θ) : ‖regular θ a‖ = ‖a‖ := by
  have hcont : Continuous (regular θ) :=
    AddMonoidHomClass.continuous_of_bound (regular θ) 1 fun x => by
      rw [one_mul]
      exact norm_extend_apply_le _ x
  refine (denseRange_of θ).induction_on a ?_ fun x => ?_
  · exact isClosed_eq (continuous_norm.comp hcont) continuous_norm
  · rw [regular_of, norm_of_eq_norm_regularRep]

/-- The representation of `A_θ` on `ℓ²(ℤ × ℤ)` is an isometry. -/
theorem isometry_regular : Isometry (regular θ) :=
  AddMonoidHomClass.isometry_of_norm (regular θ) (norm_regular θ)

/-- The image of `A_θ` in the operators of `ℓ²(ℤ × ℤ)` is the norm closure `regularRotationAlgebra θ`
of the algebra of Rieffel's operators. -/
theorem range_regular :
    Set.range (regular θ) = (regularRotationAlgebra θ : Set (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ))) := by
  rw [← closure_range_regularRep]
  refine Set.Subset.antisymm ?_
    (closure_minimal ?_ (isometry_regular θ).isClosedEmbedding.isClosed_range)
  · rintro _ ⟨a, rfl⟩
    refine (denseRange_of θ).induction_on a ?_ fun x => ?_
    · exact isClosed_closure.preimage (isometry_regular θ).continuous
    · exact subset_closure ⟨x, (regular_of θ x).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨of θ x, regular_of θ x⟩

/-- The star algebra map from `A_θ` to the norm closure `regularRotationAlgebra θ` of the algebra of
Rieffel's operators on `ℓ²(ℤ × ℤ)`. -/
noncomputable def toClosure : RotationAlgebra θ →⋆ₐ[ℂ] regularRotationAlgebra θ :=
  (regular θ).codRestrict (regularRotationAlgebra θ) fun a => by
    have h : regular θ a ∈ Set.range (regular θ) := Set.mem_range_self a
    rwa [range_regular] at h

/-- The operator of the image of an element of `A_θ` in the norm closure of the algebra of
Rieffel's operators. -/
@[simp]
theorem coe_toClosure (a : RotationAlgebra θ) :
    (toClosure θ a : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) = regular θ a :=
  rfl

/-- The map from `A_θ` to the norm closure of the algebra of Rieffel's operators preserves the
norm. -/
theorem norm_toClosure (a : RotationAlgebra θ) : ‖toClosure θ a‖ = ‖a‖ :=
  norm_regular θ a

/-- The map from `A_θ` to the norm closure of the algebra of Rieffel's operators is bijective. -/
theorem toClosure_bijective : Function.Bijective (toClosure θ) := by
  refine ⟨(injective_iff_map_eq_zero (toClosure θ)).2 fun a ha => ?_, fun y => ?_⟩
  · rw [← norm_eq_zero, ← norm_toClosure, ha, norm_zero]
  · have hy : (y : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) ∈ Set.range (regular θ) := by
      rw [range_regular]
      exact y.2
    obtain ⟨a, ha⟩ := hy
    exact ⟨a, Subtype.ext ha⟩

/-- The rotation algebra `A_θ`, the completion of the Laurent algebra in its universal
C*-seminorm, is the norm closure `regularRotationAlgebra θ` of the algebra of Rieffel's operators on
`ℓ²(ℤ × ℤ)`: the star algebra isomorphism that sends `l`, `m` to Rieffel's operators of
`(1, 0)`, `(0, 1)`. -/
noncomputable def equivClosure : RotationAlgebra θ ≃⋆ₐ[ℂ] regularRotationAlgebra θ :=
  StarAlgEquiv.ofBijective (toClosure θ) (toClosure_bijective θ)

/-- The operator of the image of an element of `A_θ` under the isomorphism with the norm
closure of the algebra of Rieffel's operators. -/
@[simp]
theorem coe_equivClosure (a : RotationAlgebra θ) :
    (equivClosure θ a : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) = regular θ a :=
  rfl

/-- The isomorphism of `A_θ` with the norm closure of the algebra of Rieffel's operators
preserves the norm. -/
theorem norm_equivClosure (a : RotationAlgebra θ) : ‖equivClosure θ a‖ = ‖a‖ :=
  norm_regular θ a

end Regular

section Examples

/-- The generators `l` and `m` of `A_θ` do not commute unless `t ^ 2 = 1`. -/
theorem l_mul_m_ne {θ : ℝ} (h : parameter θ ^ 2 ≠ 1) : l θ * m θ ≠ m θ * l θ := by
  rw [l, m, ← map_mul, ← map_mul]
  exact fun h' => LaurentAlgebra.l_mul_m_ne h (of_injective θ h')

/-- The rotation algebra `A_θ` is commutative when `t ^ 2 = 1`. -/
theorem mul_comm_of_sq_eq_one {θ : ℝ} (h : parameter θ ^ 2 = 1) (a b : RotationAlgebra θ) :
    a * b = b * a := by
  refine (denseRange_of θ).induction_on₂ ?_ (fun x y => ?_) a b
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [← map_mul, ← map_mul, LaurentAlgebra.mul_comm_of_sq_eq_one h]

/-- For irrational `θ` the rotation algebra `A_θ` has no representation on a finite dimensional
Hilbert space other than zero. -/
theorem subsingleton_of_irrational {θ : ℝ} (hθ : Irrational θ) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (φ : RotationAlgebra θ →⋆ₐ[ℂ] (H →L[ℂ] H)) : Subsingleton H :=
  let ι : (H →L[ℂ] H) →ₐ[ℂ] Module.End ℂ H :=
    { ContinuousLinearMap.toLinearMapRingHom with commutes' := fun _ => rfl }
  LaurentAlgebra.subsingleton_of_irrational hθ
    (ι.comp ((φ : RotationAlgebra θ →ₐ[ℂ] (H →L[ℂ] H)).comp (of θ).toAlgHom))

end Examples

end RotationAlgebra

end NoncommutativeTorus
