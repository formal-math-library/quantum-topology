/-
The intersection numbers of the cotangent classes on M̄_{1,1} and M̄_{1,2}.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford
import Canon.Lemmas.SingularCohomology.RingMap

/-!
# The diagonal numbers

Let `q` be a left inverse of a section `s` whose normal class is `-ψ`, let `ψ'` differ from `q^*ψ`
by a multiple of `D = s_*1` and restrict to zero on the section, and let `q^*ψ²` have integral
zero.  Then `∫ ψ'² = ∫ ψ`.  On the moduli spaces this is the equality of `∫_{M̄_{1,2}} ψ₂²` and
`∫_{M̄_{1,1}} ψ`.  There `ψ₂ - q^*ψ` is the pullback along the section at the second point of a
class supported at the two divisors over the first section.

Route: with `ψ' = q^*ψ + kD` the restriction gives `(1 - k) ∫ ψ = 0`, and
`∫ ψ'² = (2k - k²) ∫ ψ`.

## Main results

* `StableMappingClass.Moduli.sub_pullback_eq`: the difference of two normal classes.
* `StableMappingClass.Moduli.integral_sq_eq`: the identity for a section.
* `StableMappingClass.Moduli.integral_psiClass_sq_eq`: the two numbers.
-/

open AlgebraicTopology ModuliIntersectionData

noncomputable section

namespace StableMappingClass.Moduli

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The difference of two normal classes**: for `π ∘ s' = s ∘ q` it is the pullback of
`π^*D - D'` along `s'`. -/
theorem sub_pullback_eq {W : Type u} [TopologicalSpace W] {s : C(X, Y)} {q : C(Y, X)}
    {s' : C(Y, W)} {π : C(W, Y)} (hcomm : π.comp s' = s.comp q) {c : ComplexCohomology X}
    {c' D : ComplexCohomology Y} {D' : ComplexCohomology W}
    (hc : c = -ComplexCohomology.pullback s D) (hc' : c' = -ComplexCohomology.pullback s' D') :
    c' - ComplexCohomology.pullback q c =
      ComplexCohomology.pullback s' (ComplexCohomology.pullback π D - D') := by
  have h : ComplexCohomology.pullback q (ComplexCohomology.pullback s D) =
      ComplexCohomology.pullback s' (ComplexCohomology.pullback π D) :=
    calc ComplexCohomology.pullback q (ComplexCohomology.pullback s D)
        = ComplexCohomology.pullback (s.comp q) D := singularCohomologyRingMap_map ℂ s q D
      _ = ComplexCohomology.pullback (π.comp s') D := by rw [hcomm]
      _ = ComplexCohomology.pullback s' (ComplexCohomology.pullback π D) :=
          (singularCohomologyRingMap_map ℂ π s' D).symm
  rw [hc', hc, map_neg, map_sub, h]
  abel

/-- **The square of a class which differs from a pulled back one by a multiple of a section and
restricts to zero on it**: the integral is that of the class. -/
theorem integral_sq_eq {I : ComplexCohomology X →ₗ[ℂ] ℂ} {J : ComplexCohomology Y →ₗ[ℂ] ℂ}
    {s : C(X, Y)} {q : C(Y, X)} (hqs : q.comp s = ContinuousMap.id X)
    (a : singularCohomologyB ℂ X ℂ 2) {D c : ComplexCohomology Y}
    (hD : IsPushforward s I J 1 D) (ha : ComplexCohomology.of 2 a = -ComplexCohomology.pullback s D)
    {k : ℂ} (hc : c = ComplexCohomology.pullback q (ComplexCohomology.of 2 a) + k • D)
    (hc0 : ComplexCohomology.pullback s c = 0)
    (hvan : J (ComplexCohomology.pullback q (ComplexCohomology.of 2 a * ComplexCohomology.of 2 a))
      = 0) :
    J (c * c) = I (ComplexCohomology.of 2 a) := by
  set P := ComplexCohomology.pullback q (ComplexCohomology.of 2 a) with hP
  have hsP : ComplexCohomology.pullback s P = ComplexCohomology.of 2 a := by
    rw [hP, singularCohomologyRingMap_map, hqs, singularCohomologyRingMap_id]
    rfl
  have hPD : P * D = D * P := by
    have h : P = DirectSum.of (fun k => singularCohomologyB ℂ Y ℂ k) 2
        (singularCohomologyB.map ℂ ℂ 2 q a) := singularCohomologyRingMap_of ℂ q 2 a
    rw [h]
    exact commute_of_even ℂ ⟨1, rfl⟩ _ D
  have hDP : J (D * P) = I (ComplexCohomology.of 2 a) := by rw [hD P, one_mul, hsP]
  have hDD : J (D * D) = -I (ComplexCohomology.of 2 a) := by
    rw [hD D, one_mul, ha, map_neg, neg_neg]
  have hPP : J (P * P) = 0 := by rw [hP, ← map_mul, hvan]
  have hk : (1 - k) * I (ComplexCohomology.of 2 a) = 0 := by
    have h := congrArg I hc0
    rw [hc, map_add, map_smul, hsP, map_add, map_smul, map_zero,
      show ComplexCohomology.pullback s D = -ComplexCohomology.of 2 a by rw [ha, neg_neg],
      map_neg, smul_eq_mul] at h
    linear_combination h
  rw [hc, add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, map_add, map_smul, smul_eq_mul, hPD, hDP,
    hDD, hPP]
  linear_combination (-(1 - k)) * hk

/-- **The diagonal numbers.**  `∫ ψ₂² = ∫ ψ` on `M̄_{1,2}` and `M̄_{1,1}`, when `ψ₂` differs from
the pull-back of `ψ` along `q`, which forgets the first point, by a multiple of the class of the
section `s` at the point of `M̄_{1,1}` and restricts to zero on it. -/
theorem integral_psiClass_sq_eq (M : ModuliIntersectionData.{1})
    {s : C(M.space 1 1, M.space 1 2)} {q : C(M.space 1 2, M.space 1 1)}
    (hqs : q.comp s = ContinuousMap.id _)
    (hs : IsMinusNormalClass s (M.integral 1 1) (M.integral 1 2) (M.psiClass (0 : Fin 1)))
    (hvan : ∀ a : singularCohomologyB ℂ (M.space 1 1) ℂ 4,
      M.integral 1 2 (ComplexCohomology.pullback q (ComplexCohomology.of 4 a)) = 0)
    (hrestrict : ComplexCohomology.pullback s (M.psiClass (1 : Fin 2)) = 0)
    (hcomp : ∀ D, IsPushforward s (M.integral 1 1) (M.integral 1 2) 1 D →
      M.psiClass (0 : Fin 1) = -ComplexCohomology.pullback s D → ∃ k : ℂ,
      M.psiClass (1 : Fin 2) =
        ComplexCohomology.pullback q (M.psiClass (0 : Fin 1)) + k • D) :
    M.integral 1 2 (M.psiClass (1 : Fin 2) * M.psiClass (1 : Fin 2)) =
      M.integral 1 1 (M.psiClass (0 : Fin 1)) := by
  obtain ⟨D, hD, hψ⟩ := hs
  obtain ⟨k, hk⟩ := hcomp D hD hψ
  refine integral_sq_eq hqs (M.psi (0 : Fin 1)) hD hψ hk hrestrict ?_
  rw [show ComplexCohomology.of 2 (M.psi (0 : Fin 1)) * ComplexCohomology.of 2 (M.psi (0 : Fin 1)) =
    ComplexCohomology.of 4 (cupProductB (LinearMap.mul ℂ ℂ) (M.psi (0 : Fin 1))
      (M.psi (0 : Fin 1))) from DirectSum.of_mul_of _ _]
  exact hvan _

end StableMappingClass.Moduli
