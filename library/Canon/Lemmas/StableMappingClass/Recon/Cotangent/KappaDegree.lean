/-
The classes `κ_j` are homogeneous of degree `2j`.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.DegreePart
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Kappa

/-!
# The degree of a push-forward

Where integrals see the top degree only and pair perfectly, the push-forward of a homogeneous
class is homogeneous, its degree lower by twice the relative dimension.  So `κ_j` has degree `2j`
and commutes with every class.

## Main results

* `isPureDegree_of_isPushforward`, `isPureDegree_kappaClass`, `commute_kappaClass`.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A functional concentrated in one degree sees that part of a class only. -/
theorem apply_eq_apply_degreePart {I : ComplexCohomology X →ₗ[ℂ] ℂ} {d : ℕ}
    (hI : ∀ k (a : singularCohomologyB ℂ X ℂ k), k ≠ d → I (ComplexCohomology.of k a) = 0)
    (x : ComplexCohomology X) : I x = I (degreePart X d x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | of k a =>
    have ha : IsPureDegree k (DirectSum.of (singularCohomologyB ℂ X ℂ) k a) := ⟨a, rfl⟩
    rw [ha.degreePart_eq]
    split_ifs with h
    · rfl
    · rw [map_zero]
      exact hI k a (Ne.symm h)

/-- **The push-forward of a homogeneous class is homogeneous.** -/
theorem isPureDegree_of_isPushforward {f : C(X, Y)} {I : ComplexCohomology X →ₗ[ℂ] ℂ}
    {J : ComplexCohomology Y →ₗ[ℂ] ℂ} {a b dX dY : ℕ} (hd : dX + b = dY + a)
    (hI : ∀ k (x : singularCohomologyB ℂ X ℂ k), k ≠ dX → I (ComplexCohomology.of k x) = 0)
    (hJ : ∀ k (x : singularCohomologyB ℂ Y ℂ k), k ≠ dY → J (ComplexCohomology.of k x) = 0)
    (hpair : ∀ x : ComplexCohomology Y, (∀ c, J (x * c) = 0) → x = 0) {α : ComplexCohomology X}
    (hα : IsPureDegree a α) {β : ComplexCohomology Y} (h : IsPushforward f I J α β) :
    IsPureDegree b β := by
  suffices hβ : β = degreePart Y b β by rw [hβ]; exact isPureDegree_degreePart b β
  refine ext_degreePart fun q => ?_
  rw [(isPureDegree_degreePart b β).degreePart_eq]
  split_ifs with hq
  · rw [hq]
  refine hpair _ fun c => ?_
  induction c using DirectSum.induction_on with
  | zero => simp
  | add c d hc hd => simp only [mul_add, map_add, hc, hd, add_zero]
  | of l x =>
    have hx : IsPureDegree l (DirectSum.of (singularCohomologyB ℂ Y ℂ) l x) := ⟨x, rfl⟩
    by_cases hl : q + l = dY
    · have e : degreePart Y dY (β * DirectSum.of (singularCohomologyB ℂ Y ℂ) l x) =
          degreePart Y q β * DirectSum.of (singularCohomologyB ℂ Y ℂ) l x := by
        rw [degreePart_mul_of_isPureDegree hx, if_pos (by omega), show dY - l = q by omega]
      rw [← e, ← apply_eq_apply_degreePart hJ, h]
      obtain ⟨y, hy⟩ := hα.mul (hx.pullback f)
      rw [hy]
      exact hI _ y (by omega)
    · obtain ⟨y, hy⟩ := (isPureDegree_degreePart q β).mul hx
      rw [hy]
      exact hJ _ y hl

variable {M : ModuliIntersectionData.{1}}

/-- **`κ_j` has degree `2j`.** -/
theorem isPureDegree_kappaClass (H : IntegralFacts M)
    (hpair : ∀ g n, 2 < 2 * g + n → ∀ a : ComplexCohomology (M.space g n),
      (∀ c, M.integral g n (a * c) = 0) → a = 0) (j g n : ℕ) :
    IsPureDegree (2 * j) (kappaClass M j g n) := by
  by_cases h : ∃ (hs : 2 < 2 * g + n) (β : ComplexCohomology (M.space g n)),
      IsPushforward (M.forget hs) (M.integral g (n + 1)) (M.integral g n)
        (M.psiClass (Fin.last n) ^ (j + 1)) β
  · obtain ⟨hs, hβ⟩ := h
    have hpsi : IsPureDegree ((j + 1) * 2) (M.psiClass (g := g) (Fin.last n) ^ (j + 1)) :=
      IsPureDegree.pow ⟨_, rfl⟩ _
    exact isPureDegree_of_isPushforward (by omega) (H.integral_of g (n + 1) (by omega))
      (H.integral_of g n hs) (hpair g n hs) hpsi (isPushforward_kappaClass M hs hβ)
  · rw [kappaClass, dif_neg h]
    exact ⟨0, (map_zero _).symm⟩

/-- `κ_j` commutes with every class. -/
theorem commute_kappaClass (H : IntegralFacts M)
    (hpair : ∀ g n, 2 < 2 * g + n → ∀ a : ComplexCohomology (M.space g n),
      (∀ c, M.integral g n (a * c) = 0) → a = 0) {j g n : ℕ}
    (x : ComplexCohomology (M.space g n)) : Commute (kappaClass M j g n) x := by
  obtain ⟨a, ha⟩ := isPureDegree_kappaClass H hpair j g n
  rw [ha, ComplexCohomology.of, DirectSum.lof_eq_of]
  exact commute_of_even ℂ (even_two_mul j) a x

end StableMappingClass.Recon
