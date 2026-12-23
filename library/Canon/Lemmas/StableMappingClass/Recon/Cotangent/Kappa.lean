/-
The classes `κ_j` of the moduli spaces and their pullbacks by forgetting.
-/
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Section

/-!
# The classes `κ_j`

`κ_j` on `M(g, n)` is the push-forward of `ψ_{n+1}^{j+1}`.  The class of the new point pulled back
by forgetting a further one is `ψ - D`, and `ψ D = 0`; so its powers are `ψ^k + (-D)^k`, and
pulling `κ_j` back by forgetting takes away the `j`th power of the class at the new point.

## Main definitions

* `StableMappingClass.Recon.kappaClass M j g n`: the class.
* `StableMappingClass.Recon.ForgetFacts M`: the facts used about forgetting a point.

## Main results

* `isPushforward_kappaClass`, `eq_kappaClass`: the class is the push-forward.
* `pullback_forget_kappaClass`: `p^* κ_j = κ_j - ψ_{n+1}^j`.
-/

open AlgebraicTopology ModuliIntersectionData

noncomputable section

namespace StableMappingClass.Recon

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A product with a class of a right inverse pushes forward to the restriction. -/
theorem isPushforward_mul_section {s : C(X, Y)} {p : C(Y, X)} (hps : p.comp s = ContinuousMap.id X)
    {I : ComplexCohomology X →ₗ[ℂ] ℂ} {J : ComplexCohomology Y →ₗ[ℂ] ℂ} {D : ComplexCohomology Y}
    (hD : IsPushforward s I J 1 D) (z : ComplexCohomology Y) :
    IsPushforward p J I (D * z) (ComplexCohomology.pullback s z) := fun c => by
  rw [mul_assoc, hD, map_mul (ComplexCohomology.pullback s), one_mul,
    singularCohomologyRingMap_map, hps, singularCohomologyRingMap_id]
  rfl

/-- In a ring the powers of a difference with vanishing product split. -/
theorem sub_pow_succ_of_mul_eq_zero {R : Type*} [Ring R] {a b : R} (hab : a * b = 0)
    (hba : b * a = 0) (j : ℕ) : (a - b) ^ (j + 1) = a ^ (j + 1) + (-b) ^ (j + 1) := by
  induction j with
  | zero => simp [sub_eq_add_neg]
  | succ j ih =>
    have h1 : a ^ (j + 1) * -b = 0 := by rw [pow_succ, mul_assoc, mul_neg, hab, neg_zero, mul_zero]
    have h2 : (-b) ^ (j + 1) * a = 0 := by
      rw [pow_succ, mul_assoc, neg_mul, hba, neg_zero, mul_zero]
    rw [pow_succ, ih, sub_eq_add_neg, add_mul, mul_add, mul_add, h1, h2, add_zero, zero_add,
      ← pow_succ, ← pow_succ]

variable (M : ModuliIntersectionData.{1})

open scoped Classical in
/-- **The class `κ_j`**: the push-forward of `ψ_{n+1}^{j+1}`. -/
def kappaClass (j g n : ℕ) : ComplexCohomology (M.space g n) :=
  if h : ∃ (hs : 2 < 2 * g + n) (β : ComplexCohomology (M.space g n)),
      IsPushforward (M.forget hs) (M.integral g (n + 1)) (M.integral g n)
        (M.psiClass (Fin.last n) ^ (j + 1)) β then h.choose_spec.choose else 0

/-- The class is a push-forward when there is one. -/
theorem isPushforward_kappaClass {j g n : ℕ} (hs : 2 < 2 * g + n)
    (h : ∃ β, IsPushforward (M.forget hs) (M.integral g (n + 1)) (M.integral g n)
      (M.psiClass (Fin.last n) ^ (j + 1)) β) :
    IsPushforward (M.forget hs) (M.integral g (n + 1)) (M.integral g n)
      (M.psiClass (Fin.last n) ^ (j + 1)) (kappaClass M j g n) := by
  rw [kappaClass, dif_pos ⟨hs, h⟩]
  exact (Exists.choose_spec (⟨hs, h⟩ : ∃ (hs : 2 < 2 * g + n)
    (β : ComplexCohomology (M.space g n)), IsPushforward (M.forget hs) (M.integral g (n + 1))
      (M.integral g n) (M.psiClass (Fin.last n) ^ (j + 1)) β)).choose_spec

/-- The class is the only push-forward. -/
theorem eq_kappaClass {j g n : ℕ} (hs : 2 < 2 * g + n)
    (hpair : ∀ a : ComplexCohomology (M.space g n), (∀ c, M.integral g n (a * c) = 0) → a = 0)
    {β : ComplexCohomology (M.space g n)}
    (h : IsPushforward (M.forget hs) (M.integral g (n + 1)) (M.integral g n)
      (M.psiClass (Fin.last n) ^ (j + 1)) β) : β = kappaClass M j g n :=
  IsPushforward.unique hpair h (isPushforward_kappaClass M hs ⟨β, h⟩)

/-- The map forgetting the point before the last. -/
def forgetPenultimate {g n : ℕ} (h : 2 < 2 * g + (n + 1)) :
    C(M.space g (n + 2), M.space g (n + 1)) :=
  (M.forget h).comp (M.relabel (g := g) (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))).hom

/-- **The facts about forgetting a point**: a section is a right inverse with the class symmetric
in its two points, forgetting changes a cotangent class by the class of its section, and
push-forward by forgetting one point commutes with pullback by forgetting another. -/
structure ForgetFacts : Prop where
  /-- A section is a right inverse of forgetting. -/
  forget_sectionMap : ∀ (g m : ℕ) (h : 2 < 2 * g + (m + 1)) (i : Fin (m + 1)) (pt : M.space 0 3),
    (M.forget h).comp (sectionMap M i pt) = ContinuousMap.id _
  /-- The class of the section at the last point is symmetric. -/
  sectionClass_relabel : ∀ (g m : ℕ), 2 < 2 * g + (m + 1) → ∀ (pt : M.space 0 3)
    (D : ComplexCohomology (M.space g (m + 2))),
      IsPushforward (sectionMap M (Fin.last m) pt) (M.integral g (m + 1)) (M.integral g (m + 2))
          1 D →
        ComplexCohomology.pullback
          (M.relabel (g := g) (Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)))).hom D = D
  /-- Forgetting changes the class at a point by the class of its section. -/
  psiClass_castSucc : ∀ (g m : ℕ) (h : 2 < 2 * g + (m + 1)) (i : Fin (m + 1)) (pt : M.space 0 3)
    (D : ComplexCohomology (M.space g (m + 2))),
      IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D →
        M.psiClass i.castSucc = ComplexCohomology.pullback (M.forget h) (M.psiClass i) + D
  /-- Push-forward commutes with forgetting another point. -/
  baseChange : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (h' : 2 < 2 * g + (n + 1))
    (α : ComplexCohomology (M.space g (n + 1))) (β : ComplexCohomology (M.space g n)),
      IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β →
        IsPushforward (M.forget h') (M.integral g (n + 2)) (M.integral g (n + 1))
          (ComplexCohomology.pullback (forgetPenultimate M h') α)
          (ComplexCohomology.pullback (M.forget h) β)

variable {M}

/-- The class of the new point pulled back by forgetting a further one, raised to a power. -/
theorem pullback_forgetPenultimate_psiClass_pow (hF : PsiGluingFacts M) (hG : ForgetFacts M)
    [Subsingleton (M.space 0 3)] {g n : ℕ} (h : 2 < 2 * g + (n + 1))
    (hpair : ∀ a : ComplexCohomology (M.space g (n + 2)),
      (∀ c, M.integral g (n + 2) (a * c) = 0) → a = 0)
    (pt : M.space 0 3) {D : ComplexCohomology (M.space g (n + 2))}
    (hD : IsPushforward (sectionMap M (Fin.last n) pt) (M.integral g (n + 1))
      (M.integral g (n + 2)) 1 D) (j : ℕ) :
    ComplexCohomology.pullback (forgetPenultimate M h) (M.psiClass (Fin.last n) ^ (j + 1)) =
      M.psiClass (Fin.last (n + 1)) ^ (j + 1) + -(D * (-D) ^ j) := by
  have hz := psiClass_mul_eq_zero hF h hpair (Fin.last n) pt hD
  have hy : ComplexCohomology.pullback (M.forget h) (M.psiClass (Fin.last n)) =
      M.psiClass (Fin.last n).castSucc - D := by
    rw [hG.psiClass_castSucc g n h (Fin.last n) pt D hD, add_sub_cancel_right]
  rw [forgetPenultimate, ← singularCohomologyRingMap_map, map_pow, hy, map_pow, map_sub,
    hF.relabel g (n + 2) (by omega), Equiv.symm_swap, Equiv.swap_apply_left,
    hG.sectionClass_relabel g n h pt D hD,
    sub_pow_succ_of_mul_eq_zero hz.2 (((commute_psiClass M _ D).eq).symm.trans hz.2) j,
    pow_succ' (-D), neg_mul]

/-- **`p^* κ_j = κ_j - ψ_{n+1}^j`.** -/
theorem pullback_forget_kappaClass (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M)
    (hG : ForgetFacts M) [Subsingleton (M.space 0 3)] (pt : M.space 0 3) {g n : ℕ}
    (h : 2 < 2 * g + n)
    (hpush : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (α : ComplexCohomology (M.space g (n + 1))),
      ∃ β, IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β)
    (hpair : ∀ g n, 2 < 2 * g + n → ∀ a : ComplexCohomology (M.space g n),
      (∀ c, M.integral g n (a * c) = 0) → a = 0) (j : ℕ) :
    ComplexCohomology.pullback (M.forget h) (kappaClass M j g n) =
      kappaClass M j g (n + 1) - M.psiClass (Fin.last n) ^ j := by
  have h' : 2 < 2 * g + (n + 1) := by omega
  obtain ⟨D, hD, hpsi⟩ := exists_sectionClass hM h' (Fin.last n) pt
  have h1 := hG.baseChange g n h h' _ _ (isPushforward_kappaClass (j := j) M h (hpush g n h _))
  rw [pullback_forgetPenultimate_psiClass_pow hF hG h' (hpair g (n + 2) (by omega)) pt hD j] at h1
  have h2 := isPushforward_mul_section (hG.forget_sectionMap g n h' (Fin.last n) pt) hD ((-D) ^ j)
  rw [map_pow, map_neg, ← hpsi] at h2
  have h3 := isPushforward_kappaClass (j := j) M h' (hpush g (n + 1) h' _)
  refine IsPushforward.unique (hpair g (n + 1) h') h1 fun c => ?_
  rw [sub_eq_add_neg, add_mul, map_add, h3, neg_mul, map_neg, h2, add_mul, map_add, neg_mul,
    map_neg]

end StableMappingClass.Recon
