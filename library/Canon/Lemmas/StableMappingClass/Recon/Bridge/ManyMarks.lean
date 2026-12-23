/-
Forgetting many points on the smooth curves.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Facts
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SmoothLocus
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Kappa

/-!
# Many marks

On the smooth curves the classes of the sections vanish, so forgetting a point pulls `ψ_i`
back to `ψ_i`, and forgetting `m` points pulls `κ_j` back to `κ_j` minus the `j`th powers of the
classes at the forgotten points.  This carries statements from the smooth curves with many marks,
which have no automorphisms, to those with few.

## Main results

* `StableMappingClass.Recon.pullback_forget_psiClass`: the classes `ψ`.
* `StableMappingClass.Recon.pullback_forgetMany_kappaClass`: the classes `κ`.
-/

open AlgebraicTopology ModuliIntersectionData

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g n : ℕ}

/-- Classes that agree on the smooth curves agree there after forgetting a point. -/
theorem pullback_smoothInclusion_forget (hM : M.IsDeligneMumford) (h : 2 < 2 * g + n)
    {a b : ComplexCohomology (M.space g n)}
    (hab : ComplexCohomology.pullback (smoothInclusion M g n) a =
      ComplexCohomology.pullback (smoothInclusion M g n) b) :
    ComplexCohomology.pullback (smoothInclusion M g (n + 1))
        (ComplexCohomology.pullback (M.forget h) a) =
      ComplexCohomology.pullback (smoothInclusion M g (n + 1))
        (ComplexCohomology.pullback (M.forget h) b) := by
  let p : C(((M.toModularGluingData.boundary g (n + 1))ᶜ : Set (M.space g (n + 1))),
      ((M.toModularGluingData.boundary g n)ᶜ : Set (M.space g n))) :=
    ⟨fun x => ⟨M.forget h x, forget_notMem_boundary hM h x.2⟩,
      ((M.forget h).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hp : (M.forget h).comp (smoothInclusion M g (n + 1)) =
      (smoothInclusion M g n).comp p := rfl
  rw [singularCohomologyRingMap_map, singularCohomologyRingMap_map, hp,
    ← singularCohomologyRingMap_map, ← singularCohomologyRingMap_map]
  exact congrArg _ hab

/-- Forgetting one point keeps a cotangent class on the smooth curves. -/
theorem pullback_forget_psiClass (hM : M.IsDeligneMumford) (hG : ForgetFacts M) (pt : M.space 0 3)
    (hsec : ∀ (g m : ℕ), 2 < 2 * g + (m + 1) → ∀ (i : Fin (m + 1))
      (D : ComplexCohomology (M.space g (m + 2))),
        IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D →
          ComplexCohomology.pullback (smoothInclusion M g (m + 2)) D = 0)
    (h : 2 < 2 * g + n) (i : Fin n) :
    ComplexCohomology.pullback (smoothInclusion M g (n + 1))
        (ComplexCohomology.pullback (M.forget h) (M.psiClass i)) =
      ComplexCohomology.pullback (smoothInclusion M g (n + 1)) (M.psiClass i.castSucc) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    obtain ⟨D, hD, -⟩ := exists_sectionClass hM h i pt
    rw [hG.psiClass_castSucc g m h i pt D hD, map_add, hsec g m h i D hD, add_zero]

/-- **Forgetting `m` points takes away from `κ_j` the powers `ψ^j` at them** on the smooth
curves. -/
theorem pullback_forgetMany_kappaClass (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M)
    (hG : ForgetFacts M) [Subsingleton (M.space 0 3)] (pt : M.space 0 3)
    (hsec : ∀ (g m : ℕ), 2 < 2 * g + (m + 1) → ∀ (i : Fin (m + 1))
      (D : ComplexCohomology (M.space g (m + 2))),
        IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D →
          ComplexCohomology.pullback (smoothInclusion M g (m + 2)) D = 0)
    (hpush : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (α : ComplexCohomology (M.space g (n + 1))),
      ∃ β, IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β)
    (hpair : ∀ g n, 2 < 2 * g + n → ∀ a : ComplexCohomology (M.space g n),
      (∀ c, M.integral g n (a * c) = 0) → a = 0)
    (h : 2 < 2 * g + n) (j : ℕ) (m : ℕ) :
    ComplexCohomology.pullback (smoothInclusion M g (n + m))
        (ComplexCohomology.pullback (M.forgetMany h m) (kappaClass M j g n)) =
      ComplexCohomology.pullback (smoothInclusion M g (n + m))
        (kappaClass M j g (n + m) - ∑ l : Fin m, M.psiClass (Fin.natAdd n l) ^ j) := by
  induction m with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    exact congrArg _ (AlgHom.congr_fun (singularCohomologyRingMap_id ℂ) _)
  | succ m ih =>
    have hm : 2 < 2 * g + (n + m) := by omega
    rw [ModuliIntersectionData.forgetMany, ← singularCohomologyRingMap_map]
    refine (pullback_smoothInclusion_forget hM hm ih).trans ?_
    rw [map_sub (ComplexCohomology.pullback (M.forget hm)),
      pullback_forget_kappaClass hM hF hG pt hm hpush hpair j, Fin.sum_univ_castSucc]
    simp only [map_sub, map_add, map_sum, map_pow, pullback_forget_psiClass hM hG pt hsec hm]
    rw [sub_sub]
    exact congrArg _ (add_comm _ _)

end StableMappingClass.Recon
