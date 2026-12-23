/-
Homogeneity of a cohomological field theory assumes nothing about push-forwards.
-/
import Canon.Lemmas.Supplements.UnitalCohFT.ForgetPush
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality

/-!
# Homogeneity and push-forwards

The law of homogeneity contains the push-forward of a class of the theory along the map forgetting
the last point.  On the Deligne–Mumford spaces, where every theory lives, push-forwards exist and
are unique: their coarse spaces are compact complex orbifolds, so the integrals pair perfectly.
Hence the push-forward in the law is never a default, and the law can be read with any class that
has the defining property.

## Main results

* `Supplements.existsUnique_isPushforward`: push-forwards into a stable space exist and are
  unique.
* `Supplements.forgetPush_eq_iff`: `UnitalCohFT.forgetPush` is the push-forward.
* `Supplements.isHomogeneous_iff_isPushforward`: the law asks that the class which it prescribes
  is a push-forward.
* `Supplements.isHomogeneous_iff_forall`: the law is the equation for every push-forward.
-/

open ModuliIntersectionData

namespace Supplements

variable {M : ModuliIntersectionData.{1}}

/-- **Push-forwards into the Deligne–Mumford spaces exist and are unique**, for every continuous
map, every functional on the source and every class, by Poincaré duality for the orbifold. -/
theorem existsUnique_isPushforward (hM : M.IsDeligneMumford) {g n : ℕ} (hs : 2 < 2 * g + n)
    {X : Type 1} [TopologicalSpace X] (f : C(X, M.space g n))
    (I : ComplexCohomology X →ₗ[ℂ] ℂ) (α : ComplexCohomology X) :
    ∃! β, IsPushforward f I (M.integral g n) α β := by
  obtain ⟨β, hβ⟩ := StableMappingClass.Recon.exists_isPushforward_space hM hs f I α
  exact ⟨β, hβ, fun β' hβ' => StableMappingClass.IsPushforward.unique
    (fun _ => StableMappingClass.Recon.eq_zero_of_integral_mul hM hs) hβ' hβ⟩

/-- On the Deligne–Mumford spaces `UnitalCohFT.forgetPush` is the push-forward. -/
theorem forgetPush_eq_iff (hM : M.IsDeligneMumford) {g n : ℕ} (h : 2 < 2 * g + n)
    {α : ComplexCohomology (M.space g (n + 1))} {β : ComplexCohomology (M.space g n)} :
    UnitalCohFT.forgetPush h α = β ↔
      IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β := by
  have e := existsUnique_isPushforward hM h (M.forget h) (M.integral g (n + 1)) α
  obtain ⟨β', hβ', -⟩ := id e
  rw [forgetPush_eq hβ' fun _ h' => e.unique h' hβ']
  exact ⟨fun h' => h' ▸ hβ', fun h' => e.unique hβ' h'⟩

/-- **Homogeneity by duality**: the class which the equation prescribes is a push-forward of
`Ω_{g,n+1}(v, r)`. -/
theorem isHomogeneous_iff_isPushforward {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {F : UnitalCohFT M V} {μ : Module.End ℂ V} {δ : ℂ} {r : V} :
    F.IsHomogeneous μ δ r ↔ ∀ (g n : ℕ) (h : 2 < 2 * g + n) (v : Fin n → V),
      IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
        (F.omega g (n + 1) (Fin.snoc v r))
        ((((g : ℂ) - 1) * δ) • F.omega g n v + ∑ i, F.omega g n (Function.update v i (μ (v i))) -
          ComplexCohomology.halfDegree (M.space g n) (F.omega g n v)) :=
  forall₄_congr fun _ _ h _ => by
    rw [← forgetPush_eq_iff F.isDeligneMumford h, eq_sub_iff_add_eq']

/-- **Homogeneity is the equation alone**: it holds exactly when the equation holds for every
class which is a push-forward of `Ω_{g,n+1}(v, r)`.  That there is one such class, and no other,
is no part of the hypothesis. -/
theorem isHomogeneous_iff_forall {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (F : UnitalCohFT M V) (μ : Module.End ℂ V) (δ : ℂ) (r : V) :
    F.IsHomogeneous μ δ r ↔ ∀ (g n : ℕ) (h : 2 < 2 * g + n) (v : Fin n → V) β,
      IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
        (F.omega g (n + 1) (Fin.snoc v r)) β →
      ComplexCohomology.halfDegree (M.space g n) (F.omega g n v) + β =
        (((g : ℂ) - 1) * δ) • F.omega g n v +
          ∑ i, F.omega g n (Function.update v i (μ (v i))) := by
  refine forall₄_congr fun g n h v => ?_
  simp only [← forgetPush_eq_iff F.isDeligneMumford h, forall_eq']

end Supplements
