/-
Cancellation of local diffeomorphisms.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Cancellation of local diffeomorphisms

If a local diffeomorphism `p` comes first, then `g` is a local diffeomorphism, or of class `C^n`, as
soon as `g ∘ p` is.

## Main results

* `IsLocalDiffeomorphAt.of_comp_right`: if `p` and `g ∘ p` are local diffeomorphisms at a point,
  so is `g` at its image.
* `IsLocalDiffeomorphAt.contMDiffAt_of_comp`: a map is smooth at the image of a point under a
  local diffeomorphism when its composite with the local diffeomorphism is smooth at the point.
-/

open scoped Manifold ContDiff
open Set Function Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : WithTop ℕ∞}

/-- Cancellation on the right: if `p` and `g ∘ p` are local diffeomorphisms at `x`, then `g` is a
local diffeomorphism at `p x`. -/
theorem IsLocalDiffeomorphAt.of_comp_right {p : M → M'} {g : M' → N} {x : M}
    (hp : IsLocalDiffeomorphAt I I' n p x) (hgp : IsLocalDiffeomorphAt I J n (g ∘ p) x) :
    IsLocalDiffeomorphAt I' J n g (p x) := by
  obtain ⟨Φ, hx, hΦ⟩ := hp
  obtain ⟨Ψ, hx', hΨ⟩ := hgp
  have hpx : p x = Φ x := hΦ hx
  refine ⟨Φ.symm.trans Ψ, ?_, ?_⟩
  · rw [hpx]
    refine ⟨Φ.map_source hx, ?_⟩
    change Φ.toPartialEquiv.symm (Φ x) ∈ Ψ.source
    rw [Φ.left_inv hx]
    exact hx'
  · rintro y ⟨hy, hy'⟩
    have h1 : Φ.toPartialEquiv.symm y ∈ Φ.source := Φ.toPartialEquiv.map_target hy
    have h2 : p (Φ.toPartialEquiv.symm y) = y := (hΦ h1).trans (Φ.right_inv hy)
    have h3 := hΨ hy'
    change g (p (Φ.toPartialEquiv.symm y)) = Ψ (Φ.toPartialEquiv.symm y) at h3
    rw [h2] at h3
    exact h3

/-- A map out of a manifold is of class `C^n` at the image of a point under a local
diffeomorphism as soon as its composite with the local diffeomorphism is of class `C^n` at the
point. -/
theorem IsLocalDiffeomorphAt.contMDiffAt_of_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H H' H'' : Type*}
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'}
    {I'' : ModelWithCorners 𝕜 E'' H''} {A B C : Type*} [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace B] [ChartedSpace H' B] [TopologicalSpace C] [ChartedSpace H'' C]
    {n : WithTop ℕ∞} {c : A → B} {f : B → C} {a : A} (hc : IsLocalDiffeomorphAt I I' n c a)
    (hf : ContMDiffAt I I'' n (f ∘ c) a) : ContMDiffAt I' I'' n f (c a) := by
  have h₁ : ContMDiffAt I' I'' n ((f ∘ c) ∘ hc.localInverse) (c a) := by
    refine ContMDiffAt.comp (c a) ?_ hc.localInverse_contMDiffAt
    rw [hc.localInverse_left_inv hc.localInverse_mem_target]
    exact hf
  refine h₁.congr_of_eventuallyEq ?_
  filter_upwards [hc.localInverse_eventuallyEq_right] with b hb
  exact (congrArg f hb).symm
