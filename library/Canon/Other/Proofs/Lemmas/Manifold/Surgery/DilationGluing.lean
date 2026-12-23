import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DilationWindow

/-!
# Surgery in the product of circle and sphere on a link in a shell

A link in the shell between the radii `2` and `2 exp (2π)` is a link in the product of circle and
sphere. Open gluings of surgery on it there, with the shape of those on a link in the sphere.

## Main definitions

* `Canon.CircleSurgery.IsDilationGluing`

## Main results

* `Canon.CircleSurgery.shellProj_injOn`
* `Canon.CircleSurgery.IsDilationGluing.image_subset`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Real Function

namespace Canon.CircleSurgery

/-- The open shell between the radii `2` and `2 exp (2π)`, one period of the dilation. -/
def periodShell : Set (EuclideanSpace ℝ (Fin 3)) := {v | 2 < ‖v‖ ∧ ‖v‖ < 2 * exp (2 * π)}

lemma isOpen_periodShell : IsOpen periodShell :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma periodShell_ne_zero {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ periodShell) : v ≠ 0 :=
  norm_pos_iff.1 (lt_trans two_pos hv.1)

/-- The projection is injective on a period. -/
theorem shellProj_injOn : InjOn shellProj periodShell := by
  intro v hv w hw h
  obtain ⟨k, rfl⟩ := (shellProj_eq_iff (periodShell_ne_zero hv) (periodShell_ne_zero hw)).1 h
  obtain ⟨hv2, hv3⟩ := hv
  obtain ⟨hw2, hw3⟩ := hw
  rw [norm_smul, norm_of_nonneg (exp_pos _).le] at hw2 hw3
  have hn : (0 : ℝ) < ‖v‖ := by linarith
  have h1 : exp ((k : ℝ) * (2 * π)) < exp (2 * π) := by
    by_contra hle
    have := mul_le_mul (not_lt.1 hle) hv2.le two_pos.le (exp_pos _).le
    nlinarith
  have h2 : exp (-(2 * π)) < exp ((k : ℝ) * (2 * π)) := by
    rw [exp_neg, inv_lt_iff_one_lt_mul₀ (exp_pos _)]
    nlinarith [exp_pos ((k : ℝ) * (2 * π))]
  obtain rfl : k = 0 := by
    have h1' : (k : ℝ) < 1 := by nlinarith [exp_lt_exp.1 h1, pi_pos]
    have h2' : (-1 : ℝ) < k := by nlinarith [exp_lt_exp.1 h2, pi_pos]
    norm_cast at h1' h2'
    omega
  simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The maps `E` and `σ i` exhibit the oriented manifold `M` as the result of surgery on the link
`L` of the shell seen in the product of circle and sphere, along the tubes `τ i`: the analogue of
`Link.IsSurgeryGluing` with the projection of the shell in place of the chart of the sphere. -/
structure IsDilationGluing (o : ManifoldOrientation (𝓡 3) M) (L : Link)
    (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (E : CircleTimesSphere → M)
    (σ : Fin L.numComponents → ℝ × ℂ → M) : Prop where
  tubes : L.IsOpenTubeFamily τ
  tube_mem : ∀ i p, τ i p ∈ periodShell
  exterior_localDiffeomorph : ∀ x ∉ shellProj '' L.image,
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ E x
  exterior_injOn : InjOn E (shellProj '' L.image)ᶜ
  exterior_oriented : ∀ x ∉ shellProj '' L.image, PreservesOrientationAt flatOrientation o E x
  solid_localDiffeomorph : ∀ i p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (σ i) p
  solid_periodic : ∀ i t z, σ i (t + 1, z) = σ i (t, z)
  gluing : ∀ i t u, ∀ r : ℝ, 0 < r →
    σ i (t, r * unitPoint u) = E (shellProj (τ i (u, r * unitPoint t)))
  core_eq_imp : ∀ i j s t, σ i (s, 0) = σ j (t, 0) → i = j ∧ ∃ k : ℤ, t = s + k
  core_notMem : ∀ i t, σ i (t, 0) ∉ E '' (shellProj '' L.image)ᶜ
  cover : ∀ y, y ∈ E '' (shellProj '' L.image)ᶜ ∨ ∃ i t, σ i (t, 0) = y

namespace IsDilationGluing

variable {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {E : CircleTimesSphere → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- The link lies in the shell. -/
theorem image_subset (h : IsDilationGluing o L τ E σ) : L.image ⊆ periodShell := fun z hz => by
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
  exact h.tubes.core i t ▸ h.tube_mem i (t, 0)

/-- The link is closed in the product of circle and sphere. -/
theorem isClosed_image (h : IsDilationGluing o L τ E σ) : IsClosed (shellProj '' L.image) :=
  ((L.isCompact_image).image_of_continuousOn fun _ hv =>
    (isLocalDiffeomorphAt_shellProj
      (periodShell_ne_zero (h.image_subset hv))).contMDiffAt.continuousAt.continuousWithinAt
    ).isClosed

/-- A point of the shell goes to the link exactly if it is on the link. -/
theorem shellProj_mem_iff (h : IsDilationGluing o L τ E σ) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ periodShell) : shellProj v ∈ shellProj '' L.image ↔ v ∈ L.image :=
  shellProj_injOn.mem_image_iff h.image_subset hv

end IsDilationGluing

end Canon.CircleSurgery

end
