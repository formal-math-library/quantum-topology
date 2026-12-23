/-
Isotopies of the boundary extend to the manifold.
-/
import Canon.Lemmas.Manifold3.GlueCollar
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# Isotopies of the boundary extend

An isotopy of the boundary of a compact manifold that starts at the identity is turned inside a
thin collar into a homeomorphism of the manifold: the slice at height `t` is moved by the stage
`1 - t / δ` of the isotopy.

## Main results

* `TopManifold.exists_homeomorph_of_boundary_isotopy`
-/

open Set Function Topology
open scoped unitInterval

namespace TopManifold

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- An isotopy of the boundary from the identity to `H 1` extends to a homeomorphism of the
compact manifold that agrees with `H 1` on the boundary and fixes the points outside a prescribed
open set containing the boundary. -/
theorem exists_homeomorph_of_boundary_isotopy (hX : IsTopologicalManifold n X)
    (H : I → boundary n X ≃ₜ boundary n X)
    (hH : Continuous fun p : I × boundary n X => H p.1 p.2) (h0 : ∀ y, H 0 y = y)
    {W : Set X} (hW : IsOpen W) (hbW : boundary n X ⊆ W) :
    ∃ ψ : X ≃ₜ X, (∀ y : boundary n X, ψ y = H 1 y) ∧ ∀ x ∉ W, ψ x = x := by
  have : T2Space X := hX.t2Space
  have : CompactSpace (boundary n X) := isCompact_iff_compactSpace.1
    (isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x).isCompact
  obtain ⟨k, hk, hk0, -, hkopen⟩ := exists_boundaryCollar hX
  -- a height below which the collar lies in `W`
  obtain ⟨U, V, -, hV, hU, h0V, hUV⟩ := generalized_tube_lemma
    (isCompact_univ (X := boundary n X)) (isCompact_singleton (x := (0 : I)))
    (hW.preimage k.continuous)
    (fun p hp => show k p ∈ W by
      rw [show p = (p.1, 0) from Prod.ext rfl hp.2, hk0]
      exact hbW p.1.2)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
  set δ : ℝ := min r 1 with hδ
  have hδ0 : 0 < δ := lt_min hr one_pos
  have hlow : ∀ p : boundary n X × I, (p.2 : ℝ) < δ → k p ∈ W := fun p hp =>
    hUV ⟨hU (mem_univ _), hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, show ((0 : I) : ℝ) = 0 from rfl,
        sub_zero, abs_of_nonneg p.2.2.1]
      exact hp.trans_le (min_le_left _ _))⟩
  let τ : I → I := fun t => projIcc 0 1 zero_le_one (1 - (t : ℝ) / δ)
  have hτ : Continuous τ := continuous_projIcc.comp (by fun_prop)
  have hτ0 : τ 0 = 1 := by simp [τ]
  have hτ1 : ∀ t : I, δ ≤ t → τ t = 0 := fun t ht =>
    projIcc_of_le_left _ (by rw [sub_nonpos, le_div_iff₀ hδ0, one_mul]; exact ht)
  let e : boundary n X × I ≃ boundary n X × I :=
    { toFun := fun p => (H (τ p.2) p.1, p.2)
      invFun := fun p => ((H (τ p.2)).symm p.1, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have he : Continuous e :=
    (hH.comp ((hτ.comp continuous_snd).prodMk continuous_fst)).prodMk continuous_snd
  have hopen : IsOpen (k '' {p : boundary n X × I | (p.2 : ℝ) < δ}) := by
    have hset : k '' {p : boundary n X × I | (p.2 : ℝ) < δ} =
        k '' {p | (p.2 : ℝ) < 1} ∩ (k '' {p | δ ≤ (p.2 : ℝ)})ᶜ := by
      ext x
      constructor
      · rintro ⟨p, hp : (p.2 : ℝ) < δ, rfl⟩
        exact ⟨⟨p, hp.trans_le (min_le_right _ _), rfl⟩,
          fun ⟨q, hq, hqp⟩ => (hk.injective hqp ▸ hq : δ ≤ (p.2 : ℝ)).not_gt hp⟩
      · rintro ⟨⟨p, -, rfl⟩, hp⟩
        exact ⟨p, show (p.2 : ℝ) < δ from lt_of_not_ge fun h => hp ⟨p, h, rfl⟩, rfl⟩
    rw [hset]
    exact hkopen.inter (hk.isClosedMap _
      (isClosed_le continuous_const (by fun_prop))).isOpen_compl
  obtain ⟨ψ, hψ, hψ'⟩ := Manifold3.GluePieces.exists_homeomorph_extend_fixing hk hopen
    (Continuous.homeoOfEquivCompactToT2 (f := e) he) (fun p hp => by
      show (H (τ p.2) p.1, p.2) = p
      rw [hτ1 p.2 (not_lt.1 hp), h0])
  refine ⟨ψ, fun y => ?_, fun x hx => ?_⟩
  · rw [← hk0 y, hψ, ← hk0 (H 1 y)]
    show k (H (τ 0) y, 0) = _
    rw [hτ0]
  · by_cases hxk : x ∈ range k
    · obtain ⟨p, rfl⟩ := hxk
      rw [hψ]
      show k (H (τ p.2) p.1, p.2) = k p
      rw [hτ1 p.2 (le_of_not_gt fun hlt => hx (hlow p hlt)), h0]
    · exact hψ' x hxk

end TopManifold
