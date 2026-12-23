import Canon.Other.Proofs.Lemmas.Manifold.PeriodicSurface.Quotient
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.MappingTorus
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification

/-!
# Seifert decompositions of mapping tori of periodic maps

The mapping torus of an orientation-preserving map of finite order of a connected closed surface
is connected and has a Seifert decomposition over the quotient of the surface, with at least
three cores.

## Main results

* `Canon.IsMappingTorus.connectedSpace`;
* `Canon.IsMappingTorus.exists_seifertDecomposition`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {S : ClosedOrientedManifold 2} {M : ClosedOrientedManifold 3}
  {f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier}

/-- The mapping torus of a map of a connected surface is connected. -/
theorem IsMappingTorus.connectedSpace [ConnectedSpace S.carrier] (h : IsMappingTorus M f) :
    ConnectedSpace M.carrier :=
  let ⟨_, hπ⟩ := h
  hπ.1.connectedSpace hπ.2.1.contMDiff.continuous

/-- A positive disc moved by an orientation-preserving diffeomorphism is one. -/
private theorem IsPositiveDiscChart.comp_diffeomorph {B B' : ClosedOrientedManifold 2}
    {χ : ℂ → B.carrier} (hχ : IsPositiveDiscChart B χ)
    {e : B.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ B'.carrier}
    (he : IsOrientationPreserving B.orientation B'.orientation e) :
    IsPositiveDiscChart B' (e ∘ χ) :=
  hχ.comp_left (e.injective.comp hχ.injective)
    fun _ => ⟨e.isLocalDiffeomorph _, he _⟩

/-- A mapping torus has a Seifert decomposition with at least three cores over a quotient of the
surface in which the rotation discs are radially wound discs. -/
theorem RotationDiscs.exists_seifertDecomposition_of_quotient [Nonempty S.carrier]
    (R : RotationDiscs f) (hf : IsOrientationPreserving S.orientation S.orientation f)
    (hm : 0 < orderOf (f.toEquiv : Equiv.Perm S.carrier)) {B : ClosedOrientedManifold 2}
    [ConnectedSpace B.carrier] {q : S.carrier → B.carrier} (hsurj : Surjective q)
    (hfib : ∀ x y, q x = q y ↔
      ∃ j : ℕ, ((f.toEquiv : Equiv.Perm S.carrier) ^ j) x = y)
    (hq : ∀ x ∉ R.centres, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ q x ∧
      PreservesOrientationAt S.orientation B.orientation q x)
    (hR : ∀ a, ∃ χ, IsPositiveDiscChart B χ ∧ ∀ z, q (R.disc a z) = χ (powTurn (R.p a) z))
    (hM : IsMappingTorus M f) : ∃ D : SeifertDecomposition M, 3 ≤ D.count := by
  obtain ⟨C⟩ := R.nonempty_fibreCoordinate hf hm
  obtain ⟨g, e, he⟩ := StandardSurface.exists_diffeomorph_standardSurface B
  obtain ⟨π₀, hπ⟩ := hM
  obtain ⟨D, -, hD⟩ := C.exists_seifertDecomposition (q := e ∘ q)
    (fun x y => e.injective.eq_iff.trans (hfib x y))
    (fun x hx => ⟨(hq x hx).1.comp _ _ (e.isLocalDiffeomorph _),
      PreservesOrientationAt.comp (he (q x)) (hq x hx).2 (e.mdifferentiable (by simp) _)
        ((hq x hx).1.mdifferentiableAt (by simp))⟩)
    hm (e.surjective.comp hsurj)
    (fun a => by
      obtain ⟨χ, hχ, hval⟩ := hR a
      exact ⟨e ∘ χ, hχ.comp_diffeomorph he, fun z => congrArg e (hval z)⟩)
    hπ
  exact ⟨D, hD ▸ C.three_le_count⟩

/-- The mapping torus of an orientation-preserving map of finite order of a connected closed
surface has a Seifert decomposition with at least three cores. -/
theorem IsMappingTorus.exists_seifertDecomposition [ConnectedSpace S.carrier]
    (hf : IsOrientationPreserving S.orientation S.orientation f) {m : ℕ} (hm : 1 ≤ m)
    (hfm : (f.toEquiv : Equiv.Perm S.carrier) ^ m = 1) (hM : IsMappingTorus M f) :
    ∃ D : SeifertDecomposition M, 3 ≤ D.count + 2 * D.genus := by
  obtain ⟨R⟩ := nonempty_rotationDiscs f hf hm hfm
  obtain ⟨B, q, hB, -, hsurj, hfib, hq, hR⟩ := R.exists_quotient hf hm hfm
  obtain ⟨D, hD⟩ := R.exists_seifertDecomposition_of_quotient hf
    (orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, hfm⟩)) hsurj hfib hq hR hM
  exact ⟨D, hD.trans (Nat.le_add_right _ _)⟩

end Canon

end
