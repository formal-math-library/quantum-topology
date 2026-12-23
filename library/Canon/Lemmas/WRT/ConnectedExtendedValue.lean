/-
The values of a connected closed extended 3-manifold.
-/
import Canon.Lemmas.Skein.ImageClass
import Canon.Lemmas.WRT.PairTransport
import Canon.WRT.TQFT

/-!
# Values of connected closed extended 3-manifolds

The invariant `θ_p` of a connected closed 3-manifold with a framed link is the invariant of
Reshetikhin and Turaev, up to the power of `κ` that belongs to the weight.

## Main results

* `WRT.isExtendedValue_iff_exists_isPairValue`
-/

open scoped Manifold ContDiff
open BordismB Set TopologicalSpace

noncomputable section

namespace WRT

variable {p : ℕ} {A : ℂˣ} {E E' : ExtendedSurface} {X : ExtendedBordismB E E'}
  {L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}

/-- A 3-manifold and its greatest open subset have the same values. -/
private theorem exists_isPairValue_top_iff {v : ℂ} :
    (∃ (o : Manifold.Orientation (𝓡∂ (2 + 1)) (⊤ : Opens X.toBordismB.carrier))
      (K : Skein.FramedLink (𝓡∂ (2 + 1)) (⊤ : Opens X.toBordismB.carrier)),
        o.Preserves X.toBordismB.orientation Subtype.val ∧
          (K : Set (⊤ : Opens X.toBordismB.carrier)) =
            Subtype.val ⁻¹' (L : Set X.toBordismB.carrier) ∧ IsPairValue p A _ o K v) ↔
      IsPairValue p A X.toBordismB.carrier X.toBordismB.orientation L v := by
  let e : (⊤ : Opens X.toBordismB.carrier) ≃ₜ X.toBordismB.carrier := Homeomorph.Set.univ _
  refine ⟨fun ⟨o, K, ho, hK, h⟩ => h.of_homeomorph e contMDiff_subtype_val ho ?_, fun h => ?_⟩
  · rw [hK]
    exact (image_preimage_eq _ e.surjective).symm
  · have h1 := X.toBordismB.orientation.restrictOpens_preserves ⊤
    have h2 : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e.symm :=
      (ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_id
    have h3 := h1.of_inverse (g := e.symm) (fun _ => rfl)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero) (h2.mdifferentiable (by simp))
    exact ⟨_, ⟨_, Skein.FramedLink.exists_bands_image_of_preserves h2 e.symm.injective h3 L⟩, h1,
      e.symm.image_eq_preimage_symm _, h.of_homeomorph e.symm h2 h3 rfl⟩

/-- **The invariant of a connected closed extended 3-manifold** with a framed link is that of
Reshetikhin and Turaev of the manifold with the link, times `κ ^ n` for the weight `n`. -/
theorem isExtendedValue_iff_exists_isPairValue [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] [ConnectedSpace X.toBordismB.carrier] {z : ℂ} :
    IsExtendedValue p A X L z ↔
      ∃ v, IsPairValue p A X.toBordismB.carrier X.toBordismB.orientation L v ∧
        z = kappa p A ^ X.weight * v := by
  constructor
  · rintro ⟨-, -, n, U, v, hU, hd, hc, hv, rfl⟩
    obtain rfl : U = fun _ => ⊤ := funext fun i => Opens.ext <| univ_subset_iff.1 <|
      isPreconnected_univ.subset_left_of_subset_union (U i).2
        (isOpen_iUnion fun j => isOpen_iUnion fun _ : i ≠ j => (U j).2)
        (disjoint_iUnion₂_right.2 fun j h => Opens.coe_disjoint.2 (hd i j h))
        (fun x _ => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 (hc.superset (mem_univ x))
          by_cases h : i = j
          · exact .inl (h ▸ hj)
          · exact .inr (mem_iUnion₂.2 ⟨j, h, hj⟩))
        (by rw [univ_inter]; exact (hU i).nonempty)
    obtain ⟨i, -⟩ := mem_iUnion.1 (hc.superset (mem_univ (Classical.arbitrary _)))
    exact ⟨v i, exists_isPairValue_top_iff.1 (hv i), by
      rw [Fintype.prod_eq_single i fun j h => (top_ne_bot (disjoint_self.1 (hd j i h))).elim]⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨inferInstance, inferInstance, 1, fun _ => ⊤, fun _ => v, fun _ => isConnected_univ,
      fun i j h => (h (Subsingleton.elim i j)).elim, iUnion_const _,
      fun _ => exists_isPairValue_top_iff.2 hv, by simp⟩

end WRT
