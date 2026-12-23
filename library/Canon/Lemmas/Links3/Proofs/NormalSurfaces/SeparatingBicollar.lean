import Canon.NormalSurfaces.Crushing.Proofs.SurgeryFamily.Basic
import Canon.Published3.Topology.SeparatesComponent

/-!
# Bicollars of separating spheres

For a bicollared sphere in a Hausdorff space the ends of the bicollar lie on different sides of the
sphere exactly when the sphere separates the component that contains it in the official sense.

## Main results

* `Published3.Links.SeparatingBicollar.isSeparatingBicollar_iff`
-/

open Metric Set Topology

namespace Published3.Links.SeparatingBicollar

variable {W : Type} [TopologicalSpace W] [T2Space W]
  {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → W}

/-- **Separating spheres agree**: the ends of a bicollar are on different sides of its middle sphere
if and only if this sphere separates the component of the space in which it lies. -/
theorem isSeparatingBicollar_iff (hc : IsOpenEmbedding c) :
    NormalSurfaces.IsSeparatingBicollar c ↔ SeparatesComponent (range fun v => c (v, 0)) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.connectedSpace (isConnected_sphere KneserMilnor.one_lt_rank_space 0 zero_le_one)
  have hsub : ∀ p q, c q ∈ connectedComponent (c p) := fun p q =>
    (isPreconnected_range hc.continuous).subset_connectedComponent (mem_range_self p)
      (mem_range_self q)
  constructor
  · refine fun h => ⟨isConnected_range (hc.continuous.comp (by fun_prop)), ?_⟩
    rintro _ ⟨v, rfl⟩ hv
    exact h _ v v hv disjoint_sdiff_left
      ⟨hsub _ _, KneserMilnor.bicollar_notMem_middle hc.injective one_ne_zero⟩
      ⟨hsub _ _, KneserMilnor.bicollar_notMem_middle hc.injective (by norm_num)⟩
  · rintro ⟨-, h⟩ C v w hC hCS hv hw
    have : PreconnectedSpace (connectedComponent (c (v, 0))) :=
      Subtype.preconnectedSpace isPreconnected_connectedComponent
    let c₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → connectedComponent (c (v, 0)) :=
      fun q => ⟨c q, hsub _ q⟩
    have hc₀ : IsOpenEmbedding c₀ := ⟨hc.isEmbedding.codRestrict _ _, by
      convert hc.isOpen_range.preimage continuous_subtype_val
      ext x
      simp [c₀, Subtype.ext_iff]⟩
    have himage : Subtype.val '' (range fun v => c₀ (v, 0))ᶜ =
        connectedComponent (c (v, 0)) \ range fun v => c (v, 0) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, fun ⟨u, hu⟩ => hy ⟨u, Subtype.ext hu⟩⟩
      · exact fun hx => ⟨⟨x, hx.1⟩, fun ⟨u, hu⟩ => hx.2 ⟨u, congrArg Subtype.val hu⟩, rfl⟩
    obtain ⟨P, N, hP, hN, hPN, hu, -, -, hp, hn⟩ := KneserMilnor.exists_sides hc₀ fun hpre =>
      h _ ⟨v, rfl⟩ (himage ▸ hpre.image _ continuous_subtype_val.continuousOn)
    have hCD : C ⊆ connectedComponent (c (v, 0)) := by
      rw [connectedComponent_eq (hsub (v, 0) (v, 1))]
      exact hC.subset_connectedComponent hv
    have hC' : IsPreconnected (Subtype.val ⁻¹' C : Set (connectedComponent (c (v, 0)))) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 hCD]
      exact hC
    rcases hC'.subset_or_subset hP hN hPN (hu ▸ fun y hy ⟨u, hu⟩ =>
      disjoint_left.1 hCS hy ⟨u, congrArg Subtype.val hu⟩) with h | h
    · exact disjoint_left.1 hPN (h (show c₀ (w, -1) ∈ Subtype.val ⁻¹' C from hw))
        (hn w (-1) (by norm_num))
    · exact disjoint_left.1 hPN (hp v 1 one_pos)
        (h (show c₀ (v, 1) ∈ Subtype.val ⁻¹' C from hv))

end Published3.Links.SeparatingBicollar
