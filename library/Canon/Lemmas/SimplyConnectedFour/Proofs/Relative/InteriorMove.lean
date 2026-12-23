import Canon.Lemmas.Bordism.GluingDesc
import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Lemmas.Manifold.InteriorPush
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Bordism.Ends

/-!
# Moves in the interior of a piece of a gluing

The interior of the first piece of a gluing is open in it, simply connected when the piece is, and
a diffeomorphism of the gluing with compact support there comes from one of the piece which fixes
the ends.

## Main results

* `SimplyConnectedFour.simplyConnectedSpace_interior`: interiors of simply connected manifolds.
* `SimplyConnectedFour.isOpen_image_interior`: the interior of a piece is open in the gluing.
* `SimplyConnectedFour.exists_diffeomorph_of_support`: the move of the piece.
-/

open Set Function Filter Topology Manifold
open BordismB (IsGluing)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- **Interiors of simply connected manifolds** with an interior point are simply connected. -/
theorem simplyConnectedSpace_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (S : Type*) [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I 1 S]
    [SimplyConnectedSpace S] (hne : (I.interior S).Nonempty) :
    SimplyConnectedSpace ↥(I.interior S) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨⟨hne.to_subtype, fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩, fun ⟨x, hx⟩ γ => ?_⟩
  · obtain ⟨p⟩ := PathConnectedSpace.joined x y
    obtain ⟨h, hc, h0, hx0, hint, hK⟩ := exists_interiorPush hx (isCompact_range p.continuous)
    let q₁ : Path (⟨x, hx⟩ : I.interior S) ⟨h (1, y), hint 1 y hy⟩ :=
      { toFun := fun t => ⟨h (1, p t), hK _ (mem_range_self t)⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp [hx0])
        target' := Subtype.ext (by simp) }
    let q₂ : Path (⟨y, hy⟩ : I.interior S) ⟨h (1, y), hint 1 y hy⟩ :=
      { toFun := fun t => ⟨h (t, y), hint t y hy⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp [h0])
        target' := Subtype.ext (by simp) }
    exact ⟨q₁.trans q₂.symm⟩
  · let p : Path x x := γ.map continuous_subtype_val
    obtain ⟨P, P', hP, hP', hPP'⟩ := exists_path_interior_homotopic hx (p := p) (p' := Path.refl x)
      (fun t => (γ t).2) (fun _ => hx) (SimplyConnectedSpace.paths_homotopic p (Path.refl x))
    rwa [show P = γ from Path.ext (funext fun t => Subtype.ext (hP t)),
      show P' = Path.refl _ from Path.ext (funext fun t => Subtype.ext (hP' t))] at hPP'

variable {m : ℕ} {A L C : BordismB.ClosedOrientedManifold m} {W : BordismB A L}
  {Y : BordismB L C} {Z : BordismB A C} {j₁ : W.carrier → Z.carrier}
  {j₂ : Y.carrier → Z.carrier}

/-- An interior point of the first piece is off its seam. -/
theorem notMem_outSeam_of_isInteriorPoint {w : W.carrier}
    (hw : (𝓡∂ (m + 1)).IsInteriorPoint w) : w ∉ W.outCollar '' {p | p.1.1 0 = 0} := fun h =>
  ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hw
    (show w ∈ (𝓡∂ (m + 1)).boundary W.carrier by rw [W.boundary_eq]; exact Or.inr h)

/-- The interior of the first piece is open in the gluing. -/
theorem isOpen_image_interior (h : IsGluing W Y Z j₁ j₂) :
    IsOpen (j₁ '' (𝓡∂ (m + 1)).interior W.carrier) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨e, he, heq⟩ := h.isLocalDiffeomorphAt_left w (notMem_outSeam_of_isInteriorPoint hw)
  have hU : IsOpen (e.source ∩ (𝓡∂ (m + 1)).interior W.carrier) :=
    e.open_source.inter ((𝓡∂ (m + 1)).isOpen_interior (n := ∞) (by simp))
  rw [heq he]
  refine mem_of_superset ((e.toOpenPartialHomeomorph.isOpen_image_of_subset_source hU
    inter_subset_left).mem_nhds (mem_image_of_mem _ ⟨he, hw⟩)) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u, hu.2, heq hu.1⟩

/-- The map of the piece which follows a supported bijection of the gluing. -/
private theorem exists_map_of_support {f : Z.carrier → Z.carrier}
    (hinj : Injective f) {K : Set Z.carrier} (hK : K ⊆ j₁ '' (𝓡∂ (m + 1)).interior W.carrier)
    (hfix : ∀ z ∉ K, f z = z) :
    ∃ g : W.carrier → W.carrier, ∀ w, j₁ (g w) = f (j₁ w) := by
  have hr : ∀ w, f (j₁ w) ∈ range j₁ := fun w => by
    by_contra hw
    have h' : f (f (j₁ w)) = f (j₁ w) := hfix _ fun hc => hw (image_subset_range _ _ (hK hc))
    exact hw ⟨w, (hinj h').symm⟩
  choose g hg using hr
  exact ⟨g, hg⟩

/-- **A move of the piece**: a positive diffeomorphism of the gluing with compact support in the
interior of the first piece comes from one of the piece which fixes the ends. -/
theorem exists_diffeomorph_of_support (h : IsGluing W Y Z j₁ j₂)
    (φ : Z.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ Z.carrier)
    (hφ : Z.orientation.Preserves Z.orientation φ) {K : Set Z.carrier} (hKc : IsCompact K)
    (hK : K ⊆ j₁ '' (𝓡∂ (m + 1)).interior W.carrier) (hfix : ∀ z ∉ K, φ z = z) :
    ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier,
      W.orientation.Preserves W.orientation ψ ∧ (∀ w, j₁ (ψ w) = φ (j₁ w)) ∧
      (∀ a, ψ (W.inEnd a) = W.inEnd a) ∧ ∀ b, ψ (W.outEnd b) = W.outEnd b := by
  obtain ⟨g, hg⟩ := exists_map_of_support (f := ⇑φ) φ.injective hK hfix
  obtain ⟨g', hg'⟩ := exists_map_of_support (f := ⇑φ.symm) φ.symm.injective hK fun z hz => by
    conv_lhs => rw [← hfix z hz]
    exact φ.symm_apply_apply z
  have hbij : Bijective g :=
    ⟨fun u v he => h.injective_left (φ.injective (show φ (j₁ u) = φ (j₁ v) by rw [← hg, ← hg, he])),
      fun w => ⟨g' w, h.injective_left (by rw [hg, hg', φ.apply_symm_apply])⟩⟩
  have hid : ∀ w, j₁ w ∉ K → g w = w := fun w hw => h.injective_left (by rw [hg, hfix _ hw])
  have hev : ∀ w, j₁ w ∉ K → id =ᶠ[𝓝 w] g := fun w hw =>
    eventually_of_mem ((hKc.isClosed.isOpen_compl.preimage h.continuous_left).mem_nhds hw)
      fun u hu => (hid u hu).symm
  -- a point of the support and its image are interior
  have hint : ∀ w, j₁ w ∈ K → (𝓡∂ (m + 1)).IsInteriorPoint w ∧
      (𝓡∂ (m + 1)).IsInteriorPoint (g w) := by
    intro w hw
    obtain ⟨u, hu, he⟩ := hK hw
    refine ⟨h.injective_left he ▸ hu, ?_⟩
    by_cases hgw : j₁ (g w) ∈ K
    · obtain ⟨v, hv, he'⟩ := hK hgw
      exact h.injective_left he' ▸ hv
    · have : g (g w) = g w := hid _ hgw
      rw [hbij.1 this]
      exact h.injective_left he ▸ hu
  have hloc : IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ g := by
    intro w
    by_cases hw : j₁ w ∈ K
    · refine isLocalDiffeomorphAt_of_comp_left h.injective_left
        (h.isLocalDiffeomorphAt_left _ (notMem_outSeam_of_isInteriorPoint (hint w hw).2)) ?_
      rw [show j₁ ∘ g = φ ∘ j₁ from funext hg]
      exact IsLocalDiffeomorphAt.comp _ _
        (h.isLocalDiffeomorphAt_left _ (notMem_outSeam_of_isInteriorPoint (hint w hw).1))
        (φ.isLocalDiffeomorph _)
    · exact isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡∂ (m + 1)) W.carrier ∞).isLocalDiffeomorph w) (hev w hw)
  refine ⟨hloc.diffeomorphOfBijective hbij, fun w => ?_, hg, fun a => ?_, fun b => ?_⟩
  · show W.orientation.PreservesAt W.orientation g w
    by_cases hw : j₁ w ∈ K
    · have hi := notMem_outSeam_of_isInteriorPoint (hint w hw).1
      have hi' := notMem_outSeam_of_isInteriorPoint (hint w hw).2
      refine Manifold.Orientation.PreservesAt.of_comp_left (h.preservesAt_left _ hi') ?_
        ((h.isLocalDiffeomorphAt_left _ hi').mdifferentiableAt (by simp))
        ((hloc w).mdifferentiableAt (by simp))
      rw [show j₁ ∘ g = φ ∘ j₁ from funext hg]
      exact Manifold.Orientation.PreservesAt.comp (hφ _) (h.preservesAt_left w hi)
        (φ.contMDiff.mdifferentiableAt (by simp))
        ((h.isLocalDiffeomorphAt_left w hi).mdifferentiableAt (by simp))
    · exact (W.orientation.preservesAt_id w).congr_of_eventuallyEq (hev w hw)
  · refine hid _ fun hc => ?_
    exact ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint _ hc).1
      (BordismB.inEnd_mem_boundary W a)
  · refine hid _ fun hc => ?_
    exact ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint _ hc).1
      (BordismB.outEnd_mem_boundary W b)

end SimplyConnectedFour
