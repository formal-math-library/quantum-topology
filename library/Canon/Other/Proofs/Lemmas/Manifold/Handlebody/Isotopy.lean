import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.Splitting

/-!
# Isotopies of the boundary extend over a handlebody

A handlebody is the side below a middle surface of a flow on the three-sphere, where the boundary
has a collar. An isotopy of the boundary is run backwards along the collar, so that its end extends
to a homeomorphism of the handlebody.

## Main results

* `IsHandlebody.exists_homeomorph_eq_of_isotopy`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon

namespace HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- The end of an isotopy of the level zero extends over the side below it. -/
theorem exists_homeomorph_sideBelow_eq {ψ : ℝ → m.surface.carrier → m.surface.carrier}
    (hψ : Continuous fun p : ℝ × m.surface.carrier => ψ p.1 p.2) (hbij : ∀ t, Bijective (ψ t))
    (h0 : ψ 0 = id) :
    ∃ h : m.sideBelow 0 ≃ₜ m.sideBelow 0, ∀ p,
      (h ⟨m.collar (p, 0), m.collar_mem_sideBelow_iff.2 le_rfl⟩ : M.carrier) =
        m.collar (ψ 1 p, 0) := by
  classical
  have := m.connectedSpace
  have : Nonempty (m.surface.carrier × ℝ) := inferInstance
  let ν : m.surface.carrier × ℝ → m.surface.carrier × ℝ :=
    fun z => (ψ (max 0 (min 1 (z.2 + 1))) z.1, z.2)
  have hν : Bijective ν := by
    refine ⟨fun z w h => ?_, fun w => ?_⟩
    · have h2 : z.2 = w.2 := (congrArg Prod.snd h :)
      refine Prod.ext ((hbij _).1 (?_ : ψ (max 0 (min 1 (z.2 + 1))) z.1 = ψ _ w.1)) h2
      exact (congrArg Prod.fst h).trans (by rw [h2])
    · obtain ⟨q, hq⟩ := (hbij (max 0 (min 1 (w.2 + 1)))).2 w.1
      exact ⟨(q, w.2), Prod.ext hq rfl⟩
  let f : M.carrier → M.carrier := fun x =>
    if x ∈ range m.collar then m.collar (ν (invFun m.collar x)) else x
  have hf : ∀ z, f (m.collar z) = m.collar (ν z) := fun z => by
    simp only [f, if_pos (mem_range_self z), leftInverse_invFun m.injective z]
  have hid : ∀ x ∈ H.lowGraph ∪ m.collar '' (univ ×ˢ Iio (-1 : ℝ)), f x = x := by
    rintro x (hx | ⟨⟨p, t⟩, ⟨-, ht : t < -1⟩, rfl⟩)
    · exact if_neg fun h => (m.mem_range_iff.1 h).1 hx
    · rw [hf]
      simp only [ν]
      rw [min_eq_right (by linarith), max_eq_left (by linarith), h0, id]
  have hemb : Topology.IsOpenEmbedding m.collar :=
    m.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective m.injective
  have hcont : ContinuousOn f (m.sideBelow 0) := by
    refine fun x hx => ContinuousAt.continuousWithinAt ?_
    by_cases hr : x ∈ range m.collar
    · obtain ⟨z, rfl⟩ := hr
      rw [← hemb.continuousAt_iff, show f ∘ m.collar = m.collar ∘ ν from funext hf]
      exact (hemb.continuous.comp
        ((hψ.comp (f := fun z : m.surface.carrier × ℝ => (max 0 (min 1 (z.2 + 1)), z.1))
          (by fun_prop)).prodMk continuous_snd)).continuousAt
    · rcases hx with hx | hx
      · exact continuousAt_id.congr (Filter.eventuallyEq_of_mem
          ((m.isOpen_lowSide_shift (-1)).mem_nhds (.inl hx)) fun y hy => (hid y hy).symm)
      · exact absurd (image_subset_range _ _ hx) hr
  have hmaps : ∀ x ∈ m.sideBelow 0, f x ∈ m.sideBelow 0 := by
    intro x hx
    by_cases hr : x ∈ range m.collar
    · obtain ⟨z, rfl⟩ := hr
      rw [hf]
      have hz : z.2 ≤ 0 := m.collar_mem_sideBelow_iff.1 hx
      exact m.collar_mem_sideBelow_iff.2 hz
    · simpa only [f, if_neg hr] using hx
  have hinj : Injective f := fun x y hxy => by
    by_cases hx : x ∈ range m.collar <;> by_cases hy : y ∈ range m.collar
    · obtain ⟨z, rfl⟩ := hx
      obtain ⟨w, rfl⟩ := hy
      rw [hf, hf] at hxy
      rw [hν.1 (m.injective hxy)]
    · simp only [f, if_pos hx, if_neg hy] at hxy
      exact absurd (hxy ▸ mem_range_self _) hy
    · simp only [f, if_neg hx, if_pos hy] at hxy
      exact absurd (hxy.symm ▸ mem_range_self _) hx
    · simpa only [f, if_neg hx, if_neg hy] using hxy
  have hsurj : ∀ y ∈ m.sideBelow 0, ∃ x ∈ m.sideBelow 0, f x = y := fun y hy => by
    by_cases hr : y ∈ range m.collar
    · obtain ⟨z, rfl⟩ := hr
      obtain ⟨w, rfl⟩ := hν.2 z
      have hw : (ν w).2 ≤ 0 := m.collar_mem_sideBelow_iff.1 hy
      exact ⟨m.collar w, m.collar_mem_sideBelow_iff.2 hw, hf w⟩
    · exact ⟨y, hy, if_neg hr⟩
  have : CompactSpace (m.sideBelow 0) :=
    isCompact_iff_compactSpace.1 (m.isCompact_sideBelow 0)
  let F : m.sideBelow 0 → m.sideBelow 0 := fun x => ⟨f x, hmaps x x.2⟩
  have hF : Bijective F := ⟨fun x y h => Subtype.ext (hinj (congrArg Subtype.val h)), fun y => by
    obtain ⟨x, hx, e⟩ := hsurj y y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF)
    (hcont.domRestrict.subtype_mk _), fun p => ?_⟩
  show f (m.collar (p, 0)) = _
  rw [hf]
  simp [ν]

end HeegaardFlow.MiddleSurface

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- An isotopy of the boundary of a handlebody extends to it at its end. -/
theorem IsHandlebody.exists_homeomorph_eq_of_isotopy {g : ℕ} {V F : Set M}
    (hV : IsHandlebody g V) (hF : Subtype.val '' manifoldBoundary 3 V = F) {Φ : ℝ → F → F}
    (hΦ : Continuous fun p : ℝ × F => Φ p.1 p.2) (hbij : ∀ t, Bijective (Φ t)) (h0 : Φ 0 = id) :
    ∃ h : V ≃ₜ V, (∀ v, (h v : M) ∈ F ↔ (v : M) ∈ F) ∧
      ∀ (v : V) (hv : (v : M) ∈ F), (h v : M) = Φ 1 ⟨v, hv⟩ := by
  obtain ⟨H, hH⟩ := exists_heegaardFlow_sphere g
  have : ConnectedSpace orientedSphereThree.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  obtain ⟨m⟩ := H.nonempty_middleSurface
  have hg : (H.zeros 1).card = g := by
    have := H.card_zeros_zero
    simp only [LinearZeroFlow.genus] at hH
    omega
  obtain ⟨χ₀⟩ := hV
  obtain ⟨χ₁⟩ := hg ▸ m.isHandlebody_sideBelow 0
  let χ : V ≃ₜ m.sideBelow 0 := χ₀.trans χ₁.symm
  have hiff : ∀ v : V, (v : M) ∈ F ↔
      (χ v : orientedSphereThree.carrier) ∈ m.collar '' (univ ×ˢ {0}) := fun v => by
    rw [← hF, ← (m.isTopologicalManifoldWithBoundary_sideBelow 0).2,
      ← image_manifoldBoundary χ, Subtype.val_injective.mem_set_image,
      Subtype.val_injective.mem_set_image, χ.injective.mem_set_image]
  have hFV : F ⊆ V := hF ▸ Subtype.coe_image_subset _ _
  have hpt : ∀ p : m.surface.carrier, m.collar (p, 0) ∈ m.sideBelow 0 := fun p => by
    have := m.connectedSpace
    exact m.collar_mem_sideBelow_iff.2 le_rfl
  let τ : m.surface.carrier → F := fun p => ⟨χ.symm ⟨m.collar (p, 0), hpt p⟩,
    (hiff _).2 ⟨(p, 0), ⟨trivial, rfl⟩, by rw [χ.apply_symm_apply]⟩⟩
  have hτ : Bijective τ := by
    refine ⟨fun p q h => ?_, fun x => ?_⟩
    · have h' := χ.symm.injective (Subtype.ext (congrArg Subtype.val h :))
      exact congrArg Prod.fst (m.injective (congrArg Subtype.val h'))
    · obtain ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, hp⟩ := (hiff ⟨x, hFV x.2⟩).1 x.2
      refine ⟨p, Subtype.ext ?_⟩
      show ((χ.symm ⟨m.collar (p, 0), hpt p⟩ : V) : M) = x
      rw [show (⟨m.collar (p, 0), hpt p⟩ : m.sideBelow 0) = χ ⟨x, hFV x.2⟩ from Subtype.ext hp,
        χ.symm_apply_apply]
  let σ : m.surface.carrier ≃ₜ F := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective τ hτ) ((continuous_subtype_val.comp (χ.symm.continuous.comp
      ((m.isLocalDiffeomorph.contMDiff.continuous.comp
        (continuous_id.prodMk continuous_const)).subtype_mk _))).subtype_mk _)
  obtain ⟨h, hh⟩ := m.exists_homeomorph_sideBelow_eq
    (ψ := fun t p => σ.symm (Φ t (σ p)))
    (σ.symm.continuous.comp (hΦ.comp (continuous_fst.prodMk (σ.continuous.comp continuous_snd))))
    (fun t => σ.symm.bijective.comp ((hbij t).comp σ.bijective))
    (funext fun p => by simp [h0])
  have key : ∀ p, (χ.trans (h.trans χ.symm)) ⟨τ p, hFV (τ p).2⟩ =
      ⟨Φ 1 (τ p), hFV (Φ 1 (τ p)).2⟩ := fun p => by
    refine χ.injective ?_
    simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    refine Subtype.ext ?_
    have e1 : χ ⟨τ p, hFV (τ p).2⟩ = ⟨m.collar (p, 0), hpt p⟩ := χ.apply_symm_apply _
    rw [e1]
    refine (hh p).trans (congrArg Subtype.val (?_ : (⟨_, hpt _⟩ : m.sideBelow 0) = _))
    rw [← χ.apply_symm_apply ⟨_, hpt (σ.symm (Φ 1 (σ p)))⟩]
    exact congrArg χ (Subtype.ext (congrArg Subtype.val (σ.apply_symm_apply (Φ 1 (τ p))) :))
  have hval : ∀ (v : V) (hv : (v : M) ∈ F),
      ((χ.trans (h.trans χ.symm)) v : M) = Φ 1 ⟨v, hv⟩ := fun v hv => by
    obtain ⟨p, hp⟩ := hτ.2 ⟨v, hv⟩
    obtain rfl : (⟨τ p, hFV (τ p).2⟩ : V) = v := Subtype.ext (congrArg Subtype.val hp :)
    exact congrArg Subtype.val (key p)
  refine ⟨χ.trans (h.trans χ.symm), fun v => ⟨fun hv => ?_, fun hv => ?_⟩, hval⟩
  · obtain ⟨y, hy⟩ := (hbij 1).2 ⟨_, hv⟩
    have e : (χ.trans (h.trans χ.symm)) ⟨y, hFV y.2⟩ = (χ.trans (h.trans χ.symm)) v :=
      Subtype.ext ((hval _ y.2).trans (congrArg Subtype.val hy))
    exact (χ.trans (h.trans χ.symm)).injective e ▸ y.2
  · rw [hval v hv]
    exact (Φ 1 ⟨v, hv⟩).2

end Canon
