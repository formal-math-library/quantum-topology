import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Transport
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Disc

/-!
# Surgery on a summand of a connected sum

Surgery on a framed link in one summand of a connected sum, away from the disc, gives the
connected sum of the surgered summand with the other one.

## Main results

* `Canon.IsOrientedConnectedSumBy.isOpenPush₁`: a punctured summand is pushed into the sum;
* `Canon.IsFramedSurgeryGluing.isOrientedDisc`: a disc off the link is carried to a disc;
* `Canon.IsFramedSurgeryGluing.isFramedSurgery_connectedSum`: surgery on a summand.
-/

noncomputable section

open Set Topology Function Filter Metric
open scoped Manifold ContDiff

namespace Canon

open UnknotTube (V)

variable {M M' X Q Q' : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace M'] [ChartedSpace V M'] [IsManifold (𝓡 3) ∞ M']
  [TopologicalSpace X] [ChartedSpace V X] [IsManifold (𝓡 3) ∞ X]
  [TopologicalSpace Q] [ChartedSpace V Q] [IsManifold (𝓡 3) ∞ Q]
  [TopologicalSpace Q'] [ChartedSpace V Q'] [IsManifold (𝓡 3) ∞ Q']
  {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) M'}
  {oX : ManifoldOrientation (𝓡 3) X} {oQ : ManifoldOrientation (𝓡 3) Q}
  {oQ' : ManifoldOrientation (𝓡 3) Q'}

/-- The first punctured summand of a connected sum is pushed into the sum by any map extending
the inclusion. -/
theorem IsOrientedConnectedSumBy.isOpenPush₁ {i₁ : V → M} {i₂ : V → X}
    {ψ₁ : puncturedAt (𝓡 3) (i₁ 0) → Q} {ψ₂ : puncturedAt (𝓡 3) (i₂ 0) → Q}
    (h : IsOrientedConnectedSumBy o oX oQ i₁ i₂ ψ₁ ψ₂) {F : M → Q}
    (hF : ∀ a : puncturedAt (𝓡 3) (i₁ 0), F a = ψ₁ a) :
    IsOpenPush o oQ {i₁ 0}ᶜ F := by
  have hF' : F ∘ Subtype.val = ψ₁ := funext hF
  have hl : ∀ a : puncturedAt (𝓡 3) (i₁ 0), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F a := fun a =>
    ((puncturedAt (𝓡 3) (i₁ 0)).isLocalDiffeomorph_val a).of_comp_right
      (hF' ▸ h.isLocalDiffeomorph₁ a)
  refine ⟨(puncturedAt (𝓡 3) (i₁ 0)).isOpen, fun a ha b hb e => ?_, fun a ha => hl ⟨a, ha⟩,
    fun a ha => ?_⟩
  · exact congrArg Subtype.val (h.injective₁ (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩)
      ((hF ⟨a, ha⟩).symm.trans (e.trans (hF ⟨b, hb⟩))))
  · exact PreservesOrientationAt.of_comp_right (g := F) (x := (⟨a, ha⟩ : puncturedAt (𝓡 3) (i₁ 0)))
      (o.isOrientationPreserving_restrict _ _) (hF' ▸ h.orientation₁ _)
      ((hl ⟨a, ha⟩).mdifferentiableAt (by simp))
      (((puncturedAt (𝓡 3) (i₁ 0)).isLocalDiffeomorph_val _).mdifferentiableAt (n := ∞) (by simp))

namespace IsFramedSurgeryGluing

variable {ι : Type*} {τ : ι → Circle × ℂ → M} {σ : ι → Circle × ℂ → M'} {ψ : M → M'}

/-- A disc off the link is carried by the gluing to a disc. -/
theorem isOrientedDisc [T2Space M] (g : IsFramedSurgeryGluing o o' τ σ ψ) {j : V → M}
    (hj : IsOrientedDisc o j) (hd : range j ⊆ (⋃ i, coreCircle (τ i))ᶜ) :
    IsOrientedDisc o' (ψ ∘ j) := by
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (ψ ∘ j) := fun v =>
    (hj.isLocalDiffeomorph v).comp (K := 𝓡 3) (P := M')
      (g.isLocalDiffeomorphAt (hd (mem_range_self v)))
  refine .of_isOrientationPreserving (.of_continuous_injective_isOpenMap hl.contMDiff.continuous
    (fun v w e => hj.isOpenEmbedding.injective
      (g.injOn (hd (mem_range_self v)) (hd (mem_range_self w)) e)) hl.isOpenMap) hl fun v => ?_
  exact (g.preservesOrientationAt (hd (mem_range_self v))).comp (hj.preservesOrientationAt v)
    ((g.isLocalDiffeomorphAt (hd (mem_range_self v))).mdifferentiableAt (by simp))
    ((hj.isLocalDiffeomorph v).mdifferentiableAt (by simp))

/-- Surgery on a link in a summand away from the disc gives the sum of the surgered summand with
the other one. -/
theorem isFramedSurgery_connectedSum [T2Space M] (g : IsFramedSurgeryGluing o o' τ σ ψ)
    {j : V → M} {i₂ : V → X} {ψ₁ : puncturedAt (𝓡 3) (j 0) → Q}
    {ψ₂ : puncturedAt (𝓡 3) (i₂ 0) → Q} (h : IsOrientedConnectedSumBy o oX oQ j i₂ ψ₁ ψ₂)
    {φ₁ : puncturedAt (𝓡 3) ((ψ ∘ j) 0) → Q'} {φ₂ : puncturedAt (𝓡 3) (i₂ 0) → Q'}
    (h' : IsOrientedConnectedSumBy o' oX oQ' (ψ ∘ j) i₂ φ₁ φ₂)
    (hd : range j ⊆ (⋃ i, coreCircle (τ i))ᶜ) (hj0 : ∀ i, j 0 ∉ range (τ i)) {F : M → Q}
    (hF : ∀ a : puncturedAt (𝓡 3) (j 0), F a = ψ₁ a) :
    IsFramedSurgery oQ oQ' fun i => F ∘ τ i := by
  classical
  have hj' : j 0 ∈ (⋃ i, coreCircle (τ i))ᶜ := hd (mem_range_self 0)
  have hne : Nonempty Q' := ⟨φ₁ ⟨(ψ ∘ j) (EuclideanSpace.single 0 1), fun e => by
    simpa using (g.isOrientedDisc h.disc₁ hd).isOpenEmbedding.injective (mem_singleton_iff.1 e)⟩⟩
  let G : M' → Q' := fun c =>
    if hc : c = ψ (j 0) then Classical.arbitrary Q' else φ₁ ⟨c, hc⟩
  have hG : ∀ c : puncturedAt (𝓡 3) ((ψ ∘ j) 0), G c = φ₁ c := fun c => dif_neg c.2
  have pF := h.isOpenPush₁ hF
  have pG := h'.isOpenPush₁ hG
  set U := (⋃ i, coreCircle (τ i))ᶜ with hU
  set C := (⋃ i, coreCircle (F ∘ τ i)) with hC
  have hψ0 : ∀ {a : puncturedAt (𝓡 3) (j 0)}, (a : M) ∈ U → ψ a ∈ ({(ψ ∘ j) 0}ᶜ : Set M') :=
    fun {a} ha e => a.2 (g.injOn ha hj' e)
  -- points of the two pieces
  have hτ0 : ∀ i, range (τ i) ⊆ ({j 0}ᶜ : Set M) := fun i a ha e =>
    hj0 i (mem_singleton_iff.1 e ▸ ha)
  have hC' : C = F '' ⋃ i, coreCircle (τ i) := by
    rw [hC, image_iUnion]
    exact iUnion_congr fun i => range_comp F fun z => τ i (z, 0)
  have hmem₁ : ∀ a : puncturedAt (𝓡 3) (j 0), ψ₁ a ∈ Cᶜ ↔ (a : M) ∈ U := fun a => by
    rw [hC', mem_compl_iff, hU, mem_compl_iff, ← hF a]
    refine not_congr ⟨fun ⟨b, hb, e⟩ => ?_, mem_image_of_mem F⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hb
    exact pF.injOn (hτ0 i (coreCircle_subset_range _ hi)) a.2 e ▸ hb
  have hmem₂ : ∀ b, ψ₂ b ∈ Cᶜ := fun b hb => by
    rw [hC'] at hb
    obtain ⟨a, ha, e⟩ := hb
    obtain ⟨i, hi⟩ := mem_iUnion.1 ha
    obtain ⟨u, -, t, -, hu, -⟩ := (h.eq_iff ⟨a, hτ0 i (coreCircle_subset_range _ hi)⟩ b).1
      ((hF _).symm.trans e)
    exact hd ⟨t • u, hu.symm⟩ ha
  have hglue : ∀ (a : puncturedAt (𝓡 3) (j 0)) b (ha : (a : M) ∈ U),
      ψ₁ a = ψ₂ b ↔ φ₁ ⟨ψ a, hψ0 ha⟩ = φ₂ b := fun a b ha => by
    rw [h.eq_iff, h'.eq_iff]
    refine exists_congr fun u => and_congr_right fun _ => exists_congr fun t =>
      and_congr_right fun _ => and_congr_left fun _ => ?_
    exact ⟨fun e => congrArg ψ e, fun e => g.injOn ha (hd (mem_range_self _)) e⟩
  -- the gluing map of the sums
  have hex : ∀ x : Q, ∃ y, (∀ a, ψ₁ a = x → (a : M) ∈ U → G (ψ a) = y) ∧
      ∀ b, ψ₂ b = x → φ₂ b = y := fun x => by
    by_cases hx : x ∈ range ψ₂
    · obtain ⟨b, rfl⟩ := hx
      exact ⟨φ₂ b, fun a e ha => (hG ⟨ψ a, hψ0 ha⟩).trans ((hglue a b ha).1 e),
        fun b' e => by rw [h.injective₂ e]⟩
    · obtain ⟨a, rfl⟩ := (h.exists_eq x).resolve_right hx
      exact ⟨G (ψ a), fun a' e _ => by rw [h.injective₁ e], fun b e => absurd ⟨b, e⟩ hx⟩
  choose Ψ hΨ₁ hΨ₂ using hex
  have hval₁ : ∀ a : puncturedAt (𝓡 3) (j 0), (a : M) ∈ U → Ψ (ψ₁ a) = G (ψ a) :=
    fun a ha => (hΨ₁ _ a rfl ha).symm
  have hval₂ : ∀ b, Ψ (ψ₂ b) = φ₂ b := fun b => (hΨ₂ _ b rfl).symm
  have hcases : ∀ x ∈ Cᶜ, (∃ a, ψ₁ a = x ∧ (a : M) ∈ U) ∨ ∃ b, ψ₂ b = x := fun x hx =>
    (h.exists_eq x).imp_left fun ⟨a, e⟩ => ⟨a, e, (hmem₁ a).1 (e ▸ hx)⟩
  have hΨ : ∀ x ∈ Cᶜ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ x ∧
      PreservesOrientationAt oQ oQ' Ψ x := fun x hx => by
    rcases hcases x hx with ⟨a, rfl, ha⟩ | ⟨b, rfl⟩
    · have hg := pG.isLocalDiffeomorphAt _ (hψ0 ha)
      have hl := g.isLocalDiffeomorphAt ha
      have hv : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
          (Subtype.val : puncturedAt (𝓡 3) (j 0) → M) a :=
        (puncturedAt (𝓡 3) (j 0)).isLocalDiffeomorph_val a
      have he : Ψ ∘ ψ₁ =ᶠ[𝓝 a] G ∘ ψ ∘ Subtype.val := by
        filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
          (g.isOpen_compl_core.mem_nhds ha)] with z hz
        exact hval₁ z hz
      have hc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (G ∘ ψ ∘ Subtype.val) a :=
        (hv.comp (K := 𝓡 3) (P := M') hl).comp (K := 𝓡 3) (P := Q') hg
      have hd' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ (ψ₁ a) :=
        (h.isLocalDiffeomorph₁ a).of_comp_right (hc.congr_of_eventuallyEq he)
      refine ⟨hd', PreservesOrientationAt.of_comp_right (g := Ψ) (h.orientation₁ a) ?_
        (hd'.mdifferentiableAt (by simp))
        ((h.isLocalDiffeomorph₁ a).mdifferentiableAt (by simp))⟩
      refine PreservesOrientationAt.congr ?_ he
      exact PreservesOrientationAt.comp (f := ψ ∘ Subtype.val) (g := G)
        (pG.preservesOrientationAt _ (hψ0 ha))
        ((g.preservesOrientationAt ha).comp (o.isOrientationPreserving_restrict _ a)
          (hl.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp)))
        (hg.mdifferentiableAt (by simp))
        ((hv.comp (K := 𝓡 3) (P := M') hl).mdifferentiableAt (by simp))
    · have he : Ψ ∘ ψ₂ = φ₂ := funext hval₂
      have hd' := (h.isLocalDiffeomorph₂ b).of_comp_right (he ▸ h'.isLocalDiffeomorph₂ b)
      exact ⟨hd', PreservesOrientationAt.of_comp_right (g := Ψ) (h.orientation₂ b)
        (he ▸ h'.orientation₂ b) (hd'.mdifferentiableAt (by simp))
        ((h.isLocalDiffeomorph₂ b).mdifferentiableAt (by simp))⟩
  -- the new tubes
  have hσ0 : ∀ i, range (σ i) ⊆ ({(ψ ∘ j) 0}ᶜ : Set M') := by
    rintro i _ ⟨q, rfl⟩ e
    rw [mem_singleton_iff] at e
    by_cases hq : q.2 = 0
    · exact g.map_notMem_core hj' i ⟨q.1, by simpa [← hq] using e⟩
    · rw [g.newTube_eq i hq] at e
      have hx : τ i (exchangeCircles q) ∈ U := fun hm => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 hm
        exact g.notMem_core i k (exchangeCircles_snd_ne_zero hq) hk
      exact hj0 i ⟨_, g.injOn hx hj' e⟩
  have hcore : ∀ i, coreCircle (G ∘ σ i) = G '' coreCircle (σ i) := fun i =>
    range_comp G fun z => σ i (z, 0)
  have hσl : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (G ∘ σ i) := fun i q =>
    (g.newTube_isLocalDiffeomorph i q).comp _ _
      (pG.isLocalDiffeomorphAt _ (hσ0 i (mem_range_self q)))
  refine ⟨fun i => G ∘ σ i, Ψ,
    { link :=
        { tube := fun i => (g.link.tube i).comp_of_subset (hτ0 i) pF.injOn
            pF.isLocalDiffeomorphAt pF.preservesOrientationAt
          disjoint := fun i k hik => by
            show Disjoint (range (F ∘ τ i)) (range (F ∘ τ k))
            rw [range_comp, range_comp]
            exact (g.link.disjoint hik).image pF.injOn (hτ0 i) (hτ0 k)
          finite := g.link.finite }
      newTube_isOpenEmbedding := fun i =>
        .of_continuous_injective_isOpenMap (hσl i).contMDiff.continuous
          (fun q q' e => (g.newTube_isOpenEmbedding i).injective
            (pG.injOn (hσ0 i (mem_range_self q)) (hσ0 i (mem_range_self q')) e))
          (hσl i).isOpenMap
      newTube_isLocalDiffeomorph := hσl
      newTube_disjoint := fun i k hik => by
        simp only [hcore]
        exact (g.newTube_disjoint hik).image pG.injOn
          ((coreCircle_subset_range _).trans (hσ0 i)) ((coreCircle_subset_range _).trans (hσ0 k))
      contMDiffOn := fun x hx => (hΨ x hx).1.contMDiffAt.contMDiffWithinAt
      injOn := fun x hx y hy e => ?_
      image_compl := subset_antisymm ?_ ?_
      orientation := fun x hx => (hΨ x fun hm => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        exact hx i hi).2
      gluing := fun i z x hx => ?_ }⟩
  · rcases hcases x hx with ⟨a, rfl, ha⟩ | ⟨b, rfl⟩ <;>
      rcases hcases y hy with ⟨a', rfl, ha'⟩ | ⟨b', rfl⟩
    · rw [hval₁ a ha, hval₁ a' ha'] at e
      exact congrArg ψ₁ (Subtype.ext (g.injOn ha ha' (pG.injOn (hψ0 ha) (hψ0 ha') e)))
    · rw [hval₁ a ha, hval₂, hG ⟨ψ a, hψ0 ha⟩] at e
      exact (hglue a b' ha).2 e
    · rw [hval₁ a' ha', hval₂, hG ⟨ψ a', hψ0 ha'⟩] at e
      exact ((hglue a' b ha').2 e.symm).symm
    · rw [hval₂, hval₂] at e
      exact congrArg ψ₂ (h'.injective₂ e)
  · rintro _ ⟨x, hx, rfl⟩ hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    rw [hcore] at hi
    obtain ⟨c, hc, e⟩ := hi
    have hc0 := hσ0 i (coreCircle_subset_range _ hc)
    have hcW : c ∉ ψ '' U := fun h => g.image_compl.subset h (mem_iUnion.2 ⟨i, hc⟩)
    rcases hcases x hx with ⟨a, rfl, ha⟩ | ⟨b, rfl⟩
    · rw [hval₁ a ha] at e
      exact hcW ⟨a, ha, (pG.injOn hc0 (hψ0 ha) e).symm⟩
    · rw [hval₂, hG ⟨c, hc0⟩, h'.eq_iff] at e
      obtain ⟨u, -, t, -, hu, -⟩ := e
      exact hcW ⟨j (t • u), hd (mem_range_self _), hu.symm⟩
  · intro y hy
    rcases h'.exists_eq y with ⟨⟨c, hc⟩, rfl⟩ | ⟨b, rfl⟩
    · by_cases hcW : c ∈ (⋃ i, coreCircle (σ i))ᶜ
      · obtain ⟨a, ha, rfl⟩ := g.image_compl.superset hcW
        have ha0 : a ∈ ({j 0}ᶜ : Set M) := fun e => hc (by rw [mem_singleton_iff.1 e]; rfl)
        exact ⟨ψ₁ ⟨a, ha0⟩, (hmem₁ _).2 ha, by rw [hval₁ _ ha, hG ⟨ψ a, hc⟩]⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 hcW)
        exact absurd (mem_iUnion.2 ⟨i, hcore i ▸ ⟨c, hi, hG ⟨c, hc⟩⟩⟩) hy
    · exact ⟨ψ₂ b, hmem₂ b, hval₂ b⟩
  · have hxU : τ i (z, x) ∈ U := fun hm => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      exact g.notMem_core i k hx hk
    show Ψ (F (τ i (z, x))) = G (σ i (exchangeCircles (z, x)))
    rw [hF ⟨_, hτ0 i (mem_range_self _)⟩, hval₁ ⟨_, hτ0 i (mem_range_self _)⟩ hxU,
      g.gluing i z x hx]

end IsFramedSurgeryGluing

end Canon
