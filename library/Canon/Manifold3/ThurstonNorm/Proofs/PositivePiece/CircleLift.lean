/-
A circle over a curve in a simply connected open surface covers it once.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscSuperset
import Canon.Other.Proofs.Lemmas.Manifold.Surface.EmbeddedDiscMap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.SurfaceDisc
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# Circles over curves in a simply connected open surface

Let a simply connected surface without boundary, not compact, map to a space with deck
translations between points with one image, without fixed points unless trivial, and let a circle
of it be an open part of the preimage of a set. The circle bounds a disc, and a translation that
moves the circle to itself moves the disc into itself, so by Brouwer it is trivial: the map is
injective on the rim of the disc.

## Main results

* `Canon.exists_isDiscMap_injOn_of_circle`
-/

noncomputable section

open Set Metric Function Filter Topology

namespace Canon

variable {E Y : Type*} [TopologicalSpace E] [T2Space E]

/-- A homeomorphism of an open connected surface that is no sphere moves a disc into itself if it
moves the rim to itself. -/
theorem IsDiscMap.image_subset_of_image_rim [PreconnectedSpace E] (hE : HasPlaneCharts E)
    (hnc : ¬ CompactSpace E) {D : ℂ → E} (hD : IsDiscMap D) (h : E ≃ₜ E)
    (hh : h '' (D '' sphere 0 1) = D '' sphere 0 1) :
    h '' (D '' closedBall 0 1) ⊆ D '' closedBall 0 1 := by
  have hD' : IsDiscMap (h ∘ D) :=
    ⟨h.continuous.comp_continuousOn hD.continuousOn, h.injective.comp_injOn hD.injOn⟩
  have hrim : (h ∘ D) '' sphere 0 1 = D '' sphere 0 1 := by rw [image_comp, hh]
  rw [← image_comp]
  by_cases hmeet : ((h ∘ D) '' ball 0 1 ∩ D '' closedBall 0 1).Nonempty
  · have hsub : (h ∘ D) '' ball 0 1 ⊆ D '' closedBall 0 1 := by
      obtain ⟨e₀, ⟨w, hw, rfl⟩, hwD⟩ := hmeet
      have hdis : Disjoint ((h ∘ D) '' ball 0 1) (D '' sphere 0 1) := by
        rw [← hrim, disjoint_left]
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
        have := hD'.injOn (sphere_subset_closedBall hb) (ball_subset_closedBall ha) e
        exact (mem_ball_zero_iff.1 ha).ne (this ▸ mem_sphere_zero_iff_norm.1 hb)
      have hpre : IsPreconnected ((h ∘ D) '' ball 0 1) :=
        (convex_ball _ _).isPreconnected.image _ (hD'.continuousOn.mono ball_subset_closedBall)
      intro e he
      by_contra hne
      obtain ⟨z, hz, hzU, hzc⟩ := hpre (D '' ball 0 1) (D '' closedBall 0 1)ᶜ
        (hD.isOpen_image_ball hE) hD.isCompact_image.isClosed.isOpen_compl
        (fun z hz => (em (z ∈ D '' closedBall 0 1)).imp (fun hc => by
          obtain ⟨v, hv, rfl⟩ := hc
          rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hv) with h1 | h1
          · exact mem_image_of_mem D (mem_ball_zero_iff.2 h1)
          · exact absurd (mem_image_of_mem D (mem_sphere_zero_iff_norm.2 h1))
              (disjoint_left.1 hdis hz)) id)
        ⟨_, mem_image_of_mem _ hw, by
          obtain ⟨v, hv, hve⟩ := hwD
          rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hv) with h1 | h1
          · exact hve ▸ mem_image_of_mem D (mem_ball_zero_iff.2 h1)
          · exact absurd (hve ▸ mem_image_of_mem D (mem_sphere_zero_iff_norm.2 h1))
              (disjoint_left.1 hdis (mem_image_of_mem _ hw))⟩ ⟨e, he, hne⟩
      exact hzc (image_mono ball_subset_closedBall hzU)
    rintro _ ⟨v, hv, rfl⟩
    exact closure_minimal hsub hD.isCompact_image.isClosed
      (hD'.mem_closure_image_ball (mem_closedBall_zero_iff.1 hv))
  · exfalso
    obtain ⟨φ⟩ := hD'.nonempty_homeomorph_sphere_union hD hrim fun z hz hzD => by
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hz) with h1 | h1
      · exact absurd ⟨_, mem_image_of_mem _ (mem_ball_zero_iff.2 h1), hzD⟩ hmeet
      · exact h1
    set W := (h ∘ D) '' closedBall 0 1 ∪ D '' closedBall 0 1
    have hWc : IsCompact W := hD'.isCompact_image.union hD.isCompact_image
    have hWo : IsOpen W := by
      have himg : (fun q => ((φ.symm q : W) : E)) '' univ = W := by
        rw [image_univ]
        exact (φ.symm.surjective.range_comp (Subtype.val : W → E)).trans Subtype.range_coe
      rw [← himg]
      exact isOpen_image_of_planeCharts hasPlaneCharts_sphere hE isOpen_univ
        (continuous_subtype_val.comp φ.symm.continuous).continuousOn
        (Subtype.val_injective.comp φ.symm.injective).injOn
    have hWu : W = univ := (IsClopen.eq_univ ⟨hWc.isClosed, hWo⟩
      ⟨D 0, Or.inr (mem_image_of_mem D (mem_closedBall_self zero_le_one))⟩)
    exact hnc ⟨hWu ▸ hWc⟩

variable [SimplyConnectedSpace E] {p : E → Y}

/-- **A circle over a curve bounds a disc whose rim covers its image once.** -/
theorem exists_isDiscMap_injOn_of_circle (hE : HasPlaneCharts E) (hnc : ¬ CompactSpace E)
    (hdeck : ∀ a b, p a = p b →
      ∃ h : E ≃ₜ E, h a = b ∧ (∀ e, p (h e) = p e) ∧ ∀ e, h e = e → a = b)
    {K : Set Y} {L : Set E} (hLK : MapsTo p L K) {O : Set E} (hO : IsOpen O)
    (hOL : O ∩ p ⁻¹' K = L) (hL : Nonempty (L ≃ₜ Circle)) :
    ∃ D : ℂ → E, IsDiscMap D ∧ D '' sphere 0 1 = L ∧ InjOn (p ∘ D) (sphere 0 1) := by
  obtain ⟨γ⟩ := hL
  have := hE.locallyPathConnectedSpace
  classical
  have hmem : ∀ z : ℂ, z ∈ sphere (0 : ℂ) 1 → z ∈ Submonoid.unitSphere ℂ := fun z hz => hz
  let δ : ℂ → E := fun z => if hz : z ∈ sphere (0 : ℂ) 1 then (γ.symm ⟨z, hmem z hz⟩).1
    else (γ.symm 1).1
  have hδ : ContinuousOn δ (sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (γ.symm.continuous.comp
      (continuous_subtype_val.subtype_mk fun z => hmem _ z.2))).congr fun z => by
        show _ = δ z
        simp only [δ, dif_pos z.2]
        rfl
  obtain ⟨F, hF, hFδ⟩ := exists_continuousOn_closedBall_eqOn_sphere hδ
  have hFi : InjOn F (sphere 0 1) := fun z hz w hw e => by
    rw [hFδ hz, hFδ hw] at e
    simp only [δ, dif_pos hz, dif_pos hw] at e
    exact congrArg Subtype.val (γ.symm.injective (Subtype.ext e))
  obtain ⟨D, hD, hDs⟩ := exists_isDiscMap_of_liftableMaps hE
    HasLiftableMaps.of_simplyConnected hF hFi
  have hDL : D '' sphere 0 1 = L := by
    rw [hDs]
    refine Subset.antisymm ?_ fun e he => ⟨(γ ⟨e, he⟩ : ℂ), (γ ⟨e, he⟩).2, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [hFδ hz]
      simp only [δ, dif_pos hz]
      exact Subtype.prop _
    · rw [hFδ (γ ⟨e, he⟩).2]
      have h' : ((γ ⟨e, he⟩ : ℂ)) ∈ sphere (0 : ℂ) 1 := (γ ⟨e, he⟩).2
      simp only [δ, dif_pos h']
      exact congrArg Subtype.val (γ.symm_apply_apply ⟨e, he⟩)
  refine ⟨D, hD, hDL, fun z hz w hw e => hD.injOn (sphere_subset_closedBall hz)
    (sphere_subset_closedBall hw) ?_⟩
  obtain ⟨h, hzw, hp, hfix⟩ := hdeck _ _ e
  have hLc : IsCompact L := by
    rw [← hDL]
    exact (isCompact_sphere _ _).image_of_continuousOn
      (hD.continuousOn.mono sphere_subset_closedBall)
  have hLp : IsPreconnected L := by
    rw [← hDL]
    exact (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1).image _
      (hD.continuousOn.mono sphere_subset_closedBall)
  -- a translate of the circle that meets it is inside it
  have hmove : ∀ g : E ≃ₜ E, (∀ e, p (g e) = p e) → ∀ a ∈ L, g a ∈ L → MapsTo g L L := by
    intro g hg a ha hga x hx
    by_contra hxL
    obtain ⟨y, hy, hyO, hyc⟩ := (hLp.image _ g.continuous.continuousOn) O Lᶜ hO
      hLc.isClosed.isOpen_compl (fun y _ => (em (y ∈ L)).imp (fun hy => (hOL.ge hy).1) id)
      ⟨g a, mem_image_of_mem g ha, (hOL.ge hga).1⟩ ⟨g x, mem_image_of_mem g hx, hxL⟩
    obtain ⟨v, hv, rfl⟩ := hy
    exact hyc (hOL.le ⟨hyO, show p (g v) ∈ K by rw [hg]; exact hLK hv⟩)
  have hzL : D z ∈ L := hDL ▸ mem_image_of_mem D hz
  have hwL : D w ∈ L := hDL ▸ mem_image_of_mem D hw
  have hto := hmove h hp _ hzL (hzw ▸ hwL)
  have hfro := hmove h.symm (fun x => by
    conv_rhs => rw [← h.apply_symm_apply x]
    exact (hp _).symm) _ hwL (by rw [← hzw, h.symm_apply_apply]; exact hzL)
  have hsub := hD.image_subset_of_image_rim hE hnc h (by
    rw [hDL]
    exact Subset.antisymm hto.image_subset fun x hx =>
      ⟨h.symm x, hfro hx, h.apply_symm_apply x⟩)
  -- Brouwer
  set R := invFunOn D (closedBall 0 1)
  have hmaps : MapsTo (fun v => R (h (D v))) (closedBall 0 1) (closedBall 0 1) := fun v hv =>
    invFunOn_mem (hsub (mem_image_of_mem h (mem_image_of_mem D hv)))
  obtain ⟨v, hv, hfv⟩ := exists_fixedPoint_closedBall
    ((continuousOn_invFunOn (isCompact_closedBall _ _) hD.continuousOn hD.injOn).comp
      (h.continuous.comp_continuousOn hD.continuousOn)
      fun v hv => hsub (mem_image_of_mem h (mem_image_of_mem D hv))) hmaps
  refine hfix (D v) ?_
  conv_rhs => rw [← show R (h (D v)) = v from hfv]
  exact (invFunOn_eq (hsub (mem_image_of_mem h (mem_image_of_mem D hv)))).symm

end Canon
