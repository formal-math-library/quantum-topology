import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.OpenImage
import Canon.Other.Proofs.Lemmas.Manifold.JordanDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.HandleRegion
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide

/-!
# Essential circles and handle cuts

A circle off the handle that bounds no disc in the cut edge bounds none in the edge either, when
the rim of the cut bounds none: a disc in the edge either misses the band of the handle, so lies
in the cut edge, or holds the whole band in its interior, where the rim bounds a disc.

## Main results

* `Canon.Chartwise.IsHandleCut.not_boundsDiscIn`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- An embedded circle in a closed embedded disc bounds a disc in it. -/
theorem boundsDiscIn_range_of_subset {M : Type*} [TopologicalSpace M] [T2Space M]
    {f : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M} (hf : IsEmbedding f) {γ : Circle → M}
    (hγ : Continuous γ) (hi : Injective γ) (hsub : range γ ⊆ range f) :
    BoundsDiscIn (range f) (range γ) := by
  choose δ hδ using fun u => hsub (mem_range_self u)
  have hδc : Continuous δ := hf.continuous_iff.2 (by simpa [comp_def, hδ] using hγ)
  have hδi : Injective δ := fun u v h => hi (by rw [← hδ u, h, hδ v])
  obtain ⟨g, hg, -, hgS⟩ := boundsDiscIn_univ_closedBall hδc hδi
  exact ⟨f ∘ g, hf.comp hg, range_comp_subset_range g f,
    by rw [image_comp, hgS, ← range_comp]; exact congrArg range (funext hδ)⟩

namespace Chartwise

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h h₁ : N → ℝ}
  {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

/-- A circle of the cut edge off the handle that bounds no disc there bounds none in the edge. -/
theorem IsHandleCut.not_boundsDiscIn (hc : IsHandleCut h e τ h₁) (he : IsMeridianChart h e)
    (hh : IsCompactSide h)
    (hno : ¬ BoundsDiscIn {x | h x = 0} ((fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1))
    {γ : Set N} (hγH : Disjoint γ (e '' handleRegion τ))
    (hγ : ¬ BoundsDiscIn {x | h₁ x = 0} γ) : ¬ BoundsDiscIn {x | h x = 0} γ := by
  rintro ⟨f, hf, hfsub, hfS⟩
  have hτ := hc.pos
  set band := e '' (sphere 0 1 ×ˢ Icc (-τ) τ)
  have hbsrc : sphere (0 : ℂ) 1 ×ˢ Icc (-τ) τ ⊆ e.source :=
    (Set.prod_mono (sphere_subset_closedBall.trans
      (closedBall_subset_closedBall (le_add_of_nonneg_right hτ.le))) subset_rfl).trans
        hc.slab_subset
  have hbH : band ⊆ e '' handleRegion τ := image_mono fun p hp => by
    have hn : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.1 hp.1
    exact ⟨hn.le, abs_le.2 hp.2, (handleModel_le τ p).trans_eq (by rw [hn]; ring)⟩
  by_cases hmeet : (range f ∩ band).Nonempty
  · -- the band lies in the disc
    have : PreconnectedSpace Circle :=
      (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
    have hband : IsPreconnected band := by
      refine (IsPreconnected.prod ?_ isPreconnected_Icc).image _ (e.continuousOn.mono hbsrc)
      rw [show sphere (0 : ℂ) 1 = range ((↑) : Circle → ℂ) from by
        ext z; exact ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, by rintro ⟨u, rfl⟩; exact u.2⟩]
      exact (isPreconnected_range (f := fun u : Circle => (u : ℂ)) continuous_subtype_val)
    have hM := isTopologicalManifoldWithBoundary_zeros hh.contMDiff hh.regular hh.isCompact_zeros
    obtain ⟨O, hO, hOeq⟩ : ∃ O : Set N, IsOpen O ∧
        O ∩ {x | h x = 0} = f '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ < 1} := by
      classical
      obtain ⟨x₀, hx₀, -⟩ := hmeet
      let j : EuclideanSpace ℝ (Fin 2) → {x // h x = 0} := fun q =>
        if hq : q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then ⟨f ⟨q, hq⟩,
          hfsub (mem_range_self _)⟩
        else ⟨x₀, hfsub hx₀⟩
      have hj : ContinuousOn j (ball 0 1) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact ((hf.continuous.comp (continuous_inclusion ball_subset_closedBall)).subtype_mk
          fun q => hfsub (mem_range_self _)).congr fun q => by
            simp only [Set.domRestrict_apply, j, dif_pos (ball_subset_closedBall q.2)]; rfl
      have hji : InjOn j (ball 0 1) := fun a ha b hb hab => by
        simp only [j, dif_pos (ball_subset_closedBall ha), dif_pos (ball_subset_closedBall hb),
          Subtype.mk.injEq] at hab
        exact congrArg Subtype.val (hf.injective hab)
      obtain ⟨O, hO, hOj⟩ := isOpen_induced_iff.1 (hM.isOpen_image isOpen_ball hj hji).1
      refine ⟨O, hO, ?_⟩
      ext x
      constructor
      · rintro ⟨hxO, hx⟩
        obtain ⟨q, hq, hqx⟩ : (⟨x, hx⟩ : {x // h x = 0}) ∈ j '' ball 0 1 := hOj ▸ hxO
        refine ⟨⟨q, ball_subset_closedBall hq⟩, mem_ball_zero_iff.1 hq, ?_⟩
        have h₂ := congrArg Subtype.val hqx
        simp only [j, dif_pos (ball_subset_closedBall hq)] at h₂
        exact h₂
      · rintro ⟨q, hq, rfl⟩
        refine ⟨?_, hfsub (mem_range_self q)⟩
        have hmem : j q ∈ j '' ball 0 1 :=
          mem_image_of_mem j (mem_ball_zero_iff.2 hq)
        rw [← hOj] at hmem
        simp only [j, mem_preimage, dif_pos q.2] at hmem
        exact hmem
    have hin : range f ∩ band ⊆ O := fun x ⟨⟨q, hq⟩, hx⟩ => by
      have hlt : ‖(q : EuclideanSpace ℝ (Fin 2))‖ < 1 := (mem_closedBall_zero_iff.1 q.2).lt_of_ne
        fun h1 => disjoint_left.1 hγH (hfS ▸ ⟨q, h1, hq⟩) (hbH hx)
      exact (hOeq.ge ⟨q, hlt, hq⟩).1
    have hedge : band ⊆ {x | h x = 0} := by
      rintro _ ⟨p, hp, rfl⟩
      exact (he.eq_zero_iff p (hbsrc hp)).2 (mem_sphere_zero_iff_norm.1 hp.1)
    have hclosed : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
    have hsub : band ⊆ range f := by
      intro x hx
      obtain ⟨y, hyf, hyb⟩ := hmeet
      by_contra hxf
      obtain ⟨z, hz, hz₁, hz₂⟩ := hband O (range f)ᶜ hO hclosed.isOpen_compl
        (fun z hz => (em (z ∈ range f)).imp (fun h' => hin ⟨h', hz⟩) id)
        ⟨y, hyb, hin ⟨hyf, hyb⟩⟩ ⟨x, hx, hxf⟩
      obtain ⟨q, -, hq⟩ := hOeq.le ⟨hz₁, hedge hz⟩
      exact hz₂ ⟨q, hq⟩
    refine hno ?_
    let α : Circle → N := fun u => e (u, 0)
    have hmem : ∀ u : Circle, ((u : ℂ), (0 : ℝ)) ∈ sphere (0 : ℂ) 1 ×ˢ Icc (-τ) τ := fun u =>
      ⟨mem_sphere_zero_iff_norm.2 (Circle.norm_coe u), neg_nonpos.2 hτ.le, hτ.le⟩
    have hα : Continuous α := e.continuousOn.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) fun u => hbsrc (hmem u)
    have hαi : Injective α := fun u v huv =>
      Subtype.ext (congrArg Prod.fst (e.injOn (hbsrc (hmem u)) (hbsrc (hmem v)) huv))
    obtain ⟨g, hg, hgsub, hgS⟩ := boundsDiscIn_range_of_subset hf hα hαi
      (range_subset_iff.2 fun u => hsub (mem_image_of_mem e (hmem u)))
    refine ⟨g, hg, hgsub.trans hfsub, hgS.trans ?_⟩
    ext x
    exact ⟨fun ⟨u, hu⟩ => ⟨u, mem_sphere_zero_iff_norm.2 (Circle.norm_coe u), hu⟩,
      fun ⟨z, hz, hzx⟩ => ⟨⟨z, hz⟩, hzx⟩⟩
  · -- the disc lies in the cut edge
    refine hγ ⟨f, hf, fun x hx => ?_, hfS⟩
    have h0 := hfsub hx
    refine (hc.sign_iff_of_notMem he fun hH => hmeet ⟨x, hx, ?_⟩).2.2 h0
    obtain ⟨p, hp, rfl⟩ := hH
    exact mem_image_of_mem e ⟨mem_sphere_zero_iff_norm.2
      ((he.eq_zero_iff p (hc.handleRegion_subset hp)).1 h0), abs_le.1 hp.2.1⟩

end Chartwise

end Canon

end
