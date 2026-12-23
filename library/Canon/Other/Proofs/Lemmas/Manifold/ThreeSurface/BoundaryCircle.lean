import Canon.Other.Proofs.Lemmas.Manifold.DiscProductRegion
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CapCollapse
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.InnermostDisc
import Canon.Other.Proofs.Manifold.ThreeManifold.Irreducible

/-!
# Boundary circles of surfaces in irreducible manifolds

In an irreducible manifold no boundary circle of an incompressible surface, no component of which
is boundary parallel, bounds a disc in the boundary: an innermost such circle bounds a disc in
the surface, which is a component, and the sphere formed by the two discs, pushed inside, bounds
a ball, so that this component is boundary parallel.

## Main results

* `IsSurfaceCollar.exists_push`: pushing the manifold into itself along a collar.
* `IsBoundaryDisc.isBoundaryParallel_range`: the disc component is boundary parallel.
* `IsSmoothTwoSidedSurface.not_boundsDiscIn_boundary`: no boundary circle bounds a disc.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}
  {c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M} {ρ : M → M} {τ : M → ℝ}

/-- The part of a collar up to height `L`. -/
def collarBand (c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M) (L : ℝ) : Set M :=
  c '' {p | (p.2 : ℝ) ≤ L}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Pushing the manifold into itself along a collar, each boundary point up to a given height. -/
theorem IsSurfaceCollar.exists_push (hc : IsSurfaceCollar S c ρ τ)
    {μ : manifoldBoundary 3 M → ℝ} (hμ : Continuous μ) {L : ℝ} (hμ0 : ∀ a, 0 ≤ μ a)
    (hμL : ∀ a, μ a < L) (hL : L < 1) :
    ∃ Φ : M → M, IsEmbedding Φ ∧
      (∀ (a : manifoldBoundary 3 M) (t : Ico (0 : ℝ) 1), (t : ℝ) ≤ L → ∃ t' : Ico (0 : ℝ) 1,
        (t' : ℝ) = μ a + t * (1 - μ a / L) ∧ Φ (c (a, t)) = c (a, t')) ∧
      (∀ x, x ∉ collarBand c L → Φ x = x) ∧
      (∀ (a : manifoldBoundary 3 M) (t : Ico (0 : ℝ) 1), μ a ≤ t → c (a, t) ∈ range Φ) ∧
      (∀ (a : manifoldBoundary 3 M) (t : Ico (0 : ℝ) 1), (t : ℝ) < μ a → c (a, t) ∉ range Φ) ∧
      ∀ x ∉ range Φ, x ∈ range c := by
  classical
  have hL0 : ∀ a, 0 < L := fun a => (hμ0 a).trans_lt (hμL a)
  have hk : ∀ a, 0 < 1 - μ a / L := fun a => sub_pos.2 ((div_lt_one (hL0 a)).2 (hμL a))
  have hT : ∀ a, ∀ t : ℝ, 0 ≤ t → t ≤ L →
      μ a ≤ μ a + t * (1 - μ a / L) ∧ μ a + t * (1 - μ a / L) ≤ L := by
    intro a t ht htL
    refine ⟨le_add_of_nonneg_right (mul_nonneg ht (hk a).le), ?_⟩
    calc μ a + t * (1 - μ a / L) ≤ μ a + L * (1 - μ a / L) :=
          by nlinarith [mul_le_mul_of_nonneg_right htL (hk a).le]
      _ = L := by have := hL0 a; field_simp; ring
  let band := collarBand c L
  have hband : ∀ z ∈ band, ρ z ∈ manifoldBoundary 3 M ∧ 0 ≤ τ z ∧ τ z ≤ L := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hc.proj_apply, hc.height_apply]
    exact ⟨p.1.2, p.2.2.1, hp⟩
  have hnew : ∀ z (h : z ∈ band), μ ⟨ρ z, (hband z h).1⟩ +
      τ z * (1 - μ ⟨ρ z, (hband z h).1⟩ / L) ∈ Ico (0 : ℝ) 1 := fun z h =>
    ⟨(hμ0 _).trans (hT _ _ (hband z h).2.1 (hband z h).2.2).1,
      (hT _ _ (hband z h).2.1 (hband z h).2.2).2.trans_lt hL⟩
  let Φ : M → M := fun z => if h : z ∈ band then c (⟨ρ z, (hband z h).1⟩, ⟨_, hnew z h⟩) else z
  have hΦc : ∀ (a : manifoldBoundary 3 M) (t : Ico (0 : ℝ) 1), (t : ℝ) ≤ L →
      ∃ t' : Ico (0 : ℝ) 1, (t' : ℝ) = μ a + t * (1 - μ a / L) ∧ Φ (c (a, t)) = c (a, t') := by
    intro a t ht
    have h : c (a, t) ∈ band := ⟨(a, t), ht, rfl⟩
    have ha : (⟨ρ (c (a, t)), (hband _ h).1⟩ : manifoldBoundary 3 M) = a :=
      Subtype.ext (hc.proj_apply (a, t))
    refine ⟨⟨_, hnew _ h⟩, ?_, ?_⟩
    · show μ _ + τ (c (a, t)) * _ = _
      rw [ha, hc.height_apply]
    · simp only [Φ, dif_pos h]
      exact congrArg c (Prod.ext ha rfl)
  have hΦo : ∀ x, x ∉ band → Φ x = x := fun x hx => dif_neg hx
  have hsub : band ⊆ range c := image_subset_range _ _
  have hbclosed : IsClosed band := by
    have : CompactSpace (manifoldBoundary 3 M) := isCompact_iff_compactSpace.1
      isClosed_manifoldBoundary.isCompact
    refine (IsCompact.image ?_ hc.isOpenEmbedding.continuous).isClosed
    rw [show {p : manifoldBoundary 3 M × Ico (0 : ℝ) 1 | (p.2 : ℝ) ≤ L} =
      univ ×ˢ {t : Ico (0 : ℝ) 1 | (t : ℝ) ≤ L} by ext p; simp]
    refine isCompact_univ.prod (IsEmbedding.subtypeVal.isInducing.isCompact_iff.2 ?_)
    convert isCompact_Icc (a := (0 : ℝ)) (b := L)
    ext s
    exact ⟨fun ⟨r, hr, hrs⟩ => hrs ▸ ⟨r.2.1, hr⟩,
      fun hs => ⟨⟨s, hs.1, hs.2.trans_lt hL⟩, hs.2, rfl⟩⟩
  set O : Set M := c '' {p | (p.2 : ℝ) < L}
  have hO : IsOpen O := hc.isOpenEmbedding.isOpenMap _
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hΦcont : Continuous Φ := by
    rw [← continuousOn_univ, ← show band ∪ Oᶜ = univ from eq_univ_of_forall fun x =>
      (em (x ∈ O)).imp (fun ⟨p, hp, hpx⟩ => ⟨p, show (p.2 : ℝ) ≤ L from le_of_lt hp, hpx⟩) id]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hbclosed hO.isClosed_compl
    · rw [continuousOn_iff_continuous_domRestrict]
      have hρ : Continuous fun z : band => (⟨ρ z, (hband z z.2).1⟩ : manifoldBoundary 3 M) :=
        (hc.smooth_proj.continuousOn.comp_continuous continuous_subtype_val
          fun z => hsub z.2).subtype_mk _
      have hτ : Continuous fun z : band => τ z :=
        hc.smooth_height.continuousOn.comp_continuous continuous_subtype_val fun z => hsub z.2
      refine (hc.isOpenEmbedding.continuous.comp (hρ.prodMk (Continuous.subtype_mk
        ((hμ.comp hρ).add (hτ.mul (continuous_const.sub ((hμ.comp hρ).div_const L))))
        fun z : band => hnew z z.2))).congr fun z => ?_
      simp [Φ, Set.domRestrict, z.2]
    · refine continuous_id.continuousOn.congr fun x hx => ?_
      by_cases hxb : x ∈ band
      · obtain ⟨⟨a, t⟩, ht, rfl⟩ := id hxb
        obtain ⟨t', ht', he⟩ := hΦc a t ht
        have htL : (t : ℝ) = L := le_antisymm ht (not_lt.1 fun h => hx ⟨(a, t), h, rfl⟩)
        rw [he]
        refine congrArg c (Prod.ext rfl (Subtype.ext (ht'.trans ?_)))
        have := hL0 a
        rw [htL]
        field_simp
        ring
      · exact hΦo x hxb
  have hmaps : ∀ x, x ∈ band → Φ x ∈ band := fun x hx => by
    obtain ⟨⟨a, t⟩, ht, rfl⟩ := hx
    obtain ⟨t', ht', he⟩ := hΦc a t ht
    exact he ▸ ⟨(a, t'), show (t' : ℝ) ≤ L from ht' ▸ (hT a t t.2.1 ht).2, rfl⟩
  have hinj : Function.Injective Φ := fun x y h => by
    by_cases hx : x ∈ band <;> by_cases hy : y ∈ band
    · obtain ⟨⟨a, t⟩, ht, rfl⟩ := hx
      obtain ⟨⟨b, s⟩, hs, rfl⟩ := hy
      obtain ⟨t', ht', he⟩ := hΦc a t ht
      obtain ⟨s', hs', he'⟩ := hΦc b s hs
      rw [he, he'] at h
      obtain ⟨hab, hts⟩ := Prod.ext_iff.1 (hc.isOpenEmbedding.injective h)
      dsimp only at hab hts
      subst hab
      have h2 := congrArg Subtype.val hts
      rw [ht', hs'] at h2
      exact congrArg c (Prod.ext rfl (Subtype.ext
        (mul_right_cancel₀ (hk a).ne' (add_left_cancel h2))))
    · exact absurd (hΦo y hy ▸ h ▸ hmaps x hx) hy
    · exact absurd (hΦo x hx ▸ h.symm ▸ hmaps y hy) hx
    · rwa [hΦo x hx, hΦo y hy] at h
  refine ⟨Φ, (hΦcont.isClosedEmbedding hinj).isEmbedding, hΦc, hΦo, fun a t ht => ?_,
    fun a t ht => ?_, fun x hx => ?_⟩
  · by_cases htL : (t : ℝ) ≤ L
    · have hs : ((t : ℝ) - μ a) / (1 - μ a / L) ∈ Ico (0 : ℝ) 1 ∧
          ((t : ℝ) - μ a) / (1 - μ a / L) ≤ L := by
        have h : ((t : ℝ) - μ a) / (1 - μ a / L) ≤ L := by
          rw [div_le_iff₀ (hk a), mul_sub, mul_one, mul_div_cancel₀ _ (hL0 a).ne']
          linarith
        exact ⟨⟨div_nonneg (sub_nonneg.2 ht) (hk a).le, h.trans_lt hL⟩, h⟩
      obtain ⟨t', ht', he⟩ := hΦc a ⟨_, hs.1⟩ hs.2
      refine ⟨c (a, ⟨_, hs.1⟩), he.trans (congrArg c (Prod.ext rfl (Subtype.ext (ht'.trans ?_))))⟩
      rw [show ((⟨_, hs.1⟩ : Ico (0 : ℝ) 1) : ℝ) = ((t : ℝ) - μ a) / (1 - μ a / L) from rfl,
        div_mul_cancel₀ _ (hk a).ne']
      ring
    · exact ⟨c (a, t), hΦo _ fun ⟨p, hp, he⟩ => htL (by
        obtain rfl := hc.isOpenEmbedding.injective he
        exact hp)⟩
  · rintro ⟨x, hx⟩
    by_cases hxb : x ∈ band
    · obtain ⟨⟨b, s⟩, hs, rfl⟩ := hxb
      obtain ⟨t', ht', he⟩ := hΦc b s hs
      rw [he] at hx
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hc.isOpenEmbedding.injective hx)
      exact absurd ((hT b s s.2.1 hs).1) (not_le.2 (ht' ▸ ht))
    · exact hxb (hΦo x hxb ▸ hx ▸ ⟨(a, t), (ht.trans (hμL a)).le, rfl⟩)
  · by_contra h
    exact hx ⟨x, hΦo x fun hb => h (hsub hb)⟩

/-- In an irreducible manifold a disc of a surface with the rim of a disc in the boundary that
meets the surface only there is a boundary parallel component. -/
theorem IsBoundaryDisc.isBoundaryParallel_range {g f : planeDisc → M} (hg : IsBoundaryDisc S g)
    (hS : IsSmoothTwoSidedSurface S) (hM : IsIrreducible M) (hc : IsSurfaceCollar S c ρ τ)
    (hf : IsEmbedding f) (hfS : range f ⊆ S) (hfrim : f '' {p | ‖p.1‖ = 1} = discRim g) :
    connectedComponentIn S (f ⟨0, by simp⟩) = range f ∧ IsBoundaryParallel (range f) := by
  classical
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hgr : discRim g ⊆ range g := image_subset_range _ _
  -- the disc is a component
  let f' : planeDisc → S := fun p => ⟨f p, hfS (mem_range_self p)⟩
  have hf' : IsEmbedding f' := hf.codRestrict S fun p => hfS (mem_range_self p)
  have hSm := hS.isTopologicalManifoldWithBoundary
  have hfb : ∀ p, f p ∈ manifoldBoundary 3 M → ‖p.1‖ = 1 := fun p hp =>
    ((mem_closedBall_zero_iff.1 p.2).eq_or_lt).resolve_right fun h =>
      (hS.mem_boundary_iff (f' p)).2 hp
        ((isOpen_image_openDisc hSm hf'.continuous hf'.injective).2 (mem_image_of_mem f' h))
  have hopen : IsOpenMap f' := isOpenMap_of_injective_boundary
    isTopologicalManifoldWithBoundary_closedBall hSm hf'.continuous hf'.injective fun p hp =>
      (hS.mem_boundary_iff (f' p)).2 (hg.range_subset (hgr (hfrim ▸
        mem_image_of_mem f (mem_manifoldBoundary_closedBall_iff.1 hp))))
  have : PreconnectedSpace planeDisc := isPreconnected_iff_preconnectedSpace.1
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected
  set x₀ := f ⟨0, by simp⟩ with hx₀
  have hcomp : connectedComponentIn S x₀ = range f := by
    rw [connectedComponentIn_eq_image (hfS (mem_range_self _)),
      show range f = Subtype.val '' range f' by rw [← range_comp]; rfl]
    congr 1
    exact Subset.antisymm (IsClopen.connectedComponent_subset
      ⟨(isCompact_range hf'.continuous).isClosed, hopen.isOpen_range⟩ ⟨⟨0, by simp⟩, rfl⟩)
      ((isPreconnected_range hf'.continuous).subset_connectedComponent ⟨⟨0, by simp⟩, rfl⟩)
  refine ⟨hcomp, ?_⟩
  have hint : range f ∩ range g ⊆ f '' {p | ‖p.1‖ = 1} := fun y hy =>
    hfrim.symm ▸ (hg.rim_eq ▸ ⟨hy.2, hfS hy.1⟩ : y ∈ discRim g)
  have hseg : ∀ a : manifoldBoundary 3 M, IsPreconnected (range fun t => c (a, t)) := fun a => by
    have : PreconnectedSpace (Ico (0 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ico
    exact isPreconnected_range (hc.isOpenEmbedding.continuous.comp (Continuous.prodMk_right a))
  have hcol : ∀ p, c p ∈ range f ↔ (p.1 : M) ∈ discRim g := fun p => by
    have hmeet : ∀ q ∈ range f, ∀ s ∈ range (fun t => c (p.1, t)), q ∈ range (fun t => c (p.1, t)) →
        (p.1 : M) ∈ S → s ∈ range f := fun q hq s hs hqs hpS => by
      rw [← hcomp, connectedComponentIn_eq (hcomp.symm ▸ hq : q ∈ connectedComponentIn S x₀)]
      exact (hseg p.1).subset_connectedComponentIn hqs
        (range_subset_iff.2 fun t => (hc.mem_iff _).2 hpS) hs
    have h0 : (p.1 : M) ∈ range (fun t => c (p.1, t)) := ⟨_, hc.apply_zero p.1⟩
    refine ⟨fun h => ?_, fun h => hmeet p.1 ?_ (c p) (mem_range_self p.2) h0 ?_⟩
    · obtain ⟨q, hq⟩ := hmeet (c p) h p.1 h0 (mem_range_self p.2)
        ((hc.mem_iff p).1 (hfS h))
      rw [← hfrim]
      exact ⟨q, hfb q (hq ▸ p.1.2), hq⟩
    · rw [← hfrim] at h
      exact image_subset_range _ _ h
    · exact (hg.rim_eq ▸ h : (p.1 : M) ∈ range g ∩ S).2
  -- how far to push
  obtain ⟨d⟩ := hg.nonempty_capData hS hc
  obtain ⟨D, hD, hDr, hρD, hτD⟩ := d.exists_disc
  set h₀ := d.depth / 2 with hh₀
  have hh0 : 0 < h₀ := half_pos d.depth_pos
  have hh1 : h₀ < d.depth := half_lt_self d.depth_pos
  let eg := hg.isEmbedding.toHomeomorph
  let μ : manifoldBoundary 3 M → ℝ := fun a =>
    if h : (a : M) ∈ range g then τ (D (eg.symm ⟨a, h⟩)) else h₀
  have hDbox : ∀ p, ∃ t : Ico (0 : ℝ) 1, D p = c (⟨g p, hg.range_subset (mem_range_self p)⟩, t) ∧
      (t : ℝ) ≤ h₀ ∧ τ (D p) = t := fun p => by
    obtain ⟨q, ⟨-, hq2⟩, hq⟩ := (hDr.subset (mem_range_self p)).2
    have h1 : (q.1 : M) = g p := by rw [← hρD p, ← hq, hc.proj_apply]
    exact ⟨q.2, hq ▸ congrArg c (Prod.ext (Subtype.ext h1) rfl), hq2, hq ▸ hc.height_apply q⟩
  have hμg : ∀ (p : planeDisc) (h : g p ∈ manifoldBoundary 3 M), μ ⟨g p, h⟩ = τ (D p) := by
    intro p h
    have he : eg.symm ⟨g p, mem_range_self p⟩ = p := eg.symm_apply_apply p
    simp only [μ, dif_pos (mem_range_self p)]
    rw [he]
  have hμle : ∀ a, 0 ≤ μ a ∧ μ a ≤ h₀ := fun a => by
    simp only [μ]
    split_ifs with h
    · obtain ⟨t, -, ht, hτ⟩ := hDbox (eg.symm ⟨a, h⟩)
      exact hτ ▸ ⟨t.2.1, ht⟩
    · exact ⟨hh0.le, le_rfl⟩
  have hμr : ∀ a : manifoldBoundary 3 M, (a : M) ∈ discRim g → μ a = h₀ := by
    rintro ⟨a, ha⟩ ⟨p, hp, rfl⟩
    rw [hμg p ha]
    exact hτD p hp
  have hμc : Continuous μ := by
    set P₁ : Set (manifoldBoundary 3 M) := Subtype.val ⁻¹' range g
    set P₂ : Set (manifoldBoundary 3 M) := (Subtype.val ⁻¹' (range g \ S))ᶜ
    have hcov : P₁ ∪ P₂ = univ := eq_univ_of_forall fun a =>
      or_iff_not_imp_left.2 fun h h' => h h'.1
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      ((isCompact_range hg.isEmbedding.continuous).isClosed.preimage continuous_subtype_val)
      (hg.isOpen_inside hc).isClosed_compl
    · rw [continuousOn_iff_continuous_domRestrict]
      have hD1 : ∀ p, D p ∈ range c := fun p => by
        obtain ⟨t, ht, -⟩ := hDbox p
        exact ht ▸ mem_range_self _
      refine ((hc.smooth_height.continuousOn.comp_continuous hD.continuous hD1).comp
        (eg.symm.continuous.comp (Continuous.subtype_mk
          (continuous_subtype_val.comp continuous_subtype_val) fun a : P₁ => a.2))).congr
        fun a => ?_
      show _ = μ a.1
      simp only [μ, Function.comp_apply]
      rw [dif_pos (show ((a : manifoldBoundary 3 M) : M) ∈ range g from a.2)]
    · refine (continuousOn_const (c := h₀)).congr fun a ha => ?_
      by_cases h : (a : M) ∈ range g
      · exact hμr a (hg.rim_eq ▸ ⟨h, by_contra fun hS' => ha ⟨h, hS'⟩⟩)
      · exact dif_neg h
  obtain ⟨Φ, hΦ, hΦc, hΦo, hΦin, hΦout, hΦcol⟩ :=
    hc.exists_push hμc (fun a => (hμle a).1) (fun a => (hμle a).2.trans_lt hh1) d.depth_lt
  -- the image of the two discs
  have hΦg : ∀ p, Φ (g p) = D p := fun p => by
    obtain ⟨t, ht, -, hτ⟩ := hDbox p
    obtain ⟨t', ht', he⟩ :=
      hΦc ⟨g p, hg.range_subset (mem_range_self p)⟩ ⟨0, by simp⟩ d.depth_pos.le
    rw [hc.apply_zero] at he
    have htt : t' = t := Subtype.ext (by rw [ht', hμg, hτ]; simp)
    rw [he, ht, htt]
  have himg : Φ '' range g = range D := by
    rw [← range_comp]
    exact congrArg range (funext hΦg)
  have hbox : ∀ z ∈ range f, z ∈ collarBand c d.depth → ∃ (a : manifoldBoundary 3 M)
      (t : Ico (0 : ℝ) 1), z = c (a, t) ∧ (a : M) ∈ discRim g ∧ (t : ℝ) ≤ d.depth := by
    rintro z hz ⟨⟨a, t⟩, ht, rfl⟩
    exact ⟨a, t, rfl, (hcol _).1 hz, ht⟩
  have hΦf : ∀ z ∈ range f, Φ z ∈ range f ∧ Φ z ∈ d.capped := fun z hz => by
    by_cases hzb : z ∈ collarBand c d.depth
    · obtain ⟨a, t, rfl, ha, ht⟩ := hbox z hz hzb
      obtain ⟨t', ht', he⟩ := hΦc a t ht
      rw [he]
      have hz' : c (a, t') ∈ range f := (hcol _).2 ha
      refine ⟨hz', (d.mem_capped_iff _).2 ?_⟩
      have hge : h₀ ≤ (t' : ℝ) := by
        rw [ht', hμr a ha]
        have : 0 ≤ 1 - h₀ / d.depth := sub_nonneg.2 ((div_le_one d.depth_pos).2 hh1.le)
        nlinarith [t.2.1]
      rcases hge.eq_or_lt with h | h
      · refine .inr ⟨⟨hgr ha, h.ge⟩, ?_⟩
        rw [d.level_eq_zero ha, d.height_eq_zero _ h.le]
      · exact .inl ⟨(hc.mem_iff _).1 (hfS hz'), fun h' => h.not_ge h'.2⟩
    · rw [hΦo z hzb]
      refine ⟨hz, .inl ⟨hfS hz, fun ⟨p, hp, hpz⟩ => hzb ⟨p, ?_, hpz⟩⟩⟩
      exact hp.2.trans hh1.le
  set C := Φ '' (range f ∪ range g) with hC
  have hCsub : C ⊆ d.capped := by
    rw [hC, image_union, himg]
    exact union_subset (image_subset_iff.2 fun z hz => (hΦf z hz).2) (hDr ▸ inter_subset_left)
  have hrest : d.capped \ C = S \ range f := by
    ext z
    constructor
    · rintro ⟨hz, hzC⟩
      rw [hC, image_union, himg, mem_union, not_or] at hzC
      have hzb : z ∉ collarBox g c h₀ := fun hb => hzC.2 (hDr.symm ▸ ⟨hz, hb⟩)
      have hzS : z ∈ S := hz.elim And.left fun h => absurd h.1 hzb
      refine ⟨hzS, fun hzf => hzC.1 ?_⟩
      by_cases hb : z ∈ collarBand c d.depth
      · obtain ⟨a, t, rfl, ha, ht⟩ := hbox z hzf hb
        have hge : μ a ≤ t := by
          rw [hμr a ha]
          exact le_of_not_ge fun h => hzb ((d.mem_box_iff _).2 ⟨hgr ha, h⟩)
        obtain ⟨x, hx⟩ := hΦin a t hge
        refine ⟨x, ?_, hx⟩
        by_cases hxb : x ∈ collarBand c d.depth
        · obtain ⟨⟨b, s⟩, hs, rfl⟩ := hxb
          obtain ⟨t', -, he⟩ := hΦc b s hs
          rw [hx] at he
          obtain rfl := (Prod.ext_iff.1 (hc.isOpenEmbedding.injective he)).1
          exact (hcol _).2 ha
        · exact (hΦo x hxb).symm.trans hx ▸ hzf
      · exact ⟨z, hzf, hΦo z hb⟩
    · rintro ⟨hzS, hzf⟩
      have hzb : z ∉ collarBox g c h₀ := by
        rintro ⟨p, hp, rfl⟩
        exact hzf ((hcol p).2 (d.mem_rim_of_mem _ hp.1 ((hc.mem_iff p).1 hzS)))
      refine ⟨.inl ⟨hzS, hzb⟩, ?_⟩
      rw [hC, image_union, himg]
      rintro (⟨x, hx, rfl⟩ | h)
      · exact hzf (hΦf x hx).1
      · exact hzb (hDr ▸ h).2
  have hCcl : IsClosed C := (((isCompact_range hf.continuous).union
    (isCompact_range hg.isEmbedding.continuous)).image hΦ.continuous).isClosed
  have hsurf : IsSmoothTwoSidedSurface C := d.isSmoothTwoSidedSurface.of_isClosed hCsub hCcl
    (hrest ▸ hcomp ▸ (hS.isClosed_component x₀).2)
  -- the ball
  obtain ⟨σ⟩ := nonempty_homeomorph_sphere_of_discs hf hg.isEmbedding hfrim hint
  have hCσ : Nonempty (C ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨((hΦ.comp IsEmbedding.subtypeVal).toHomeomorph.trans (Homeomorph.setCongr
      (by rw [range_comp, Subtype.range_coe, hC]))).symm.trans σ⟩
  obtain ⟨B, hB, hBs⟩ := hM.2 C hCσ hsurf.isTwoSided
  have hBΦ : range B ⊆ range Φ := by
    let F : EuclideanSpace ℝ (Fin 3) → M := fun v =>
      if h : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 then B ⟨v, h⟩ else B ⟨0, by simp⟩
    have hF : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, F p = B p := fun p => dif_pos p.2
    have hFc : ContinuousOn F (closedBall 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hB.continuous.congr fun p => (hF p).symm
    have hb : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
    obtain ⟨hBo, hBi⟩ := isOpen_image_and_subset_manifoldInterior hM.1 isOpen_ball (hFc.mono hb)
      fun v hv w hw h => by
        rw [hF ⟨v, hb hv⟩, hF ⟨w, hb hw⟩] at h
        exact congrArg Subtype.val (hB.injective h)
    intro y hy
    by_contra hy'
    obtain ⟨⟨a, t⟩, rfl⟩ := hΦcol y hy'
    have ht : (t : ℝ) < μ a := not_le.1 fun h => hy' (hΦin a t h)
    set P : Set M := (fun s => c (a, s)) '' {s : Ico (0 : ℝ) 1 | (s : ℝ) ≤ t}
    have hPpre : IsPreconnected P := by
      refine IsPreconnected.image ?_ _
        (hc.isOpenEmbedding.continuous.comp (Continuous.prodMk_right a)).continuousOn
      refine IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1 ?_
      convert isPreconnected_Icc (a := (0 : ℝ)) (b := (t : ℝ))
      ext s
      exact ⟨fun ⟨r, hr, hrs⟩ => hrs ▸ ⟨r.2.1, hr⟩,
        fun hs => ⟨⟨s, hs.1, hs.2.trans_lt t.2.2⟩, hs.2, rfl⟩⟩
    have hPsub : P ⊆ F '' ball 0 1 ∪ (range B)ᶜ := by
      rintro _ ⟨s, hs, rfl⟩
      refine (em (c (a, s) ∈ range B)).imp ?_ id
      rintro ⟨p, hp⟩
      rcases (mem_closedBall_zero_iff.1 p.2).eq_or_lt with h1 | h1
      · refine absurd ?_ (hΦout a s (lt_of_le_of_lt hs ht))
        exact image_subset_range Φ _ (hBs.subset ⟨p, h1, hp⟩)
      · exact ⟨p.1, mem_ball_zero_iff.2 h1, (hF p).trans hp⟩
    have hdisj : Disjoint (F '' ball 0 1) (range B)ᶜ := by
      rw [disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ h
      exact h ⟨⟨v, hb hv⟩, (hF ⟨v, hb hv⟩).symm⟩
    have h0 : (a : M) ∈ P := ⟨⟨0, by simp⟩, t.2.1, hc.apply_zero a⟩
    have hat : c (a, t) ∈ P := ⟨t, le_refl (t : ℝ), rfl⟩
    rcases hPpre.subset_or_subset hBo (isCompact_range hB.continuous).isClosed.isOpen_compl
      hdisj hPsub with h | h
    · exact (a.2 : (a : M) ∈ manifoldBoundary 3 M) (hBi (h h0))
    · exact h hat hy
  let B' : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M := fun p =>
    hΦ.toHomeomorph.symm ⟨B p, hBΦ (mem_range_self p)⟩
  have hB' : IsEmbedding B' :=
    hΦ.toHomeomorph.symm.isEmbedding.comp (hB.codRestrict _ fun p => hBΦ (mem_range_self p))
  have hΦB : ∀ p, Φ (B' p) = B p := fun p =>
    congrArg Subtype.val (hΦ.toHomeomorph.apply_symm_apply ⟨B p, hBΦ (mem_range_self p)⟩)
  refine isBoundaryParallel_range_of_boundsBall hf hg.isEmbedding hfrim hint hg.range_subset
    ⟨B', hB', image_injective.2 hΦ.injective ?_⟩
  rw [← image_comp, show Φ ∘ B' = B from funext hΦB, hBs]

/-- In an irreducible manifold no boundary circle of an incompressible smooth two-sided surface
without boundary parallel component bounds a disc in the boundary. -/
theorem IsSmoothTwoSidedSurface.not_boundsDiscIn_boundary (hS : IsSmoothTwoSidedSurface S)
    (hcomp : ¬ IsCompressibleSurface S)
    (hpar : ∀ x ∈ S, ¬ IsBoundaryParallel (connectedComponentIn S x)) (hM : IsIrreducible M)
    (hsur : IsTopologicalManifoldWithBoundary 2 (manifoldBoundary 3 M))
    (hc : IsSurfaceCollar S c ρ τ) {z : manifoldBoundary 3 M} (hz : (z : M) ∈ S) :
    ¬ BoundsDiscIn univ (connectedComponentIn (Subtype.val ⁻¹' S) z) := by
  intro hdisc
  obtain ⟨g, hg⟩ := hS.exists_isBoundaryDisc hsur hz hdisc
  have hb : BoundsDiscIn S (discRim g) := by_contra fun h =>
    hcomp (.inr ⟨g, hg.isEmbedding, hg.range_subset, hg.preimage_eq, h⟩)
  obtain ⟨f, hf, hfS, hfrim⟩ := hb
  obtain ⟨hC, hP⟩ := hg.isBoundaryParallel_range hS hM hc hf hfS hfrim
  exact hpar _ (hfS (mem_range_self _)) (hC ▸ hP)

end Canon

end
