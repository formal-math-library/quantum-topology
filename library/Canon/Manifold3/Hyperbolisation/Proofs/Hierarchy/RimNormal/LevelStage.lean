/-
The cusp part of a level and a transverse band.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.Stage
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.CuspFrontier
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Complex.ReImTopology

/-!
# The cusp part of a level as a stage sees it

The cusp part of a level is a finite union of tori, annuli and rectangles.  So the frontier
consists of circles open in it, each component is open in the boundary away from the frontier, and
the sides lie in the frontier, all of it on annuli.  A band transverse to the frontier has a
collar that the frontier passes from side to side at each crossing.

## Main results

* `Manifold3.Hyperbolisation.IsPolyhedralBand.exists_twoSidedCut`: the collar of a band.
* `Manifold3.Hyperbolisation.IsTransverseBand.both_sides`: the crossings.
* `Manifold3.Hyperbolisation.IsTowerShape.hasCuspCases`
* `Manifold3.Hyperbolisation.IsTowerShape.exists_frontier_circle`: the circles of the frontier.
* `Manifold3.Hyperbolisation.IsTowerShape.isOpen_inner`
* `Manifold3.Hyperbolisation.IsTowerShape.annulus_sides`
-/

noncomputable section

open Set Function Metric Topology Filter TopManifold

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A C L P S H : Set E}

/-- The disc is the square, circle onto rim. -/
theorem exists_square_disc :
    ∃ e : closedBall (0 : ℂ) 1 ≃ₜ Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1,
      ∀ z, (|((e z).1 : ℝ)| = 1 ∨ |((e z).2 : ℝ)| = 1) ↔ ‖(z : ℂ)‖ = 1 := by
  set s : Set ℂ := Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1
  have hsc : IsClosed s := isClosed_Icc.reProdIm isClosed_Icc
  obtain ⟨h, -, hcl, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall (s := s)
    (((convex_Icc (-1 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Icc (-1 : ℝ) 1).linear_preimage Complex.imLm))
    ⟨0, by rw [Complex.interior_reProdIm, interior_Icc]; exact ⟨by norm_num, by norm_num⟩⟩
    ((isBounded_Icc (-1 : ℝ) 1).reProdIm (isBounded_Icc _ _))
  rw [hsc.closure_eq] at hcl
  have hmem : ∀ z : closedBall (0 : ℂ) 1, h.symm z ∈ s := fun z => by
    obtain ⟨w, hw, hwz⟩ := hcl.ge z.2
    rw [← hwz, h.symm_apply_apply]
    exact hw
  let e : closedBall (0 : ℂ) 1 ≃ₜ Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1 :=
    { toFun := fun z => (⟨(h.symm z).re, (hmem z).1⟩, ⟨(h.symm z).im, (hmem z).2⟩)
      invFun := fun p => ⟨h ⟨p.1, p.2⟩, hcl.le ⟨_, ⟨p.1.2, p.2.2⟩, rfl⟩⟩
      left_inv := fun z => Subtype.ext (by simp)
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := (h.continuous.comp (Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)))).subtype_mk _ }
  refine ⟨e, fun z => ?_⟩
  have hz : ‖(z : ℂ)‖ = 1 ↔ h.symm z ∈ frontier s := by
    rw [← mem_sphere_zero_iff_norm, ← hfr]
    exact ⟨fun ⟨w, hw, hwz⟩ => by rwa [← hwz, h.symm_apply_apply],
      fun hw => ⟨_, hw, h.apply_symm_apply _⟩⟩
  rw [hz, Complex.frontier_reProdIm, frontier_Icc (by norm_num), closure_Icc]
  simp only [mem_union, Complex.mem_reProdIm, mem_insert_iff, mem_singleton_iff]
  show |(h.symm z).re| = 1 ∨ |(h.symm z).im| = 1 ↔ _
  rw [abs_eq zero_le_one, abs_eq zero_le_one]
  constructor
  · rintro (h' | h')
    · exact .inr ⟨h'.symm, (hmem z).2⟩
    · exact .inl ⟨(hmem z).1, h'.symm⟩
  · rintro (⟨-, h'⟩ | ⟨h', -⟩)
    · exact .inr h'.symm
    · exact .inl h'.symm

omit [NormedSpace ℝ E] in
/-- The collar of a band, with the boundary kept, is positive just on the half band off the
surface. -/
theorem IsPolyhedralBand.exists_twoSidedCut [NormedSpace ℝ E] (hb : IsPolyhedralBand A S H)
    (hA : IsCompact A) :
    ∃ T : Canon.TwoSidedCut A, T.surface = Subtype.val ⁻¹' S ∧
      (∀ y t, T.collar (y, t) ∈ boundary 3 A ↔ (y : A) ∈ boundary 3 A) ∧
      ∀ q, (T.collar q : E) ∈ H ↔ q.2 ∈ Icc (0 : ℝ) 1 := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  obtain ⟨c, hc, hc0, hcH⟩ := hb.exists_collar
  refine ⟨⟨Subtype.val ⁻¹' S, c, hb.witness.1.2.1.isCompact, hc, hc0⟩, rfl, fun y t => ?_,
    fun q => ⟨fun hq => ?_, fun hq => hcH.le ⟨_, ⟨q, hq, rfl⟩, rfl⟩⟩⟩
  · let T : ((Subtype.val ⁻¹' S : Set A) × ℝ) ≃ₜ ((Subtype.val ⁻¹' S : Set A) × ℝ) :=
      (Homeomorph.refl _).prodCongr (Homeomorph.addRight t)
    have h := mem_boundary_iff_of_isOpenEmbedding (n := 3) (hc.comp T.isOpenEmbedding) (y, 0)
    rw [show (c ∘ T) (y, 0) = c (y, t) by simp [T]] at h
    show c (y, t) ∈ _ ↔ _
    rw [h, ← mem_boundary_iff_of_isOpenEmbedding hc, hc0]
  · obtain ⟨_, ⟨q', hq', rfl⟩, he⟩ := hcH.ge hq
    rwa [← hc.injective (Subtype.ext he : c q' = c q)]

omit [NormedSpace ℝ E] in
/-- At a crossing a transverse set passes the collar from side to side. -/
theorem IsTransverseBand.both_sides {Q : Set E}
    (hQ : IsTransverseBand S H Q) (hQA : Q ⊆ A) {T : Canon.TwoSidedCut A}
    (hT : T.surface = Subtype.val ⁻¹' S) (hH : ∀ q, (T.collar q : E) ∈ H ↔ q.2 ∈ Icc (0 : ℝ) 1) :
    ∀ z ∈ Subtype.val ⁻¹' Q ∩ T.surface,
      z ∈ closure (Subtype.val ⁻¹' Q ∩ T.collar '' {q | 0 < q.2}) ∧
      z ∈ closure (Subtype.val ⁻¹' Q ∩ T.collar '' {q | q.2 < 0}) := by
  intro z hz
  obtain ⟨O, hO, hOc⟩ := isOpen_induced_iff.1
    (T.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod (isOpen_Ioo (a := (-1 : ℝ)) (b := 1))))
  have hzO : (z : E) ∈ O := hOc.ge ⟨(⟨z, hz.2⟩, 0), by simp, T.collar_zero _⟩
  have htrans := hQ.2 z ⟨hz.1, hT.le hz.2⟩
  have key : ∀ B : Set E, B ⊆ Q → (z : E) ∈ closure B → ∀ s : Set ℝ,
      (∀ q : T.surface × ℝ, q.2 ∈ Ioo (-1 : ℝ) 1 → (T.collar q : E) ∈ B → q.2 ∈ s) →
      z ∈ closure (Subtype.val ⁻¹' Q ∩ T.collar '' {q | q.2 ∈ s}) := by
    intro B hB hzB s hs
    refine mem_closure_iff.2 fun V hV hzV => ?_
    obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
    obtain ⟨y, ⟨hyV, hyO⟩, hyB⟩ := mem_closure_iff.1 hzB _ (hV'.inter hO) ⟨hzV, hzO⟩
    obtain ⟨q, hq, hqy⟩ := hOc.le (show (⟨y, hQA (hB hyB)⟩ : A) ∈ Subtype.val ⁻¹' O from hyO)
    exact ⟨⟨y, hQA (hB hyB)⟩, hyV, hB hyB,
      q, hs q hq.2 (by rw [hqy]; exact hyB), hqy⟩
  refine ⟨key _ inter_subset_left htrans.1 (Ioi 0) fun q hq hy => ?_,
    key _ sdiff_subset htrans.2 (Iio 0) fun q hq hy => ?_⟩
  · refine ((hH q).1 hy.2.1).1.lt_of_ne fun h => hy.2.2 ?_
    have hqS : T.collar q ∈ T.surface := T.collar_mem_surface_iff.2 h.symm
    exact hT.le hqS
  · exact not_le.1 fun h => hy.2 ((hH q).2 ⟨h, hq.2.le⟩)

omit [NormedSpace ℝ E] in
/-- The closure of the boundary outside the cusp part, in the manifold. -/
theorem preimage_frontier_eq :
    Subtype.val ⁻¹' (C ∩ outerBoundary A C) =
      (Subtype.val ⁻¹' C ∩ closure (boundary 3 A \ Subtype.val ⁻¹' C) : Set A) := by
  have him : Subtype.val '' (boundary 3 A \ Subtype.val ⁻¹' C) = setBoundary A \ C := by
    ext y
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx.1, rfl⟩, hx.2⟩,
      by rintro ⟨⟨x, hx, rfl⟩, hC⟩; exact ⟨x, ⟨hx, hC⟩, rfl⟩⟩
  ext x
  refine and_congr_right fun _ => ?_
  rw [closure_subtype, him]
  rfl

variable (h : IsTowerLevel A C L P) (hs : IsTowerShape A C L)
include h hs

omit h in
omit [NormedSpace ℝ E] in
/-- The sides lie in the frontier. -/
theorem IsTowerShape.sides_subset_frontier (hL : L ⊆ C) : L ⊆ C ∩ outerBoundary A C := by
  intro x hx
  refine ⟨hL hx, ?_⟩
  rcases hs.cusp_cases x (hL hx) with ⟨hd, -⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · exact absurd (.inl hx) (disjoint_left.1 hd (mem_connectedComponentIn (hL hx)))
  · obtain ⟨v, hv⟩ := e.surjective ⟨x, mem_connectedComponentIn (hL hx)⟩
    have hv' : (e v : E) = x := congrArg Subtype.val hv
    rw [← hv', (he v).2, ← (he v).1, hv']
    exact hx
  · obtain ⟨v, hv⟩ := e.surjective ⟨x, mem_connectedComponentIn (hL hx)⟩
    have hv' : (e v : E) = x := congrArg Subtype.val hv
    rw [← hv', (he v).2]
    exact .inl ((he v).1.1 (hv'.symm ▸ hx))

/-- The components of the cusp part are tori, annuli and discs. -/
theorem IsTowerShape.hasCuspCases :
    HasCuspCases (Subtype.val ⁻¹' C : Set A) (Subtype.val ⁻¹' (C ∩ outerBoundary A C)) := by
  intro x hx
  obtain ⟨hT, k₀, hk₀⟩ := exists_component_homeomorph (h.cusp_subset.trans (setBoundary_subset A)) hx
  let k := k₀.trans (Homeomorph.setCongr hT.symm)
  have hk : ∀ z, ((k z : A) : E) = z := hk₀
  have hmem : ∀ z, (k z : A) ∈ (Subtype.val ⁻¹' (C ∩ outerBoundary A C) : Set A) ↔
      (z : E) ∈ outerBoundary A C := fun z => by
    show ((k z : A) : E) ∈ C ∩ outerBoundary A C ↔ _
    rw [hk]
    exact and_iff_right (connectedComponentIn_subset _ _ z.2)
  rcases hs.cusp_cases _ hx with ⟨hd, ⟨e⟩⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · refine .inl ⟨disjoint_left.2 fun a ha haQ => ?_, ⟨e.trans k⟩⟩
    obtain ⟨z, hz⟩ := k.surjective ⟨a, ha⟩
    have hza : ((z : E)) = (a : E) := by rw [← hk z, hz]
    exact disjoint_left.1 hd z.2 (.inr (hza ▸ haQ.2))
  · exact .inr (.inl ⟨e.trans k, fun z => (hmem (e z)).trans (he z).2⟩)
  · obtain ⟨q, hq⟩ := exists_square_disc
    exact .inr (.inr ⟨(q.trans e).trans k,
      fun z => ((hmem (e (q z))).trans (he (q z)).2).trans (hq z)⟩)

/-- On the frontier are sides only, except on rectangles. -/
theorem IsTowerShape.annulus_sides :
    ∀ z ∈ (Subtype.val ⁻¹' (C ∩ outerBoundary A C) : Set A), z ∈ Subtype.val ⁻¹' L ∨
      Nonempty (closedBall (0 : ℂ) 1 ≃ₜ connectedComponentIn (Subtype.val ⁻¹' C : Set A) z) := by
  intro z hz
  obtain ⟨hT, k₀, hk₀⟩ :=
    exists_component_homeomorph (h.cusp_subset.trans (setBoundary_subset A)) hz.1
  let k := k₀.trans (Homeomorph.setCongr hT.symm)
  have hk : ∀ z, ((k z : A) : E) = z := hk₀
  rcases hs.cusp_cases _ hz.1 with ⟨hd, -⟩ | ⟨e, he⟩ | ⟨e, -⟩
  · exact absurd (.inr hz.2) (disjoint_left.1 hd (mem_connectedComponentIn hz.1))
  · obtain ⟨v, hv⟩ := e.surjective ⟨z, mem_connectedComponentIn hz.1⟩
    have hv' : (e v : E) = z := congrArg Subtype.val hv
    left
    show (z : E) ∈ L
    rw [← hv', (he v).1, ← (he v).2, hv']
    exact hz.2
  · obtain ⟨q, -⟩ := exists_square_disc
    exact .inr ⟨(q.trans e).trans k⟩

omit hs in
/-- A component of the cusp part is open in it. -/
theorem IsTowerLevel.exists_isOpen_component {x : A} (hx : (x : E) ∈ C) :
    ∃ O : Set A, IsOpen O ∧ connectedComponentIn (Subtype.val ⁻¹' C : Set A) x =
      Subtype.val ⁻¹' C ∩ O := by
  have hCc : IsClosed C := (Canon.GluingSpines.isCompact_of_isCompactPolyhedron h.cusp).isClosed
  set 𝒦 := {K' | ∃ z ∈ C, K' = connectedComponentIn C z} \ {connectedComponentIn C (x : E)}
  have hrest : IsClosed (⋃₀ 𝒦) := by
    rw [sUnion_eq_biUnion]
    refine ((finite_cuspComponents h.cusp).subset sdiff_subset).isClosed_biUnion ?_
    rintro _ ⟨⟨z, hz, rfl⟩, -⟩
    exact isClosed_of_closure_subset <| isPreconnected_connectedComponentIn.closure
      |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hz))
        (closure_minimal (connectedComponentIn_subset _ _) hCc)
  refine ⟨(Subtype.val ⁻¹' ⋃₀ 𝒦)ᶜ, (hrest.preimage continuous_subtype_val).isOpen_compl, ?_⟩
  rw [(exists_component_homeomorph (h.cusp_subset.trans (setBoundary_subset A)) hx).1]
  ext a
  constructor
  · refine fun ha => ⟨connectedComponentIn_subset C (x : E) ha, ?_⟩
    rintro ⟨_, ⟨⟨z, hz, rfl⟩, hne⟩, haz⟩
    exact hne ((connectedComponentIn_eq haz).trans (connectedComponentIn_eq ha).symm)
  · rintro ⟨haC, ha⟩
    by_contra hno
    exact ha ⟨connectedComponentIn C (a : E), ⟨⟨a, haC, rfl⟩, fun he => hno
      (show (a : E) ∈ connectedComponentIn C (x : E) from he ▸ mem_connectedComponentIn haC)⟩,
      mem_connectedComponentIn haC⟩

omit hs in
/-- Away from the frontier a component of the cusp part is open in the boundary. -/
theorem IsTowerLevel.isOpen_inner :
    ∀ x ∈ (Subtype.val ⁻¹' C : Set A), ∃ O : Set A, IsOpen O ∧
      connectedComponentIn (Subtype.val ⁻¹' C : Set A) x \
        Subtype.val ⁻¹' (C ∩ outerBoundary A C) = boundary 3 A ∩ O := by
  intro x hx
  obtain ⟨O, hO, hOx⟩ := h.exists_isOpen_component hx
  refine ⟨O ∩ (closure (boundary 3 A \ Subtype.val ⁻¹' C))ᶜ,
    hO.inter isClosed_closure.isOpen_compl, ?_⟩
  rw [preimage_frontier_eq, hOx]
  ext a
  constructor
  · rintro ⟨⟨haC, haO⟩, hno⟩
    obtain ⟨b, hb, hba⟩ := h.cusp_subset haC
    exact ⟨Subtype.ext hba ▸ hb, haO, fun hc => hno ⟨haC, hc⟩⟩
  · rintro ⟨hab, haO, hc⟩
    have haC : a ∈ (Subtype.val ⁻¹' C : Set A) :=
      by_contra fun hn => hc (subset_closure ⟨hab, hn⟩)
    exact ⟨⟨haC, haO⟩, fun hn => hc hn.2⟩

omit [NormedSpace ℝ E] h hs in
/-- A connected part that is closed and has closed rest is a component. -/
theorem eq_connectedComponentIn_of_closed_rest {X : Type*} [TopologicalSpace X] {Q R : Set X}
    (hR : IsPreconnected R) (hRQ : R ⊆ Q) (hRc : IsClosed R) (hrest : IsClosed (Q \ R)) {z : X}
    (hz : z ∈ R) : R = connectedComponentIn Q z := by
  refine Subset.antisymm (hR.subset_connectedComponentIn hz hRQ) fun y hy => ?_
  by_contra hyR
  obtain ⟨w, -, hwR, hwn⟩ := isPreconnected_closed_iff.1
    (isPreconnected_connectedComponentIn (F := Q) (x := z)) R (Q \ R) hRc hrest
    (fun w hw => (em (w ∈ R)).imp id fun hw' => ⟨connectedComponentIn_subset Q z hw, hw'⟩)
    ⟨z, mem_connectedComponentIn (hRQ hz), hz⟩ ⟨y, hy, connectedComponentIn_subset Q z hy, hyR⟩
  exact hwn.2 hwR

/-- **The circles of the frontier.** -/
theorem IsTowerShape.exists_frontier_circle :
    ∀ z ∈ (Subtype.val ⁻¹' (C ∩ outerBoundary A C) : Set A), ∃ e : Circle → A, IsEmbedding e ∧
      range e = connectedComponentIn (Subtype.val ⁻¹' (C ∩ outerBoundary A C)) z ∧
      ∃ U, IsOpen U ∧ range e = Subtype.val ⁻¹' (C ∩ outerBoundary A C) ∩ U := by
  intro z hz
  set Q : Set A := Subtype.val ⁻¹' (C ∩ outerBoundary A C)
  have hCc : IsClosed C := (Canon.GluingSpines.isCompact_of_isCompactPolyhedron h.cusp).isClosed
  have hQc : IsClosed Q := (hCc.inter isClosed_closure).preimage continuous_subtype_val
  obtain ⟨O, hO, hOz⟩ := h.exists_isOpen_component hz.1
  set Z := connectedComponentIn (Subtype.val ⁻¹' C : Set A) z
  -- a circle with closed rest
  have mk : ∀ g : Circle → A, IsEmbedding g → z ∈ range g → range g ⊆ Q →
      IsClosed (Q \ range g) → ∃ e : Circle → A, IsEmbedding e ∧
        range e = connectedComponentIn Q z ∧ ∃ U, IsOpen U ∧ range e = Q ∩ U := by
    intro g hg hzg hgQ hrest
    refine ⟨g, hg, eq_connectedComponentIn_of_closed_rest (isPreconnected_range hg.continuous) hgQ
      (isCompact_range hg.continuous).isClosed hrest hzg, (Q \ range g)ᶜ, hrest.isOpen_compl, ?_⟩
    ext a
    exact ⟨fun ha => ⟨hgQ ha, fun hn => hn.2 ha⟩, fun ha => by_contra fun hn => ha.2 ⟨ha.1, hn⟩⟩
  have hout : Q \ Z = Q \ O := by
    ext a
    rw [Set.mem_sdiff, Set.mem_sdiff, hOz]
    exact and_congr_right fun ha => not_congr ⟨fun h => h.2, fun h => ⟨ha.1, h⟩⟩
  have hzZ : z ∈ Z := mem_connectedComponentIn hz.1
  rcases hs.hasCuspCases h z hz.1 with ⟨hd, -⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · exact absurd hz (disjoint_left.1 hd hzZ)
  · obtain ⟨⟨u, s⟩, hus⟩ := e.surjective ⟨z, hzZ⟩
    have hus' : (e (u, s) : A) = z := congrArg Subtype.val hus
    have hs1 : |(s : ℝ)| = 1 := (he (u, s)).1 (by rw [hus']; exact hz)
    let g : Circle → A := fun v => e (v, s)
    have hg : Continuous g := by fun_prop
    let other : Set A := (fun v => (e v : A)) '' (univ ×ˢ {t : Icc (-1 : ℝ) 1 | (t : ℝ) = -(s : ℝ)})
    have hoc : IsClosed other := ((isCompact_univ.prod
      (isClosed_eq continuous_subtype_val continuous_const).isCompact).image (by fun_prop)).isClosed
    refine mk g (hg.isClosedEmbedding fun a b hab => (Prod.mk.inj (e.injective (Subtype.ext hab))).1
      ).isEmbedding ⟨u, hus'⟩ (range_subset_iff.2 fun v => (he (v, s)).2 hs1) ?_
    have : Q \ range g = (Q \ O) ∪ (Q ∩ other) := by
      rw [← hout]
      ext a
      constructor
      · rintro ⟨haQ, hag⟩
        by_cases haZ : a ∈ Z
        · obtain ⟨⟨v, t⟩, hvt⟩ := e.surjective ⟨a, haZ⟩
          have hvt' : (e (v, t) : A) = a := congrArg Subtype.val hvt
          have ht1 : |(t : ℝ)| = 1 := (he (v, t)).1 (by rw [hvt']; exact haQ)
          refine .inr ⟨haQ, (v, t), ⟨mem_univ _, ?_⟩, hvt'⟩
          rcases (abs_eq_abs.1 (ht1.trans hs1.symm)) with h' | h'
          · exact absurd ⟨v, (congrArg (fun r => (e (v, r) : A)) (Subtype.ext h').symm).trans hvt'⟩ hag
          · exact h'
        · exact .inl ⟨haQ, haZ⟩
      · rintro (⟨haQ, haZ⟩ | ⟨haQ, ⟨v, t⟩, ⟨-, ht⟩, rfl⟩)
        · exact ⟨haQ, fun ⟨v, hv⟩ => haZ (hv ▸ (e (v, s)).2)⟩
        · refine ⟨haQ, fun ⟨w, hw⟩ => ?_⟩
          obtain ⟨-, rfl⟩ := Prod.mk.inj (e.injective (Subtype.ext hw))
          have h0 : (s : ℝ) = 0 := by linarith [show (s : ℝ) = -(s : ℝ) from ht]
          rw [h0, abs_zero] at hs1
          exact zero_ne_one hs1
    rw [this]
    exact (hQc.sdiff hO).union (hQc.inter hoc)
  · obtain ⟨w, hw⟩ := e.surjective ⟨z, hzZ⟩
    have hw' : (e w : A) = z := congrArg Subtype.val hw
    let g : Circle → A := fun v => e ⟨v, mem_closedBall_zero_iff.2 (Circle.norm_coe v).le⟩
    have hg : Continuous g := by fun_prop
    refine mk g (hg.isClosedEmbedding fun a b hab => Circle.coe_injective
      (congrArg (fun x : closedBall (0 : ℂ) 1 => (x : ℂ)) (e.injective (Subtype.ext hab)))).isEmbedding
      ⟨⟨w, mem_sphere_zero_iff_norm.2 ((he w).1 (by rw [hw']; exact hz))⟩, hw'⟩
      (range_subset_iff.2 fun v => (he _).2 (Circle.norm_coe v)) ?_
    have : Q \ range g = Q \ O := by
      rw [← hout]
      ext a
      refine and_congr_right fun haQ => not_congr ⟨fun ⟨v, hv⟩ => hv ▸ (e _).2, fun haZ => ?_⟩
      obtain ⟨x, hx⟩ := e.surjective ⟨a, haZ⟩
      have hx' : (e x : A) = a := congrArg Subtype.val hx
      exact ⟨⟨x, mem_sphere_zero_iff_norm.2 ((he x).1 (by rw [hx']; exact haQ))⟩, hx'⟩
    rw [this]
    exact hQc.sdiff hO

omit hs h in
omit [NormedSpace ℝ E] in
/-- The boundary is a surface. -/
theorem exists_boundary_chart (hM : IsTopologicalManifold 3 A) (x : boundary 3 A) :
    ∃ e : OpenPartialHomeomorph (boundary 3 A) ℂ, x ∈ e.source := by
  let k : boundary 3 A ≃ₜ setBoundary A := IsEmbedding.subtypeVal.homeomorphImage _
  obtain ⟨e, he⟩ := hasPlaneCharts_setBoundary hM (k x)
  exact ⟨k.toOpenPartialHomeomorph.trans e, by simpa using he⟩

end Manifold3.Hyperbolisation

end
