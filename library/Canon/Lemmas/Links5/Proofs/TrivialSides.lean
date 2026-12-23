/-
Trivial sides of curves on the boundary of a complex are trivial sides of curves on a surface.
-/
import Canon.Lemmas.Links5.Proofs.DrawnCircles
import Canon.Lemmas.Links5.Proofs.FlagDiscEuler

/-!
# Trivial sides of curves

Whether a side of a curve is trivial with respect to a boundary pattern is defined twice: in
`Canon/Published5/BoundaryPattern.lean` for subsets of a surface, and in
`Canon/Lemmas/NormalSurfaces/Knottedness/Useful.lean` by counting, for the arcs of a surface in the
boundary of a cell complex and its marked edges. On the boundary with the arcs drawn on it the two
definitions agree for curves that cross the pattern at most three times.

## Main results

* `Links5.isTrivialSide_iff`: the two definitions agree.
-/

open Equiv Set Topology StateCircles FlagSurface
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern

namespace Links5

variable {C : PatternedComplex} {P : C.Pattern} {hsep : C.HasSeparateCaps}
  {col : Place P.count → Bool}

/-- The vertices of the pattern are vertices of the complex at which three marked edges meet. -/
theorem exists_corner_of_mem_vertices (hreg : C.HasRegularVertices)
    (hm : Published5.IsBoundaryPattern (markSet P hsep)) {x : DrawnSurface P hsep}
    (hx : x ∈ Published5.vertices (markSet P hsep)) :
    ∃ (d : Fin C.size) (hd : C.kind d = .lake), C.mark d = true ∧
      x = .point _ (cornerFlag hd) (sidePoint 0 0) ∧
        Nat.card {e // C.mark e = true ∧ C.kind e = .lake ∧ C.vertexSetoid d e} = 3 := by
  have hS := exists_chart_drawn (P := P) hsep
  obtain ⟨⟨φ, hφ, z, hz, rfl⟩, hx⟩ := hx
  rw [← Published5.hasValence_two_iff hS] at hx
  have hz' : z.1 1 = 0 := by
    by_contra h
    exact hx (hasValence_drawn_edge hsep (A := markSides P) hφ hz h)
  obtain rfl : z = sidePoint 0 0 := by rw [← hz']; exact eq_sidePoint hz
  obtain ⟨⟨u, hu⟩, hM, e⟩ := exists_tail_at_vertex hsep (A := markSides P)
    (fun u => drawnMate_mem_markSides) hφ
  obtain ⟨y, hy, hm'⟩ := hM
  obtain rfl : u = .seg y := hy
  rw [e] at hx ⊢
  obtain ⟨d, rfl⟩ | ⟨p, rfl⟩ := corner_or_point y
  · refine ⟨d, hu, hm', rfl, ?_⟩
    have hv := hasValence_markSet_corner (P := P) hsep hreg hu
    exact ((isBoundaryPattern_markSet_iff hsep hreg).1 hm d hu hm').resolve_left
      fun h => hx (by rwa [h] at hv)
  · exact absurd (hasValence_markSet_point hsep hu hm' rfl) hx

/-- The marked edges at a vertex of a side are all on the side. -/
theorem isMarkedTail_iff (hreg : C.HasRegularVertices) (hsep : C.HasSeparateCaps)
    (hcol : P.IsColouring col) {d : Fin C.size} (hd : C.kind d = .lake ∧ col ⟨d, 0⟩ = true)
    (e : Fin C.size) : P.IsMarkedTail col e ∧ C.vertexSetoid d e ↔
      C.mark e = true ∧ C.kind e = .lake ∧ C.vertexSetoid d e := by
  have hne : ∀ {d : Fin C.size}, C.kind d = .lake → C.kind d ≠ .glued := fun h => by
    rw [h]
    decide
  refine ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun ⟨hm, hk, h⟩ => ⟨⟨hm, hk, ?_⟩, h⟩⟩
  rw [(hcol.turn_lake hsep hd.1 ((vertexSetoid_iff_sameCycle hreg (hne hd.1) (hne hk)).1 h)).2]
  exact hd.2

/-- **Trivial sides counted in the complex are trivial sides** on its boundary. -/
theorem isTrivialSide_sideSet (hreg : C.HasRegularVertices)
    (hm : Published5.IsBoundaryPattern (markSet P hsep)) {p : Point P.count}
    (hp : C.kind p.1 = .lake) (hcr : P.crossings ≤ 3) (h : P.IsTrivialSide col) :
    Published5.IsTrivialSide (markSet P hsep) (rimSet P hsep) (sideSet hsep col) := by
  have hcol := h.isColouring
  have ht := transverse_markSet_rimSet hsep hcol hm
  refine Published5.isTrivialSide_of_subsingleton_vertices hm
    (isDisk_sideSet hreg hcol h.isDiscSide hp) (isOpen_sideSet_diff hcol) ht
    ((encard_markSet_inter_rimSet hsep).trans_le (by exact_mod_cast hcr))
    (fun J hJ => not_isJordanCurve_of_no_circle hreg hcol h.no_circle hJ) ?_
  have key : ∀ x ∈ Published5.vertices (markSet P hsep) ∩ sideSet hsep col,
      ∃ (d : Fin C.size) (hd : C.kind d = .lake), P.IsBranch col d ∧
        x = .point _ (cornerFlag hd) (sidePoint 0 0) := by
    rintro _ ⟨hx, ψ, hψ, w, rfl⟩
    have hr : FlagSpace.point _ ψ w ∉ rimSet P hsep := fun h =>
      Published5.notMem_vertices_of_transverse ht h hx
    obtain ⟨d, hd, hmd, e, h3⟩ := exists_corner_of_mem_vertices hreg hm hx
    have hc := ((inColour_iff_or_mem_rimSet hcol
      (FlagSpace.point_eq_point_iff.1 e).2).resolve_right hr).1 hψ
    refine ⟨d, hd, ⟨⟨hmd, hc⟩, ?_⟩, e⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight (isMarkedTail_iff hreg hsep hcol hc)), h3]
  intro x hx y hy
  obtain ⟨d, hd, hdb, rfl⟩ := key x hx
  obtain ⟨e, he, heb, rfl⟩ := key y hy
  refine FlagSpace.point_eq_point_iff.2 ⟨rfl, (sharesVertex_iff hsep).2 ?_⟩
  exact sameCycle_turnPlace_corner.2 ⟨e, (vertexSetoid_iff_sameCycle hreg (by rw [hd]; decide)
    (by rw [he]; decide)).1 (h.branch_unique d e hdb heb), rfl⟩

/-- A side that is a disc is one in the complex. -/
theorem isDiscSide_of_isDisk (hreg : C.HasRegularVertices) (hcol : P.IsColouring col)
    (h : MarkedSurface.IsDisk (sideSet hsep col) (rimSet P hsep)) : P.IsDiscSide col := by
  obtain ⟨f, hf, hfB, hfC⟩ := h
  have hi : IsEmbedding (sideInclusion hsep hcol) :=
    ((continuous_sideInclusion hsep hcol).isClosedEmbedding
      (sideInclusion_injective hsep hcol)).isEmbedding
  let e : SideSurface hsep hcol ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
    (hi.toHomeomorph.trans (Homeomorph.setCongr ((range_sideInclusion hcol).trans hfB.symm))).trans
      hf.toHomeomorph.symm
  have he : ∀ p, ‖(e p : ℂ)‖ = 1 ↔ p ∈ border (sideChanges hsep hcol) := fun p => by
    have h1 : f (e p) = sideInclusion hsep hcol p :=
      congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply _)
    have h2 : f (e p) ∈ f '' {z | ‖(z : ℂ)‖ = 1} ↔ ‖(e p : ℂ)‖ = 1 := hf.injective.mem_set_image
    rw [← h2, hfC, h1, ← image_border hcol]
    exact (sideInclusion_injective hsep hcol).mem_set_image
  obtain ⟨hc, hχ⟩ := isConnected_and_eulerChar_of_homeomorph
    (isBorderedSurface_darts (next := nextSide hcol) (mateSide_mateSide hsep hcol)) e he
  exact isDiscSide_iff.2
    ⟨(isConnected_side_iff hsep hcol).1 hc, (eulerChar_side hsep hcol hreg).symm.trans hχ⟩

/-- A pattern has no closed piece inside a trivial side. -/
theorem eq_empty_of_isTrivialSide {S : Type*} [TopologicalSpace S] {M B R K : Set S}
    (h : Published5.IsTrivialSide M R B) (hBo : IsOpen (B \ R)) (hK : IsCompact K)
    (hKM : K ⊆ M ∩ (B \ R)) (hKl : ∀ x ∈ K, MarkedSurface.PlanarAt K x {z | z.im = 0}) :
    K = ∅ := by
  obtain ⟨dirs, e, hdirs, hes, -, he, -⟩ := h.exists_chart hBo
  rw [MarkedSurface.image_inter_source_eq_iff] at he
  have hKe : K ⊆ e.source := fun x hx => hes.ge (hKM hx).2
  by_contra hne
  obtain ⟨x, hxK, hx⟩ := hK.exists_isMaxOn (nonempty_iff_ne_empty.2 hne)
    (e.continuousOn.mono hKe).norm
  have hx : ∀ y ∈ K, ‖e y‖ ≤ ‖e x‖ := hx
  by_cases h0 : e x = 0
  · obtain ⟨f, hfx, hf0, hf⟩ := hKl x hxK
    rw [MarkedSurface.image_inter_source_eq_iff] at hf
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, (t : ℂ) ∈ f.target :=
      Complex.continuous_ofReal.continuousAt.continuousWithinAt.eventually_mem
        (f.open_target.mem_nhds (by rw [Complex.ofReal_zero, ← hf0]; exact f.map_source hfx))
    obtain ⟨t, ht, ht0⟩ := (ht.and self_mem_nhdsWithin).exists
    have hy : f.symm t ∈ K := (hf _ (f.map_target ht)).2 (by rw [f.right_inv ht]; simp)
    have hyx : f.symm t = x := e.injOn (hKe hy) (hKe hxK) (by
      rw [h0]
      exact norm_le_zero_iff.1 ((hx _ hy).trans (by rw [h0, norm_zero])))
    have := f.right_inv ht
    rw [hyx, hf0] at this
    exact ht0.ne (by exact_mod_cast this)
  · have hxM : MarkedSurface.PlanarAt M x {z | z.im = 0} := by
      by_contra hM
      exact h0 (Published5.apply_eq_zero_of_mem_vertices hdirs e
        ((MarkedSurface.image_inter_source_eq_iff e).2 he) ⟨(hKM hxK).1, hM⟩ (hKe hxK))
    obtain ⟨U, hU, hxU, hMU⟩ := exists_isOpen_inter_subset_of_line
      (fun y hy => (hKM hy).1) (hKl x hxK) hxM
    obtain ⟨u, hu, t, ht, hxt⟩ : e x ∈ MarkedSurface.star dirs := (he x (hKe hxK)).1 (hKM hxK).1
    have hW : ∀ᶠ r : ℝ in 𝓝[>] 1, (r : ℂ) * e x ∈ e.target ∩ e.symm ⁻¹' U := by
      have hc : Continuous fun r : ℝ => (r : ℂ) * e x := by fun_prop
      refine hc.continuousAt.continuousWithinAt.eventually_mem
        ((e.symm.isOpen_inter_preimage hU).mem_nhds ?_)
      beta_reduce
      rw [Complex.ofReal_one, one_mul]
      exact ⟨e.map_source (hKe hxK), by rwa [mem_preimage, e.left_inv (hKe hxK)]⟩
    obtain ⟨r, ⟨hr, hrU⟩, hr1⟩ := (hW.and self_mem_nhdsWithin).exists
    have hr1 : 1 < r := hr1
    have hy : e.symm ((r : ℂ) * e x) ∈ K := hMU ⟨(he _ (e.map_target hr)).2 (by
      rw [e.right_inv hr, hxt]
      exact ⟨u, hu, r * t, mul_nonneg (by linarith) ht, by push_cast; ring⟩), hrU⟩
    have := hx _ hy
    rw [e.right_inv hr, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
    nlinarith [norm_pos_iff.2 h0]

/-- A vertex of a side where marked edges branch is a vertex of the pattern. -/
theorem mem_vertices_of_isBranch (hreg : C.HasRegularVertices) (hcol : P.IsColouring col)
    (hm : Published5.IsBoundaryPattern (markSet P hsep)) {d : Fin C.size} (hd : P.IsBranch col d) :
    .point _ (cornerFlag hd.1.2.1) (sidePoint 0 0) ∈ Published5.vertices (markSet P hsep) ∩
      (sideSet hsep col \ rimSet P hsep) := by
  have hS := exists_chart_drawn (P := P) hsep
  have hv := hasValence_markSet_corner (P := P) hsep hreg hd.1.2.1
  have hV : FlagSpace.point _ (cornerFlag hd.1.2.1) (sidePoint 0 0) ∈
      Published5.vertices (markSet P hsep) := by
    refine ⟨⟨_, ⟨_, rfl, hd.1.1⟩, _, by simp [sidePoint], rfl⟩, fun h => ?_⟩
    have h2 := hasValence_unique hS hv ((Published5.hasValence_two_iff hS).2 h)
    have h3 := hd.2
    rw [Nat.card_congr (Equiv.subtypeEquivRight (isMarkedTail_iff hreg hsep hcol hd.1.2)), h2] at h3
    omega
  exact ⟨hV, ⟨cornerFlag hd.1.2.1, hd.1.2, _, rfl⟩, fun h =>
    Published5.notMem_vertices_of_transverse (transverse_markSet_rimSet hsep hcol hm) h hV⟩

/-- Marked edges that make a circle in a side are a closed piece of the pattern. -/
theorem eq_empty_of_even (hreg : C.HasRegularVertices) (hcol : P.IsColouring col)
    (hm : Published5.IsBoundaryPattern (markSet P hsep))
    (h : Published5.IsTrivialSide (markSet P hsep) (rimSet P hsep) (sideSet hsep col))
    {A : Set (Fin C.size)} (hA : ∀ d ∈ A, P.IsMarkedTail col d ∧ P.count d = 0 ∧
      ∃ e ∈ A, e ≠ d ∧ P.gapSetoid ⟨d, 0⟩ ⟨e, 0⟩)
    (hA' : ∀ d ∈ A, Even (Nat.card {e // e ∈ A ∧ C.vertexSetoid d e})) : A = ∅ := by
  have hne : ∀ {d : Fin C.size}, C.kind d = .lake → C.kind d ≠ .glued := fun h => by
    rw [h]
    decide
  have hS := exists_chart_drawn (P := P) hsep
  let B : Set P.CutDart := {u | ∃ d ∈ A, u = .seg ⟨d, 0⟩}
  have hB : ∀ u ∈ B, drawnMate P u ∈ B := by
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨hdm, -, e, he, hed, h⟩ := hA d hd
    refine ⟨e, he, congrArg CutDart.seg ?_⟩
    exact (((P.gapSetoid_iff_mateGap (hne hdm.2.1) (hne (hA e he).1.2.1)).1 h).resolve_left
      fun h => hed (congrArg Sigma.fst h)).symm
  have hBM : B ⊆ markSides P := by
    rintro _ ⟨d, hd, rfl⟩
    exact ⟨_, rfl, (hA d hd).1.1⟩
  -- two of the marked edges meet at each vertex on them
  have hcard : ∀ d (hd : d ∈ A), Published5.HasValence (edgeSet (drawnChanges hsep) {ψ | ψ.1.1 ∈ B})
      (.point _ (cornerFlag (hA d hd).1.2.1) (sidePoint 0 0)) 2 := fun d hd => by
    have hk := (hA d hd).1.2.1
    refine hasValence_drawn hsep hB _ ?_
    let f : {e // e ∈ A ∧ C.vertexSetoid d e} → {u : LakeSide P // u.1 ∈ B ∧
        (turnPlace P).SameCycle (vertexPlace (⟨.seg ⟨d, 0⟩, hk⟩, false)) (tailPlace u.1)} :=
      fun e => ⟨⟨.seg ⟨e.1, 0⟩, (hA e.1 e.2.1).1.2.1⟩, ⟨e.1, e.2.1, rfl⟩,
        sameCycle_turnPlace_corner.2 ⟨e.1, (vertexSetoid_iff_sameCycle hreg (hne hk)
          (hne (hA e.1 e.2.1).1.2.1)).1 e.2.2, rfl⟩⟩
    have hf : Function.Bijective f := by
      refine ⟨fun e e' h => ?_, ?_⟩
      · exact Subtype.ext (congrArg Sigma.fst (CutDart.seg.inj (congrArg (fun u => u.1.1) h)))
      · rintro ⟨⟨u, hu⟩, huB, h⟩
        obtain ⟨e, he, rfl⟩ := id huB
        obtain ⟨e', he', e''⟩ := sameCycle_turnPlace_corner.1 h
        obtain rfl : e = e' := congrArg Sigma.fst e''
        exact ⟨⟨e, he, (vertexSetoid_iff_sameCycle hreg (hne hk) (hne hu)).2 he'⟩, rfl⟩
    refine (Nat.card_eq_of_bijective f hf).symm.trans ?_
    have h1 : 0 < Nat.card {e // e ∈ A ∧ C.vertexSetoid d e} :=
      Nat.card_pos_iff.2 ⟨⟨d, hd, Setoid.refl' _ _⟩, inferInstance⟩
    have h3 : Nat.card {e // e ∈ A ∧ C.vertexSetoid d e} ≤
        Nat.card {e // C.mark e = true ∧ C.kind e = .lake ∧ C.vertexSetoid d e} :=
      Nat.card_le_card_of_injective
        (fun e => ⟨e.1, (hA e.1 e.2.1).1.1, (hA e.1 e.2.1).1.2.1, e.2.2⟩)
        fun e e' h => Subtype.ext (congrArg (fun e => e.1) h)
    have h4 := (isBoundaryPattern_markSet_iff hsep hreg).1 hm d hk (hA d hd).1.1
    obtain ⟨k, hk⟩ := hA' d hd
    omega
  -- the curve misses them
  have hpoint : ∀ φ : LakeSide P × Bool, φ.1.1 ∈ B → ∀ z : stdSimplex ℝ (Fin 3), z.1 2 = 0 →
      z.1 1 = 0 → ∃ (d : Fin C.size) (hd : d ∈ A), FlagSpace.point (drawnChanges hsep) φ z =
        .point _ (cornerFlag (hA d hd).1.2.1) (sidePoint 0 0) := by
    intro φ hφ z hz hz'
    rw [eq_sidePoint hz, hz']
    obtain ⟨⟨_, hu⟩, ⟨d, hd, rfl⟩, e⟩ := exists_tail_at_vertex hsep hB hφ
    exact ⟨d, hd, e⟩
  have hK : edgeSet (drawnChanges hsep) {ψ | ψ.1.1 ∈ B} = ∅ := by
    refine eq_empty_of_isTrivialSide h (isOpen_sideSet_diff hcol) (isCompact_edgeSet _) ?_ ?_
    · rintro _ ⟨φ, hφ, z, hz, rfl⟩
      refine ⟨⟨φ, hBM hφ, z, hz, rfl⟩, ?_, fun hr => ?_⟩
      · obtain ⟨d, hd, e⟩ := id hφ
        exact ⟨φ, e ▸ (hA d hd).1.2, z, rfl⟩
      · by_cases hz' : z.1 1 = 0
        · obtain ⟨d, hd, e⟩ := hpoint φ hφ z hz hz'
          obtain ⟨q, hq⟩ := (markSet_inter_rimSet hsep).le ⟨⟨φ, hBM hφ, z, hz, rfl⟩, hr⟩
          obtain ⟨d', -, h'⟩ := sameCycle_turnPlace_corner.1
            ((sharesVertex_iff hsep).1 (FlagSpace.point_eq_point_iff.1 (e.symm.trans hq.symm)).2)
          exact absurd (congrArg (fun x : Place P.count => (x.2 : ℕ)) h') (Nat.succ_ne_zero _)
        · obtain ⟨h, e⟩ := exists_edgeArc_eq (s := drawnChanges hsep) (x := φ) hz
          obtain ⟨d, hd, e'⟩ := id hφ
          exact edgeArc_notMem_rimSet hsep e' ⟨h.1.lt_of_ne' hz', h.2.trans_lt one_lt_two⟩ (e ▸ hr)
    · rintro _ ⟨φ, hφ, z, hz, rfl⟩
      refine Published5.HasValence.planarAt_line hS ?_
      by_cases hz' : z.1 1 = 0
      · obtain ⟨d, hd, e⟩ := hpoint φ hφ z hz hz'
        exact e ▸ hcard d hd
      · exact hasValence_drawn_edge hsep hφ hz hz'
  refine eq_empty_of_forall_notMem fun d hd => ?_
  have : FlagSpace.point _ (cornerFlag (hA d hd).1.2.1) (sidePoint 0 0) ∈
      edgeSet (drawnChanges hsep) {ψ | ψ.1.1 ∈ B} := ⟨_, ⟨d, hd, rfl⟩, _, by simp [sidePoint], rfl⟩
  exact hK.le this

/-- **Trivial sides in a complex are trivial sides** on its boundary, and conversely. -/
theorem isTrivialSide_iff (hreg : C.HasRegularVertices) (hcol : P.IsColouring col)
    (hm : Published5.IsBoundaryPattern (markSet P hsep)) {p : Point P.count}
    (hp : C.kind p.1 = .lake) (hcr : P.crossings ≤ 3) : P.IsTrivialSide col ↔
      Published5.IsTrivialSide (markSet P hsep) (rimSet P hsep) (sideSet hsep col) := by
  refine ⟨isTrivialSide_sideSet hreg hm hp hcr, fun h => ⟨hcol, ?_, fun d e hd he => ?_,
    fun A => eq_empty_of_even hreg hcol hm h⟩⟩
  · obtain ⟨f, -, hf, hfB, hfC, -⟩ := h
    exact isDiscSide_of_isDisk hreg hcol ⟨f, hf, hfB, hfC⟩
  · have h1 := mem_vertices_of_isBranch hreg hcol hm hd
    have h2 := mem_vertices_of_isBranch hreg hcol hm he
    have h3 := h.subsingleton_vertices (isOpen_sideSet_diff hcol) h1 h2
    obtain ⟨d', h4, h5⟩ := sameCycle_turnPlace_corner.1
      ((sharesVertex_iff hsep).1 (FlagSpace.point_eq_point_iff.1 h3).2)
    obtain rfl : e = d' := congrArg Sigma.fst h5
    exact (vertexSetoid_iff_sameCycle hreg (by rw [hd.1.2.1]; decide)
      (by rw [he.1.2.1]; decide)).2 h4

end Links5
