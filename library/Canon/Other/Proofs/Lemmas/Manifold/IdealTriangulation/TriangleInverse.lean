import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleSymmetry
import Canon.Other.Proofs.Lemmas.Topology.ExtensionThroughFolding
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# Maps of the standard triangle less its corners

A continuous map of the triangle less its corners that is a bijection of the open triangle, has
finite fibres and carries each open side onto an open side has an inverse that extends continuously
to the closed triangle, as a bijection that takes corners to corners. The inverse is found as a
lift through the closure of the graph.
-/

noncomputable section

open Set Function Filter
open scoped Topology

namespace Canon

/-- A point of the triangle that is no corner is inside or on an open side. -/
lemma mem_interior_or_side {z : EuclideanPlane}
    (hz : z ∈ stdTriangle \ range stdTriangleVertex) :
    z ∈ stdTriangleInterior ∨ ∃ k, z ∈ stdTriangleSide k := by
  rcases mem_stdTriangle_cases hz.1 with h | h | ⟨k, rfl⟩
  exacts [.inl h, .inr h, absurd ⟨k, rfl⟩ hz.2]

/-- The open triangle has no corner. -/
lemma interior_subset_sdiff_vertex :
    stdTriangleInterior ⊆ stdTriangle \ range stdTriangleVertex := by
  rintro z hz
  refine ⟨stdTriangleInterior_subset hz, ?_⟩
  rintro ⟨k, rfl⟩
  fin_cases k <;> simp [stdTriangleVertex, stdTriangleInterior] at hz

/-- An open side has no corner. -/
lemma side_subset_sdiff_vertex (k : Fin 3) :
    stdTriangleSide k ⊆ stdTriangle \ range stdTriangleVertex := fun _ hz =>
  ⟨stdTriangleSide_subset k hz, fun ⟨l, e⟩ => stdTriangleVertex_notMem_side k l (e ▸ hz)⟩

/-- An open side misses the open triangle. -/
lemma disjoint_side_interior (k : Fin 3) :
    Disjoint (stdTriangleSide k) stdTriangleInterior := disjoint_left.2 fun z hk ⟨i₀, i₁, i₂⟩ => by
  rcases stdTriangleSide_coord hk with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> linarith [h.1, h.2.1, h.2.2]

/-- Every point of the triangle is a limit of points inside. -/
lemma stdTriangle_subset_closure_interior : stdTriangle ⊆ closure stdTriangleInterior := by
  rw [← interior_stdTriangle, convex_stdTriangle.closure_interior_eq_closure_of_nonempty_interior
    ⟨EuclideanSpace.single (0 : Fin 2) (1 / 4) + EuclideanSpace.single (1 : Fin 2) (1 / 4), by
      rw [interior_stdTriangle]; norm_num [stdTriangleInterior]⟩]
  exact subset_closure

/-- The inverse of a map of the triangle less its corners which is a bijection of the open
triangle, has finite fibres and carries sides onto sides extends to the closed triangle. -/
theorem exists_triangle_inverse {ψ : EuclideanPlane → EuclideanPlane}
    (hc : ContinuousOn ψ (stdTriangle \ range stdTriangleVertex))
    (hi : InjOn ψ stdTriangleInterior) (him : ψ '' stdTriangleInterior = stdTriangleInterior)
    (hside : ∀ k, ∃ j, ψ '' stdTriangleSide k = stdTriangleSide j)
    (hfin : ∀ w, ((stdTriangle \ range stdTriangleVertex) ∩ ψ ⁻¹' {w}).Finite) :
    ∃ Φ : EuclideanPlane → EuclideanPlane, ContinuousOn Φ stdTriangle ∧ InjOn Φ stdTriangle ∧
      MapsTo Φ stdTriangleInterior stdTriangleInterior ∧
      MapsTo Φ (frontier stdTriangle) (frontier stdTriangle) ∧
      (∀ w ∈ frontier stdTriangle, Φ w ∈ range stdTriangleVertex ↔ w ∈ range stdTriangleVertex) ∧
      ∀ z ∈ stdTriangle \ range stdTriangleVertex, Φ (ψ z) = z := by
  classical
  set K := stdTriangle \ range stdTriangleVertex with hK
  set Ω := stdTriangleInterior with hΩ
  have hopen : IsOpen Ω := by rw [hΩ, ← interior_stdTriangle]; exact isOpen_interior
  have hψΩ : MapsTo ψ Ω Ω := fun z hz => him.subset (mem_image_of_mem ψ hz)
  have hΩK : Ω ⊆ K := interior_subset_sdiff_vertex
  have hψK : MapsTo ψ K K := fun z hz => by
    rcases mem_interior_or_side hz with h | ⟨k, h⟩
    · exact hΩK (hψΩ h)
    · obtain ⟨j, hj⟩ := hside k
      exact side_subset_sdiff_vertex j (hj ▸ mem_image_of_mem ψ h)
  have hψint : ∀ z ∈ K, ψ z ∈ Ω → z ∈ Ω := fun z hz h => by
    rcases mem_interior_or_side hz with h' | ⟨k, h'⟩
    · exact h'
    · obtain ⟨j, hj⟩ := hside k
      exact absurd h ((disjoint_side_interior j).notMem_of_mem_left
        (hj ▸ mem_image_of_mem ψ h'))
  -- the inverse on the open triangle
  set inv := invFunOn ψ Ω with hinv
  have hinvm : ∀ w ∈ Ω, inv w ∈ Ω ∧ ψ (inv w) = w := fun w hw =>
    ⟨invFunOn_mem (him.symm.subset hw), invFunOn_eq (him.symm.subset hw)⟩
  have hinvl : ∀ z ∈ Ω, inv (ψ z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  have hinvc : ContinuousOn inv Ω := (continuousOn_open_iff hopen).2 fun W hW => by
    have e : Ω ∩ inv ⁻¹' W = ψ '' (Ω ∩ W) := Set.ext fun w =>
      ⟨fun ⟨hw, hwW⟩ => ⟨inv w, ⟨(hinvm w hw).1, hwW⟩, (hinvm w hw).2⟩,
        fun ⟨z, ⟨hz, hzW⟩, e⟩ => e ▸ ⟨hψΩ hz,
          show inv (ψ z) ∈ W from (hinvl z hz).symm ▸ hzW⟩⟩
    exact e ▸ isOpen_image_of_continuousOn_injOn (hopen.inter hW)
      (hc.mono (inter_subset_left.trans hΩK)) (hi.mono inter_subset_left)
  -- the closure of the graph
  set A := closure ((fun z => (z, ψ z)) '' Ω) with hA
  have hAsub : A ⊆ stdTriangle ×ˢ stdTriangle := closure_minimal
    (image_subset_iff.2 fun z hz => ⟨stdTriangleInterior_subset hz,
      stdTriangleInterior_subset (hψΩ hz)⟩)
    (isCompact_stdTriangle.prod isCompact_stdTriangle).isClosed
  have : CompactSpace A := isCompact_iff_compactSpace.1
    ((isCompact_stdTriangle.prod isCompact_stdTriangle).of_isClosed_subset isClosed_closure hAsub)
  have hAK : ∀ a ∈ A, a.1 ∈ K → a.2 = ψ a.1 := fun a ha ha' => by
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 ha
    choose z hz e using hu
    have h₁ : Tendsto z atTop (𝓝 a.1) :=
      ((continuous_fst.tendsto a).comp hlim).congr fun n => by simp [← e n]
    refine tendsto_nhds_unique ((continuous_snd.tendsto a).comp hlim)
      (((hc a.1 ha').tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨h₁, .of_forall fun n => hΩK (hz n)⟩)).congr fun n => ?_)
    simp [← e n]
  have hAΩ : ∀ a ∈ A, a.2 ∈ Ω → a.1 = inv a.2 := fun a ha ha' => by
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 ha
    choose z hz e using hu
    have h₂ := (continuous_snd.tendsto a).comp hlim
    refine tendsto_nhds_unique ((continuous_fst.tendsto a).comp hlim)
      (((hinvc.continuousAt (hopen.mem_nhds ha')).tendsto.comp h₂).congr fun n => ?_)
    simp [← e n, hinvl _ (hz n)]
  -- the lift of the triangle to the graph
  obtain ⟨χ, hχ, hχe⟩ := exists_continuous_lift_of_finite_fibres
    (f := fun a : A => (a : EuclideanPlane × EuclideanPlane).2)
    (g := fun w : stdTriangle => (w : EuclideanPlane))
    (D := {a : A | (a : EuclideanPlane × EuclideanPlane).2 ∈ Ω})
    (E := Subtype.val ⁻¹' Ω) (continuous_snd.comp continuous_subtype_val) continuous_subtype_val
    (fun w => Set.Finite.of_finite_image (f := fun a : A => (a : EuclideanPlane × EuclideanPlane).1)
      ((((hfin w).union (finite_range stdTriangleVertex))).subset (by
        rintro _ ⟨a, ha, rfl⟩
        rcases em ((a : EuclideanPlane × EuclideanPlane).1 ∈ range stdTriangleVertex) with h | h
        · exact .inr h
        · exact .inl ⟨⟨(hAsub a.2).1, h⟩,
            (hAK a a.2 ⟨(hAsub a.2).1, h⟩).symm.trans ha⟩))
      fun a ha b hb e => Subtype.ext (Prod.ext e (ha.trans hb.symm)))
    (fun a ha b e => Subtype.ext (Prod.ext
      ((hAΩ b b.2 (e ▸ ha : (b : EuclideanPlane × EuclideanPlane).2 ∈ Ω)).trans
        ((congrArg inv e).trans (hAΩ a a.2 ha).symm)) e))
    (by
      rw [Subtype.dense_iff, Subtype.image_preimage_coe,
        inter_eq_right.2 stdTriangleInterior_subset]
      exact stdTriangle_subset_closure_interior)
    (fun w hw => ⟨⟨(inv w, (w : EuclideanPlane)), subset_closure ⟨inv w, (hinvm w hw).1,
      Prod.ext rfl (hinvm w hw).2⟩⟩, hw, rfl⟩)
    fun w N hN => by
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hN
      refine ⟨Metric.ball w r, hsub, Metric.ball_mem_nhds w hr,
        Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
      convert ((convex_ball (w : EuclideanPlane) r).inter
        convex_stdTriangle.interior).isPreconnected using 1
      rw [interior_stdTriangle]
      exact Set.ext fun x => ⟨fun ⟨y, hy, e⟩ => e ▸ hy,
        fun hx => ⟨⟨x, stdTriangleInterior_subset hx.2⟩, hx, rfl⟩⟩
  set Φ : EuclideanPlane → EuclideanPlane := fun w =>
    if h : w ∈ stdTriangle then (χ ⟨w, h⟩ : EuclideanPlane × EuclideanPlane).1 else w with hΦ
  have hgraph : ∀ w ∈ stdTriangle, (Φ w, w) ∈ A := fun w hw => by
    have e : (Φ w, w) = (χ ⟨w, hw⟩ : EuclideanPlane × EuclideanPlane) :=
      Prod.ext (dif_pos hw) (hχe ⟨w, hw⟩).symm
    exact e ▸ (χ ⟨w, hw⟩).2
  have hΦc : ContinuousOn Φ stdTriangle := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    rw [show stdTriangle.domRestrict Φ = fun w => (χ w : EuclideanPlane × EuclideanPlane).1 from
      funext fun w => dif_pos w.2]
    fun_prop
  have hΦψ : ∀ z ∈ K, Φ (ψ z) = z := by
    refine Set.EqOn.of_subset_closure (s := Ω) (fun z hz => ?_)
      (hΦc.comp hc fun z hz => (hψK hz).1) continuousOn_id hΩK
      fun z hz => stdTriangle_subset_closure_interior hz.1
    exact (hAΩ _ (hgraph _ (hψK (hΩK hz)).1) (hψΩ hz)).trans (hinvl z hz)
  have hψi : InjOn ψ K := fun z hz z' hz' e => by rw [← hΦψ z hz, e, hΦψ z' hz']
  choose j hj using hside
  have hji : Injective j := fun k l e => by
    by_contra hne
    obtain ⟨z, hz⟩ : (stdTriangleSide k).Nonempty :=
      ⟨_, midpoint_mem_openSegment (stdTriangleVertex k) (stdTriangleVertex (k + 1))⟩
    obtain ⟨z', hz', ez⟩ : ψ z ∈ ψ '' stdTriangleSide l := by
      rw [hj l, ← e, ← hj k]
      exact mem_image_of_mem ψ hz
    exact (disjoint_stdTriangleSide hne).notMem_of_mem_left hz
      (hψi (side_subset_sdiff_vertex l hz') (side_subset_sdiff_vertex k hz) ez ▸ hz')
  have hψsurj : ∀ w ∈ K, ∃ z ∈ K, ψ z = w := fun w hw => by
    rcases mem_interior_or_side hw with h | ⟨l, h⟩
    · exact ⟨inv w, hΩK (hinvm w h).1, (hinvm w h).2⟩
    · obtain ⟨k, rfl⟩ := (Finite.injective_iff_surjective.1 hji) l
      obtain ⟨z, hz, e⟩ : w ∈ ψ '' stdTriangleSide k := (hj k).symm ▸ h
      exact ⟨z, side_subset_sdiff_vertex k hz, e⟩
  have hΦK : ∀ w ∈ K, Φ w ∈ K ∧ ψ (Φ w) = w := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := hψsurj w hw
    rw [hΦψ z hz]
    exact ⟨hz, rfl⟩
  have hΦtri : MapsTo Φ stdTriangle stdTriangle := fun w hw => (hAsub (hgraph w hw)).1
  have hΦv : ∀ w ∈ range stdTriangleVertex, Φ w ∈ range stdTriangleVertex := by
    rintro _ ⟨k, rfl⟩
    by_contra h
    have hm := stdTriangleVertex_mem k
    exact (hψK ⟨hΦtri hm, h⟩).2
      ⟨k, hAK _ (hgraph _ hm) (⟨hΦtri hm, h⟩ : Φ (stdTriangleVertex k) ∈ K)⟩
  -- the corners are permuted
  choose ν hν using fun k => hΦv _ ⟨k, rfl⟩
  have hνs : Surjective ν := fun l => by
    have hsub : stdTriangle ⊆ Φ '' stdTriangle :=
      stdTriangle_subset_closure_interior.trans (closure_minimal
        (fun z hz => ⟨ψ z, (hψK (hΩK hz)).1, hΦψ z (hΩK hz)⟩)
        (isCompact_stdTriangle.image_of_continuousOn hΦc).isClosed)
    obtain ⟨w, hw, e⟩ := hsub (stdTriangleVertex_mem l)
    rcases em (w ∈ range stdTriangleVertex) with ⟨k, rfl⟩ | h
    · exact ⟨k, injective_stdTriangleVertex ((hν k).trans e)⟩
    · exact absurd ⟨l, e.symm⟩ (hΦK w ⟨hw, h⟩).1.2
  refine ⟨Φ, hΦc, fun w hw w' hw' e => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, hΦψ⟩
  · rcases em (w ∈ range stdTriangleVertex) with ⟨k, rfl⟩ | h <;>
      rcases em (w' ∈ range stdTriangleVertex) with ⟨l, rfl⟩ | h'
    · rw [(Finite.injective_iff_surjective.2 hνs) (injective_stdTriangleVertex
        ((hν k).trans (e.trans (hν l).symm)))]
    · exact absurd (e ▸ hΦv _ ⟨k, rfl⟩) (hΦK w' ⟨hw', h'⟩).1.2
    · exact absurd (e.symm ▸ hΦv _ ⟨l, rfl⟩) (hΦK w ⟨hw, h⟩).1.2
    · rw [← (hΦK w ⟨hw, h⟩).2, e, (hΦK w' ⟨hw', h'⟩).2]
  · obtain ⟨h₁, h₂⟩ := hΦK w (hΩK hw)
    exact hψint _ h₁ (h₂.symm ▸ hw)
  · rw [isCompact_stdTriangle.isClosed.frontier_eq, interior_stdTriangle] at hw ⊢
    refine ⟨hΦtri hw.1, fun h => ?_⟩
    rcases em (w ∈ range stdTriangleVertex) with hv | hv
    · exact (hΩK h).2 (hΦv w hv)
    · exact hw.2 ((hΦK w ⟨hw.1, hv⟩).2 ▸ hψΩ h)
  · refine ⟨fun h => by_contra fun hv => ?_, hΦv w⟩
    exact (hΦK w ⟨isCompact_stdTriangle.isClosed.frontier_subset hw, hv⟩).1.2 h

end Canon
