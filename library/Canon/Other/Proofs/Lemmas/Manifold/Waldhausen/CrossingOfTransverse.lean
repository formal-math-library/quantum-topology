import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CrossingChart

/-!
# The crossing of two transverse levels

Two surfaces cut out by functions whose differentials are independent at their common interior
points cross in the interior: each has a retraction that keeps, near the common points, the other
function and the retraction onto the common points, so its product neighbourhood is vertical in
the coordinates given by that retraction and the two functions.

## Main results

* `Canon.exists_crossing_of_transverse`: the crossing, with a tube in the coordinates of the two
  functions.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A compact surface has a retraction that keeps the boundary and, on an open set that charts
cover, keeps a function and the fibres of a map. -/
theorem exists_adaptedRetraction [T2Space M] [SigmaCompactSpace M] {S Ω : Set M}
    (hS : IsSmoothTwoSidedSurface S) (hSc : IsCompact S) {π : M → M} {ν : M → ℝ} {i j : Fin 3}
    (hi : i ≠ 0) (hij : j ≠ i)
    (hc : ∀ x ∈ S ∩ closure Ω, ∃ c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M, x ∈ c.source ∧
      c.source ⊆ manifoldInterior 3 M ∧ (∀ z ∈ c.source, z ∈ S ↔ (c z).val i = 0) ∧
      ∀ z ∈ c.source, ∀ w ∈ c.source, (ν w = ν z ∧ π w = π z ↔
        (c w).val 0 = (c z).val 0 ∧ (c w).val j = (c z).val j)) :
    ∃ (r : M → M) (N : Set M), IsRetractionOn S
      (fun z w => (z ∈ (𝓡∂ 3).boundary M ↔ w ∈ (𝓡∂ 3).boundary M) ∧
        (z ∈ Ω → ν w = ν z ∧ π w = π z)) r N ∧ S ⊆ N := by
  refine exists_smooth_retraction_near hSc subset_rfl fun x hx => ?_
  by_cases hxΩ : x ∈ closure Ω
  · obtain ⟨c, hc, hxc, hci, hcS, hcν⟩ := hc x ⟨hx, hxΩ⟩
    have hb : ∀ z ∈ c.source, z ∉ (𝓡∂ 3).boundary M := fun z hz h => by
      rw [← manifoldBoundary_eq_boundary] at h
      exact h (hci hz)
    refine ⟨⟨c, coordProj i, hc, fun q => coordProj_eq_self_iff.2 (coordProj_self i q),
      fun q hq => ?_, fun z hz => (hcS z hz).trans coordProj_eq_self_iff.symm, fun z hz => ?_⟩, hxc⟩
    · show (0 : ℝ) ≤ coordProj i q 0
      rw [coordProj_apply, if_neg hi.symm]
      exact hq
    by_cases hzΩ : z ∈ Ω
    · refine ⟨{q | q 0 = (c z).val 0} ∩ {q | q j = (c z).val j},
        (convex_hyperplane (EuclideanSpace.proj 0).isLinear _).inter
          (convex_hyperplane (EuclideanSpace.proj j).isLinear _),
        ⟨by simp [coordProj_apply, hi.symm], by simp [coordProj_apply, hij]⟩, fun w hw => ?_⟩
      refine ⟨fun h => (hcν z hz w hw).1 (h.2 hzΩ), fun h =>
        ⟨iff_of_false (hb z hz) (hb w hw), fun _ => (hcν z hz w hw).2 h⟩⟩
    · exact ⟨univ, convex_univ, mem_univ _, fun w hw => iff_of_true
        ⟨iff_of_false (hb z hz) (hb w hw), fun h => absurd h hzΩ⟩ (mem_univ _)⟩
  · obtain ⟨e, he, hxe, heS⟩ := hS.exists_chart hx
    have ho := (isClosed_closure (s := Ω)).isOpen_compl
    have hsrc : ∀ z ∈ (e.restr (closure Ω)ᶜ).source, z ∈ e.source ∧ z ∉ closure Ω := fun z hz => by
      rwa [e.restr_source' _ ho] at hz
    refine ⟨⟨e.restr (closure Ω)ᶜ, coordProj 2, restr_mem_maximalAtlas _ he ho,
      fun q => coordProj_eq_self_iff.2 (coordProj_self 2 q), fun q hq => ?_,
      fun z hz => (heS z (hsrc z hz).1).trans coordProj_eq_self_iff.symm, fun z hz => ?_⟩,
      by rw [e.restr_source' _ ho]; exact ⟨hxe, hxΩ⟩⟩
    · show (0 : ℝ) ≤ coordProj 2 q 0
      rw [coordProj_apply, if_neg (by decide)]
      exact hq
    obtain ⟨C, hC, hzC, hiff⟩ := exists_convex_boundary_cond e (hsrc z hz).1
      (P := coordProj 2) fun q => by simp [coordProj_apply]
    refine ⟨C, hC, hzC, fun w hw => Iff.trans ?_ (hiff w (hsrc w hw).1)⟩
    exact ⟨fun h => h.1, fun h => ⟨h, fun hz' => absurd (subset_closure hz') (hsrc z hz).2⟩⟩

/-- Scaling the open interval into itself. -/
theorem exists_isOpenEmbedding_scale {δ κ : ℝ} (hδ : 0 < δ) (hle : δ ≤ κ) :
    ∃ σ : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1, IsOpenEmbedding σ ∧ ∀ t, κ * σ t = δ * t := by
  have hκ : 0 < κ := hδ.trans_le hle
  refine ⟨fun t => ⟨δ / κ * t, abs_lt.1 ?_⟩, ?_, fun t => ?_⟩
  · rw [abs_mul, abs_of_pos (div_pos hδ hκ)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hκ).2 hle)).trans_lt (abs_lt.2 t.2)
  · exact .of_comp _ isOpen_Ioo.isOpenEmbedding_subtypeVal
      ((Homeomorph.mulLeft₀ (δ / κ) (div_pos hδ hκ).ne').isOpenEmbedding.comp
        isOpen_Ioo.isOpenEmbedding_subtypeVal)
  · show κ * (δ / κ * t) = δ * t
    field_simp

omit [IsManifold (𝓡∂ 3) ∞ M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- Near a compact set covered by crossing coordinates these coordinates are a tube of it. -/
theorem exists_crossTube {C G : Set M} {π : M → M} {a b : M → ℝ} (hC : IsCompact C)
    (hπid : ∀ x ∈ C, π x = x) (h0 : ∀ x ∈ C, a x = 0 ∧ b x = 0) (hG : IsOpen G) (hCG : C ⊆ G)
    (hcont : ContinuousOn (fun y => (π y, a y, b y)) G) (hπm : MapsTo π G C)
    (hinj : InjOn (fun y => (π y, a y, b y)) G)
    (hch : ∀ y ∈ G, ∃ e c, y ∈ c.source ∧ IsCrossCoordinates C π a b e c) :
    ∃ η > (0 : ℝ), ∀ δ, 0 < δ → δ ≤ η →
      ∃ tube : C × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 → M, IsOpenEmbedding tube ∧ ∀ q,
        tube q ∈ G ∧ π (tube q) = q.1 ∧ a (tube q) = δ * q.2.1 ∧ b (tube q) = δ * q.2.2 := by
  let Ψ : G → C × ℝ × ℝ := fun y => (⟨π y, hπm y.2⟩, a y, b y)
  have hΨi : Function.Injective Ψ := fun y y' hyy => Subtype.ext (hinj y.2 y'.2
    (congrArg (fun q : C × ℝ × ℝ => ((q.1 : M), q.2)) hyy))
  have hΨc : Continuous Ψ := by
    have h := continuousOn_iff_continuous_domRestrict.1 hcont
    exact (h.fst.subtype_mk _).prodMk h.snd
  have hΨ : IsOpenEmbedding Ψ := by
    refine .of_continuous_injective_isOpenMap hΨc hΨi fun A hA => isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨y, hyA, rfl⟩
    obtain ⟨e, c, hyc, hec⟩ := hch y y.2
    have hA' : IsOpen (Subtype.val '' A ∩ c.source : Set M) :=
      (hG.isOpenEmbedding_subtypeVal.isOpenMap _ hA).inter c.open_source
    refine mem_of_superset ((hec.isOpen_image hA' inter_subset_right).mem_nhds
      ⟨y, ⟨⟨y, hyA, rfl⟩, hyc⟩, rfl, rfl, rfl⟩) ?_
    rintro q ⟨_, ⟨⟨z, hzA, rfl⟩, -⟩, h1, h2, h3⟩
    exact ⟨z, hzA, Prod.ext (Subtype.ext h1) (Prod.ext h2 h3)⟩
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  obtain ⟨B₁, B₂, -, hB₂, hB₁, hB₂0, hB⟩ := generalized_tube_lemma (isCompact_univ (X := C))
    (isCompact_singleton (x := ((0, 0) : ℝ × ℝ))) hΨ.isOpen_range (by
      rintro ⟨p, q⟩ ⟨-, rfl : q = _⟩
      exact ⟨⟨p, hCG p.2⟩, Prod.ext (Subtype.ext (hπid p p.2))
        (Prod.ext (h0 p p.2).1 (h0 p p.2).2)⟩)
  obtain ⟨η, hη, hηB⟩ := Metric.isOpen_iff.1 hB₂ _ (hB₂0 rfl)
  refine ⟨η, hη, fun δ hδ hδη => ?_⟩
  let box : C × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 → C × ℝ × ℝ :=
    fun q => (q.1, δ * q.2.1, δ * q.2.2)
  have hbox : IsOpenEmbedding box := by
    have h1 : IsOpenEmbedding fun t : Ioo (-1 : ℝ) 1 => δ * (t : ℝ) :=
      (Homeomorph.mulLeft₀ δ hδ.ne').isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal
    exact IsOpenEmbedding.id.prodMap (h1.prodMap h1)
  have hboxr : ∀ q, box q ∈ range Ψ := fun q => hB ⟨hB₁ (mem_univ _), hηB (by
    have hlt : ∀ t : Ioo (-1 : ℝ) 1, |δ * (t : ℝ)| < η := fun t => by
      rw [abs_mul, abs_of_pos hδ]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_right hδ (abs_lt.2 t.2)) hδη
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (hlt q.2.1) (hlt q.2.2))⟩
  choose τ hτ using hboxr
  have hτo : IsOpenEmbedding τ := .of_comp _ hΨ (by rwa [show Ψ ∘ τ = box from funext hτ])
  exact ⟨fun q => τ q, hG.isOpenEmbedding_subtypeVal.comp hτo, fun q => ⟨(τ q).2,
    congrArg (fun r => ((r.1 : C) : M)) (hτ q), congrArg (fun r => r.2.1) (hτ q),
    congrArg (fun r => r.2.2) (hτ q)⟩⟩

omit [IsManifold (𝓡∂ 3) ∞ M] [ChartedSpace (EuclideanHalfSpace 3) M] [TopologicalSpace M] in
/-- A band that moves a coordinate alone reaches a point from its image under the retraction. -/
theorem band_eq_of_coord {S : Set M} {k : S × Ioo (-1 : ℝ) 1 → M} {r : M → M} {u : M → ℝ}
    {ε d : ℝ} (hε : 0 < ε) (hkv : ∀ x (t : Ioo (-1 : ℝ) 1), r (k (x, t)) = x ∧ u (k (x, t)) = ε * t)
    {z x : M} (hz : z ∈ range k) (hr : r z = x) (hx : x ∈ S) (hu : u z = d)
    {t : Ioo (-1 : ℝ) 1} (ht : ε * t = d) : k (⟨x, hx⟩, t) = z := by
  obtain ⟨⟨s, t'⟩, rfl⟩ := hz
  obtain ⟨h1, h2⟩ := hkv s t'
  have h3 : (t : ℝ) = t' := mul_left_cancel₀ hε.ne' (ht.trans (hu.symm.trans h2))
  congr 2
  exacts [Subtype.ext (hr.symm.trans h1), Subtype.ext h3]

/-- Two surfaces cut out by functions that cross at their common interior points cross in the
interior, with a tube in the coordinates of the functions, inside a given neighbourhood over a
given closed set. -/
theorem exists_crossing_of_transverse [T2Space M] [CompactSpace M] {U V W C₀ : Set M}
    {a b : M → ℝ}
    (hU : IsOpen U) (ha : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ a U)
    (hScl : IsClosed {z ∈ U | a z = 0})
    (haR : ∀ x ∈ {z ∈ U | a z = 0}, ∃ v : E3, (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) a x v ≠ (0 : ℝ))
    (hV : IsOpen V) (hb : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ b V)
    (hTcl : IsClosed {z ∈ V | b z = 0})
    (hbR : ∀ x ∈ {z ∈ V | b z = 0}, ∃ v : E3, (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) b x v ≠ (0 : ℝ))
    (hC : IsCompact ({z ∈ U | a z = 0} ∩ {z ∈ V | b z = 0} ∩ manifoldInterior 3 M))
    (hW : IsOpen W) (hC₀ : IsClosed C₀)
    (hCW : {z ∈ U | a z = 0} ∩ {z ∈ V | b z = 0} ∩ manifoldInterior 3 M ∩ C₀ ⊆ W)
    (hind : ∀ p ∈ {z ∈ U | a z = 0} ∩ {z ∈ V | b z = 0} ∩ manifoldInterior 3 M,
      ∃ v : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) b p v = (0 : ℝ) ∧
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) a p v ≠ (0 : ℝ)) :
    ∃ (X : Crossing {z ∈ U | a z = 0} {z ∈ V | b z = 0} (manifoldInterior 3 M)) (δ : ℝ), 0 < δ ∧
      ∀ p α β, a (X.tube (p, α, β)) = δ * α ∧ b (X.tube (p, α, β)) = δ * β ∧
        ((p : M) ∈ C₀ → X.tube (p, α, β) ∈ W) := by
  classical
  set S := {z ∈ U | a z = 0}
  set T := {z ∈ V | b z = 0}
  set O := manifoldInterior 3 M
  set C := S ∩ T ∩ O
  obtain ⟨π, Nπ, hπ, hπc⟩ := exists_crossRetraction hU ha hV hb hC
    (fun p hp => (hbR p hp.1.2).imp fun w hw => hw.2) hind
  choose e c hc hpc hcsub hec using fun p : C => hπc p p.2
  set G₀ : Set M := ⋃ p : C, (c p).source
  have hG₀ : IsOpen G₀ := isOpen_iUnion fun p => (c p).open_source
  set Wo : Set M := W ∪ ⋃ p : C, (c p).source ∩ π ⁻¹' C₀ᶜ
  have hWo : IsOpen Wo := hW.union (isOpen_iUnion fun p =>
    (hπ.smooth.continuousOn.mono fun y hy => (hcsub p hy).1).isOpen_inter_preimage
      (c p).open_source hC₀.isOpen_compl)
  obtain ⟨Ω, hΩ, hCΩ, hΩG, -⟩ := exists_open_between_and_isCompact_closure hC (hG₀.inter hWo)
    fun p hp => ⟨mem_iUnion.2 ⟨⟨p, hp⟩, hpc _⟩, by
      by_cases hp₀ : p ∈ C₀
      · exact Or.inl (hCW ⟨hp, hp₀⟩)
      · refine Or.inr (mem_iUnion.2 ⟨⟨p, hp⟩, hpc _, ?_⟩)
        rw [mem_preimage, hπ.eq_self p ⟨(hcsub ⟨p, hp⟩ (hpc _)).1, hp⟩]
        exact hp₀⟩
  obtain ⟨rS, NS, hrS, hSN⟩ := exists_adaptedRetraction (Ω := Ω) (π := π) (ν := b) (i := 2)
    (j := 1) (⟨hScl, U, a, hU, ha, rfl, haR⟩ : IsSmoothTwoSidedSurface S) hScl.isCompact
    (by decide) (by decide) fun x hx => by
      obtain ⟨p, hxp⟩ := mem_iUnion.1 (hΩG hx.2).1
      refine ⟨c p, hc p, hxp, fun z hz => (hcsub p hz).2.2, fun z hz => ?_, fun z hz w hw => ?_⟩
      · rw [((hec p).coord z hz).2.2]
        exact and_iff_right (hcsub p hz).2.1.1
      · rw [(hec p).map_eq_iff hz hw, ((hec p).coord z hz).2.1, ((hec p).coord w hw).2.1]
        exact and_comm
  obtain ⟨rT, NT, hrT, hTN⟩ := exists_adaptedRetraction (Ω := Ω) (π := π) (ν := a) (i := 1)
    (j := 2) (⟨hTcl, V, b, hV, hb, rfl, hbR⟩ : IsSmoothTwoSidedSurface T) hTcl.isCompact
    (by decide) (by decide) fun x hx => by
      obtain ⟨p, hxp⟩ := mem_iUnion.1 (hΩG hx.2).1
      refine ⟨c p, hc p, hxp, fun z hz => (hcsub p hz).2.2, fun z hz => ?_, fun z hz w hw => ?_⟩
      · rw [((hec p).coord z hz).2.1]
        exact and_iff_right (hcsub p hz).2.1.2
      · rw [(hec p).map_eq_iff hz hw, ((hec p).coord z hz).2.2, ((hec p).coord w hw).2.2]
        exact and_comm
  obtain ⟨εS, kS, hεS, hkS, hkSN, hSk, hkSv, hkS0, hkSb⟩ :=
    exists_productNeighbourhood_of_retraction hScl.isCompact hU ha rfl haR
      ⟨hrS.isOpen, hrS.smooth, hrS.mem, hrS.eq_self, fun z hz => (hrS.cond z hz).1⟩ hSN
  obtain ⟨εT, kT, hεT, hkT, hkTN, hTk, hkTv, hkT0, hkTb⟩ :=
    exists_productNeighbourhood_of_retraction hTcl.isCompact hV hb rfl hbR
      ⟨hrT.isOpen, hrT.smooth, hrT.mem, hrT.eq_self, fun z hz => (hrT.cond z hz).1⟩ hTN
  -- near the common points the retraction and the functions determine the point
  have hcon : ∀ p : C, ContinuousOn (fun y => (π y, a y, b y)) (c p).source := fun p =>
    (hπ.smooth.continuousOn.mono fun y hy => (hcsub p hy).1).prodMk
      ((ha.continuousOn.mono fun y hy => (hcsub p hy).2.1.1).prodMk
        (hb.continuousOn.mono fun y hy => (hcsub p hy).2.1.2))
  have hπid : ∀ x ∈ C, π x = x := fun x hx =>
    hπ.eq_self x ⟨(hcsub ⟨x, hx⟩ (hpc _)).1, hx⟩
  obtain ⟨V₁, hV₁, hinj⟩ := InjOn.exists_mem_nhdsSet (f := fun y => (π y, a y, b y))
    (fun x hx y hy hxy => by simpa [hπid x hx, hπid y hy] using congrArg Prod.fst hxy) hC
    (fun x hx => (hcon ⟨x, hx⟩).continuousAt ((c _).open_source.mem_nhds (hpc _)))
    fun x hx => ⟨(c ⟨x, hx⟩).source, (c ⟨x, hx⟩).open_source.mem_nhds (hpc _),
      fun y hy y' hy' hyy => by
        simp only [Prod.mk.injEq] at hyy
        refine (c ⟨x, hx⟩).injOn hy hy' (Subtype.ext ?_)
        obtain ⟨-, h1, h2⟩ := (hec ⟨x, hx⟩).coord y hy
        obtain ⟨-, h1', h2'⟩ := (hec ⟨x, hx⟩).coord y' hy'
        ext l
        fin_cases l
        · exact (((hec ⟨x, hx⟩).map_eq_iff hy' hy).1 hyy.1)
        · simpa [h1, h1'] using hyy.2.2
        · simpa [h2, h2'] using hyy.2.1⟩
  obtain ⟨G₁, hG₁, hCG₁, hG₁V⟩ := mem_nhdsSet_iff_exists.1 hV₁
  set G : Set M := (G₁ ∩ Ω) ∩ ((range kS ∩ rS ⁻¹' G₁) ∩ (range kT ∩ rT ⁻¹' G₁))
  have hG : IsOpen G := (hG₁.inter hΩ).inter
    (((hrS.smooth.continuousOn.mono fun z hz => (hkSN hz).2).isOpen_inter_preimage
      hkS.isOpen_range hG₁).inter ((hrT.smooth.continuousOn.mono fun z hz =>
        (hkTN hz).2).isOpen_inter_preimage hkT.isOpen_range hG₁))
  have hCG : C ⊆ G := fun p hp => ⟨⟨hCG₁ hp, hCΩ hp⟩,
    ⟨hSk hp.1.1, show rS p ∈ G₁ from (hrS.eq_self p ⟨hSN hp.1.1, hp.1.1⟩).symm ▸ hCG₁ hp⟩,
    hTk hp.1.2, show rT p ∈ G₁ from (hrT.eq_self p ⟨hTN hp.1.2, hp.1.2⟩).symm ▸ hCG₁ hp⟩
  have hGc : ∀ y ∈ G, ∃ p : C, y ∈ (c p).source := fun y hy =>
    mem_iUnion.1 (hΩG (subset_closure hy.1.2)).1
  obtain ⟨η, hη, htube⟩ := exists_crossTube hC hπid (fun x hx => ⟨hx.1.1.2, hx.1.2.2⟩) hG hCG
    (fun y hy => by
      obtain ⟨p, hp⟩ := hGc y hy
      exact ((hcon p).continuousAt ((c p).open_source.mem_nhds hp)).continuousWithinAt)
    (fun y hy => by
      obtain ⟨p, hp⟩ := hGc y hy
      exact ((hec p).mapsTo hp).2)
    (hinj.mono fun y hy => hG₁V hy.1.1)
    fun y hy => let ⟨p, hp⟩ := hGc y hy; ⟨e p, c p, hp, hec p⟩
  have hδ : 0 < min η (min εS εT) := lt_min hη (lt_min hεS hεT)
  set δ := min η (min εS εT)
  obtain ⟨tube, htubeo, htv⟩ := htube δ hδ (min_le_left _ _)
  obtain ⟨σS, hσS, hσSv⟩ :=
    exists_isOpenEmbedding_scale hδ ((min_le_right _ _).trans (min_le_left _ _) : δ ≤ εS)
  obtain ⟨σT, hσT, hσTv⟩ :=
    exists_isOpenEmbedding_scale hδ ((min_le_right _ _).trans (min_le_right _ _) : δ ≤ εT)
  have hOo : IsOpen O := isOpen_manifoldInterior
  have hbd : ∀ x, x ∈ O ↔ x ∉ (𝓡∂ 3).boundary M := fun x => by
    rw [← manifoldBoundary_eq_boundary]
    exact ⟨fun h h' => h' h, fun h => by_contra h⟩
  let incl : ∀ A : Set M, (A ∩ O : Set M) → A := fun A x => ⟨x, x.2.1⟩
  have hincl : ∀ A : Set M, IsOpenEmbedding (incl A) := fun A => by
    refine ⟨IsEmbedding.inclusion inter_subset_left, ?_⟩
    convert hOo.preimage (continuous_subtype_val : Continuous (Subtype.val : A → M)) using 1
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2.2, fun hx => ⟨⟨x, x.2, hx⟩, rfl⟩⟩
  have hO : ∀ q, tube q ∈ O ∧ tube q ∈ U ∧ tube q ∈ V := fun q => by
    obtain ⟨p, hp⟩ := hGc _ (htv q).1
    exact ⟨(hcsub p hp).2.2, (hcsub p hp).2.1.1, (hcsub p hp).2.1.2⟩
  have hG₁inj : ∀ y y', y ∈ G₁ → y' ∈ G₁ → π y = π y' → a y = a y' → b y = b y' → y = y' :=
    fun y y' hy hy' h1 h2 h3 => hinj (hG₁V hy) (hG₁V hy') (by simp [h1, h2, h3])
  have hzero : ∀ {κ : ℝ} {σ : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1}, 0 < κ →
      (∀ t, κ * σ t = δ * t) → σ ⟨0, by simp⟩ = ⟨0, by simp⟩ := fun hκ hσ => Subtype.ext
    ((mul_eq_zero.1 ((hσ ⟨0, by simp⟩).trans (mul_zero δ))).resolve_left hκ.ne')
  have hrange : ∀ {A : Set M} {k : A × Ioo (-1 : ℝ) 1 → M}
      {σ : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1},
      (∀ s t, k (s, t) ∈ (𝓡∂ 3).boundary M ↔ (s : M) ∈ (𝓡∂ 3).boundary M) →
      range (fun q : (A ∩ O : Set M) × Ioo (-1 : ℝ) 1 => k (incl A q.1, σ q.2)) ⊆ O := by
    rintro A k σ hk _ ⟨q, rfl⟩
    refine (hbd (k (incl A q.1, σ q.2))).2 fun h => ?_
    exact (hbd q.1.val).1 q.1.2.2 ((hk (incl A q.1) (σ q.2)).1 h)
  refine ⟨{
    left := fun q => kS (incl S q.1, σS q.2)
    right := fun q => kT (incl T q.1, σT q.2)
    tube := tube
    isCompact_inter := hC
    isOpenEmbedding_left := hkS.comp ((hincl S).prodMap hσS)
    isOpenEmbedding_right := hkT.comp ((hincl T).prodMap hσT)
    isOpenEmbedding_tube := htubeo
    left_zero := fun x => by rw [hzero hεS hσSv, hkS0]
    right_zero := fun x => by rw [hzero hεT hσTv, hkT0]
    tube_zero := fun p => ?_
    range_left := hrange hkSb
    range_right := hrange hkTb
    left_tube := fun p α β => ?_
    right_tube := fun p α β => ?_ }, δ, hδ, fun p α β => ⟨(htv _).2.2.1, (htv _).2.2.2, ?_⟩⟩
  · obtain ⟨hG', h1, h2, h3⟩ := htv (p, ⟨0, by simp⟩, ⟨0, by simp⟩)
    exact hG₁inj _ _ hG'.1.1 (hCG₁ p.2) (h1.trans (hπid p p.2).symm)
      (by simpa [p.2.1.1.2] using h2) (by simpa [p.2.1.2.2] using h3)
  · obtain ⟨hxG, h1, h2, h3⟩ := htv (p, ⟨0, by simp⟩, β)
    obtain ⟨hzG, k1, k2, k3⟩ := htv (p, α, β)
    have hxS : tube (p, ⟨0, by simp⟩, β) ∈ S ∩ O :=
      ⟨⟨(hO _).2.1, by simpa using h2⟩, (hO _).1⟩
    refine ⟨hxS, band_eq_of_coord hεS hkSv hzG.2.1.1 ?_ hxS.1 k2 (hσSv α)⟩
    have hNz := (hkSN hzG.2.1.1).2
    obtain ⟨hν, hπs⟩ := (hrS.cond _ hNz).2 hzG.1.2
    exact hG₁inj _ _ hzG.2.1.2 hxG.1.1 (hπs.trans (k1.trans h1.symm))
      ((hrS.mem _ hNz).2.trans hxS.1.2.symm) (hν.trans (k3.trans h3.symm))
  · obtain ⟨hxG, h1, h2, h3⟩ := htv (p, α, ⟨0, by simp⟩)
    obtain ⟨hzG, k1, k2, k3⟩ := htv (p, α, β)
    have hxT : tube (p, α, ⟨0, by simp⟩) ∈ T ∩ O :=
      ⟨⟨(hO _).2.2, by simpa using h3⟩, (hO _).1⟩
    refine ⟨hxT, band_eq_of_coord hεT hkTv hzG.2.2.1 ?_ hxT.1 k3 (hσTv β)⟩
    have hNz := (hkTN hzG.2.2.1).2
    obtain ⟨hν, hπs⟩ := (hrT.cond _ hNz).2 hzG.1.2
    exact hG₁inj _ _ hzG.2.2.2 hxG.1.1 (hπs.trans (k1.trans h1.symm))
      (hν.trans (k2.trans h2.symm)) ((hrT.mem _ hNz).2.trans hxT.1.2.symm)
  · intro hp₀
    rcases (hΩG (subset_closure (htv (p, α, β)).1.1.2)).2 with h | h
    · exact h
    · obtain ⟨q, -, hq⟩ := mem_iUnion.1 h
      rw [mem_preimage, show π (tube (p, α, β)) = p from (htv (p, α, β)).2.1] at hq
      exact absurd hp₀ hq

end Canon
