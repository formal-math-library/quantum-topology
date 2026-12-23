import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.NormalSurface.Coordinates
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Bicollar
import Mathlib.Topology.Connected.Clopen

/-!
# Minimal vertex solutions are carried by connected surfaces

An open and closed part of a normal surface is a normal surface, and the coordinates of two
complementary parts add up to those of the whole. So a surface whose coordinates form a minimal
vertex solution is connected, as Hass, Lagarias and Pippenger use in their algorithm.
-/

open Set Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M]

/-- An open and closed part of a properly embedded surface is properly embedded. -/
theorem IsProperlyEmbeddedSurface.of_clopen {S A : Set M} (hS : IsProperlyEmbeddedSurface S)
    (hA : A ⊆ S) (hc : IsClosed A) (hc' : IsClosed (S \ A)) : IsProperlyEmbeddedSurface A := by
  have hi : IsOpenEmbedding (inclusion hA) := by
    refine ⟨.inclusion _, ?_⟩
    rw [range_inclusion]
    have : {y : S | (y : M) ∈ A} = Subtype.val ⁻¹' (S \ A)ᶜ := by
      ext y
      simp
    rw [this]
    exact hc'.isOpen_compl.preimage continuous_subtype_val
  refine ⟨hc, hS.isSurface.of_isOpenEmbedding hi, ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, (hS.boundary_eq.subset
        ⟨inclusion hA y, (mem_manifoldBoundary_iff_of_isOpenEmbedding hi y).2 hy, rfl⟩).2⟩
    · rintro ⟨hp, hb⟩
      obtain ⟨q, hq, hqp⟩ := hS.boundary_eq.symm.subset ⟨hA hp, hb⟩
      refine ⟨⟨p, hp⟩, (mem_manifoldBoundary_iff_of_isOpenEmbedding hi _).1 ?_, rfl⟩
      exact (Subtype.ext hqp : q = inclusion hA ⟨p, hp⟩) ▸ hq
  · intro x
    obtain ⟨U, hU, hxU, c, hcol, hc₀⟩ := hS.isLocallyBicollared (inclusion hA x)
    let e : inclusion hA ⁻¹' U → U := U.restrictPreimage (inclusion hA)
    exact ⟨inclusion hA ⁻¹' U, hU.preimage hi.continuous, hxU, c ∘ Prod.map e id,
      hcol.comp ((hi.restrictPreimage U).prodMap IsOpenEmbedding.id), fun u ↦ hc₀ (e u)⟩

namespace Triangulation

variable {T : Triangulation M}

/-- An open and closed part of a normal surface is normal; the coordinates of two complementary
parts add up to those of the surface, and those of a non-empty part do not all vanish. -/
theorem IsNormalSurfaceWithCoordinates.exists_add_of_clopen {S : Set M}
    {v : T.NormalDiscType → ℕ} (hv : T.IsNormalSurfaceWithCoordinates S v) {A : Set M}
    (hA : A ⊆ S) (hc : IsClosed A) (hc' : IsClosed (S \ A)) :
    ∃ w w' : T.NormalDiscType → ℕ, T.IsNormalSurfaceWithCoordinates A w ∧
      T.IsNormalSurfaceWithCoordinates (S \ A) w' ∧ w + w' = v := by
  classical
  let P : Bool → Set M := fun b ↦ if b then A else S \ A
  let Q : Bool → Set (Fin T.numVertices → ℝ) := fun b ↦ Subtype.val '' (T.homeo ⁻¹' P b)
  have hPc : ∀ b, IsClosed (P b) := fun b ↦ by cases b <;> simpa [P]
  have hK : IsClosed (geometricRealization T.complex) :=
    Set.toFinite T.complex.faces |>.isClosed_biUnion fun s _ ↦ isClosed_closedSimplex s
  have hQc : ∀ b, IsClosed (Q b) := fun b ↦
    hK.isClosedEmbedding_subtypeVal.isClosedMap _ ((hPc b).preimage T.homeo.continuous)
  have hQd : ∀ x, x ∈ Q true → x ∉ Q false := by
    rintro - ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    obtain rfl : y = x := Subtype.ext hyx
    exact hy.2 hx
  have hQu : Subtype.val '' (T.homeo ⁻¹' S) = Q true ∪ Q false := by
    rw [← image_union, ← preimage_union]
    simp [P, union_sdiff_cancel hA]
  choose E hE hdE hUE using hv.exists_discs
  have hin : ∀ s (hs : s ∈ T.simplicesOfDim 3) i, E s hs i ⊆ Q true ∨ E s hs i ⊆ Q false := by
    intro s hs i
    have hsub : E s hs i ⊆ Q true ∪ Q false := hQu ▸
      (subset_iUnion (E s hs) i).trans ((hUE s hs).subset.trans inter_subset_left)
    by_contra h
    rw [not_or, not_subset, not_subset] at h
    obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := h
    obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1 (hE s hs i).isPreconnected _ _ (hQc true)
      (hQc false) hsub ⟨y, hy, (hsub hy).resolve_right hy'⟩
      ⟨x, hx, (hsub hx).resolve_left hx'⟩
    exact hQd z hz.1 hz.2
  let side : ∀ s (hs : s ∈ T.simplicesOfDim 3),
      (Σ d : {d : T.NormalDiscType // d.tetrahedron = s}, Fin (v d.1)) → Bool :=
    fun s hs i ↦ decide (E s hs i ⊆ Q true)
  have hside : ∀ s hs i, E s hs i ⊆ Q (side s hs i) := by
    intro s hs i
    by_cases h : E s hs i ⊆ Q true
    · simp [side, h]
    · simpa [side, h] using (hin s hs i).resolve_left h
  let S' : Bool → T.NormalDiscType → Finset ℕ := fun b d ↦
    {k ∈ Finset.range (v d) | ∃ hk : k < v d,
      side d.tetrahedron d.2.1 ⟨⟨d, rfl⟩, ⟨k, hk⟩⟩ = b}
  have hcoord : ∀ b, T.IsNormalSurfaceWithCoordinates (P b) fun d ↦ (S' b d).card := by
    intro b
    refine ⟨⟨hv.properlyEmbedded.1, ?_⟩, fun s hs ↦ ?_⟩
    · cases b
      · exact hv.properlyEmbedded.2.of_clopen sdiff_subset hc'
          (by simpa [P, sdiff_sdiff_cancel_left hA] using hc)
      · exact hv.properlyEmbedded.2.of_clopen hA hc hc'
    have hlt : ∀ d, ∀ k ∈ S' b d, k < v d := fun d k hk ↦
      Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    let g : (Σ d : {d : T.NormalDiscType // d.tetrahedron = s}, Fin (S' b d.1).card) →
        Σ d : {d : T.NormalDiscType // d.tetrahedron = s}, Fin (v d.1) :=
      fun i ↦ ⟨i.1, ⟨((S' b i.1.1).orderEmbOfFin rfl i.2), hlt _ _
        ((S' b i.1.1).orderEmbOfFin_mem rfl i.2)⟩⟩
    have hgside : ∀ i, side s hs (g i) = b := by
      rintro ⟨⟨d, rfl⟩, k⟩
      exact (Finset.mem_filter.1 ((S' b d).orderEmbOfFin_mem rfl k)).2.2
    refine ⟨fun i ↦ E s hs (g i), fun i ↦ hE s hs (g i), fun i j hij ↦ hdE s hs fun h ↦ hij ?_, ?_⟩
    · obtain ⟨i₁, i₂⟩ := i
      obtain ⟨j₁, j₂⟩ := j
      obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
      obtain rfl : i₁ = j₁ := h₁
      have h₃ := congrArg Fin.val (eq_of_heq h₂)
      exact congrArg (Sigma.mk i₁) (((S' b i₁.1).orderEmbOfFin rfl).injective h₃)
    · ext x
      constructor
      · rintro hx
        obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact ⟨hgside i ▸ hside s hs (g i) hi, ((hUE s hs).subset (mem_iUnion.2 ⟨_, hi⟩)).2⟩
      · rintro ⟨hxQ, hxs⟩
        obtain ⟨⟨⟨d, rfl⟩, k⟩, hi⟩ := mem_iUnion.1 ((hUE s hs).symm.subset ⟨hQu.symm.subset (by
          cases b
          · exact Or.inr hxQ
          · exact Or.inl hxQ), hxs⟩)
        have hb : side _ hs ⟨⟨d, rfl⟩, k⟩ = b := by
          by_contra h
          have := hside _ hs _ hi
          cases b
          · rw [Bool.not_eq_false] at h
            exact hQd x (h ▸ this) hxQ
          · rw [Bool.not_eq_true] at h
            exact hQd x hxQ (h ▸ this)
        have hk : (k : ℕ) ∈ S' b d :=
          Finset.mem_filter.2 ⟨Finset.mem_range.2 k.2, k.2, hb⟩
        obtain ⟨m, hm⟩ : (k : ℕ) ∈ range ((S' b d).orderEmbOfFin rfl) := by
          rwa [Finset.range_orderEmbOfFin, Finset.mem_coe]
        have hg : g ⟨⟨d, rfl⟩, m⟩ = ⟨⟨d, rfl⟩, k⟩ := congrArg (Sigma.mk _) (Fin.ext hm)
        exact mem_iUnion.2 ⟨⟨⟨d, rfl⟩, m⟩, hg.symm ▸ hi⟩
  refine ⟨_, _, hcoord true, hcoord false, funext fun d ↦ ?_⟩
  have hd : Disjoint (S' true d) (S' false d) := Finset.disjoint_left.2 fun k h h' ↦ by
    obtain ⟨hk, e⟩ := (Finset.mem_filter.1 h).2
    obtain ⟨_, e'⟩ := (Finset.mem_filter.1 h').2
    exact Bool.noConfusion (e.symm.trans e')
  have hu : S' true d ∪ S' false d = Finset.range (v d) := by
    ext k
    simp only [S', Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hk ↦ ?_⟩
    cases h : side d.tetrahedron d.2.1 ⟨⟨d, rfl⟩, ⟨k, hk⟩⟩
    · exact Or.inr ⟨hk, hk, h⟩
    · exact Or.inl ⟨hk, hk, h⟩
  rw [Pi.add_apply, ← Finset.card_union_of_disjoint hd, hu, Finset.card_range]

/-- A normal surface with a point in some tetrahedron has non-zero coordinates. -/
theorem IsNormalSurfaceWithCoordinates.ne_zero {S : Set M} {v : T.NormalDiscType → ℕ}
    (hv : T.IsNormalSurfaceWithCoordinates S v) {p : M} (hp : p ∈ S)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.simplicesOfDim 3)
    (hps : p ∈ T.simplex s) : v ≠ 0 := by
  intro h
  obtain ⟨E, -, -, hU⟩ := hv.exists_discs s hs
  obtain ⟨x, hx, rfl⟩ := hps
  obtain ⟨i, -⟩ := mem_iUnion.1 (hU.symm.subset ⟨⟨x, hp, rfl⟩, hx⟩)
  have := i.2.pos
  simp [h] at this

/-- A normal surface whose coordinates are a minimal vertex solution is connected, when every
point of the space lies in a tetrahedron. -/
theorem IsMinimalVertexSolution.isPreconnected {S : Set M} {v : T.NormalDiscType → ℕ}
    (hmin : T.IsMinimalVertexSolution v) (hv : T.IsNormalSurfaceWithCoordinates S v)
    (hcover : ∀ p ∈ S, ∃ s ∈ T.simplicesOfDim 3, p ∈ T.simplex s) : IsPreconnected S := by
  classical
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hsub ⟨p, hpS, hpt⟩ ⟨q, hqS, hqt'⟩
  by_contra hne
  rw [nonempty_iff_ne_empty, not_not] at hne
  have hd : S \ (S ∩ t) = S ∩ t' := by
    ext x
    refine ⟨fun hx ↦ ⟨hx.1, (hsub hx.1).resolve_left fun h ↦ hx.2 ⟨hx.1, h⟩⟩,
      fun hx ↦ ⟨hx.1, fun h ↦ ?_⟩⟩
    have : x ∈ S ∩ (t ∩ t') := ⟨hx.1, h.2, hx.2⟩
    rwa [hne] at this
  obtain ⟨w, w', hw, hw', hsum⟩ := hv.exists_add_of_clopen inter_subset_left
    (hv.properlyEmbedded.2.isClosed.inter ht)
    (hd ▸ hv.properlyEmbedded.2.isClosed.inter ht')
  rw [hd] at hw'
  obtain ⟨s, hs, hps⟩ := hcover p hpS
  obtain ⟨s', hs', hqs⟩ := hcover q hqS
  have hw0 := hw.ne_zero ⟨hpS, hpt⟩ hs hps
  obtain ⟨c, hc⟩ := hmin.1.2.2 _ hw.mem_normalCone _ hw'.mem_normalCone
    (funext fun d ↦ by simp [← hsum])
  refine hw'.ne_zero ⟨hqS, hqt'⟩ hs' hqs (funext fun d ↦ ?_)
  have h1 := hmin.2 w hw0 ⟨c, hc⟩ d
  have h2 := congrFun hsum d
  simp only [Pi.add_apply, Pi.zero_apply] at h2 ⊢
  omega

end Triangulation

end Canon
