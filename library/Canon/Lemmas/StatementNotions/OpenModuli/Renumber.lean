/-
Gluing strips to a family of surfaces renumbers its boundaries.
-/
import Canon.Lemmas.ChainFactorization.CellularUnion.Reindex
import Canon.Lemmas.StatementNotions.OpenModuli.Composites

/-!
# Gluing strips

The thinnest strips of an identification of boundary types are unique up to isomorphism.  A surface
to which they are glued is the same surface with its boundaries renumbered.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsStrip.exists_isIso`
* `StatementNotions.OpenModuli.SurfaceFamily.IsStrip.exists_isComposite_left`,
  `IsStrip.exists_isComposite_right`: a renumbered surface is glued from the surface and strips.
* `StatementNotions.OpenModuli.SurfaceFamily.IsStrip.trans`: strips glued to strips.
-/

open ChainFactorization Set Filter Topology Function Manifold
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- Families of open embeddings of the pieces of a surface that agree on the overlaps are the
restrictions of one family. -/
theorem IsEmbeddingFamily.exists_desc_pieces {n : ℕ} {ι M P W : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace 2) P] [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 2) W] {i : ι → ExtendedSimplex n → M → W}
    {f : ι → ExtendedSimplex n → M → P} (hi : ∀ k, IsEmbeddingFamily (i k))
    (hs : ∀ b w, ∃ k x, i k b x = w) (hf : ∀ k, IsEmbeddingFamily (f k))
    (h : ∀ b k l x y, i k b x = i l b y ↔ f k b x = f l b y) :
    ∃ F : ExtendedSimplex n → W → P, IsEmbeddingFamily F ∧ ∀ k b x, F b (i k b x) = f k b x := by
  choose k x hx using hs
  have key : ∀ l b y, f (k b (i l b y)) b (x b (i l b y)) = f l b y := fun l b y =>
    (h b _ l _ y).1 (hx b _)
  refine ⟨fun b w => f (k b w) b (x b w), ⟨fun b w w' hw => ?_, fun ⟨b, w⟩ => ?_⟩, key⟩
  · rw [← hx b w, ← hx b w']
    exact (h b _ _ _ _).2 hw
  · rw [← hx b w]
    exact isLocalDiffeomorphAt_of_eventually_comp_eq (w := (b, x b w))
      (ψ := fun q : ExtendedSimplex n × W => (q.1, f (k q.1 q.2) q.1 (x q.1 q.2)))
      ((hi _).isLocalDiffeomorph (b, x b w)) ((hf (k b w)).isLocalDiffeomorph (b, x b w))
      (Eventually.of_forall fun q => Prod.ext rfl (key _ q.1 q.2))

namespace SurfaceFamily

variable {L : Type u} {α α' β β' γ : OpenClosedBoundary L} {n : ℕ}

namespace IsStrip

variable {e : BoundaryIso α β} {S : SurfaceFamily α β n}

theorem outgoing (hS : IsStrip e S) (k : Fin α.numOpen) (b : ExtendedSimplex n) (z : halfAnnulus) :
    S.outgoing (e.intervals k) b z = S.incoming k b z := hS.1 k b z

theorem exists_eq (hS : IsStrip e S) (b : ExtendedSimplex n) (x : S.carrier) :
    ∃ k z, S.incoming k b z = x := hS.2 b x

/-- Collars in a surface are the images of strips. -/
theorem exists_isEmbedding (hS : IsStrip e S) {X : SurfaceFamily α' β' n}
    {c : Fin α.numOpen → ExtendedSimplex n → halfAnnulus → X.carrier} {E : Set halfAnnulus}
    (hc : ∀ k, IsCollar X.J (c k) E) (hne : ∀ k l, k ≠ l → ∀ b z w, c k b z ≠ c l b w)
    (hl : ∀ k b z (x : (𝓡∂ 2).boundary X.carrier), x.1 = c k b z →
      X.label x = if z.1.1 1 < 0 then α.src k else α.tgt k) :
    ∃ j, IsEmbedding S X j ∧ ∀ k b z, j b (S.incoming k b z) = c k b z := by
  have h : ∀ b k l z w, S.incoming k b z = S.incoming l b w ↔ c k b z = c l b w := by
    intro b k l z w
    by_cases hk : k = l
    · subst hk
      exact ((S.isCollar_incoming k).isEmbeddingFamily.injective b).eq_iff.trans
        ((hc k).isEmbeddingFamily.injective b).eq_iff.symm
    · exact iff_of_false (S.incoming_ne k l hk b z w) (hne k l hk b z w)
  obtain ⟨j, hj, hj'⟩ := IsEmbeddingFamily.exists_desc_pieces
    (fun k => (S.isCollar_incoming k).isEmbeddingFamily) hS.exists_eq
    (fun k => (hc k).isEmbeddingFamily) h
  obtain rfl : c = fun k b => j b ∘ S.incoming k b :=
    funext fun k => funext fun b => funext fun z => (hj' k b z).symm
  have hh : ∀ b x, IsHolomorphicAt S X j b x := fun b x v => by
    obtain ⟨k, z, rfl⟩ := hS.exists_eq b x
    have hd := mfderiv_comp z (hj.mdifferentiableAt b _)
      ((S.isCollar_incoming k).isEmbeddingFamily.mdifferentiableAt b z)
    obtain ⟨v, rfl⟩ := (S.isCollar_incoming k).isEmbeddingFamily.surjective_mfderiv b z v
    have h1 := (hc k).holomorphic b z v
    rw [hd] at h1
    exact (congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (j b) (S.incoming k b z))
      ((S.isCollar_incoming k).holomorphic b z v)).symm.trans h1
  refine ⟨j, ⟨⟨hj, fun b x v => ⟨0, 1, one_pos, ?_⟩, fun b x y hy => ?_⟩, hh⟩, fun _ _ _ => rfl⟩
  · rw [hh b x v, zero_smul, one_smul, zero_add]
  · obtain ⟨k, z, hz⟩ := hS.exists_eq b x.1
    rw [hl k b z y (by rw [← hy, ← hz]; rfl), S.label_incoming k b z x hz.symm]

/-- The strips of an identification are unique up to isomorphism. -/
theorem exists_isIso (hS : IsStrip e S) {T : SurfaceFamily α β n} (hT : IsStrip e T) :
    ∃ φ, IsIso S T φ := by
  obtain ⟨φ, hφ, h⟩ := hS.exists_isEmbedding T.isCollar_incoming T.incoming_ne T.label_incoming
  refine ⟨φ, hφ.isSmoothEmbedding, fun b x => ?_, fun b x _ => hφ.holomorphic b x, h,
    fun k b z => ?_⟩
  · obtain ⟨k, z, rfl⟩ := hT.exists_eq b x
    exact ⟨_, h k b z⟩
  · obtain ⟨k, rfl⟩ := e.intervals.surjective k
    rw [hS.outgoing, hT.outgoing, h]

/-- A surface with renumbered incoming boundaries is glued from strips and the surface. -/
theorem exists_isComposite_left (hS : IsStrip e S) {X : SurfaceFamily β γ n}
    {Z : SurfaceFamily α γ n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    (hi : IsEmbedding X Z i) (hs : ∀ b, Surjective (i b))
    (hin : ∀ k b z, Z.incoming k b z = i b (X.incoming (e.intervals k) b z))
    (hout : ∀ k b z, Z.outgoing k b z = i b (X.outgoing k b z)) :
    ∃ j, IsComposite S X Z j i := by
  obtain ⟨j, hj, h⟩ := hS.exists_isEmbedding Z.isCollar_incoming Z.incoming_ne Z.label_incoming
  refine ⟨j, hj, hi, fun b z => .inr (hs b z), fun b s x => ⟨fun hx => ?_, ?_⟩,
    fun k b z => (h k b z).symm, hout⟩
  · obtain ⟨k, z, rfl⟩ := hS.exists_eq b s
    rw [h, hin] at hx
    exact ⟨e.intervals k, z, hS.outgoing k b z, hi.injective b hx⟩
  · rintro ⟨k, z, rfl, rfl⟩
    obtain ⟨k, rfl⟩ := e.intervals.surjective k
    rw [hS.outgoing, h, hin]

/-- A surface with renumbered outgoing boundaries is glued from the surface and strips. -/
theorem exists_isComposite_right (hS : IsStrip e S) {X : SurfaceFamily γ α n}
    {Z : SurfaceFamily γ β n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    (hi : IsEmbedding X Z i) (hs : ∀ b, Surjective (i b))
    (hin : ∀ k b z, Z.incoming k b z = i b (X.incoming k b z))
    (hout : ∀ k b z, Z.outgoing (e.intervals k) b z = i b (X.outgoing k b z)) :
    ∃ j, IsComposite X S Z i j := by
  obtain ⟨j, hj, h⟩ := hS.exists_isEmbedding (fun k => Z.isCollar_outgoing (e.intervals k))
    (fun k l hk => Z.outgoing_ne _ _ (e.intervals.injective.ne hk)) fun k b z x hx => by
      rw [Z.label_outgoing _ b z x hx, e.src_eq, e.tgt_eq]
  refine ⟨j, hi, hj, fun b z => .inl (hs b z), fun b x s => ⟨fun hx => ?_, ?_⟩, hin,
    fun k b z => ?_⟩
  · obtain ⟨k, z, rfl⟩ := hS.exists_eq b s
    rw [h, hout] at hx
    exact ⟨k, z, (hi.injective b hx).symm, rfl⟩
  · rintro ⟨k, z, rfl, rfl⟩
    rw [h, hout]
  · obtain ⟨k, rfl⟩ := e.intervals.surjective k
    rw [hS.outgoing, h]

/-- A surface glued from strips and a surface is covered by the surface. -/
theorem surjective_right (hS : IsStrip e S) {X : SurfaceFamily β γ n} {Z : SurfaceFamily α γ n}
    {j : ExtendedSimplex n → S.carrier → Z.carrier} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    (h : IsComposite S X Z j i) (b : ExtendedSimplex n) : Surjective (i b) := fun z => by
  rcases h.mem_range b z with ⟨s, rfl⟩ | hz
  · obtain ⟨k, w, rfl⟩ := hS.exists_eq b s
    exact ⟨_, by rw [← hS.outgoing, h.glue]⟩
  · exact hz

/-- Strips glued to the incoming boundaries renumber them. -/
theorem incoming_eq (hS : IsStrip e S) {X : SurfaceFamily β γ n} {Z : SurfaceFamily α γ n}
    {j : ExtendedSimplex n → S.carrier → Z.carrier} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    (h : IsComposite S X Z j i) (k : Fin α.numOpen) (b : ExtendedSimplex n) (z : halfAnnulus) :
    Z.incoming k b z = i b (X.incoming (e.intervals k) b z) := by
  rw [h.incoming, ← hS.outgoing, h.glue]

/-- A surface glued from a surface and strips is covered by the surface. -/
theorem surjective_left (hS : IsStrip e S) {X : SurfaceFamily γ α n} {Z : SurfaceFamily γ β n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → S.carrier → Z.carrier}
    (h : IsComposite X S Z i j) (b : ExtendedSimplex n) : Surjective (i b) := fun z => by
  rcases h.mem_range b z with hz | ⟨s, rfl⟩
  · exact hz
  · obtain ⟨k, w, rfl⟩ := hS.exists_eq b s
    exact ⟨_, h.glue k b w⟩

/-- Strips glued to the outgoing boundaries renumber them. -/
theorem outgoing_eq (hS : IsStrip e S) {X : SurfaceFamily γ α n} {Z : SurfaceFamily γ β n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → S.carrier → Z.carrier}
    (h : IsComposite X S Z i j) (k : Fin α.numOpen) (b : ExtendedSimplex n) (z : halfAnnulus) :
    Z.outgoing (e.intervals k) b z = i b (X.outgoing k b z) := by
  rw [h.outgoing, hS.outgoing, h.glue]

/-- Strips glued to strips are strips. -/
theorem trans (hS : IsStrip e S) {f : BoundaryIso β γ} {T : SurfaceFamily β γ n} (hT : IsStrip f T)
    {Z : SurfaceFamily α γ n} {i : ExtendedSimplex n → S.carrier → Z.carrier}
    {j : ExtendedSimplex n → T.carrier → Z.carrier} (h : IsComposite S T Z i j) :
    IsStrip (e.trans f) Z := by
  refine ⟨fun k b z => ?_, fun b z => ?_⟩
  · refine (hT.outgoing_eq h (e.intervals k) b z).trans ?_
    rw [hS.outgoing, h.incoming]
  · obtain ⟨s, rfl⟩ := hT.surjective_left h b z
    obtain ⟨k, w, rfl⟩ := hS.exists_eq b s
    exact ⟨k, w, h.incoming k b w⟩

end IsStrip

/-- Gluing the thinnest strips to the incoming boundaries changes nothing. -/
theorem exists_isComposite_refl_left {S : SurfaceFamily α α n} (hS : IsStrip (.refl α) S)
    (X : SurfaceFamily α β n) : ∃ j, IsComposite S X X j fun _ x => x :=
  hS.exists_isComposite_left (.refl X) (fun _ => surjective_id) (fun _ _ _ => rfl) fun _ _ _ => rfl

/-- Gluing the thinnest strips to the outgoing boundaries changes nothing. -/
theorem exists_isComposite_refl_right {S : SurfaceFamily β β n} (hS : IsStrip (.refl β) S)
    (X : SurfaceFamily α β n) : ∃ j, IsComposite X S X (fun _ x => x) j :=
  hS.exists_isComposite_right (.refl X) (fun _ => surjective_id) (fun _ _ _ => rfl) fun _ _ _ => rfl

end SurfaceFamily

end StatementNotions.OpenModuli

end
