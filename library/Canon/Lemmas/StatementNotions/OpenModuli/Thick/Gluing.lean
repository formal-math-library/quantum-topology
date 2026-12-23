/-
Gluing of thick surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Classification
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.LongStrips

/-!
# Gluing thick surfaces

The surface glued from thick surfaces is thick, and the surfaces glued from smoothly isomorphic
surfaces are smoothly isomorphic.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.exists_isSmoothIso`
* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.isThick`
-/

open Function Manifold OpenClosedTFT
open scoped ContDiff

universe u

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α α' β β' γ : OpenClosedBoundary L} {n : ℕ}

/-- The surfaces glued from smoothly isomorphic surfaces are smoothly isomorphic. -/
theorem IsComposite.exists_isSmoothIso {X X' : SurfaceFamily α γ n} {Y Y' : SurfaceFamily γ β n}
    {Z Z' : SurfaceFamily α β n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    {i' : ExtendedSimplex n → X'.carrier → Z'.carrier}
    {j' : ExtendedSimplex n → Y'.carrier → Z'.carrier}
    {φ : ExtendedSimplex n → X.carrier → X'.carrier}
    {ψ : ExtendedSimplex n → Y.carrier → Y'.carrier} (h : IsComposite X Y Z i j)
    (h' : IsComposite X' Y' Z' i' j') (hφ : IsSmoothIso X X' φ) (hψ : IsSmoothIso Y Y' ψ) :
    ∃ χ, IsSmoothIso Z Z' χ ∧ (∀ b x, χ b (i b x) = i' b (φ b x)) ∧
      ∀ b y, χ b (j b y) = j' b (ψ b y) := by
  obtain ⟨χ, hχ, h1, h2⟩ := h.left.isSmoothEmbedding.exists_desc h.right.isSmoothEmbedding
    h.mem_range (h'.left.isSmoothEmbedding.comp hφ.isSmoothEmbedding)
    (h'.right.isSmoothEmbedding.comp hψ.isSmoothEmbedding) fun b x y => by
      rw [h.eq_iff, comp_apply, comp_apply, h'.eq_iff]
      refine exists_congr fun k => exists_congr fun z => ?_
      rw [← hφ.outgoing, ← hψ.incoming, (hφ.injective b).eq_iff, (hψ.injective b).eq_iff]
  refine ⟨χ, ⟨hχ, fun b z => ?_, fun k b z => ?_, fun k b z => ?_⟩, h1, h2⟩
  · rcases h'.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨x, rfl⟩ := hφ.surjective b x
      exact ⟨_, h1 b x⟩
    · obtain ⟨y, rfl⟩ := hψ.surjective b y
      exact ⟨_, h2 b y⟩
  · rw [h.incoming, h1, comp_apply, hφ.incoming, h'.incoming]
  · rw [h.outgoing, h2, comp_apply, hψ.outgoing, h'.outgoing]

variable {b : ExtendedSimplex n}

/-- The image of an end under an embedding of surfaces is a local diffeomorphism that preserves
orientation. -/
theorem IsSmoothEmbedding.comp_end {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsSmoothEmbedding X Y φ)
    {o : Manifold.Orientation (𝓡∂ 2) X.carrier} {o' : Manifold.Orientation (𝓡∂ 2) Y.carrier}
    (ho : IsComplexOrientation o (X.J b)) (ho' : IsComplexOrientation o' (Y.J b)) {ι : Type} {R : ℝ}
    {e : ι → EuclideanHalfSpace 2 → X.carrier} (he : IsEnds R o e) (k : ι)
    {z : EuclideanHalfSpace 2} (hz : 1 < ‖z.1‖) (hz' : ‖z.1‖ < R) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (φ b ∘ e k) z ∧
      planeOrientation.PreservesAt o' (φ b ∘ e k) z := by
  have h1 := he.isLocalDiffeomorphAt k z hz hz'
  have h2 := h.isEmbeddingFamily.isLocalDiffeomorph_apply b (e k z)
  exact ⟨IsLocalDiffeomorphAt.comp _ _ h1 h2, (h.preservesAt ho ho' _).comp
    (he.preservesAt k z hz hz') (h2.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))⟩

/-- The surface glued from thick surfaces is thick. -/
theorem IsComposite.isThick {X : SurfaceFamily α γ 0} {Y : SurfaceFamily γ β 0}
    {Z : SurfaceFamily α β 0} {i : ExtendedSimplex 0 → X.carrier → Z.carrier}
    {j : ExtendedSimplex 0 → Y.carrier → Z.carrier} (h : IsComposite X Y Z i j) (hX : X.IsThick)
    (hY : Y.IsThick) : Z.IsThick := by
  have b : ExtendedSimplex 0 := Classical.arbitrary _
  obtain ⟨o, ho⟩ := X.exists_isComplexOrientation b
  obtain ⟨o', ho'⟩ := Y.exists_isComplexOrientation b
  obtain ⟨p, hp⟩ := Z.exists_isComplexOrientation b
  obtain ⟨R, e, hR, he, hXe⟩ := hX.exists_isEnds ho
  obtain ⟨R', e', hR', he', hYe⟩ := hY.exists_isEnds ho'
  let E : Fin α.numOpen ⊕ Fin β.numOpen → EuclideanHalfSpace 2 → Z.carrier :=
    Sum.elim (fun k => i b ∘ e (.inl k)) fun k => j b ∘ e' (.inr k)
  have hE : ∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < 8 → E k z = Z.ends b k z := by
    rintro (k | k) z hz hz'
    · exact (congrArg (i b) (hXe (.inl k) z hz hz')).symm.trans (h.incoming k b _).symm
    · exact (congrArg (j b) (hYe (.inr k) z hz hz')).symm.trans (h.outgoing k b _).symm
  have hm : ∀ k k' z w, 1 < ‖z.1‖ → ‖z.1‖ < R → i b (e (.inl k) z) ≠ j b (e' (.inr k') w) := by
    intro k k' z w hz hz' hzw
    obtain ⟨m, u, h1, -⟩ := (h.eq_iff b _ _).1 hzw
    have h2 := halfTurn_mem u.2.1 u.2.2
    have h3 : X.ends b (.inr m) (halfTurn u) = X.outgoing m b u := by
      refine congrArg (X.outgoing m b) (Subtype.ext ?_)
      rw [comp_apply, halfTurn_halfTurn (norm_pos_iff.1 (one_pos.trans u.2.1)),
        coe_toHalfAnnulus u.2]
    rw [← h3, hXe _ _ h2.1 h2.2] at h1
    exact Sum.inr_ne_inl (he.eq_of_eq _ _ _ _ h2.1 (h2.2.trans hR) hz hz' h1).1
  refine ⟨min R R', p, E, lt_min hR hR', (isEnds hp).of_eqOn one_lt_two
    (fun k z hz hz' => hE k z hz (hz'.trans (by norm_num))) ?_ ?_ ?_, fun b' k z hz hz' => ?_⟩
  · rintro (k | k) z hz hz'
    · exact (h.left.isSmoothEmbedding.comp_end ho hp he _ hz (lt_min_iff.1 hz').1).1
    · exact (h.right.isSmoothEmbedding.comp_end ho' hp he' _ hz (lt_min_iff.1 hz').2).1
  · rintro (k | k) z hz hz'
    · exact (h.left.isSmoothEmbedding.comp_end ho hp he _ hz (lt_min_iff.1 hz').1).2
    · exact (h.right.isSmoothEmbedding.comp_end ho' hp he' _ hz (lt_min_iff.1 hz').2).2
  · rintro (k | k) (k' | k') z w hz hz' hw hw' hzw <;> rw [lt_min_iff] at hz' hw'
    · exact (he.eq_of_eq _ _ _ _ hz hz'.1 hw hw'.1 (h.left.injective b hzw)).imp_left
        fun h => congrArg _ (Sum.inl_injective h)
    · exact (hm k k' z w hz hz'.1 hzw).elim
    · exact (hm k' k w z hw hw'.1 hzw.symm).elim
    · exact (he'.eq_of_eq _ _ _ _ hz hz'.2 hw hw'.2 (h.right.injective b hzw)).imp_left
        fun h => congrArg _ (Sum.inr_injective h)
  · obtain rfl := Subsingleton.elim b b'
    exact (hE k z hz hz').symm

end StatementNotions.OpenModuli.SurfaceFamily
