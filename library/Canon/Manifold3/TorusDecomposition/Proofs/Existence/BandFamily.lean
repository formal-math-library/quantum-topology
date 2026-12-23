/-
Finite families of disjoint smoothly collared incompressible tori.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.SmoothTorus
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.TopBandFamily

/-!
# Families of bands

A family of bands is a finite family of disjoint smooth collars of π₁-injective tori in the
interior of a 3-manifold.  The middles of the bands are the tori of a family, the collars
together make one collar of their union, and so the manifold cut along the bands has the
properties proved for families of incompressible tori.

## Main definitions

* `NormalSurfaces.TorusUniqueness.BandFamily`: the family, with its `cut` and its `piece`s.
* `NormalSurfaces.TorusUniqueness.BandFamily.snoc`: a band added.

## Main results

* `NormalSurfaces.TorusUniqueness.BandFamily.exists_collar`: the bands as one collar.
* `NormalSurfaces.TorusUniqueness.BandFamily.isToralPiece`: the pieces are toral pieces.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness

set_option quotPrecheck false in
/-- Finitely many disjoint smooth collars of tori in the interior, the middles injective on
fundamental groups. -/
structure BandFamily (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] where
  /-- The number of bands. -/
  n : ℕ
  /-- The bands. -/
  band : Fin n → (Circle × Circle) × ℝ → M
  isOpenEmbedding : ∀ i, IsOpenEmbedding (band i)
  isLocalDiffeomorphAt : ∀ i p, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞
      (band i) p
  pairwise_disjoint : Pairwise fun i j => Disjoint (range (band i)) (range (band j))
  range_subset_interior : ∀ i, range (band i) ⊆ (𝓡∂ 3).interior M
  isPi1Injective : ∀ i, Canon.IsPi1Injective (range fun k => band i (k, 0))

namespace BandFamily

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  (S : BandFamily M)

/-- The middle of a band. -/
def torus (i : Fin S.n) : Set M := range fun k => S.band i (k, 0)

/-- The tori of the family. -/
def tori : Set (Set M) := range S.torus

/-- The manifold cut along the bands. -/
def cut : Set M := (⋃ i, S.band i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ

/-- The two ends of the bands. -/
def ends : Set M := ⋃ i, S.band i '' {p | p.2 = 1 ∨ p.2 = -1}

/-- A component of the cut manifold. -/
def piece (x : M) : Set M := connectedComponentIn S.cut x

theorem mem_cut_iff {y : M} : y ∈ S.cut ↔ ∀ i p, S.band i p = y → 1 ≤ |p.2| := by
  simp only [cut, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and, mem_ofPred_eq]
  refine ⟨fun h i p hp => not_lt.1 fun hlt => h i p (abs_lt.1 hlt) hp, fun h i p hp hpy => ?_⟩
  exact absurd (abs_lt.2 hp) (not_lt.2 (h i p hpy))

/-- A point of two bands is the same point of the same band. -/
theorem eq_of_band_eq {i j : Fin S.n} {p q : (Circle × Circle) × ℝ} (h : S.band i p = S.band j q) :
    i = j ∧ p = q := by
  obtain rfl : i = j := by_contra fun hij =>
    disjoint_left.1 (S.pairwise_disjoint hij) ⟨p, rfl⟩ ⟨q, h.symm⟩
  exact ⟨rfl, (S.isOpenEmbedding i).injective h⟩

theorem band_mem_cut {i : Fin S.n} {p : (Circle × Circle) × ℝ} (hp : 1 ≤ |p.2|) : S.band i p ∈
    S.cut :=
  S.mem_cut_iff.2 fun _ _ h => by rwa [(S.eq_of_band_eq h).2]

theorem disjoint_torus {i j : Fin S.n} (hij : i ≠ j) : Disjoint (S.torus i) (S.torus j) :=
  (S.pairwise_disjoint hij).mono (range_comp_subset_range (fun k => (k, (0 : ℝ))) _)
    (range_comp_subset_range (fun k => (k, (0 : ℝ))) _)

theorem finite_tori : S.tori.Finite := finite_range _

theorem pairwiseDisjoint_tori : S.tori.PairwiseDisjoint id := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  exact S.disjoint_torus fun h => hne (h ▸ rfl)

theorem tori_nonempty (hn : 0 < S.n) : S.tori.Nonempty := ⟨_, ⟨0, hn⟩, rfl⟩

theorem subset_interior {T : Set M} (hT : T ∈ S.tori) : T ⊆ (𝓡∂ 3).interior M := by
  obtain ⟨i, rfl⟩ := hT
  exact (range_comp_subset_range (fun k => (k, (0 : ℝ))) _).trans (S.range_subset_interior i)

variable [IsManifold (𝓡∂ 3) ∞ M]

theorem isIncompressibleTorus {T : Set M} (hT : T ∈ S.tori) :
    Manifold3.IsIncompressibleTorus (𝓡∂ 3) T := by
  obtain ⟨i, rfl⟩ := hT
  exact ⟨⟨_, isSmoothEmbedding_level (S.isOpenEmbedding i) (S.isLocalDiffeomorphAt i), rfl⟩,
    S.isPi1Injective i⟩

variable [T2Space M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The bands are one collar of the union of the tori. -/
theorem exists_collar : ∃ c : ↥(⋃₀ S.tori) × ℝ → M, IsOpenEmbedding c ∧ (∀ x, c (x, 0) = x) ∧
    range c ⊆ (𝓡∂ 3).interior M ∧ cutSet c = S.cut ∧
      c '' {p | p.2 = 1 ∨ p.2 = -1} = S.ends ∧
      ∀ A : Set ℝ, c '' {p | p.2 ∈ A} = ⋃ i, S.band i '' {p | p.2 ∈ A} := by
  obtain ⟨φ, c, hc, h0, hcd, himg⟩ :=
    exists_collar_of_bands S.isOpenEmbedding S.pairwise_disjoint
  refine ⟨c, hc, h0, range_subset_iff.2 fun p => ?_, congrArg compl (himg (Ioo (-1) 1)),
    himg {1, -1}, himg⟩
  obtain ⟨x, t⟩ := p
  obtain ⟨⟨i, k⟩, rfl⟩ := φ.surjective x
  exact (hcd i k t).symm ▸ S.range_subset_interior i ⟨_, rfl⟩

omit [T2Space M] in
theorem isCompact_union : IsCompact (⋃₀ S.tori) :=
  S.finite_tori.isCompact_sUnion fun _ hT =>
    TorusFamily.isCompact (S.isIncompressibleTorus hT)

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] in
theorem isClosed_cut : IsClosed S.cut :=
  (isOpen_iUnion fun i => (S.isOpenEmbedding i).isOpenMap _
    (isOpen_Ioo.preimage continuous_snd)).isClosed_compl

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem isClosed_ends : IsClosed S.ends :=
  isClosed_iUnion_of_finite fun i => by
    rw [show {p : (Circle × Circle) × ℝ | p.2 = 1 ∨ p.2 = -1} = univ ×ˢ {1, -1} by ext p; simp]
    exact ((isCompact_univ.prod (toFinite _).isCompact).image
      (S.isOpenEmbedding i).continuous).isClosed

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] in
theorem isPreconnected_piece (x : M) : IsPreconnected (S.piece x) :=
  isPreconnected_connectedComponentIn

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] in
theorem piece_subset (x : M) : S.piece x ⊆ S.cut := connectedComponentIn_subset _ _

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] in
theorem mem_piece {x : M} (hx : x ∈ S.cut) : x ∈ S.piece x := mem_connectedComponentIn hx

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] in
theorem piece_eq {x y : M} (hy : y ∈ S.piece x) : S.piece x = S.piece y :=
  connectedComponentIn_eq hy

variable [SecondCountableTopology M]

omit [IsManifold (𝓡∂ 3) ∞ M] [SecondCountableTopology M] in
theorem isClosed_piece {x : M} (hx : x ∈ S.cut) : IsClosed (S.piece x) := by
  obtain ⟨c, hc, -, -, hcut, -, -⟩ := S.exists_collar
  rw [← hcut] at hx
  rw [piece, ← hcut]
  exact TorusUniqueness.isClosed_piece hc hx

/-- A piece is the cut manifold near each of its points. -/
theorem exists_isOpen_inter_cut {x : M} (hx : x ∈ S.cut) :
    ∃ O, IsOpen O ∧ O ∩ S.cut = S.piece x := by
  obtain ⟨c, hc, -, -, hcut, -, -⟩ := S.exists_collar
  rw [← hcut] at hx
  rw [piece, ← hcut]
  exact TorusUniqueness.exists_isOpen_inter_cut S.isCompact_union hc hx

/-- Off the ends a piece is a neighbourhood. -/
theorem mem_nhds_piece {x z : M} (hx : x ∈ S.cut) (hz : z ∈ S.piece x) (hze : z ∉ S.ends) :
    S.piece x ∈ 𝓝 z := by
  obtain ⟨c, hc, -, -, hcut, hends, -⟩ := S.exists_collar
  rw [← hcut] at hx
  rw [piece, ← hcut] at hz ⊢
  exact TorusUniqueness.mem_nhds_piece S.isCompact_union hc hx hz (hends.symm ▸ hze)

theorem manifoldBoundary_piece {x : M} (hx : x ∈ S.cut) :
    Canon.manifoldBoundary 3 ↥(S.piece x) =
      Subtype.val ⁻¹' (S.ends ∪ (𝓡∂ 3).boundary M) := by
  obtain ⟨c, hc, -, -, hcut, hends, -⟩ := S.exists_collar
  rw [← hcut] at hx
  have h := TorusUniqueness.manifoldBoundary_piece S.isCompact_union hc hx
  unfold piece
  rw [← hcut, ← hends]
  exact h

/-- There are finitely many pieces. -/
theorem finite_pieces [CompactSpace M] : (S.piece '' S.cut).Finite := by
  have hcompact : IsCompact S.cut := S.isClosed_cut.isCompact
  choose O hO hOeq using fun x : S.cut => S.exists_isOpen_inter_cut x.2
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover O hO fun y hy =>
    mem_iUnion.2 ⟨⟨y, hy⟩, ((hOeq ⟨y, hy⟩).symm ▸ S.mem_piece hy :).1⟩
  refine (t.finite_toSet.image fun x => S.piece x.1).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hxt, hxy⟩ := mem_iUnion₂.1 (ht hy)
  exact ⟨x, hxt, S.piece_eq (hOeq x ▸ ⟨hxy, hy⟩)⟩

theorem isPi1Injective_piece (x : M) : Canon.IsPi1Injective (S.piece x) := by
  obtain ⟨c, hc, h0, -, hcut, -, -⟩ := S.exists_collar
  rw [piece, ← hcut]
  exact TorusUniqueness.isPi1Injective_piece S.finite_tori S.pairwiseDisjoint_tori
    (fun _ hT => S.isIncompressibleTorus hT) hc h0 x

/-- The pieces of a family that is not empty are toral pieces. -/
theorem isToralPiece [CompactSpace M] [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M)
    (hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle))
    (hn : 0 < S.n) {x : M} (hx : x ∈ S.cut) : IsToralPiece ↥(S.piece x) := by
  obtain ⟨c, hc, h0, hint, hcut, -, -⟩ := S.exists_collar
  rw [← hcut] at hx
  rw [piece, ← hcut]
  exact isToralPiece_piece S.finite_tori S.pairwiseDisjoint_tori
    (fun _ hT => S.isIncompressibleTorus hT) hc h0 hint hM hirr hbd (S.tori_nonempty hn) hx

/-- A band added to a family, away from its bands. -/
def snoc (e : (Circle × Circle) × ℝ → M) (he : IsOpenEmbedding e)
    (hed : ∀ p, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ e p)
    (hint : range e ⊆ (𝓡∂ 3).interior M)
    (hinj : Canon.IsPi1Injective (range fun k => e (k, 0)))
    (hdisj : ∀ i, Disjoint (range (S.band i)) (range e)) : BandFamily M where
  n := S.n + 1
  band := Fin.snoc S.band e
  isOpenEmbedding := Fin.lastCases (by simpa using he) fun i => by
    simpa using S.isOpenEmbedding i
  isLocalDiffeomorphAt := Fin.lastCases (by simpa using hed) fun i => by
    simpa using S.isLocalDiffeomorphAt i
  pairwise_disjoint := by
    intro i j hij
    induction i using Fin.lastCases with
    | last => induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => simpa using (hdisj j).symm
    | cast i => induction j using Fin.lastCases with
      | last => simpa using hdisj i
      | cast j => simpa using S.pairwise_disjoint fun h => hij (congrArg Fin.castSucc h)
  range_subset_interior := Fin.lastCases (by simpa using hint) fun i => by
    simpa using S.range_subset_interior i
  isPi1Injective := Fin.lastCases (by simpa using hinj) fun i => by
    simpa using S.isPi1Injective i

end BandFamily

end NormalSurfaces.TorusUniqueness

end
