/-
The pieces of a torus decomposition, for every collar.
-/
import Canon.Lemmas.NormalSurfaces.TorusFamily.Interface
import Canon.Manifold3.TorusDecomposition.Proofs.FamilyPieces
import Canon.Other.Proofs.Lemmas.Topology.BandIsotopy

/-!
# The pieces of a torus decomposition

An ambient isotopy carries the band of one collar of the tori to that of another, so the manifold
cut along any collar in the interior has Seifert fibred or atoroidal components.  In an irreducible
manifold they are compact orientable irreducible manifolds with an injective torus in the boundary,
and with toral boundary all of their boundary consists of such tori.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_homeomorph_collar`
* `NormalSurfaces.TorusUniqueness.borderedPiece_of_collar`
* `NormalSurfaces.TorusUniqueness.piece_of_collar`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness

/-- Two bands about one compact middle are carried to one another by a homeomorphism. -/
theorem exists_homeomorph_collar {M : Type*} [TopologicalSpace M] [T2Space M] {S : Set M}
    (hS : IsCompact S) {c c' : ↥S × ℝ → M} (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c')
    (h0 : ∀ s, c (s, 0) = s) (h0' : ∀ s, c' (s, 0) = s) :
    ∃ φ : M ≃ₜ M, φ '' (c' '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ =
      (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let u : ↥S × Ioo (-3 : ℝ) 3 → M := fun p => c' (p.1, (p.2 : ℝ))
  let v : ↥S × Ioo (-3 : ℝ) 3 → M := fun p => c (p.1, (p.2 : ℝ))
  have hu : IsOpenEmbedding u :=
    hc'.comp (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
  have hv : IsOpenEmbedding v :=
    hc.comp (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
  obtain ⟨ε, -, G, hG, -, -, -, hband⟩ :=
    Canon.exists_isotopy_bands hu hv fun x => (h0' x).trans (h0 x).symm
  have hG' : ∀ p, (G.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← G.apply_symm_apply p]
    exact (hG _).symm
  let φ : M ≃ₜ M :=
    { toFun := fun y => (G (1, y)).2
      invFun := fun y => (G.symm (1, y)).2
      left_inv := fun y => by
        show (G.symm (1, (G (1, y)).2)).2 = y
        rw [show ((1 : unitInterval), (G (1, y)).2) = G (1, y) from Prod.ext (hG (1, y)).symm rfl,
          G.symm_apply_apply]
      right_inv := fun y => by
        show (G (1, (G.symm (1, y)).2)).2 = y
        rw [show ((1 : unitInterval), (G.symm (1, y)).2) = G.symm (1, y) from
            Prod.ext (hG' (1, y)).symm rfl,
          G.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hφ : ∀ x (t : ℝ), |t| ≤ 2 → φ (c' (x, t)) = c (x, if ε x then -t else t) := by
    intro x t ht
    have h := hband x ⟨t, by constructor <;> linarith [(abs_le.1 ht).1, (abs_le.1 ht).2]⟩
      ⟨if ε x then -t else t, by
        split_ifs <;> constructor <;> linarith [(abs_le.1 ht).1, (abs_le.1 ht).2]⟩ ht rfl
    exact congrArg Prod.snd h
  refine ⟨φ, ?_⟩
  rw [φ.image_compl]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨⟨x, t⟩, ht, rfl⟩, rfl⟩
    rw [hφ x t (le_of_lt (lt_trans (abs_lt.2 ht) one_lt_two))]
    refine ⟨_, ?_, rfl⟩
    show (if ε x then -t else t) ∈ Ioo (-1 : ℝ) 1
    split_ifs
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · exact ht
  · rintro ⟨⟨x, t⟩, ht, rfl⟩
    let t' : ℝ := if ε x then -t else t
    have ht' : t' ∈ Ioo (-1 : ℝ) 1 := by
      simp only [t']
      split_ifs
      · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · exact ht
    refine ⟨_, ⟨(x, t'), ht', rfl⟩, ?_⟩
    rw [hφ x t' (le_of_lt (lt_trans (abs_lt.2 ht') one_lt_two))]
    simp only [t']
    split_ifs <;> simp

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M]

/-- **The pieces of a torus decomposition** along any collar in the interior are bordered pieces,
each Seifert fibred or atoroidal. -/
theorem borderedPiece_of_collar (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M)
    {𝒯 : Set (Set M)} (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty)
    {c : ↥(⋃₀ 𝒯) × ℝ → M} (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x)
    (hint : range c ⊆ (𝓡∂ 3).interior M) {x : M} (hx : x ∈ cutSet c) :
    IsBorderedPiece ↥(connectedComponentIn (cutSet c) x) ∧
      (Nonempty (Manifold3.SeifertFibration ↥(connectedComponentIn (cutSet c) x)) ∨
        Manifold3.IsAtoroidal ↥(connectedComponentIn (cutSet c) x)) := by
  classical
  have hfin := TorusFamily.finite h
  have hd := TorusFamily.pairwiseDisjoint h
  have hinc := fun T (hT : T ∈ 𝒯) => TorusFamily.isIncompressibleTorus_of_mem h hT
  have hS : IsCompact (⋃₀ 𝒯) :=
    hfin.isCompact_sUnion fun T hT => TorusFamily.isCompact (hinc T hT)
  refine ⟨isBorderedPiece_piece hfin hd hinc hc h0 hint hM hirr hne hx, ?_⟩
  obtain ⟨c', hc', hc'0, hpiece⟩ := TorusFamily.exists_collar h
  obtain ⟨φ, hφ⟩ := exists_homeomorph_collar hS hc hc' h0 hc'0
  obtain ⟨y, hy, rfl⟩ := hφ.superset hx
  rw [cutSet, ← hφ, ← φ.image_connectedComponentIn hy]
  exact (hpiece y hy).imp (fun ⟨F⟩ => ⟨F.map (φ.image _)⟩)
    (TorusFamily.isAtoroidal_congr (φ.image _))

/-- With toral boundary these pieces are toral pieces. -/
theorem piece_of_collar (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M)
    (hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle))
    {𝒯 : Set (Set M)} (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty)
    {c : ↥(⋃₀ 𝒯) × ℝ → M} (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x)
    (hint : range c ⊆ (𝓡∂ 3).interior M) {x : M} (hx : x ∈ cutSet c) :
    IsToralPiece ↥(connectedComponentIn (cutSet c) x) ∧
      (Nonempty (Manifold3.SeifertFibration ↥(connectedComponentIn (cutSet c) x)) ∨
        Manifold3.IsAtoroidal ↥(connectedComponentIn (cutSet c) x)) :=
  ⟨isToralPiece_piece (TorusFamily.finite h) (TorusFamily.pairwiseDisjoint h)
      (fun _ hT => TorusFamily.isIncompressibleTorus_of_mem h hT) hc h0 hint hM hirr hbd hne hx,
    (borderedPiece_of_collar hM hirr h hne hc h0 hint hx).2⟩

end NormalSurfaces.TorusUniqueness
