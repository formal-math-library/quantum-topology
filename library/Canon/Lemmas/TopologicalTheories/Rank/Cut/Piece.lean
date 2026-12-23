/-
Classes of pieces in the space that contains them.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Cut.Extension
import Canon.Lemmas.TopologicalTheories.Rank.Interface
import Canon.Lemmas.TopologicalTheories.Rank.Survival.Transfer

/-!
# Classes of pieces

A relative cocycle of a piece is carried to a cocycle of the space that vanishes off the interior
of the piece.  When the chains agree with the sign `s`, the intersection numbers of these cocycles
are `s` times those in the piece, and cocycles of pieces that do not overlap do not meet.

## Main results

* `FarTopology.Rank.exists_piece_extension`: the cocycles and their intersection numbers.
* `FarTopology.Rank.equivariantPairing_eq_zero_of_disjoint`: pieces that do not overlap.
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology GroupRing
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rank

variable {P W : Type} [TopologicalSpace P] [TopologicalSpace W] {Γ : Type} [Group Γ]
  {a : singularCochain W Γ 1} {e : C(P, W)} {s : ℤ} {z : singularChain W 4}
  {z' : singularChain P 4}

omit [Group Γ] in
/-- The image of the interior of a piece is open. -/
theorem IsPiece.isOpen_image (he : IsPiece e) : IsOpen (e '' (boundary 4 P)ᶜ) := by
  have h := he.2.2.isOpen_range
  rwa [Set.range_domRestrict] at h

/-- The push forward of chains carried by `S` is carried by the image. -/
theorem map_mem_singularChainsIn_image {n : ℕ} (e : C(P, W)) {S : Set P} {c : singularChain P n}
    (hc : c ∈ singularChainsIn P S n) :
    singularChainPush n e c ∈ singularChainsIn W (e '' S) n := by
  classical
  refine (mem_singularChainsIn_iff _).2 fun σ hσ t => ?_
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
  exact ⟨_, (mem_singularChainsIn_iff _).1 hc τ hτ t, rfl⟩

/-- **Extension from a piece.** Relative cocycles of a piece give cocycles of the space that
vanish off a compact subset of its interior and meet on `z` with `s` times the intersection
numbers of the piece. -/
theorem exists_piece_extension [CompactSpace P] [T2Space W] (hP : IsTopologicalManifold 4 P)
    (he : IsPiece e) (hag : Agrees e s z' z)
    (hz' : singularChainBoundary P 4 z' ∈ singularChainsIn P (boundary 4 P) 3)
    (ha : IsGroupCocycle a) {ι : Type*} (φ : ι → singularCochain P (MonoidAlgebra ℂ Γ) 2)
    (hφ : ∀ k, φ k ∈ equivariantCocycles (pullCochain e a) (boundary 4 P)) :
    ∃ (ψ : ι → singularCochain W (MonoidAlgebra ℂ Γ) 2) (K : Set W),
      IsCompact K ∧ K ⊆ e '' (boundary 4 P)ᶜ ∧ (∀ k, ψ k ∈ equivariantCocycles a Kᶜ) ∧
      ∀ k l, equivariantPairing a z (ψ k) (ψ l) =
        s • equivariantPairing (pullCochain e a) z' (φ k) (φ l) := by
  obtain ⟨c, hU, hc⟩ := exists_collapse hP he.1.isEmbedding he.isOpen_image
  have hAP := inter_range_eq_image_boundary (n := 4) he.1.injective
  choose φ₀ hφ₀ using fun k => exists_pullCochain_eq (A := MonoidAlgebra ℂ Γ) he.1.isEmbedding (φ k)
  have hco : ∀ k, equivariantCoboundary a (φ₀ k) ∈ vanishingCochains (range e) 3 := fun k => by
    rw [mem_vanishingCochains_iff_pullCochain he.1.isEmbedding,
      ← equivariantCoboundary_pullCochain, hφ₀, (hφ k).2]
  have hzero : ∀ k, φ₀ k ∈ vanishingCochains ((e '' (boundary 4 P)ᶜ)ᶜ ∩ range e) 2 := fun k => by
    refine mem_relativeCochains_iff_forall.2 fun σ hσ => ?_
    obtain ⟨σ', rfl⟩ := exists_map_simplex he.1.isEmbedding fun t => (hσ t).2
    rw [show φ₀ k _ = φ k σ' from congrFun (hφ₀ k) σ']
    refine mem_relativeCochains_iff_forall.1 (hφ k).1 σ' fun t => ?_
    obtain ⟨b, hb, hbt⟩ := hAP.le (hσ t)
    exact he.1.injective hbt ▸ hb
  choose ψ hψ hψU hψP using fun k => exists_extension_of_piece c ha (φ₀ k) (hco k) (hzero k)
  have hψA : ∀ k, ψ k ∈ vanishingCochains (e '' (boundary 4 P)ᶜ)ᶜ 2 := fun k =>
    mem_relativeCochains_iff_forall.2 fun σ hσ =>
      mem_relativeCochains_iff_forall.1 (hψU k) σ fun t => c.subset (hσ t)
  have hcU : c.Uᶜ ⊆ e '' (boundary 4 P)ᶜ := compl_subset_comm.1 c.subset
  refine ⟨ψ, c.Uᶜ, (isCompact_range e.continuous).of_isClosed_subset hU.isClosed_compl
    (hcU.trans (image_subset_range _ _)), hcU, fun k => ⟨?_, hψ k⟩, fun k l => ?_⟩
  · rw [compl_compl]
    exact hψU k
  obtain ⟨u, w, hu, hzw⟩ := hag
  rw [equivariantPairing_eq_cupValue, equivariantPairing_eq_cupValue,
    cupValue_extension c hc ha hu (zP := s • singularChainPush 4 e z')
      (Submodule.smul_mem _ _ ?_) ?_ ⟨w, ?_⟩ (hco k) (hzero k) (hco l) (hψ k) (hψA k) (hψP k)
      (hψ l) (hψP l)]
  · rw [cupValue_apply, map_zsmul, ← cupValue_apply]
    show s • cupValue a 2 2 4 (Finsupp.mapDomain _ z') _ _ = _
    rw [cupValue_map, hφ₀, hφ₀]
  · exact singularChainsIn_mono (image_subset_range _ _) _
      (map_mem_singularChainsIn_image (S := univ) e ((mem_singularChainsIn_iff _).2
        fun _ _ _ => trivial))
  · rw [map_zsmul, singularChainBoundary_singularChainPush]
    refine Submodule.smul_mem _ _ ?_
    rw [hAP]
    exact map_mem_singularChainsIn_image e hz'
  · rw [hzw]
    show s • singularChainPush 4 e z' + u + _ - u - s • singularChainPush 4 e z' = _
    abel

/-- **Pieces that do not overlap do not meet.** Cocycles that vanish off two sets without common
point, the second one open with a collapse, have intersection number zero. -/
theorem equivariantPairing_eq_zero_of_disjoint {P' : Type} [TopologicalSpace P'] {e' : C(P', W)}
    (hdis : Disjoint (range e) (e' '' (boundary 4 P')ᶜ))
    (ha : IsGroupCocycle a) (hag : Agrees e s z' z)
    {ψ ψ' : singularCochain W (MonoidAlgebra ℂ Γ) 2}
    (hψ : ψ ∈ equivariantCocycles a (e '' (boundary 4 P)ᶜ)ᶜ)
    (hψ' : ψ' ∈ equivariantCocycles a (e' '' (boundary 4 P')ᶜ)ᶜ) :
    equivariantPairing a z ψ ψ' = 0 := by
  obtain ⟨u, w, hu, hzw⟩ := hag
  have hpush : singularChainPush 4 e z' ∈ singularChainsIn W (e' '' (boundary 4 P')ᶜ)ᶜ 4 :=
    singularChainsIn_mono (hdis.subset_compl_right.trans' (image_subset_range _ univ)) _
      (map_mem_singularChainsIn_image e ((mem_singularChainsIn_iff _).2 fun _ _ _ => trivial))
  have hw : cupValue a 2 2 4 (singularChainBoundary W 5 w) ψ ψ' = 0 :=
    cupValue_boundary_eq_zero (P := univ) (p := 2) (q := 2) ha
      ((mem_singularChainsIn_iff _).2 fun _ _ _ => trivial)
      (hψ.2 ▸ (relativeCochains ℤ W (MonoidAlgebra ℂ Γ) univ 3).zero_mem)
      (hψ'.2 ▸ (relativeCochains ℤ W (MonoidAlgebra ℂ Γ) univ 3).zero_mem)
  rw [equivariantPairing_eq_cupValue, hzw, cupValue_apply, map_add, map_add, map_zsmul,
    ← cupValue_apply, ← cupValue_apply, ← cupValue_apply, hw,
    cupValue_eq_zero_of_left hu hψ.1]
  show s • cupValue a 2 2 4 (singularChainPush 4 e z') ψ ψ' + 0 + 0 = 0
  rw [cupValue_eq_zero_of_right hpush ψ hψ'.1, smul_zero, add_zero, add_zero]

end FarTopology.Rank

end
