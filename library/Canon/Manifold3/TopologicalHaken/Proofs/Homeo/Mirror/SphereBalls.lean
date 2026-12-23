/-
Irreducibility from indecomposability.
-/
import Canon.Bridge.Proofs.TwistedAlexander.SphereSide
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.LowDimensionalTopology.FreeSplitting.Vertices
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Tree
import Canon.Riemannian.SphericalSpaceForm.Proofs

/-!
# Manifolds whose groups fix a vertex are irreducible

A bicollared sphere gives the fundamental group a tree with free edges, the pieces beside the
sphere being its ends.  If a vertex is fixed, every other vertex has trivial stabiliser, so on one
side of the sphere all loops are null-homotopic and the sphere separates.  By the Poincaré
conjecture it bounds a ball.

## Main results

* `LowDimensionalTopology.isIrreducible_of_fixesVertexInTrees`.
-/

open Set Function Topology Metric TreeAction
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace LowDimensionalTopology

variable {M : Type} [TopologicalSpace M] {x₀ : M}

/-- An element of the loops in a set fixes their piece. -/
theorem exists_smul_eq_of_loop {W : Set M} {x : M} (hx : x ∈ W) (p : Quotient x₀ x) (l : Path x x)
    (hl : ∀ u, l u ∈ W) :
    ∃ g : FundamentalGroup M x₀, g • Canon.Piece.of hx p = Canon.Piece.of hx p ∧
      (g = 1 → l.Homotopic (Path.refl x)) := by
  refine ⟨(FundamentalGroup.fromPath ((p.trans (qmk l)).trans p.symm))⁻¹, ?_, fun h => ?_⟩
  · rw [Canon.Piece.smul_of, inv_inv]
    refine (Canon.Piece.of_eq_of_iff.2 ⟨l, hl, ?_⟩).symm
    show ((p.trans (qmk l)).trans p.symm).trans p = _
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  · have h1 : (p.trans (qmk l)).trans p.symm = Path.Homotopic.Quotient.refl x₀ :=
      inv_eq_one.1 h
    refine Path.Homotopic.Quotient.exact ?_
    rw [Path.Homotopic.Quotient.mk_refl]
    calc qmk l = p.symm.trans (((p.trans (qmk l)).trans p.symm).trans p) := by
          simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.trans_refl]
          rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.refl_trans]
      _ = _ := by
        rw [h1, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.symm_trans]

/-- The trivial side of a bicollared sphere when the group fixes a vertex in trees. -/
theorem nullhomotopic_side_of_fixesVertexInTrees [T2Space M] [PathConnectedSpace M]
    [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (hfix : FixesVertexInTrees (FundamentalGroup M x₀))
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hc : IsOpenEmbedding c)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ JoinedIn (range fun y => c (y, 0))ᶜ (c (p, -1)) (c (p, 1)) ∧
      ((∀ l : Path (c (p, -1)) (c (p, -1)), (∀ u, l u ∉ range fun y => c (y, 0)) →
          l.Homotopic (Path.refl _)) ∨
        ∀ l : Path (c (p, 1)) (c (p, 1)), (∀ u, l u ∉ range fun y => c (y, 0)) →
          l.Homotopic (Path.refl _)) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hemb : IsEmbedding fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => c (y, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  let h := hemb.toHomeomorph
  let C : Canon.TwoSidedCut M :=
    { surface := range fun y => c (y, 0)
      collar := fun z => c (h.symm z.1, z.2)
      isCompact := isCompact_range hemb.continuous
      isOpenEmbedding := hc.comp (h.symm.isOpenEmbedding.prodMap .id)
      collar_zero := fun s => congrArg Subtype.val (h.apply_symm_apply s) }
  have : SimplyConnectedSpace C.surface := h.symm.toHomotopyEquiv.simplyConnectedSpace
  -- the edges are free
  have hfree : IsFreeOnEdges (FundamentalGroup M x₀) (C.graph x₀) := by
    refine ⟨C.isTree_graph hloc, fun g _ _ h => C.preservesAdj g h, fun g u v huv he => ?_⟩
    rcases Sym2.eq_iff.1 he with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have key : ∀ e : Canon.Piece x₀ C.surface,
          g • C.minus e = C.minus e → g • C.plus e = C.plus e → g = 1 := by
        intro e hm hp
        obtain ⟨y, hy, q, rfl⟩ := e.exists_of
        obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
        obtain ⟨l, rfl⟩ := (C.mem_pi1Image_of_smul_ends hloc g hy γ).1 (by
          rw [C.endsLabelling_apply, Prod.smul_mk, hm, hp])
        rw [Subsingleton.elim l 1, map_one]
      rcases (C.graph_adj_iff hloc).1 huv with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      exacts [key e hu hv, key e hv hu]
    · exact (C.noInversion hloc g huv hu hv).elim
  obtain ⟨v, hv⟩ := hfix _ (C.graph x₀) hfree
  -- off the fixed vertex loops are null
  have hnull : ∀ {x : M} (hx : x ∈ C.surfaceᶜ) (q : Quotient x₀ x), Canon.Piece.of hx q ≠ v →
      ∀ l : Path x x, (∀ u, l u ∈ C.surfaceᶜ) → l.Homotopic (Path.refl x) := by
    intro x hx q hne l hl
    obtain ⟨g, hg, hg1⟩ := exists_smul_eq_of_loop hx q l hl
    exact hg1 (by_contra fun h1 => hne (hfree.eq_of_smul_eq h1 hg (hv g)))
  obtain ⟨x, hx⟩ : ∃ x, x = c (p, 0) := ⟨_, rfl⟩
  have hxS : x ∈ C.surface := ⟨p, hx.symm⟩
  have hcollar : ∀ a : ℝ, C.collar (⟨x, hxS⟩, a) = c (p, a) := fun a => by
    show c (h.symm _, a) = _
    rw [show h.symm ⟨x, hxS⟩ = p from h.injective (by
      rw [h.apply_symm_apply]; exact Subtype.ext hx)]
  let e₀ : Canon.Piece x₀ C.surface :=
    Canon.Piece.of hxS (qmk (PathConnectedSpace.somePath x₀ x))
  have hside : ∀ {a : ℝ} (ha : a ≠ 0), ∃ (hW : c (p, a) ∈ C.surfaceᶜ)
      (q : Quotient x₀ (c (p, a))), C.side ha e₀ = Canon.Piece.of hW q := fun {a} ha => by
    refine ⟨fun hW => ha (C.collar_mem_surface_iff.1 ((hcollar a).symm ▸ hW)),
      ((qmk (PathConnectedSpace.somePath x₀ x)).trans (C.out ⟨x, hxS⟩ a)).cast rfl
        (hcollar a).symm, ?_⟩
    rw [C.side_of, Canon.Piece.of_cast]
  obtain ⟨hWm, qm, hm⟩ := hside (neg_ne_zero.2 (one_ne_zero (α := ℝ)))
  obtain ⟨hWp, qp, hp⟩ := hside (one_ne_zero (α := ℝ))
  have hne : Canon.Piece.of hWm qm ≠ Canon.Piece.of hWp qp := by
    rw [← hm, ← hp]
    exact C.minus_ne_plus_self hloc e₀
  -- the edges are translates of one, so the fixed vertex is one of its ends
  have hE : ∀ e, ∃ g : FundamentalGroup M x₀, g • e₀ = e := fun e => by
    obtain ⟨y, hy, q, rfl⟩ := e.exists_of
    obtain ⟨η⟩ := PathConnectedSpace.joined (⟨x, hxS⟩ : C.surface) ⟨y, hy⟩
    let η' : Path x y := η.map continuous_subtype_val
    let γ := qmk (PathConnectedSpace.somePath x₀ x)
    refine ⟨(FundamentalGroup.fromPath ((q.trans (qmk η').symm).trans γ.symm))⁻¹, ?_⟩
    rw [Canon.Piece.smul_of, inv_inv]
    refine Canon.Piece.of_eq_of_iff.2 ⟨η', fun u => (η u).2, ?_⟩
    show q = (((q.trans (qmk η').symm).trans γ.symm).trans γ).trans (qmk η')
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  have hend : Canon.Piece.of hWm qm = v ∨ Canon.Piece.of hWp qp = v := by
    by_contra! hno
    obtain ⟨W⟩ := (C.isTree_graph hloc).connected.preconnected v (Canon.Piece.of hWm qm)
    have hlen : ¬ W.Nil := fun h => hno.1 h.eq.symm
    rcases (C.graph_adj_iff hloc).1 (W.adj_snd hlen) with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ <;>
      obtain ⟨g, rfl⟩ := hE e
    · rw [C.minus_smul, Canon.TwoSidedCut.minus, hm] at h1
      exact hno.1 (by rw [← hv g⁻¹, ← h1, inv_smul_smul])
    · rw [C.plus_smul, Canon.TwoSidedCut.plus, hp] at h2
      exact hno.2 (by rw [← hv g⁻¹, ← h2, inv_smul_smul])
  refine ⟨fun hJ => ?_, ?_⟩
  · -- the two ends are translates
    obtain ⟨η, hη⟩ := hJ
    let g : FundamentalGroup M x₀ :=
      (FundamentalGroup.fromPath ((qp.trans (qmk η).symm).trans qm.symm))⁻¹
    have hg : g • Canon.Piece.of hWm qm = Canon.Piece.of hWp qp := by
      rw [Canon.Piece.smul_of, inv_inv]
      refine Canon.Piece.of_eq_of_iff.2 ⟨η, hη, ?_⟩
      show qp = (((qp.trans (qmk η).symm).trans qm.symm).trans qm).trans (qmk η)
      simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    rcases hend with h1 | h1
    · exact hne (h1.trans ((hv g).symm.trans (h1 ▸ hg)))
    · rw [h1] at hne hg
      exact hne (smul_left_cancel g (hg.trans (hv g).symm))
  · by_cases h1 : Canon.Piece.of hWm qm = v
    · exact .inr fun l hl => hnull hWp qp (fun h2 => hne (h1.trans h2.symm)) l hl
    · exact .inl fun l hl => hnull hWm qm h1 l hl

/-- **A closed manifold whose group fixes a vertex in trees is irreducible.** -/
theorem isIrreducible_of_fixesVertexInTrees [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] (o : Manifold.Orientation (𝓡∂ 3) M) {k : ℕ}
    (τ : Manifold3.BoundaryTori M k) (hfix : FixesVertexInTrees (FundamentalGroup M x₀)) :
    Manifold3.IsIrreducible M := by
  intro c hc
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨v, hv⟩ := NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 3))).2
    (zero_le_one (α := ℝ))
  obtain ⟨hsep, hside⟩ := nullhomotopic_side_of_fixesVertexInTrees
    (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := M)) hfix hc ⟨v, hv⟩
  exact TwistedAlexanderB.boundsBall_of_nullhomotopic_side
    (fun N _ _ _ _ _ _ => Riemannian.poincare_and_elliptisation_proved N) o τ hc hsep hside

end LowDimensionalTopology

end
