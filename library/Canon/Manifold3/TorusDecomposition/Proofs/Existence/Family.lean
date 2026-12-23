/-
A family of incompressible tori with geometrically atoroidal pieces.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Assembly
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.BoundaryBands
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Chain
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Interior
import Canon.Manifold3.TorusDecomposition.Proofs.NestedStages.Termination

/-!
# A family with geometrically atoroidal pieces

A compact orientable irreducible 3-manifold with toral boundary contains finitely many disjoint
incompressible tori, possibly none, along which all pieces are geometrically atoroidal.  Start
from bands beside the boundary and add a band about a bad torus as long as there is one; nested
stages of the interior carry some edge along, so this stops.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_forall_step_not`: steps come to an end.
* `NormalSurfaces.TorusUniqueness.exists_bandFamily_isGeomAtoroidal`,
  `NormalSurfaces.TorusUniqueness.exists_family_isGeomAtoroidal`
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M]

omit [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] in
/-- Without bands there is one piece, the manifold. -/
private theorem piece_empty (x : M) (S : BandFamily M) (hn : S.n = 0) : S.piece x = univ := by
  have : S.cut = univ :=
    eq_univ_of_forall fun y => S.mem_cut_iff.2 fun i => absurd i.pos (by omega)
  rw [BandFamily.piece, this, connectedComponentIn_univ,
    PreconnectedSpace.connectedComponent_eq_univ]

/-- **Steps come to an end.** From a family of bands, not empty, whose pieces at the boundary have
commutative fundamental groups, steps that keep a property lead to a family with the property
that has no further such step. -/
theorem exists_forall_step_not (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M)
    (hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle))
    {S₀ : BandFamily M} (hn : 0 < S₀.n)
    (hstart : ∀ x ∈ S₀.cut, (S₀.piece x ∩ (𝓡∂ 3).boundary M).Nonempty →
      ∀ (y : S₀.piece x) (a b : FundamentalGroup ↥(S₀.piece x) y), Commute a b)
    (good : BandFamily M → Prop) (h₀ : good S₀) :
    ∃ S : BandFamily M, 0 < S.n ∧ good S ∧ ∀ s : S.Step, ¬ good s.next := by
  by_contra hno
  push Not at hno
  -- otherwise there is always a step
  choose next hnext using hno
  let T : ℕ → {S : BandFamily M // 0 < S.n ∧ good S} := fun n =>
    Nat.rec ⟨S₀, hn, h₀⟩ (fun _ S => ⟨(next S.1 S.2.1 S.2.2).next, Nat.succ_pos _,
      hnext S.1 S.2.1 S.2.2⟩) n
  -- the interior as a manifold without boundary
  have hMt : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  have hirr' : Canon.IsIrreducible M := hirr.toOther (.ofOther hMt)
  obtain ⟨o⟩ := hM
  obtain ⟨N, _, _, _, _, _, o₀, κ, hκd, hκo, hκr, -⟩ := Canon.exists_interiorModel o.toOther
  obtain ⟨h, hh, hconn, hnest, hdisc, hsph, hnot⟩ := BandFamily.exists_stages ⟨o⟩ hirr hbd hκd hκo
    hκr (fun n => (T n).1) (fun n => next (T n).1 (T n).2.1 (T n).2.2) (fun n => rfl) hn hstart
  have hr' : range κ = Canon.manifoldInterior 3 M :=
    hκr.trans TopManifold.other_manifoldInterior_eq_modelInterior.symm
  let e : Canon.manifoldInterior 3 M ≃ₜ N :=
    (hκo.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr')).symm
  have : ConnectedSpace N := by
    have hne : (Canon.manifoldInterior 3 M).Nonempty := hMt.dense_manifoldInterior.nonempty
    have := isConnected_iff_connectedSpace.1 ⟨hne, hMt.isPreconnected_manifoldInterior⟩
    exact e.surjective.connectedSpace e.continuous
  have : LocallyCompactSpace N :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hB := Canon.Chartwise.spheresBoundBalls_univ_of_isIrreducible o₀
    (hirr'.isIrreducible_manifoldInterior.of_homeomorph e)
  obtain ⟨j, hj⟩ := TorusFiniteness.exists_edgesCarried hB h fun n =>
    { isCompactSide := fun i _ => hh i
      isConnected := fun i _ => hconn i
      zero_subset := subset_univ _
      nested := fun i _ => hnest i
      exists_disc_in_edge := fun i _ f hf _ hfs => hdisc i f hf hfs
      not_sphere := fun i _ => hsph i }
  exact hnot j hj

/-- **Bands with geometrically atoroidal pieces.** A compact, connected, orientable, irreducible
3-manifold with toral boundary has a family of bands, possibly empty, along which every piece is
geometrically atoroidal. -/
theorem exists_bandFamily_isGeomAtoroidal (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M)
    (hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle)) :
    ∃ S : BandFamily M, ∀ x ∈ S.cut, IsGeomAtoroidal ↥(S.piece x) := by
  by_cases hF : ∃ F : Set M, IsInnerTorus F
  swap
  · let S : BandFamily M :=
      { n := 0
        band := fun i => i.elim0
        isOpenEmbedding := fun i => i.elim0
        isLocalDiffeomorphAt := fun i => i.elim0
        pairwise_disjoint := fun i => i.elim0
        range_subset_interior := fun i => i.elim0
        isPi1Injective := fun i => i.elim0 }
    have hg : IsGeomAtoroidal M := fun F hF' => absurd ⟨F, hF'⟩ hF
    exact ⟨S, fun x _ => hg.of_homeomorph
      ((Homeomorph.Set.univ M).symm.trans (Homeomorph.setCongr (piece_empty x S rfl).symm))⟩
  obtain ⟨F₀, hF₀⟩ := hF
  obtain ⟨⟨c₀, hc₀, -, hcF₀⟩, hF₀i⟩ := id hF₀
  -- an injective torus
  let j₀ : C(Circle × Circle, M) :=
    ⟨fun k => c₀ (k, 0), hc₀.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hj₀ : ∀ p, Injective (FundamentalGroup.map j₀ p) := fun p => by
    let e : Circle × Circle ≃ₜ F₀ :=
      (hc₀.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.trans
        (Homeomorph.setCongr hcF₀)
    let e' : C(Circle × Circle, F₀) := e
    let ι : C(F₀, M) := ⟨Subtype.val, continuous_subtype_val⟩
    intro u v huv
    refine (FundamentalGroup.map_homeomorph_bijective e p).1 (hF₀i (e p) ?_)
    exact (FundamentalGroup.map_comp_apply ι e' p u).symm.trans
      (Eq.trans huv (FundamentalGroup.map_comp_apply ι e' p v))
  have hMt : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  have hirr' : Canon.IsIrreducible M := hirr.toOther (.ofOther hMt)
  have hbdM : ∀ y ∈ Canon.manifoldBoundary 3 M,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 M) y ≃ₜ Circle × Circle) := by
    rw [Canon.manifoldBoundary_eq_boundary]
    exact hbd
  obtain ⟨S₁, hS₁n, hS₁, -⟩ := exists_boundaryBands hirr' hbdM j₀ hj₀
  -- a start with a band
  obtain ⟨S₀, hS₀n, hS₀⟩ : ∃ S : BandFamily M, 0 < S.n ∧
      ∀ x ∈ S.cut, (S.piece x ∩ (𝓡∂ 3).boundary M).Nonempty →
        ∀ (y : S.piece x) (a b : FundamentalGroup ↥(S.piece x) y), Commute a b := by
    rcases ((𝓡∂ 3).boundary M).eq_empty_or_nonempty with hb | hb
    swap
    · exact ⟨S₁, hS₁n hb, hS₁⟩
    rcases Nat.eq_zero_or_pos S₁.n with hn | hn
    swap
    · exact ⟨S₁, hn, hS₁⟩
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    have hx : x ∈ S₁.cut := S₁.mem_cut_iff.2 fun i => absurd i.pos (by omega)
    obtain ⟨s, -⟩ := BandFamily.exists_step hx fun hg => by
      have hg' : IsGeomAtoroidal M := hg.of_homeomorph
        ((Homeomorph.setCongr (piece_empty x S₁ hn)).trans (Homeomorph.Set.univ M))
      obtain ⟨z, hz, -⟩ := hg' F₀ hF₀
      rw [Canon.manifoldBoundary_eq_boundary, hb] at hz
      exact hz
    exact ⟨s.next, Nat.succ_pos _, fun z _ hz => absurd hz (by rw [hb, inter_empty]; simp)⟩
  obtain ⟨S, hSn, -, hS⟩ := exists_forall_step_not hM hirr hbd hS₀n hS₀ (fun _ => True) trivial
  exact ⟨S, fun x hx => by_contra fun hbad =>
    hS (BandFamily.exists_step hx hbad).choose trivial⟩

/-- **A family with geometrically atoroidal pieces.** A compact, connected, orientable,
irreducible 3-manifold with toral boundary has finitely many disjoint incompressible tori,
possibly none, with a collar, along which every piece is geometrically atoroidal. -/
theorem exists_family_isGeomAtoroidal (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M)
    (hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle)) :
    ∃ (𝒯 : Set (Set M)) (c : ↥(⋃₀ 𝒯) × ℝ → M), 𝒯.Finite ∧ 𝒯.PairwiseDisjoint id ∧
      (∀ T ∈ 𝒯, Manifold3.IsIncompressibleTorus (𝓡∂ 3) T) ∧ IsOpenEmbedding c ∧
      (∀ x, c (x, 0) = x) ∧ range c ⊆ (𝓡∂ 3).interior M ∧
      ∀ x ∈ cutSet c, IsGeomAtoroidal ↥(connectedComponentIn (cutSet c) x) := by
  obtain ⟨S, hS⟩ := exists_bandFamily_isGeomAtoroidal hM hirr hbd
  obtain ⟨c, hc, h0, hint, hcut, -, -⟩ := S.exists_collar
  refine ⟨S.tori, c, S.finite_tori, S.pairwiseDisjoint_tori,
    fun T hT => S.isIncompressibleTorus hT, hc, h0, hint, fun x hx => ?_⟩
  rw [hcut] at hx ⊢
  exact hS x hx

end NormalSurfaces.TorusUniqueness

end
