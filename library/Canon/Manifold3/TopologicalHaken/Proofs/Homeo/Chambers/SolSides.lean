/-
The tree of a minimal decomposition near a torus with small pieces on both sides.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.VertexFibre
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceStar
import Canon.Manifold3.TorusDecomposition.Proofs.NotParallel
import Canon.Manifold3.TorusDecomposition.Proofs.PieceParallel
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.VirtuallyBoundary

/-!
# Tori between two pieces that are virtually boundary

A piece with a boundary group of finite index has exactly two planes.  In a minimal decomposition
of a closed manifold such a piece has all of its boundary beside one torus, so a torus with such
pieces on both sides gives a tree in which each vertex has two neighbours and is a translate of
an end of one edge: the tree is a line.

## Main results

* `LowDimensionalTopology.Chambers.exists_pair_planes`
* `LowDimensionalTopology.Chambers.joinedIn_of_mem_small_piece`
* `LowDimensionalTopology.Chambers.exists_small_sides_of_product`
* `LowDimensionalTopology.Chambers.exists_smul_eq_end`
* `LowDimensionalTopology.Chambers.exists_two_neighbours`
* `LowDimensionalTopology.Chambers.exists_two_neighbours_all`

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut manifoldBoundary)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open NormalSurfaces.TorusUniqueness

namespace LowDimensionalTopology.Chambers

/-- Pieces at points that are joined in the set differ by an element of the group. -/
theorem exists_smul_of_joinedIn {X : Type*} [TopologicalSpace X] {x₀ x y : X} {W : Set X}
    (hj : JoinedIn W x y) (hx : x ∈ W) (hy : y ∈ W) (p : Path.Homotopic.Quotient x₀ x)
    (q : Path.Homotopic.Quotient x₀ y) :
    ∃ g : FundamentalGroup X x₀, g • Piece.of hx p = Piece.of hy q := by
  let l := hj.somePath
  refine ⟨(FundamentalGroup.fromPath (q.trans ((qmk l).symm.trans p.symm)))⁻¹, ?_⟩
  rw [Piece.smul_of, inv_inv, Piece.of_eq_of_iff]
  refine ⟨l, hj.somePath_mem, ?_⟩
  show q = ((q.trans ((qmk l).symm.trans p.symm)).trans p).trans (qmk l)
  simp [Path.Homotopic.Quotient.trans_assoc]

section Planes

variable {X : Type} [TopologicalSpace X]

/-- **A piece with a boundary group of finite index has exactly two planes.** -/
theorem exists_pair_planes (hX : IsToralPiece X) (hvb : IsVirtuallyBoundary X) (x₀ : X) :
    ∃ u w : Piece x₀ (manifoldBoundary 3 X), u ≠ w ∧ ∀ z, z = u ∨ z = w := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have hM := hX.isOrientableManifold.1
  have := hM.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := (hM.isClosedTopologicalManifold_boundary
    (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  -- the stabiliser of a plane is the group of its component
  have hstab : ∀ (z : manifoldBoundary 3 X) (γ : Path x₀ (z : X)),
      MulAction.stabilizer (FundamentalGroup X x₀) (Piece.of z.2 (qmk γ)) =
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
          C(manifoldBoundary 3 X, X)) z).range.map
            (fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom := fun z γ => by
    rw [show MulAction.stabilizer (FundamentalGroup X x₀) (Piece.of z.2 (qmk γ)) =
        Canon.CharacterVariety.pi1Image (manifoldBoundary 3 X) z γ from
      Subgroup.ext fun g => MulAction.mem_stabilizer_iff.trans (Piece.smul_mk_eq_iff g z.2 γ)]
    unfold Canon.CharacterVariety.pi1Image
    rw [MonoidHom.range_comp]
  rcases hvb.product_or_index_eq_two hX with ⟨⟨e⟩⟩ | ⟨hconn, hidx⟩
  · have hfix : ∀ (g : FundamentalGroup X x₀) {z : X} (hz : z ∈ manifoldBoundary 3 X)
        (p : Path.Homotopic.Quotient x₀ z), g • Piece.of hz p = Piece.of hz p := fun g z hz p => by
      obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
      rw [← MulAction.mem_stabilizer_iff, hstab ⟨z, hz⟩ γ,
        range_eq_top_of_homeomorph_torus_prod hX e ⟨z, hz⟩,
        Subgroup.map_top_of_surjective _ (MulEquiv.surjective _)]
      exact Subgroup.mem_top g
    have hend : ∀ p : X, p ∈ manifoldBoundary 3 X ↔ (e p).2 = 0 ∨ (e p).2 = 1 := fun p => by
      rw [← e.injective.mem_set_image, Canon.image_manifoldBoundary]
      exact Canon.mem_manifoldBoundary_torus_prod_interval_iff _
    have hmem : ∀ (i : I) (k : Circle × Circle), (i = 0 ∨ i = 1) →
        e.symm (k, i) ∈ manifoldBoundary 3 X := fun i k hi => by
      rw [hend, e.apply_symm_apply]
      exact hi
    let z₀ := e.symm ((1, 1), 0)
    let z₁ := e.symm ((1, 1), 1)
    let u := Piece.of (hmem 0 (1, 1) (.inl rfl)) (qmk (PathConnectedSpace.somePath x₀ z₀))
    let w := Piece.of (hmem 1 (1, 1) (.inr rfl)) (qmk (PathConnectedSpace.somePath x₀ z₁))
    refine ⟨u, w, fun h => ?_, fun P => ?_⟩
    · obtain ⟨η, hη, -⟩ := Piece.of_eq_of_iff.1 h
      have hc : IsPreconnected (range fun t => ((e (η t)).2 : ℝ)) := isPreconnected_range
        ((continuous_subtype_val.comp (continuous_snd.comp e.continuous)).comp η.continuous)
      obtain ⟨t, ht⟩ := hc.ordConnected.uIcc_subset ⟨0, rfl⟩ ⟨1, rfl⟩
        (show (1 / 2 : ℝ) ∈ _ by simp [Set.uIcc_of_le]; norm_num)
      have ht' : ((e (η t)).2 : ℝ) = 1 / 2 := ht
      rcases (hend (η t)).1 (hη t) with h' | h' <;> rw [h'] at ht' <;> norm_num at ht'
    · obtain ⟨z, hz, p, rfl⟩ := P.exists_of
      have hlev : ∀ i : I, (i = 0 ∨ i = 1) → (e z).2 = i →
          JoinedIn (manifoldBoundary 3 X) (e.symm ((1, 1), i)) z := fun i hi he => by
        obtain ⟨a⟩ := PathConnectedSpace.joined ((1, 1) : Circle × Circle) (e z).1
        refine ⟨((a.prod (Path.refl i)).map e.symm.continuous).cast rfl ?_, fun t => hmem i _ hi⟩
        rw [← he, Prod.mk.eta, e.symm_apply_apply]
      rcases (hend z).1 hz with h' | h'
      · obtain ⟨g, hg⟩ := exists_smul_of_joinedIn (hlev 0 (.inl rfl) h') _ hz
          (qmk (PathConnectedSpace.somePath x₀ z₀)) p
        exact .inl (hg.symm.trans (hfix g _ _))
      · obtain ⟨g, hg⟩ := exists_smul_of_joinedIn (hlev 1 (.inr rfl) h') _ hz
          (qmk (PathConnectedSpace.somePath x₀ z₁)) p
        exact .inr (hg.symm.trans (hfix g _ _))
  · obtain ⟨z, hz⟩ := hX.boundary_nonempty
    let γ : Path x₀ z := PathConnectedSpace.somePath x₀ z
    set u := Piece.of hz (qmk γ)
    have : ConnectedSpace (manifoldBoundary 3 X) := isConnected_iff_connectedSpace.1 hconn
    have : PathConnectedSpace (manifoldBoundary 3 X) :=
      pathConnectedSpace_iff_connectedSpace.2 inferInstance
    have horb : MulAction.orbit (FundamentalGroup X x₀) u = univ := eq_univ_iff_forall.2 fun P => by
      obtain ⟨a, ha, p, rfl⟩ := P.exists_of
      obtain ⟨g, hg⟩ := exists_smul_of_joinedIn ((isPathConnected_iff_pathConnectedSpace.2
        (inferInstanceAs (PathConnectedSpace (manifoldBoundary 3 X)))).joinedIn z hz a ha)
        hz ha (qmk γ) p
      exact ⟨g, hg⟩
    have hcard : Nat.card (Piece x₀ (manifoldBoundary 3 X)) = 2 := by
      rw [← ncard_univ, ← horb, ← MulAction.index_stabilizer, hstab ⟨z, hz⟩ γ]
      exact (Subgroup.index_map_equiv _ (fundamentalGroupMulEquivOfPath γ).symm).trans (hidx _)
    obtain ⟨a, b, hab, h⟩ := Nat.card_eq_two_iff.1 hcard
    exact ⟨a, b, hab, fun P => by simpa using h.superset (mem_univ P)⟩

end Planes

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
  (hirr : Manifold3.IsIrreducible M) (hbdM : (𝓡∂ 3).boundary M = ∅) {𝒯 : Set (Set M)}
  (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty) {C : TwoSidedCut M}
  (hC : C.surface = ⋃₀ 𝒯) (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒮)
include hM hirr hbdM h hne hC hleast

/-- **A piece that is virtually boundary has all its ends beside one torus.** -/
theorem joinedIn_of_mem_small_piece {y q : C.surface} {s t : ℝ} (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) (hvb : IsVirtuallyBoundary ↥(piece C (C.collar (y, s))))
    (hq : C.collar (q, t) ∈ piece C (C.collar (y, s))) : JoinedIn C.surface (y : M) q := by
  have hfacts := fun {z : M} (hz : z ∈ cutSet C.collar) => piece_facts hM hirr hbdM h hne hC hz
  obtain ⟨S, c, hcpt, hc, h0⟩ := C
  subst hC
  obtain ⟨y, T, hT, hyT⟩ := y
  have hfin := NormalSurfaces.TorusFamily.finite h
  have hd := NormalSurfaces.TorusFamily.pairwiseDisjoint h
  have hinc := fun T (hT : T ∈ 𝒯) => NormalSurfaces.TorusFamily.isIncompressibleTorus_of_mem h hT
  have hint : range c ⊆ (𝓡∂ 3).interior M := by
    rw [← ModelWithCorners.compl_boundary, hbdM, compl_empty]
    exact subset_univ _
  have hTc : connectedComponentIn (⋃₀ 𝒯) y = T :=
    NormalSurfaces.TorusFamily.connectedComponentIn_sUnion_tori h hT hyT
  obtain ⟨hX, -, -, hbd, -⟩ := hfacts (mem_cutSet_end hc ⟨y, T, hT, hyT⟩ hs)
  have hqb : (⟨c (q, t), hq⟩ : ↥(connectedComponentIn (cutSet c) (c (⟨y, T, hT, hyT⟩, s)))) ∈
      manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) (c (⟨y, T, hT, hyT⟩, s))) := by
    rw [hbd]
    exact ⟨(q, t), ht, rfl⟩
  suffices hqT : (q : M) ∈ T by
    obtain ⟨e⟩ := NormalSurfaces.TorusFamily.nonempty_homeomorph (hinc T hT)
    have : IsPathConnected T :=
      isPathConnected_iff_pathConnectedSpace.2 (e.surjective.pathConnectedSpace e.continuous)
    exact (this.joinedIn y hyT q hqT).mono (subset_sUnion_of_mem hT)
  obtain ⟨p, hp, he⟩ : ∃ p : ↥(⋃₀ 𝒯) × ℝ, (p.1 : M) ∈ T ∧ c p = c (q, t) := by
    rcases hvb.product_or_connected hX with hcon | ⟨⟨e⟩⟩
    · have hyb : (⟨c (⟨y, T, hT, hyT⟩, s), mem_connectedComponentIn (mem_cutSet_end hc _ hs)⟩ :
          ↥(connectedComponentIn (cutSet c) (c (⟨y, T, hT, hyT⟩, s)))) ∈
          manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) (c (⟨y, T, hT, hyT⟩, s))) := by
        rw [hbd]
        exact ⟨(_, s), hs, rfl⟩
      have hmem := hcon.isPreconnected.subset_connectedComponentIn hyb subset_rfl hqb
      rw [connectedComponentIn_boundary_piece hcpt hc hint _ hs, hTc] at hmem
      obtain ⟨p, ⟨hp, -⟩, he⟩ := hmem
      exact ⟨p, hp, he⟩
    · obtain ⟨p, ⟨hp, -⟩, he⟩ := ((exists_isParallelBy_or_ends_of_product hfin hd hinc hc h0
        hint hT ⟨y, T, hT, hyT⟩ hyT hs e).resolve_left fun ⟨G, W, hG, hW⟩ =>
          not_isParallelBy_of_minimal h hleast hT hG hW) ⟨_, hq⟩ hqb
      exact ⟨p, hp, he⟩
  rwa [show p = (q, t) from hc.injective he] at hp

/-- **A piece that is a product lies on both sides of one torus.** -/
theorem exists_small_sides_of_product {x : M} (hx : x ∈ cutSet C.collar)
    (e : ↥(piece C x) ≃ₜ (Circle × Circle) × I) :
    ∃ y : C.surface, ∀ s : ℝ, (s = 1 ∨ s = -1) →
      IsVirtuallyBoundary ↥(piece C (C.collar (y, s))) := by
  have hfacts := fun {z : M} (hz : z ∈ cutSet C.collar) => piece_facts hM hirr hbdM h hne hC hz
  have hsame := fun {y q : C.surface} {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) =>
    joinedIn_of_mem_small_piece hM hirr hbdM h hne hC hleast (y := y) (q := q) hs ht
  obtain ⟨hX, -, -, hbd, -⟩ := hfacts hx
  set P := piece C x
  have hvb : IsVirtuallyBoundary ↥P := by
    obtain ⟨z, hz⟩ := hX.boundary_nonempty
    exact ⟨⟨z, hz⟩, by rw [range_eq_top_of_homeomorph_torus_prod hX e]; infer_instance⟩
  have hend : ∀ p : P, p ∈ manifoldBoundary 3 P ↔ (e p).2 = 0 ∨ (e p).2 = 1 := fun p => by
    rw [← e.injective.mem_set_image, Canon.image_manifoldBoundary]
    exact Canon.mem_manifoldBoundary_torus_prod_interval_iff _
  have hcoord : ∀ i : I, (i = 0 ∨ i = 1) → ∃ (y : C.surface) (s : ℝ), (s = 1 ∨ s = -1) ∧
      C.collar (y, s) = (e.symm ((1, 1), i) : M) := fun i hi => by
    have hm : e.symm ((1, 1), i) ∈ manifoldBoundary 3 P := by
      rw [hend, e.apply_symm_apply]; exact hi
    rw [hbd] at hm
    obtain ⟨⟨y, s⟩, hs, he⟩ := hm
    exact ⟨y, s, hs, he⟩
  obtain ⟨y, s, hs, hys⟩ := hcoord 0 (.inl rfl)
  obtain ⟨q, t, ht, hqt⟩ := hcoord 1 (.inr rfl)
  have hP : piece C (C.collar (y, s)) = P := (connectedComponentIn_eq
    (show C.collar (y, s) ∈ piece C x from hys ▸ (e.symm _).2)).symm
  have hj : JoinedIn C.surface (y : M) q :=
    hsame hs ht (hP.symm ▸ hvb) (hP.symm ▸ hqt ▸ (e.symm _).2)
  -- the two ends are at different heights
  have hst : s ≠ t := fun hst => by
    subst hst
    let η : Path y q := ⟨⟨fun u => ⟨hj.somePath u, hj.somePath_mem u⟩,
      hj.somePath.continuous.subtype_mk _⟩, Subtype.ext hj.somePath.source,
      Subtype.ext hj.somePath.target⟩
    let j : I → M := fun u => C.collar (η u, s)
    have hj' : Continuous j := C.isOpenEmbedding.continuous.comp
      (η.continuous.prodMk continuous_const)
    have hjP : ∀ u, j u ∈ P := fun u => by
      rw [← hP]
      refine (isPreconnected_range hj').subset_connectedComponentIn
        ⟨0, by simp [j]⟩ ?_ ⟨u, rfl⟩
      rintro _ ⟨v, rfl⟩
      exact mem_cutSet_end C.isOpenEmbedding (η v) hs
    let k : I → P := fun u => ⟨j u, hjP u⟩
    have hk : ∀ u, k u ∈ manifoldBoundary 3 P := fun u => by
      rw [hbd]
      exact ⟨(η u, s), hs, rfl⟩
    have hc : IsPreconnected (range fun u => ((e (k u)).2 : ℝ)) := isPreconnected_range
      ((continuous_subtype_val.comp (continuous_snd.comp e.continuous)).comp (hj'.subtype_mk _))
    have h0 : k 0 = e.symm ((1, 1), 0) := Subtype.ext (by simp [k, j, hys])
    have h1 : k 1 = e.symm ((1, 1), 1) := Subtype.ext (by simp [k, j, hqt])
    obtain ⟨u, hu⟩ := hc.ordConnected.uIcc_subset ⟨0, rfl⟩ ⟨1, rfl⟩
      (show (1 / 2 : ℝ) ∈ _ by simp [h0, h1, Set.uIcc_of_le]; norm_num)
    have hu' : ((e (k u)).2 : ℝ) = 1 / 2 := hu
    rcases (hend (k u)).1 (hk u) with h' | h' <;> rw [h'] at hu' <;> norm_num at hu'
  -- the whole line over the path stays in one piece
  let η : Path q y := ⟨⟨fun u => ⟨hj.symm.somePath u, hj.symm.somePath_mem u⟩,
    hj.symm.somePath.continuous.subtype_mk _⟩, Subtype.ext hj.symm.somePath.source,
    Subtype.ext hj.symm.somePath.target⟩
  have hyt : piece C (C.collar (y, t)) = P := by
    refine (connectedComponentIn_eq (x := x) ?_).symm
    rw [connectedComponentIn_eq (show C.collar (q, t) ∈ connectedComponentIn _ x from
      hqt ▸ (e.symm _).2)]
    refine (isPreconnected_range (C.isOpenEmbedding.continuous.comp
      (η.continuous.prodMk (continuous_const (y := t))))).subset_connectedComponentIn
      ⟨0, by simp⟩ ?_ ⟨1, by simp⟩
    rintro _ ⟨v, rfl⟩
    exact mem_cutSet_end C.isOpenEmbedding (η v) ht
  refine ⟨y, fun r hr => ?_⟩
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    first | exact absurd rfl hst | rw [hP]; exact hvb | rw [hyt]; exact hvb

variable {x₀ : M} [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))
include hloc

omit hleast in
/-- A vertex over a piece that is virtually boundary has exactly two neighbours. -/
theorem exists_two_neighbours {x : M} (hx : x ∈ cutSet C.collar) (γ : Path x₀ x)
    (hvb : IsVirtuallyBoundary ↥(piece C x)) :
    ∃ a b, a ≠ b ∧
      ∀ z, (C.graph x₀).Adj (Piece.of (cutSet_subset_compl C hx) (qmk γ)) z ↔ z = a ∨ z = b := by
  obtain ⟨hX, -, -, hbd, hinj⟩ := piece_facts hM hirr hbdM h hne hC hx
  obtain ⟨u, w, huw, hall⟩ := exists_pair_planes hX hvb (pieceBase hx)
  obtain ⟨f, hadj, hf, hsurj, -⟩ := exists_planes hx hloc hbd hinj γ
  refine ⟨f u, f w, hf.ne huw, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨p, rfl⟩ := hsurj z hz
    exact (hall p).imp (congrArg f) (congrArg f)
  · rintro (rfl | rfl)
    exacts [hadj u, hadj w]

/-- **All vertices are translates of the ends of one edge** when both of its sides are virtually
boundary. -/
theorem exists_smul_eq_end {y : C.surface} (γ : Path x₀ (y : M))
    (hy : ∀ s : ℝ, (s = 1 ∨ s = -1) → IsVirtuallyBoundary ↥(piece C (C.collar (y, s))))
    (v : Piece x₀ C.surfaceᶜ) :
    ∃ g : FundamentalGroup M x₀, g • C.minus (Piece.of y.2 (qmk γ)) = v ∨
      g • C.plus (Piece.of y.2 (qmk γ)) = v := by
  set d := Piece.of y.2 (qmk γ) with hd
  -- the other end of an edge at one of the two vertices
  have hside : ∀ (a : ℝ) (ha : a ≠ 0), (a = 1 ∨ a = -1) → ∀ (e : Piece x₀ C.surface) (b : ℝ)
      (hb : b ≠ 0), (b = 1 ∨ b = -1) → C.side hb e = C.side ha d →
        ∃ g : FundamentalGroup M x₀, e = g • d := fun a ha ha' e b hb hb' he => by
    obtain ⟨q, hq, p, rfl⟩ := e.exists_of
    rw [C.side_of, C.side_of, Piece.of_eq_of_iff] at he
    obtain ⟨η, hη, -⟩ := he
    obtain ⟨η', hη', -⟩ := exists_pushed C η hη (mem_cutSet_end C.isOpenEmbedding ⟨q, hq⟩ hb')
      (mem_cutSet_end C.isOpenEmbedding y ha')
    have hqP : C.collar (⟨q, hq⟩, b) ∈ piece C (C.collar (y, a)) := by
      refine (isPreconnected_range η'.continuous).subset_connectedComponentIn
        η'.target_mem_range (range_subset_iff.2 hη') η'.source_mem_range
    obtain ⟨g, hg⟩ := exists_smul_of_joinedIn
      (joinedIn_of_mem_small_piece hM hirr hbdM h hne hC hleast ha' hb' (hy a ha') hqP)
      y.2 hq (qmk γ) p
    exact ⟨g, hg.symm⟩
  have hstep : ∀ z, (C.graph x₀).Adj (C.minus d) z ∨ (C.graph x₀).Adj (C.plus d) z →
      ∃ g : FundamentalGroup M x₀, g • C.minus d = z ∨ g • C.plus d = z := by
    intro z hz
    rcases hz with hz | hz <;> rcases (C.graph_adj_iff hloc).1 hz with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
    · obtain ⟨g, rfl⟩ := hside _ _ (.inr rfl) e _ _ (.inr rfl) h1
      exact ⟨g, .inr (by rw [← h2, C.plus_smul])⟩
    · obtain ⟨g, rfl⟩ := hside _ _ (.inr rfl) e _ _ (.inl rfl) h2
      exact ⟨g, .inl (by rw [← h1, C.minus_smul])⟩
    · obtain ⟨g, rfl⟩ := hside _ _ (.inl rfl) e _ _ (.inr rfl) h1
      exact ⟨g, .inr (by rw [← h2, C.plus_smul])⟩
    · obtain ⟨g, rfl⟩ := hside _ _ (.inl rfl) e _ _ (.inl rfl) h2
      exact ⟨g, .inl (by rw [← h1, C.minus_smul])⟩
  obtain ⟨W⟩ := (C.isTree_graph hloc).connected.preconnected (C.minus d) v
  suffices key : ∀ (u v : Piece x₀ C.surfaceᶜ), (C.graph x₀).Walk u v →
      (∃ g : FundamentalGroup M x₀, g • C.minus d = u ∨ g • C.plus d = u) →
      ∃ g : FundamentalGroup M x₀, g • C.minus d = v ∨ g • C.plus d = v from
    key _ _ W ⟨1, .inl (one_smul _ _)⟩
  intro u v W
  induction W with
  | nil => exact id
  | @cons u z v huz _ ih =>
    rintro ⟨g, hg⟩
    have hgz : (C.graph x₀).Adj (g⁻¹ • u) (g⁻¹ • z) := C.preservesAdj g⁻¹ huz
    obtain ⟨k, hk⟩ := hstep (g⁻¹ • z) (hg.imp (fun e => by rwa [← e, inv_smul_smul] at hgz)
      fun e => by rwa [← e, inv_smul_smul] at hgz)
    refine ih ⟨g * k, ?_⟩
    rcases hk with e | e
    exacts [.inl (by rw [mul_smul, e, smul_inv_smul]), .inr (by rw [mul_smul, e, smul_inv_smul])]

/-- **The tree is a line** when both sides of one torus are virtually boundary: every vertex has
exactly two neighbours. -/
theorem exists_two_neighbours_all {y : C.surface} (γ : Path x₀ (y : M))
    (hy : ∀ s : ℝ, (s = 1 ∨ s = -1) → IsVirtuallyBoundary ↥(piece C (C.collar (y, s))))
    (v : Piece x₀ C.surfaceᶜ) :
    ∃ a b, a ≠ b ∧ ∀ z, (C.graph x₀).Adj v z ↔ z = a ∨ z = b := by
  set d := Piece.of y.2 (qmk γ)
  have hend : ∀ s (hs : s ≠ (0 : ℝ)), (s = 1 ∨ s = -1) → ∃ a b, a ≠ b ∧
      ∀ z, (C.graph x₀).Adj (C.side hs d) z ↔ z = a ∨ z = b := fun s hs h1 => by
    rw [show C.side hs d = Piece.of (cutSet_subset_compl C
        (mem_cutSet_end C.isOpenEmbedding y h1))
        (qmk (γ.trans ((C.fibrePath y 0 s).cast (C.collar_zero y).symm rfl))) by
      rw [C.side_of, C.out_eq, ← Path.Homotopic.Quotient.mk_trans]]
    exact exists_two_neighbours hM hirr hbdM h hne hC hloc
      (mem_cutSet_end C.isOpenEmbedding y h1) _ (hy s h1)
  have key : ∀ (g : FundamentalGroup M x₀) (u : Piece x₀ C.surfaceᶜ),
      (∃ a b, a ≠ b ∧ ∀ z, (C.graph x₀).Adj u z ↔ z = a ∨ z = b) →
      ∃ a b, a ≠ b ∧ ∀ z, (C.graph x₀).Adj (g • u) z ↔ z = a ∨ z = b := by
    rintro g u ⟨a, b, hab, hu⟩
    refine ⟨g • a, g • b, fun e => hab (MulAction.injective g e), fun z => ?_⟩
    rw [← inv_smul_eq_iff, ← inv_smul_eq_iff, ← hu]
    exact ⟨fun hz => by simpa using C.preservesAdj g⁻¹ hz,
      fun hz => by simpa using C.preservesAdj g hz⟩
  obtain ⟨g, rfl | rfl⟩ := exists_smul_eq_end hM hirr hbdM h hne hC hleast hloc γ hy v
  exacts [key g _ (hend _ _ (.inr rfl)), key g _ (hend _ _ (.inl rfl))]

end LowDimensionalTopology.Chambers

end
