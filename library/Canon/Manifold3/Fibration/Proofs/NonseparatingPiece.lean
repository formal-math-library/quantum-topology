/-
A piece of a collared set with a winding labelling does not separate.
-/
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Tree

/-!
# A piece of a collared set that does not separate

When the complement of a collared set is labelled by integers on which a non-trivial character
acts by translations, some piece of the set has connected complement: otherwise the jumps at the
pieces are those of a sum of indicators of sides, and the difference would be an equivariant
constant on the tree of the set.

## Main results

* `Canon.TwoSidedCut.isPreconnected_compl_or_sides`: a connected piece has at most two sides.
* `Canon.TwoSidedCut.exists_isPreconnected_compl`: some piece does not separate.
-/

noncomputable section

open Set Function Topology
open Path.Homotopic (Quotient)

namespace Canon.TwoSidedCut

variable {M : Type*} [TopologicalSpace M] (D : TwoSidedCut M)

/-- The fibre through a point outside a piece misses the piece. -/
theorem collar_notMem_of_subset {K : Set M} (hKS : K ⊆ D.surface) (s : D.surface) {t : ℝ}
    (h : (s : M) ∉ K ∨ t ≠ 0) : D.collar (s, t) ∉ K := fun hK => by
  obtain rfl := D.collar_mem_surface_iff.1 (hKS hK)
  rw [D.collar_zero] at hK
  exact h.elim (fun h => h hK) fun h => h rfl

variable [PreconnectedSpace M] [LocallyConnectedSpace M]

/-- A connected piece, open in the set, either has connected complement or has the two sides of
its collar in different components of the complement. -/
theorem isPreconnected_compl_or_sides {K : Set M} (hK : IsClosed K) (hKS : K ⊆ D.surface)
    (hKo : IsOpen (Subtype.val ⁻¹' K : Set D.surface)) (hKc : IsPreconnected K)
    (s : D.surface) (hs : (s : M) ∈ K) :
    IsPreconnected Kᶜ ∨
      D.collar (s, -1) ∉ connectedComponentIn Kᶜ (D.collar (s, 1)) := by
  refine or_iff_not_imp_right.2 fun h => ?_
  rw [not_not] at h
  let K' : Set D.surface := Subtype.val ⁻¹' K
  have hK'c : IsPreconnected K' :=
    (Topology.IsInducing.subtypeVal.isPreconnected_image).1 <| by
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 hKS]
  have hpos : D.collar '' (K' ×ˢ Ioi (0 : ℝ)) ⊆ connectedComponentIn Kᶜ (D.collar (s, 1)) :=
    ((hK'c.prod isPreconnected_Ioi).image _ D.isOpenEmbedding.continuous.continuousOn)
      |>.subset_connectedComponentIn ⟨(s, 1), ⟨hs, one_pos⟩, rfl⟩ <| by
        rintro _ ⟨⟨s', t⟩, ⟨-, ht⟩, rfl⟩
        exact D.collar_notMem_of_subset hKS s' (Or.inr (ne_of_gt ht))
  have hneg : D.collar '' (K' ×ˢ Iio (0 : ℝ)) ⊆ connectedComponentIn Kᶜ (D.collar (s, 1)) := by
    rw [connectedComponentIn_eq h]
    refine ((hK'c.prod isPreconnected_Iio).image _ D.isOpenEmbedding.continuous.continuousOn)
      |>.subset_connectedComponentIn ⟨(s, -1), ⟨hs, by simp⟩, rfl⟩ ?_
    rintro _ ⟨⟨s', t⟩, ⟨-, ht⟩, rfl⟩
    exact D.collar_notMem_of_subset hKS s' (Or.inr (ne_of_lt ht))
  have hO : IsOpen (D.collar '' (K' ×ˢ univ)) :=
    D.isOpenEmbedding.isOpenMap _ (hKo.prod isOpen_univ)
  have hall : Kᶜ ⊆ connectedComponentIn Kᶜ (D.collar (s, 1)) := fun x hx => by
    set C := connectedComponentIn Kᶜ x with hC
    have hCo : IsOpen C := hK.isOpen_compl.connectedComponentIn
    obtain ⟨y, hy, hyC⟩ : ∃ y ∈ closure C, y ∉ C := by
      by_contra! hcl
      have hcl' : IsClosed C := isClosed_of_closure_subset hcl
      rcases isClopen_iff.1 ⟨hcl', hCo⟩ with h0 | h1
      · exact notMem_empty x (h0 ▸ mem_connectedComponentIn hx)
      · exact connectedComponentIn_subset Kᶜ x (h1.ge (mem_univ (s : M))) hs
    have hyK : y ∈ K := by
      by_contra hyK
      obtain ⟨z, hzy, hzC⟩ := mem_closure_iff.1 hy _ hK.isOpen_compl.connectedComponentIn
        (mem_connectedComponentIn hyK)
      exact hyC (by
        rw [hC, connectedComponentIn_eq hzC, ← connectedComponentIn_eq hzy]
        exact mem_connectedComponentIn hyK)
    obtain ⟨z, ⟨⟨s', t⟩, ⟨hs', -⟩, rfl⟩, hzC⟩ := mem_closure_iff.1 hy _ hO
      ⟨(⟨y, hKS hyK⟩, 0), ⟨hyK, mem_univ _⟩, D.collar_zero ⟨y, hKS hyK⟩⟩
    have ht : t ≠ 0 := fun ht => connectedComponentIn_subset Kᶜ x hzC <| by
      rw [ht, D.collar_zero]
      exact hs'
    have hmem : D.collar (s', t) ∈ connectedComponentIn Kᶜ (D.collar (s, 1)) := by
      rcases lt_or_gt_of_ne ht with ht | ht
      · exact hneg ⟨_, ⟨hs', ht⟩, rfl⟩
      · exact hpos ⟨_, ⟨hs', ht⟩, rfl⟩
    rw [connectedComponentIn_eq hmem, ← connectedComponentIn_eq hzC]
    exact mem_connectedComponentIn hx
  rw [show Kᶜ = connectedComponentIn Kᶜ (D.collar (s, 1)) from
    hall.antisymm (connectedComponentIn_subset _ _)]
  exact isPreconnected_connectedComponentIn

variable [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M] {x₀ : M}
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))

include hloc in
omit [PreconnectedSpace M] [LocallyConnectedSpace M] in
/-- An equivariant integer on the vertices that is equal at the ends of each edge kills the
character. -/
theorem character_eq_one_of_lift {χ : FundamentalGroup M x₀ →* Multiplicative ℤ}
    (Φ : Piece x₀ D.surfaceᶜ → ℤ) (hsmul : ∀ g v, Φ (g • v) = (χ g).toAdd + Φ v)
    (hedge : ∀ e : Piece x₀ D.surface, Φ (D.minus e) = Φ (D.plus e)) : χ = 1 := by
  have hconst : ∀ {u v}, (D.graph x₀).Adj u v → Φ u = Φ v := fun {u v} huv => by
    rcases (D.graph_adj_iff hloc).1 huv with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    exacts [hedge e, (hedge e).symm]
  have hT := (D.isTree_graph hloc (x₀ := x₀)).connected
  have hall : ∀ u v, Φ u = Φ v := fun u v => by
    obtain ⟨w⟩ := hT.preconnected u v
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hconst h).trans ih
  have : Nonempty (Piece x₀ D.surfaceᶜ) := hT.nonempty
  obtain ⟨v⟩ := this
  refine MonoidHom.ext fun g => Multiplicative.toAdd.injective ?_
  have := hsmul g v
  rw [hall (g • v) v] at this
  show (χ g).toAdd = 0
  omega

include hloc in
/-- **Some piece does not separate**: the complement of a collared set with finitely many closed
connected pieces is labelled by integers moved by a non-trivial character. -/
theorem exists_isPreconnected_compl {κ : Type*} [Fintype κ] (K : κ → Set M)
    (hK : ∀ k, IsClosed (K k)) (hne : ∀ k, (K k).Nonempty)
    (hdisj : Pairwise (Disjoint on K)) (hcov : ⋃ k, K k = D.surface)
    (hKc : ∀ k, IsPathConnected (K k)) {χ : FundamentalGroup M x₀ →* Multiplicative ℤ}
    (hχ : χ ≠ 1) (L : Labelling (fun g n => (χ g).toAdd + n) D.surfaceᶜ) :
    ∃ k, IsPreconnected (K k)ᶜ := by
  classical
  by_contra! hsep
  have hKS : ∀ k, K k ⊆ D.surface := fun k => hcov ▸ subset_iUnion K k
  have hKo : ∀ k, IsOpen (Subtype.val ⁻¹' K k : Set D.surface) := fun k => by
    have : (Subtype.val ⁻¹' K k : Set D.surface) =
        (⋃ j ∈ ({k}ᶜ : Set κ), Subtype.val ⁻¹' K j)ᶜ := by
      ext ⟨x, hx⟩
      simp only [mem_preimage, mem_compl_iff, mem_iUnion, mem_singleton_iff, exists_prop, not_exists,
        not_and]
      refine ⟨fun hxk j hj hxj => disjoint_left.1 (hdisj hj) hxj hxk, fun h => ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov.ge hx)
      by_contra hxk
      exact h j (fun hjk => hxk (hjk ▸ hj)) hj
    rw [this]
    exact ((toFinite _).isClosed_biUnion fun j _ =>
      (hK j).preimage continuous_subtype_val).isOpen_compl
  choose z hz using hne
  let side : κ → Set M := fun k =>
    connectedComponentIn (K k)ᶜ (D.collar (⟨z k, hKS k (hz k)⟩, 1))
  have hside : ∀ k (s : D.surface), (s : M) ∈ K k →
      D.collar (s, 1) ∈ side k ∧ D.collar (s, -1) ∉ side k := by
    intro k s hs
    let K' : Set D.surface := Subtype.val ⁻¹' K k
    have hK'c : IsPreconnected K' :=
      (Topology.IsInducing.subtypeVal.isPreconnected_image).1 <| by
        rw [Subtype.image_preimage_coe, inter_eq_right.2 (hKS k)]
        exact (hKc k).isConnected.isPreconnected
    have h1 : D.collar (s, 1) ∈ side k :=
      ((hK'c.prod isPreconnected_singleton).image _ D.isOpenEmbedding.continuous.continuousOn)
        |>.subset_connectedComponentIn
          ⟨(⟨z k, hKS k (hz k)⟩, 1), ⟨hz k, rfl⟩, rfl⟩
          (by
            rintro _ ⟨⟨s', t⟩, ⟨-, ht⟩, rfl⟩
            exact D.collar_notMem_of_subset (hKS k) s' (Or.inr (ht.trans_ne one_ne_zero)))
          ⟨(s, 1), ⟨hs, rfl⟩, rfl⟩
    refine ⟨h1, ?_⟩
    show D.collar (s, -1) ∉ connectedComponentIn (K k)ᶜ (D.collar (⟨z k, hKS k (hz k)⟩, 1))
    rw [connectedComponentIn_eq h1]
    exact ((D.isPreconnected_compl_or_sides (hK k) (hKS k) (hKo k)
      (hKc k).isConnected.isPreconnected s hs).resolve_left (hsep k))
  have hsame : ∀ k (s : D.surface), (s : M) ∉ K k →
      (D.collar (s, 1) ∈ side k ↔ D.collar (s, -1) ∈ side k) := by
    intro k s hs
    have hseg := (isPreconnected_singleton.prod isPreconnected_univ).image _
      (D.isOpenEmbedding.continuous.continuousOn (s := ({s} : Set D.surface) ×ˢ (univ : Set ℝ)))
    have hsub : D.collar '' ({s} ×ˢ univ) ⊆ (K k)ᶜ := by
      rintro _ ⟨⟨s', t⟩, ⟨hs', -⟩, rfl⟩
      obtain rfl : s' = s := hs'
      exact D.collar_notMem_of_subset (hKS k) _ (Or.inl hs)
    have key : ∀ {a b : ℝ}, D.collar (s, a) ∈ side k → D.collar (s, b) ∈ side k := fun {a b} h => by
      show _ ∈ connectedComponentIn (K k)ᶜ (D.collar (⟨z k, hKS k (hz k)⟩, 1))
      rw [connectedComponentIn_eq h]
      exact hseg.subset_connectedComponentIn ⟨(s, a), ⟨rfl, trivial⟩, rfl⟩ hsub
        ⟨(s, b), ⟨rfl, trivial⟩, rfl⟩
    exact ⟨key, key⟩
  have hlsmul : ∀ g (v : Piece x₀ D.surfaceᶜ),
      Piece.lift L (g • v) = (χ g).toAdd + Piece.lift L v := fun g v => by
    obtain ⟨x, hx, p, rfl⟩ := v.exists_of
    rw [Piece.smul_of, Piece.lift_of, Piece.lift_of, L.map_loop, inv_inv]
  -- the jump at a piece is the same over all its points
  let jump : Piece x₀ D.surface → ℤ := fun e =>
    Piece.lift L (D.plus e) - Piece.lift L (D.minus e)
  have hjump : ∀ k, ∃ d, ∀ x (hx : x ∈ D.surface) p, x ∈ K k → jump (Piece.of hx p) = d := by
    intro k
    obtain ⟨q⟩ := PathConnectedSpace.joined x₀ (z k)
    refine ⟨jump (Piece.of (hKS k (hz k)) (.mk q)), fun x hx p hxK => ?_⟩
    obtain ⟨η, hη⟩ := (hKc k).joinedIn x hxK (z k) (hz k)
    rw [← Piece.of_trans hx (hKS k (hz k)) p η fun t => hKS k (hη t)]
    obtain ⟨g, hg⟩ : ∃ g : FundamentalGroup M x₀, g • Piece.of (hKS k (hz k)) (.mk q) =
        Piece.of (hKS k (hz k)) (p.trans (.mk η)) :=
      ⟨(FundamentalGroup.fromPath ((p.trans (.mk η)).trans (Path.Homotopic.Quotient.mk q).symm))⁻¹, by
        rw [Piece.smul_of, inv_inv]
        exact congrArg (Piece.of _) (by simp)⟩
    rw [← hg]
    simp only [jump, D.minus_smul, D.plus_smul, hlsmul, add_sub_add_left_eq_sub]
  choose d hd using hjump
  let ind : κ → M → ℤ := fun k x => if x ∈ side k then 1 else 0
  let L' : Labelling (fun g n => (χ g).toAdd + n) D.surfaceᶜ :=
    { toFun := fun x hx p => L.toFun x hx p - ∑ k, d k * ind k x
      map_loop := fun x hx g p => by
        rw [L.map_loop]
        exact add_sub_assoc _ _ _
      map_path := fun x y hx hy p η hη => by
        rw [L.map_path x y hx hy p η hη]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        have hsub : range η ⊆ (K k)ᶜ := range_subset_iff.2 fun t h => hη t (hKS k h)
        have hiff : y ∈ side k ↔ x ∈ side k := by
          have key : ∀ {a b}, a ∈ range η → b ∈ range η → a ∈ side k → b ∈ side k :=
            fun {a b} ha hb h => by
              show b ∈ connectedComponentIn (K k)ᶜ (D.collar (⟨z k, hKS k (hz k)⟩, 1))
              rw [connectedComponentIn_eq h]
              exact (isPreconnected_range η.continuous).subset_connectedComponentIn ha hsub hb
          exact ⟨key ⟨1, η.target⟩ ⟨0, η.source⟩, key ⟨0, η.source⟩ ⟨1, η.target⟩⟩
        simp only [ind, hiff] }
  refine hχ (D.character_eq_one_of_lift hloc (Piece.lift L') (fun g v => ?_) fun e => ?_)
  · obtain ⟨x, hx, p, rfl⟩ := v.exists_of
    rw [Piece.smul_of, Piece.lift_of, Piece.lift_of, L'.map_loop, inv_inv]
  · obtain ⟨x, hx, p, rfl⟩ := e.exists_of
    obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 (hcov.ge hx)
    have hkey : ∀ k, ind k (D.collar (⟨x, hx⟩, 1)) - ind k (D.collar (⟨x, hx⟩, -1)) =
        if k = k₀ then 1 else 0 := fun k => by
      split_ifs with hk
      · subst hk
        simp [ind, (hside k ⟨x, hx⟩ hk₀).1, (hside k ⟨x, hx⟩ hk₀).2]
      · have := hsame k ⟨x, hx⟩ fun h => disjoint_left.1 (hdisj hk) h hk₀
        simp [ind, this]
    have hsum : (∑ k, d k * ind k (D.collar (⟨x, hx⟩, 1))) -
        ∑ k, d k * ind k (D.collar (⟨x, hx⟩, -1)) = d k₀ := by
      rw [← Finset.sum_sub_distrib]
      simp only [← mul_sub, hkey, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    have hj := hd k₀ x hx p hk₀
    simp only [jump, D.side_of, Piece.lift_of] at hj
    simp only [minus, plus, D.side_of, Piece.lift_of, L']
    linarith

end Canon.TwoSidedCut

end
