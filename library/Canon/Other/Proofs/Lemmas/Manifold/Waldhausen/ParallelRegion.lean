import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.Fold
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.NoFixedVertex
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.SurfaceSubgroup
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PieceGroups
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Union

/-!
# The region between parallel surfaces

Let two connected π₁-injective surfaces of a closed 3-manifold without second homotopy miss each
other, and let a piece of each have the same stabiliser. In the tree of their union the path between
the two edges is fixed by the group of either, so somewhere on it an edge of the first meets an edge
of the second, and no other edge is at their vertex. The part over that vertex is a flat side with
both surfaces as frontier, and each carries the group of its closure.

Route: unlike the degree argument for a homotopy between the surfaces, only the tree and the
coverings of the regions are used.

## Main results

* `Canon.TwoSidedCut.exists_regionBetween`
-/

noncomputable section

open Set Function Topology MulAction
open scoped Topology.Homotopy
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon

/-- The union of two closed π₁-injective sets that do not meet is π₁-injective. -/
private theorem IsPi1Injective.union {M : Type*} [TopologicalSpace M] {A B : Set M}
    (hA : IsPi1Injective A) (hB : IsPi1Injective B) (hAc : IsClosed A) (hBc : IsClosed B)
    (hAB : Disjoint A B) : IsPi1Injective (A ∪ B) := fun x => by
  have key : ∀ {L : Set M}, IsPi1Injective L → L ⊆ A ∪ B →
      IsClopen (Subtype.val ⁻¹' L : Set ↥(A ∪ B)) → (x : M) ∈ L →
      Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(A ∪ B), M)) x) := fun {L} hL hLU hcl hx => by
    let L' : Set ↥(A ∪ B) := Subtype.val ⁻¹' L
    let ψ : C(L', L) := ⟨fun z => ⟨z.1.1, z.2⟩, by fun_prop⟩
    let ψ' : C(L, L') := ⟨fun z => ⟨⟨z.1, hLU z.2⟩, z.2⟩, by fun_prop⟩
    have hb := bijective_map_val_of_connectedComponent_subset (L := L') (x := x) hx
      (hcl.connectedComponent_subset hx)
    intro a b hab
    obtain ⟨a, rfl⟩ := hb.2 a
    obtain ⟨b, rfl⟩ := hb.2 b
    have hψ : Injective (FundamentalGroup.map ψ ⟨x, hx⟩) :=
      fundamentalGroup_map_injective_of_comp (g := ψ') (fundamentalGroup_map_id_injective _)
    have hc : ∀ c : FundamentalGroup L' ⟨x, hx⟩, FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(L, M)) _ (FundamentalGroup.map ψ ⟨x, hx⟩ c) =
        FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(A ∪ B), M)) x
          (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(L', ↥(A ∪ B)))
            ⟨x, hx⟩ c) := fun c => by
      induction c using Path.Homotopic.Quotient.ind with | mk l => rfl
    exact congrArg _ (hψ (hL _ ((hc a).trans (hab.trans (hc b).symm))))
  have hA' : (Subtype.val ⁻¹' A : Set ↥(A ∪ B)) = (Subtype.val ⁻¹' B)ᶜ := ext fun z =>
    ⟨fun h h' => hAB.ne_of_mem h h' rfl, fun h => z.2.resolve_right h⟩
  have hAo : IsClopen (Subtype.val ⁻¹' A : Set ↥(A ∪ B)) :=
    ⟨hAc.preimage continuous_subtype_val,
      hA' ▸ (hBc.preimage continuous_subtype_val).isOpen_compl⟩
  by_cases hx : (x : M) ∈ A
  · exact key hA subset_union_left hAo hx
  · refine key hB subset_union_right ?_ (x.2.resolve_left hx)
    rw [← compl_compl (Subtype.val ⁻¹' B : Set ↥(A ∪ B)), ← hA']
    exact hAo.compl

/-- A surface in a set of two is one in the union. -/
private theorem manifoldInterior_eq_univ_of_union {M : Type*} [TopologicalSpace M] {A B U : Set M}
    (hA : manifoldInterior 2 A = univ) (hB : manifoldInterior 2 B = univ) (hAc : IsClosed A)
    (hBc : IsClosed B) (hAB : Disjoint A B) (hU : U = A ∪ B) :
    manifoldInterior 2 U = univ := by
  subst hU
  refine eq_univ_of_forall fun x => ?_
  have key : ∀ {L L' : Set M}, manifoldInterior 2 L = univ → ∀ (hL : L ⊆ A ∪ B), IsClosed L' →
      Disjoint L L' → A ∪ B ⊆ L ∪ L' → (x : M) ∈ L → x ∈ manifoldInterior 2 ↥(A ∪ B) :=
    fun {L L'} hi hL hc hd hsub hx => by
      have : Nonempty L := ⟨⟨x, hx⟩⟩
      have hj : IsOpenEmbedding (inclusion hL) := ⟨IsEmbedding.inclusion hL, by
        rw [range_inclusion]
        convert (hc.preimage continuous_subtype_val).isOpen_compl using 1
        exact ext fun z => ⟨fun h h' => hd.ne_of_mem h h' rfl,
          fun h => (hsub z.2).resolve_right h⟩⟩
      have h := (OpenPartialHomeomorph.mem_manifoldInterior_iff
        (hj.toOpenPartialHomeomorph (inclusion hL)) (mem_univ (⟨x, hx⟩ : L))).1
          (hi ▸ mem_univ _)
      exact h
  by_cases hx : (x : M) ∈ A
  · exact key hA subset_union_left hBc hAB subset_rfl hx
  · exact key hB subset_union_right hAc hAB.symm (union_comm A B).subset (x.2.resolve_left hx)

namespace TwoSidedCut

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M]

/-- Two surfaces that miss each other and have pieces with one stabiliser are the frontier of a
flat side whose closure has the group of either. -/
theorem exists_regionBetween [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (hπ₂ : ∀ x : M, Subsingleton (π_ 2 M x)) (C D : TwoSidedCut M)
    (hCD : Disjoint C.surface D.surface) [ConnectedSpace C.surface] [ConnectedSpace D.surface]
    (hC : manifoldInterior 2 C.surface = univ) (hD : manifoldInterior 2 D.surface = univ)
    (hCi : IsPi1Injective C.surface) (hDi : IsPi1Injective D.surface)
    (hCinf : ∀ s : C.surface, Infinite (FundamentalGroup C.surface s))
    (hDinf : ∀ s : D.surface, Infinite (FundamentalGroup D.surface s))
    {x₀ : M} {e : Piece x₀ C.surface} {e' : Piece x₀ D.surface}
    (he : stabilizer (FundamentalGroup M x₀) e = stabilizer (FundamentalGroup M x₀) e') :
    ∃ U : Set M, IsFlatSide U ∧ frontier U = C.surface ∪ D.surface ∧
      IsPathConnected (closure U) ∧ IsPi1Injective (closure U) ∧
      (∀ (h : C.surface ⊆ closure U) s, Bijective (FundamentalGroup.map
        (⟨inclusion h, continuous_inclusion h⟩ : C(C.surface, closure U)) s)) ∧
      ∀ (h : D.surface ⊆ closure U) s, Bijective (FundamentalGroup.map
        (⟨inclusion h, continuous_inclusion h⟩ : C(D.surface, closure U)) s) := by
  classical
  have hM : manifoldInterior 3 M = univ := manifoldInterior_eq_univ_of_chartedSpace
  have hMm : IsTopologicalManifoldWithBoundary 3 M :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hM
  have := hMm.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hC).locallyPathConnectedSpace
  have := (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hD).locallyPathConnectedSpace
  have : PathConnectedSpace C.surface := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace D.surface := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a) := fun x =>
    letI := hMm.atlas
    exists_nhds_loops_nullhomotopic_of_model (modelWithCornersEuclideanHalfSpace 3) x
  -- the tree of the union
  obtain ⟨X, hX⟩ := C.exists_union D hCD
  have hCX : C.surface ⊆ X.surface := hX.symm ▸ subset_union_left
  have hDX : D.surface ⊆ X.surface := hX.symm ▸ subset_union_right
  have hXsub : X.surface ⊆ C.surface ∪ D.surface := hX.subset
  have hCc := C.isCompact.isClosed
  have hDc := D.isCompact.isClosed
  have hXi : IsPi1Injective X.surface := hX.symm ▸ hCi.union hDi hCc hDc hCD
  have hXs : manifoldInterior 2 X.surface = univ :=
    manifoldInterior_eq_univ_of_union hC hD hCc hDc hCD hX
  set iC := Piece.ofSubset (x₀ := x₀) hCX
  set iD := Piece.ofSubset (x₀ := x₀) hDX
  have hiC : Injective iC := Piece.ofSubset_injective hCc hDc hCD hCX hXsub
  have hiD : Injective iD := Piece.ofSubset_injective hDc hCc hCD.symm hDX
    (hXsub.trans (union_comm _ _).subset)
  have hCDne : ∀ v w, iC v ≠ iD w :=
    Piece.ofSubset_left_ne_right hCc hDc hCD hCX hDX hXsub
  have hiCs : ∀ (g : FundamentalGroup M x₀) v, iC (g • v) = g • iC v := Piece.ofSubset_smul hCX
  have hiDs : ∀ (g : FundamentalGroup M x₀) w, iD (g • w) = g • iD w := Piece.ofSubset_smul hDX
  have hkind : ∀ c : Piece x₀ X.surface, (∃ v, iC v = c) ∨ ∃ w, iD w = c := fun c => by
    obtain ⟨x, hx, p, rfl⟩ := c.exists_of
    exact (hXsub hx).imp (fun h => ⟨Piece.of h p, rfl⟩) fun h => ⟨Piece.of h p, rfl⟩
  have hstC : ∀ v, stabilizer (FundamentalGroup M x₀) (iC v) = stabilizer _ v := fun v =>
    Subgroup.ext fun g => ⟨fun (h : g • iC v = iC v) => hiC (by rwa [hiCs]),
      fun (h : g • v = v) => show g • iC v = iC v by rw [← hiCs, h]⟩
  have hstD : ∀ w, stabilizer (FundamentalGroup M x₀) (iD w) = stabilizer _ w := fun w =>
    Subgroup.ext fun g => ⟨fun (h : g • iD w = iD w) => hiD (by rwa [hiDs]),
      fun (h : g • w = w) => show g • iD w = iD w by rw [← hiDs, h]⟩
  obtain ⟨s⟩ := (inferInstance : Nonempty C.surface)
  obtain ⟨t⟩ := (inferInstance : Nonempty D.surface)
  have hCiso : ∀ v, Nonempty (stabilizer (FundamentalGroup M x₀) (iC v) ≃*
      FundamentalGroup C.surface s) := fun v => hstC v ▸ C.nonempty_mulEquiv_stabilizer hCi v s
  have hDiso : ∀ w, Nonempty (stabilizer (FundamentalGroup M x₀) (iD w) ≃*
      FundamentalGroup D.surface t) := fun w => hstD w ▸ D.nonempty_mulEquiv_stabilizer hDi w t
  have hinf : ∀ c : Piece x₀ X.surface, Infinite (stabilizer (FundamentalGroup M x₀) c) :=
    fun c => by
    rcases hkind c with ⟨v, rfl⟩ | ⟨w, rfl⟩
    · obtain ⟨φ⟩ := hCiso v
      have := hCinf s
      exact Infinite.of_injective _ φ.symm.injective
    · obtain ⟨φ⟩ := hDiso w
      have := hDinf t
      exact Infinite.of_injective _ φ.symm.injective
  -- the path between the edges is fixed by their common stabiliser
  set H := stabilizer (FundamentalGroup M x₀) e
  let fixedV : Piece x₀ X.surfaceᶜ → Prop := fun u => ∀ g ∈ H, g • u = u
  have hfixEnds : ∀ c : Piece x₀ X.surface, (∀ g ∈ H, g • c = c) →
      fixedV (X.minus c) ∧ fixedV (X.plus c) := fun c hc =>
    ⟨fun g hg => by rw [← X.minus_smul, hc g hg], fun g hg => by rw [← X.plus_smul, hc g hg]⟩
  have hcross : ∀ {u w} (p : (X.graph x₀).Walk u w), (∀ z ∈ p.support, fixedV z) →
      (∃ v, (∀ g ∈ H, g • iC v = iC v) ∧ (X.minus (iC v) = u ∨ X.plus (iC v) = u)) →
      (∃ v', (∀ g ∈ H, g • iD v' = iD v') ∧ (X.minus (iD v') = w ∨ X.plus (iD v') = w)) →
      ∃ z v v', (∀ g ∈ H, g • iC v = iC v) ∧ (∀ g ∈ H, g • iD v' = iD v') ∧
        (X.minus (iC v) = z ∨ X.plus (iC v) = z) ∧
        (X.minus (iD v') = z ∨ X.plus (iD v') = z) := by
    intro u w p
    induction p with
    | @nil z =>
      rintro - ⟨v, hv, hvu⟩ ⟨v', hv', hvw⟩
      exact ⟨z, v, v', hv, hv', hvu, hvw⟩
    | @cons a b c hab q ih =>
      rintro hfix ⟨v, hv, hva⟩ hlast
      have ha : fixedV a := hfix _ (by simp)
      have hb : fixedV b := hfix _ (by simp)
      obtain ⟨f, hfa, hfb⟩ : ∃ f, (X.minus f = a ∨ X.plus f = a) ∧
          (X.minus f = b ∨ X.plus f = b) := by
        rcases (X.graph_adj_iff hloc).1 hab with ⟨f, h1, h2⟩ | ⟨f, h1, h2⟩
        exacts [⟨f, .inl h1, .inr h2⟩, ⟨f, .inr h2, .inl h1⟩]
      have hf : ∀ g ∈ H, g • f = f := fun g hg => by
        refine X.ends_injective hloc ?_ ?_
        · rw [X.minus_smul]
          rcases hfa with h | h
          · rw [h, ha g hg]
          · rw [hfb.resolve_right fun h' => hab.ne (h.symm.trans h'), hb g hg]
        · rw [X.plus_smul]
          rcases hfa with h | h
          · rw [hfb.resolve_left fun h' => hab.ne (h.symm.trans h'), hb g hg]
          · rw [h, ha g hg]
      rcases hkind f with ⟨v₁, rfl⟩ | ⟨w₁, rfl⟩
      · exact ih (fun z hz => hfix z (by simp [hz])) ⟨v₁, hf, hfb⟩ hlast
      · exact ⟨a, v, w₁, hv, hf, hva, hfa⟩
  have heC : ∀ g ∈ H, g • iC e = iC e := fun g hg => by
    have hg' : g • e = e := hg
    rw [← hiCs, hg']
  have heD : ∀ g ∈ H, g • iD e' = iD e' := fun g hg => by
    have hg' : g • e' = e' := he.le hg
    rw [← hiDs, hg']
  obtain ⟨v, va, vb, hva, hvb, ha, hb⟩ : ∃ z v v', (∀ g ∈ H, g • iC v = iC v) ∧
      (∀ g ∈ H, g • iD v' = iD v') ∧ (X.minus (iC v) = z ∨ X.plus (iC v) = z) ∧
      (X.minus (iD v') = z ∨ X.plus (iD v') = z) := by
    have hT := X.isTree_graph (x₀ := x₀) hloc
    obtain ⟨p, hp⟩ := (hT.1.preconnected (X.minus (iC e)) (X.minus (iD e'))).exists_isPath
    refine hcross p (fun z hz g hg => ?_) ⟨e, heC, .inl rfl⟩ ⟨e', heD, .inl rfl⟩
    let φ : X.graph x₀ →g X.graph x₀ := ⟨(g • ·), fun h => X.preservesAdj g h⟩
    have h0 : φ (X.minus (iC e)) = X.minus (iC e) := (hfixEnds _ heC).1 g hg
    have h1 : φ (X.minus (iD e')) = X.minus (iD e') := (hfixEnds _ heD).1 g hg
    have hq : ((p.map φ).copy h0 h1).IsPath := (SimpleGraph.Walk.isPath_copy _ _ _).2
      (hp.map (MulAction.injective g))
    have heq : (p.map φ).copy h0 h1 = p :=
      congrArg Subtype.val ((hT.isAcyclic.subsingleton_path _ _).elim ⟨_, hq⟩ ⟨p, hp⟩)
    obtain ⟨n, rfl, hn⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hz
    conv_rhs => rw [← heq, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map]
    rfl
  set a := iC va
  set b := iD vb
  have hab : a ≠ b := hCDne va vb
  have hHa : H ≤ stabilizer _ a := fun g hg => hva g hg
  have hHb : H ≤ stabilizer _ b := fun g hg => hvb g hg
  -- the stabilisers there are commensurable, so there are no other edges
  have hfin : (stabilizer (FundamentalGroup M x₀) a ⊓ stabilizer _ b).relIndex
      (stabilizer (FundamentalGroup M x₀) b) ≠ 0 := by
    obtain ⟨ψ⟩ := C.nonempty_mulEquiv_stabilizer hCi e s
    obtain ⟨ι⟩ := hDiso vb
    let φ : FundamentalGroup C.surface s →* stabilizer (FundamentalGroup M x₀) b :=
      (Subgroup.inclusion hHb).comp ψ.symm.toMonoidHom
    have hφ : Injective φ := (Subgroup.inclusion_injective hHb).comp ψ.symm.injective
    have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
    have : CompactSpace D.surface := isCompact_iff_compactSpace.1 D.isCompact
    have := hCinf s
    have hcl := finiteIndex_range_of_isClosedTopologicalManifold_two
      (A := C.surface) (B := D.surface) (b := t)
      ⟨inferInstance, inferInstance, inferInstance, hC⟩
      ⟨inferInstance, inferInstance, inferInstance, hD⟩
      (ι.toMonoidHom.comp φ) (ι.injective.comp hφ)
    have hindex : φ.range.index ≠ 0 := by
      have h := hcl.index_ne_zero
      rwa [MonoidHom.range_comp,
        Subgroup.index_map_of_bijective (f := ι.toMonoidHom) ι.bijective] at h
    have hsub : H.subgroupOf (stabilizer (FundamentalGroup M x₀) b) = φ.range := by
      ext k
      exact ⟨fun hk => ⟨ψ ⟨k, hk⟩, Subtype.ext (by simp [φ])⟩,
        fun ⟨l, hl⟩ => hl ▸ (ψ.symm l).2⟩
    exact fun h0 => hindex (hsub ▸ Subgroup.relIndex_eq_zero_of_le_left (le_inf hHa hHb) h0)
  have honly := fun c hc => X.eq_or_eq_of_relIndex_ne_zero hM hπ₂ hXs hXi ha hb hab
    (fun c _ => hinf c) hfin c hc
  -- the stabiliser of the vertex is that of either edge
  have hstv : ∀ g : FundamentalGroup M x₀, g • v = v → g • a = a ∧ g • b = b := fun g hg => by
    have hat : ∀ {c}, (X.minus c = v ∨ X.plus c = v) →
        X.minus (g • c) = v ∨ X.plus (g • c) = v := fun hc => hc.imp
      (fun h => by rw [X.minus_smul, h, hg]) fun h => by rw [X.plus_smul, h, hg]
    refine ⟨(honly _ (hat ha)).resolve_right fun h => ?_,
      (honly _ (hat hb)).resolve_left fun h => ?_⟩
    · exact hCDne (g • va) vb ((hiCs g va).trans h)
    · exact hCDne va (g • vb) (h.symm.trans (hiDs g vb).symm)
  -- the sides
  have hsgn : ∀ {c}, (X.minus c = v ∨ X.plus c = v) →
      ∃ r : ℝ, ∃ hr : r ≠ 0, X.side hr c = v ∧ X.side (neg_ne_zero.2 hr) c ≠ v := fun {c} hc => by
    rcases hc with h | h
    · refine ⟨-1, neg_ne_zero.2 one_ne_zero, h, fun h' => ?_⟩
      simp only [neg_neg] at h'
      exact X.minus_ne_plus_self hloc c (h.trans h'.symm)
    · exact ⟨1, one_ne_zero, h, fun h' => X.minus_ne_plus_self hloc c (h'.trans h.symm)⟩
  obtain ⟨ra, hra, hrav, hrav'⟩ := hsgn ha
  obtain ⟨rb, hrb, hrbv, hrbv'⟩ := hsgn hb
  let σ : X.surface → ℝ := fun x => if (x : M) ∈ C.surface then ra else rb
  have hσ : ∀ x, σ x ≠ 0 := fun x => by
    simp only [σ]; split_ifs <;> assumption
  have hσc : IsLocallyConstant σ := by
    have hcl : IsClopen (Subtype.val ⁻¹' C.surface : Set X.surface) := by
      refine ⟨hCc.preimage continuous_subtype_val, ?_⟩
      convert (hDc.preimage (continuous_subtype_val : Continuous
        (Subtype.val : X.surface → M))).isOpen_compl using 1
      exact ext fun z => ⟨fun h h' => hCD.ne_of_mem h h' rfl, fun h => (hXsub z.2).resolve_right h⟩
    refine (IsLocallyConstant.iff_exists_open σ).2 fun x => ?_
    by_cases hx : (x : M) ∈ C.surface
    · refine ⟨_, hcl.isOpen, hx, fun y hy => ?_⟩
      have hy' : (y : M) ∈ C.surface := hy
      simp only [σ, if_pos hx, if_pos hy']
    · refine ⟨_, hcl.compl.isOpen, hx, fun y hy => ?_⟩
      have hy' : (y : M) ∉ C.surface := hy
      simp only [σ, if_neg hx, if_neg hy']
  set O := orbit (FundamentalGroup M x₀) v
  have hO : ∀ (g : FundamentalGroup M x₀), ∀ w ∈ O, g • w ∈ O := fun g w hw =>
    mem_orbit_of_mem_orbit g hw
  -- every edge is a translate of one of the two
  have horb : ∀ (x : X.surface) (p : Quotient x₀ (x : M)), ∃ g : FundamentalGroup M x₀,
      (σ x = ra ∧ Piece.of x.2 p = g • a) ∨ (σ x = rb ∧ Piece.of x.2 p = g • b) := fun x p => by
    by_cases hx : (x : M) ∈ C.surface
    · obtain ⟨g, hg⟩ := C.exists_smul_eq_of_connected va (Piece.of hx p)
      refine ⟨g, .inl ⟨if_pos hx, ?_⟩⟩
      rw [← hiCs, hg]
      rfl
    · have hx' := (hXsub x.2).resolve_left hx
      obtain ⟨g, hg⟩ := D.exists_smul_eq_of_connected vb (Piece.of hx' p)
      refine ⟨g, .inr ⟨if_neg hx, ?_⟩⟩
      rw [← hiDs, hg]
      rfl
  have hside : ∀ {r r' : ℝ} (h : r ≠ 0) (h' : r' ≠ 0) (c : Piece x₀ X.surface), r = r' →
      X.side h c = X.side h' c := by
    rintro r _ h h' c rfl; rfl
  have hin : ∀ (x : X.surface) (p : Quotient x₀ (x : M)), X.side (hσ x) (Piece.of x.2 p) ∈ O :=
    fun x p => by
    obtain ⟨g, ⟨hr, h⟩ | ⟨hr, h⟩⟩ := horb x p
    · exact ⟨g, by rw [h, hside (hσ x) hra _ hr, X.smul_side, hrav]⟩
    · exact ⟨g, by rw [h, hside (hσ x) hrb _ hr, X.smul_side, hrbv]⟩
  have hout : ∀ (x : X.surface) (p : Quotient x₀ (x : M)),
      X.side (neg_ne_zero.2 (hσ x)) (Piece.of x.2 p) ∉ O := fun x p => by
    rintro ⟨k, hk⟩
    change k • v = _ at hk
    have hkey : ∀ {r : ℝ} (hr : r ≠ 0) {c d : Piece x₀ X.surface}, (c = a ∨ c = b) →
        (d = a ∨ d = b) → c ≠ d → X.side hr c = v → X.side (neg_ne_zero.2 hr) c ≠ v →
        (∀ g : FundamentalGroup M x₀, g • c ≠ d) → ∀ g : FundamentalGroup M x₀,
          k • v ≠ X.side (neg_ne_zero.2 hr) (g • c) := by
      intro r hr c d hc hd hcd hcv hcv' hne g h
      set f := k⁻¹ • g • c
      have hf : X.side (neg_ne_zero.2 hr) f = v := by
        rw [X.smul_side, ← h, inv_smul_smul]
      have hfv : X.minus f = v ∨ X.plus f = v := by
        have hends : X.side (neg_ne_zero.2 hr) f = X.minus f ∨
            X.side (neg_ne_zero.2 hr) f = X.plus f := by
          obtain ⟨y, hy, q, hq⟩ := f.exists_of
          rw [← hq]
          rcases (neg_ne_zero.2 hr).lt_or_gt with hlt | hgt
          · left
            rw [X.side_of_out _ (neg_ne_zero.2 hr) (mul_self_pos.2 (neg_ne_zero.2 hr)) ⟨y, hy⟩ q,
              minus, X.side_of_out _ (neg_ne_zero.2 hr) (by nlinarith) ⟨y, hy⟩ q]
          · right
            rw [X.side_of_out _ (neg_ne_zero.2 hr) (mul_self_pos.2 (neg_ne_zero.2 hr)) ⟨y, hy⟩ q,
              plus, X.side_of_out _ (neg_ne_zero.2 hr) (by linarith) ⟨y, hy⟩ q]
        exact hends.imp (fun h => h.symm.trans hf) fun h => h.symm.trans hf
      have hfd : f ≠ d := fun h => hne (k⁻¹ * g) (by rw [mul_smul]; exact h)
      have hfc : f = c := by
        rcases honly f hfv with h | h <;> rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
        all_goals first
          | exact h
          | exact absurd rfl hcd
          | exact absurd h hfd
      exact hcv' (hfc ▸ hf)
    obtain ⟨g, ⟨hr, h⟩ | ⟨hr, h⟩⟩ := horb x p
    · rw [h, hside _ (neg_ne_zero.2 hra) _ (congrArg Neg.neg hr)] at hk
      refine hkey hra (.inl rfl) (.inr rfl) hab hrav hrav' (fun g h' => ?_) g hk
      exact hCDne (g • va) vb ((hiCs g va).trans h')
    · rw [h, hside _ (neg_ne_zero.2 hrb) _ (congrArg Neg.neg hr)] at hk
      refine hkey hrb (.inr rfl) (.inl rfl) hab.symm hrbv hrbv' (fun g h' => ?_) g hk
      exact hCDne va (g • vb) (h'.symm.trans (hiDs g vb).symm)
  -- the part over the vertex
  have hK := X.isPi1Injective_compl hMm hXi
  obtain ⟨hflat, hcl, hfr⟩ := X.isFlatSide_closedPart_sdiff hO hσ hin hout hXs hσc
  have hKi := X.isPi1Injective_closedPart hO hσ hin hout hM hXs hσc hK
  -- loops come from the surfaces
  have hloops : ∀ (z : M) (hzX : z ∈ X.surface) (l : Path z z), (∀ w, l w ∈ X.closedPart O) →
      ∃ η : Path z z, (∀ w, η w ∈ X.surface) ∧ qmk l = qmk η := fun z hzX l hl => by
    obtain ⟨q₀⟩ := PathConnectedSpace.joined x₀ z
    set g : FundamentalGroup M x₀ :=
      (FundamentalGroup.fromPath (((qmk q₀).trans (qmk l)).trans (qmk q₀).symm))⁻¹
    have h := X.partVertex_trans hO hσ hin hout hσc (.inl hzX) (.inl hzX) (qmk q₀) l hl
    have hgp : Piece.of hzX ((qmk q₀).trans (qmk l)) = g • Piece.of hzX (qmk q₀) := by
      rw [Piece.smul_of]
      refine congrArg (Piece.of hzX) ?_
      simp only [g, inv_inv]
      show (qmk q₀).trans (qmk l) =
        (((qmk q₀).trans (qmk l)).trans (qmk q₀).symm).trans (qmk q₀)
      rw [Path.Homotopic.Quotient.trans_assoc _ (qmk q₀).symm, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    have hfix : g • Piece.of hzX (qmk q₀) = Piece.of hzX (qmk q₀) := by
      rw [X.partVertex_of_mem hσ hzX, X.partVertex_of_mem hσ hzX, hgp, X.smul_side] at h
      obtain ⟨k, ⟨hr, hk⟩ | ⟨hr, hk⟩⟩ := horb ⟨z, hzX⟩ (qmk q₀)
      · rw [hk, hside _ hra _ hr, X.smul_side, hrav, smul_smul] at h
        have := (hstv (k⁻¹ * g * k) (by rw [mul_assoc, mul_smul, h, inv_smul_smul])).1
        rw [mul_assoc, mul_smul, inv_smul_eq_iff, mul_smul] at this
        rw [hk]; exact this
      · rw [hk, hside _ hrb _ hr, X.smul_side, hrbv, smul_smul] at h
        have := (hstv (k⁻¹ * g * k) (by rw [mul_assoc, mul_smul, h, inv_smul_smul])).2
        rw [mul_assoc, mul_smul, inv_smul_eq_iff, mul_smul] at this
        rw [hk]; exact this
    obtain ⟨η, hη, hh⟩ := Piece.of_eq_of_iff.1 (hgp.trans hfix).symm
    refine ⟨η, hη, ?_⟩
    have h2 := congrArg (Path.Homotopic.Quotient.trans (qmk q₀).symm) hh
    simpa [← Path.Homotopic.Quotient.trans_assoc] using h2
  have hbij : ∀ {L L' : Set M}, IsPi1Injective L → IsClosed L → IsClosed L' → Disjoint L L' →
      X.surface ⊆ L ∪ L' → L ⊆ X.surface → ∀ (h : L ⊆ X.closedPart O) (z : L),
      Bijective (FundamentalGroup.map
        (⟨inclusion h, continuous_inclusion h⟩ : C(L, X.closedPart O)) z) :=
    fun {L L'} hLi hLc hL'c hd hsub hLX h z => by
      refine ⟨fundamentalGroup_map_injective_of_comp
        (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(X.closedPart O, M))) (hLi z), fun γ => ?_⟩
      obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
      obtain ⟨η, hη, hl⟩ := hloops z (hLX z.2) (l.map continuous_subtype_val) fun w => (l w).2
      have hηS : ∀ w, η w ∈ L :=
        Piece.forall_mem_left hLc hL'c hd η (fun w => hsub (hη w)) z.2
      refine ⟨FundamentalGroup.fromPath (qmk
        ⟨⟨fun w => ⟨η w, hηS w⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
          Subtype.ext η.target⟩), hKi _ ?_⟩
      exact congrArg FundamentalGroup.fromPath hl.symm
  refine ⟨X.closedPart O \ X.surface, hflat, hfr.trans hX, ?_⟩
  rw [hcl]
  exact ⟨X.isPathConnected_closedPart hO (mem_orbit_self v) subset_rfl fun x => ⟨σ x, hσ x,
    fun u hu => (X.collar_mem_closedPart_iff hO hσ hin hout x _).2
        (by nlinarith [mul_nonneg hu.1 (mul_self_nonneg (σ x))])⟩,
    hKi, hbij hCi hCc hDc hCD hXsub hCX,
    hbij hDi hDc hCc hCD.symm (hXsub.trans (union_comm _ _).subset) hDX⟩

end TwoSidedCut

end Canon

end
