import Canon.Other.Proofs.Lemmas.GroupTheory.TreeFold
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.Fold
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.SurfaceSubgroup
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SphereClassification
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.DeleteRegion
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.OfAction
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic

/-!
# A surface whose tree is the tree of the action

Let the fundamental group of a closed irreducible 3-manifold with trivial second homotopy group
act on a tree with one orbit of edges, without fixed vertex, and with the group of one closed
surface as the stabiliser of every edge. A labelled surface of least measure, with an equivariant
map of regions to vertices of least total length, has no fold: two walls at a region with one step
of their geodesics have commensurable stabilisers, so there is no other wall and the step can be
taken away. So the map of trees is injective and the surface is connected.

## Main results

* `Canon.exists_surface_of_action_edgeStabilizer`
* `Canon.TwoSidedCut.exists_labellings_of_injective`
-/

noncomputable section

open Set Metric Topology MulAction
open scoped Manifold ContDiff Topology.Homotopy
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon

/-- Labellings with sides keep them after a map of the labels that commutes with loops. -/
theorem Labelling.HasSides.mapLabel {X : Type*} [TopologicalSpace X] {x₀ : X} {V V' : Type*}
    {act : FundamentalGroup X x₀ → V → V} {actE : FundamentalGroup X x₀ → V × V → V × V}
    {act' : FundamentalGroup X x₀ → V' → V'} {actE' : FundamentalGroup X x₀ → V' × V' → V' × V'}
    {S : Set X} {Lc : Labelling act Sᶜ} {Ls : Labelling actE S} (h : Lc.HasSides Ls) (f : V → V')
    (hf : ∀ g v, f (act g v) = act' g (f v))
    (hf₂ : ∀ g e, Prod.map f f (actE g e) = actE' g (Prod.map f f e)) :
    (Lc.mapLabel f hf).HasSides (Ls.mapLabel (Prod.map f f) hf₂) := fun x hx => by
  obtain ⟨O, hO, hxO, hOc, hhom, hj, A, B, hcov, ⟨hA, hAO, hxA, hAl⟩, hB, hBO, hxB, hBl⟩ := h x hx
  exact ⟨O, hO, hxO, hOc, hhom, hj, A, B, hcov,
    ⟨hA, hAO, hxA, fun y hy hy' η hη q => congrArg f (hAl y hy hy' η hη q)⟩,
    hB, hBO, hxB, fun y hy hy' η hη q => congrArg f (hBl y hy hy' η hη q)⟩

variable {M : Type} [TopologicalSpace M]

/-- The stabiliser of a piece is the image of the fundamental group of the component it lies
over, which injects when the set is π₁-injective. -/
theorem Piece.exists_injective_hom_stabilizer {x₀ : M} {S : Set M} (hinj : IsPi1Injective S)
    {x : M} (hx : x ∈ S) (γ : Path x₀ x) :
    ∃ φ : FundamentalGroup (connectedComponentIn S x) ⟨x, mem_connectedComponentIn hx⟩ →*
        FundamentalGroup M x₀, Function.Injective φ ∧
      φ.range = stabilizer (FundamentalGroup M x₀) (Piece.of hx (qmk γ)) := by
  refine ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom.comp
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(connectedComponentIn S x, M)) ⟨x, mem_connectedComponentIn hx⟩),
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.injective.comp
      (hinj.connectedComponentIn x _), ?_⟩
  ext g
  rw [mem_stabilizer_iff, Piece.smul_mk_eq_iff]
  constructor
  · rintro ⟨l, rfl⟩
    induction l using Path.Homotopic.Quotient.ind with
    | _ η => exact ⟨qmk (η.map (continuous_inclusion (connectedComponentIn_subset S x))), rfl⟩
  · rintro ⟨l, rfl⟩
    induction l using Path.Homotopic.Quotient.ind with
    | _ η =>
      have hη : ∀ t, (η t : M) ∈ connectedComponentIn S x := fun t =>
        (isPreconnected_range
          (continuous_subtype_val.comp η.continuous)).subset_connectedComponentIn
          ⟨0, congrArg Subtype.val η.source⟩ (range_subset_iff.2 fun u => (η u).2)
          (mem_range_self t)
      exact ⟨qmk ⟨⟨fun t => ⟨η t, hη t⟩,
        (continuous_subtype_val.comp η.continuous).subtype_mk hη⟩,
        Subtype.ext (show (η 0 : M) = x from congrArg Subtype.val η.source),
        Subtype.ext (show (η 1 : M) = x from congrArg Subtype.val η.target)⟩,
        rfl⟩

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
  [CompactSpace M]

/-- A component without boundary and with trivial fundamental group is a sphere. -/
theorem IsSmoothTwoSidedSurface.nonempty_homeomorph_sphere_of_subsingleton {S : Set M}
    (hS : IsSmoothTwoSidedSurface S) (hbd : manifoldBoundary 3 M = ∅) (hconn : IsConnected S)
    {s : S} (hπ : Subsingleton (FundamentalGroup S s)) :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hm := hS.isTopologicalManifoldWithBoundary
  have := isCompact_iff_compactSpace.1 hS.1.isCompact
  have := hm.locallyPathConnectedSpace
  have := isConnected_iff_connectedSpace.1 hconn
  have hp : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : SimplyConnectedSpace S := simply_connected_iff_loops_nullhomotopic.2 ⟨hp, fun y γ => by
    have : Subsingleton (FundamentalGroup S y) :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (hp.somePath s y)).toEquiv.symm.subsingleton
    exact Path.Homotopic.Quotient.eq.1
      (Subsingleton.elim (FundamentalGroup.fromPath ⟦γ⟧) (FundamentalGroup.fromPath ⟦Path.refl y⟧))⟩
  refine nonempty_homeomorph_sphere_of_simplyConnected (manifoldBoundary_eq_empty_iff.1 ?_)
  exact image_eq_empty.1 (hS.boundary_eq.trans (by rw [hbd, inter_empty]))

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] in
/-- An injective equivariant map of the tree of a collared set gives labellings of the set and
of its complement with sides, in which classes with one edge differ by a path in the set. -/
theorem TwoSidedCut.exists_labellings_of_injective [ConnectedSpace M] (C : TwoSidedCut M) {x₀ : M}
    {V : Type*} [MulAction (FundamentalGroup M x₀) V] {T : SimpleGraph V}
    (f : Piece x₀ C.surfaceᶜ → V) (hf : ∀ (g : FundamentalGroup M x₀) P, f (g • P) = g • f P)
    (hinj : Function.Injective f) (hadj : ∀ ⦃u v⦄, (C.graph x₀).Adj u v → T.Adj (f u) (f v)) :
    ∃ (Lc : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) C.surfaceᶜ)
      (Ls : Labelling (fun (g : FundamentalGroup M x₀) (e : V × V) => g • e) C.surface),
      (∀ x hx p, Lc.toFun x hx p = f (Piece.of hx p)) ∧
      (∀ x hx q, T.Adj (Ls.toFun x hx q).1 (Ls.toFun x hx q).2) ∧ Lc.HasSides Ls ∧
      ∀ x (hx : x ∈ C.surface) q x' (hx' : x' ∈ C.surface) q',
        s((Ls.toFun x' hx' q').1, (Ls.toFun x' hx' q').2) =
            s((Ls.toFun x hx q).1, (Ls.toFun x hx q).2) →
          ∃ η : Path x x', (∀ t, η t ∈ C.surface) ∧ q' = q.trans (qmk η) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := M)
  have hf₂ : ∀ (g : FundamentalGroup M x₀) (e : Piece x₀ C.surfaceᶜ × Piece x₀ C.surfaceᶜ),
      Prod.map f f (g • e) = g • Prod.map f f e := fun g e => Prod.ext (hf g e.1) (hf g e.2)
  exact ⟨(Piece.labelling x₀ C.surfaceᶜ).mapLabel f hf,
    (C.endsLabelling x₀).mapLabel (Prod.map f f) hf₂, fun x hx p => rfl,
    fun x hx q => hadj (C.adj_ends hloc _),
    (C.hasSides (exists_isOpen_isSimplyConnected_of_model (𝓡∂ 3))).mapLabel f hf hf₂,
    fun x hx q x' hx' q' h => C.exists_path_of_ends_eq hloc x hx q x' hx' q'
      (Sym2.map.injective hinj h)⟩

/-- An action on a tree with one orbit of edges, without fixed vertex and with a closed surface
group as the stabiliser of each edge comes from a connected π₁-injective surface whose tree maps
into the tree injectively. -/
theorem exists_surface_of_action_edgeStabilizer [ConnectedSpace M]
    (hbd : manifoldBoundary 3 M = ∅) (hirr : IsIrreducible M)
    (hπ₂ : ∀ x : M, Subsingleton (π_ 2 M x)) {x₀ : M} {V : Type*}
    [MulAction (FundamentalGroup M x₀) V] {T : SimpleGraph V} (hT : T.IsTree)
    (hadj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T)
    (hinv : TreeSplitting.NoInversion (FundamentalGroup M x₀) T)
    (hfix : ∀ v : V, ∃ g : FundamentalGroup M x₀, g • v ≠ v)
    (horb : ∀ a b c d, T.Adj a b → T.Adj c d →
      ∃ g : FundamentalGroup M x₀, s(g • a, g • b) = s(c, d))
    {Y : Type} [TopologicalSpace Y] [ConnectedSpace Y] (hY : IsClosedTopologicalManifold 2 Y)
    (y : Y) [Infinite (FundamentalGroup Y y)]
    (hedge : ∀ u v, T.Adj u v → Nonempty
      ((stabilizer (FundamentalGroup M x₀) u ⊓ stabilizer (FundamentalGroup M x₀) v :
        Subgroup (FundamentalGroup M x₀)) ≃* FundamentalGroup Y y)) :
    ∃ C : TwoSidedCut M, IsSmoothTwoSidedSurface C.surface ∧ IsPathConnected C.surface ∧
      IsPi1Injective C.surface ∧
      IsEmpty (C.surface ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ∃ f : Piece x₀ C.surfaceᶜ → V, (∀ (g : FundamentalGroup M x₀) P, f (g • P) = g • f P) ∧
        Function.Bijective f ∧ ∀ u v, T.Adj (f u) (f v) ↔ (C.graph x₀).Adj u v := by
  classical
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  -- a labelled surface of least measure
  obtain ⟨S₀, h₀, -⟩ := exists_isLabelledSurface_of_action hT hadj hinv (W₀ := ∅)
    { toFun := fun x hx => hx.elim, map_loop := fun x hx => hx.elim,
      map_path := fun x _ hx => hx.elim } (Or.inl rfl)
  obtain ⟨S, hL, hmin⟩ := (InvImage.wf surfaceMeasure wellFounded_lt).has_min
    {S | IsLabelledSurface (fun g (v : V) => g • v) (smulEdge hadj) S} ⟨S₀, h₀⟩
  have hsmaller : ∀ S', IsLabelledSurface (fun g (v : V) => g • v) (smulEdge hadj) S' →
      ¬ surfaceMeasure S' < surfaceMeasure S := hmin
  have hinj : IsPi1Injective S := by_contra fun h => by
    obtain ⟨S', hS', -, hlt⟩ := hL.exists_lt_of_not_isPi1Injective h
    exact hsmaller S' hS' hlt
  have hsph : ∀ x ∈ S,
      IsEmpty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    fun x hx => ⟨fun φ => by
      obtain ⟨S', hS', -, hlt⟩ := hL.exists_lt_of_removable hx
        (.inl ⟨⟨φ⟩, hirr.2 _ ⟨φ⟩ (hL.smooth.component x).isTwoSided⟩)
      exact hsmaller S' hS' hlt⟩
  have hSb : manifoldInterior 2 S = univ := manifoldBoundary_eq_empty_iff.1
    (image_eq_empty.1 (hL.smooth.boundary_eq.trans (by rw [hbd, inter_empty])))
  obtain ⟨C, rfl⟩ := hL.smooth.isTwoSided.exists_twoSidedCut hL.smooth.1.isCompact
  have hloc := exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := M)
  -- an equivariant map of least total length
  obtain ⟨R, hR⟩ := C.exists_finset_forall_exists_smul (x₀ := x₀)
  let len : (Piece x₀ C.surfaceᶜ → V) → ℕ :=
    fun f => ∑ e ∈ R, T.dist (f (C.minus e)) (f (C.plus e))
  obtain ⟨f, hf, hfmin⟩ := (InvImage.wf len wellFounded_lt).has_min
    {f | ∀ (g : FundamentalGroup M x₀) P, f (g • P) = g • f P}
    ⟨_, Piece.lift_smul hL.complement.some⟩
  have hne : ∀ e, f (C.minus e) ≠ f (C.plus e) := fun e he => by
    obtain ⟨S', hS', -, hlt⟩ := hL.exists_lt_of_ends_eq C f hf he
    exact hsmaller S' hS' hlt
  have hne' : ∀ ⦃u v⦄, (C.graph x₀).Adj u v → f u ≠ f v := fun u v h => by
    rcases (C.graph_adj_iff hloc).1 h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    exacts [hne e, (hne e).symm]
  have hedgeOf : ∀ {r u}, (C.graph x₀).Adj r u →
      ∃ e, s(C.minus e, C.plus e) = s(r, u) := fun {r u} h => by
    rcases (C.graph_adj_iff hloc).1 h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    exacts [⟨e, rfl⟩, ⟨e, Sym2.eq_swap⟩]
  -- the group of a wall
  have hgroup : ∀ e : Piece x₀ C.surface, ∀ {a b : V}, T.Adj a b →
      (∀ g ∈ stabilizer (FundamentalGroup M x₀) e, g • a = a ∧ g • b = b) →
        Infinite (stabilizer (FundamentalGroup M x₀) e) ∧
        (stabilizer (FundamentalGroup M x₀) e).relIndex
          (stabilizer (FundamentalGroup M x₀) a ⊓ stabilizer (FundamentalGroup M x₀) b) ≠ 0 := by
    intro e a b hab hle
    obtain ⟨x, hx, q, rfl⟩ := e.exists_of
    induction q using Path.Homotopic.Quotient.ind with
    | _ γ =>
      obtain ⟨φ, hφ, hrange⟩ := Piece.exists_injective_hom_stabilizer hinj hx γ
      obtain ⟨ι⟩ := hedge a b hab
      have hcomp := hL.smooth.component x
      have hconn : IsConnected (connectedComponentIn C.surface x) :=
        isConnected_connectedComponentIn_iff.2 hx
      have := isConnected_iff_connectedSpace.1 hconn
      have hcl : IsClosedTopologicalManifold 2 (connectedComponentIn C.surface x) :=
        ⟨isCompact_iff_compactSpace.1 hcomp.1.isCompact, inferInstance, inferInstance,
          manifoldBoundary_eq_empty_iff.1
            (image_eq_empty.1 (hcomp.boundary_eq.trans (by rw [hbd, inter_empty])))⟩
      have : Nontrivial (FundamentalGroup (connectedComponentIn C.surface x)
          ⟨x, mem_connectedComponentIn hx⟩) := by
        refine not_subsingleton_iff_nontrivial.1 fun h => (hsph x hx).false ?_
        exact (hcomp.nonempty_homeomorph_sphere_of_subsingleton hbd hconn h).some
      set K := stabilizer (FundamentalGroup M x₀) a ⊓ stabilizer (FundamentalGroup M x₀) b
      have hK : ∀ l, φ l ∈ K := fun l => hle _ (hrange ▸ ⟨l, rfl⟩)
      have hfin := finiteIndex_range_of_isClosedTopologicalManifold_two hcl hY
        (ι.toMonoidHom.comp (φ.codRestrict K hK))
        (ι.injective.comp fun l m h => hφ (congrArg Subtype.val h))
      have hsub : (stabilizer (FundamentalGroup M x₀) (Piece.of hx (qmk γ))).subgroupOf K =
          (φ.codRestrict K hK).range := by
        ext k
        rw [Subgroup.mem_subgroupOf, ← hrange]
        exact ⟨fun ⟨l, hl⟩ => ⟨l, Subtype.ext hl⟩, fun ⟨l, hl⟩ => ⟨l, congrArg Subtype.val hl⟩⟩
      have hindex : ((φ.codRestrict K hK).range).index ≠ 0 := by
        have h := hfin.index_ne_zero
        rwa [MonoidHom.range_comp,
          Subgroup.index_map_of_bijective (f := ι.toMonoidHom) ι.bijective] at h
      refine ⟨?_, by rwa [Subgroup.relIndex, hsub]⟩
      have : Infinite K := Infinite.of_injective _ ι.symm.injective
      have : Infinite (φ.codRestrict K hK).range := by
        have h := (φ.codRestrict K hK).range.card_mul_index
        rw [Nat.card_eq_zero_of_infinite (α := K), mul_eq_zero] at h
        exact (Nat.card_eq_zero.1 (h.resolve_right hindex)).resolve_left (not_isEmpty_of_nonempty _)
      have : Infinite (FundamentalGroup (connectedComponentIn C.surface x)
          ⟨x, mem_connectedComponentIn hx⟩) :=
        Infinite.of_surjective _ (φ.codRestrict K hK).rangeRestrict_surjective
      rw [← hrange]
      exact Infinite.of_injective φ.rangeRestrict
        fun l m h => hφ (congrArg Subtype.val h)
  have hfix₂ : ∀ {r u} {e : Piece x₀ C.surface}, s(C.minus e, C.plus e) = s(r, u) →
      ∀ g ∈ stabilizer (FundamentalGroup M x₀) e, g • r = r ∧ g • u = u := fun {r u e} h g hg => by
    have hg' : g • e = e := hg
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [← C.minus_smul, ← C.plus_smul, hg']
  -- no fold
  have hfold : ∀ ⦃r s t⦄, (C.graph x₀).Adj r s → (C.graph x₀).Adj r t → s ≠ t →
      T.dist (f s) (f t) = T.dist (f r) (f s) + T.dist (f r) (f t) := by
    intro r s t hrs hrt hst
    by_contra hbad
    obtain ⟨a, hra, has, hat⟩ := TreeSplitting.exists_adj_of_dist_ne hT hbad
    have hstep : ∀ {u}, T.dist a (f u) + 1 = T.dist (f r) (f u) →
        ∀ g : FundamentalGroup M x₀, g • r = r → g • u = u → g • a = a := fun {u} hu g hgr hgu => by
      refine TreeSplitting.eq_of_adj_of_dist_add_one hT (r := f r) ?_ hra ?_ hu
      · have := hadj g hra
        rwa [← hf, hgr] at this
      · have := hu
        rwa [← TreePotential.dist_smul hT hadj g a, ← hf, hgu] at this
    obtain ⟨e₁, he₁⟩ := hedgeOf hrs
    obtain ⟨e₂, he₂⟩ := hedgeOf hrt
    have hat₁ : ∀ {e u}, s(C.minus e, C.plus e) = s(r, u) → C.minus e = r ∨ C.plus e = r :=
      fun {e u} h => (Sym2.eq_iff.1 h).imp And.left And.right
    have hne₁₂ : e₁ ≠ e₂ := fun h => hst (Sym2.congr_right.1 (he₁.symm.trans (h ▸ he₂)))
    have hle : ∀ {e u}, s(C.minus e, C.plus e) = s(r, u) →
        T.dist a (f u) + 1 = T.dist (f r) (f u) →
        ∀ g ∈ stabilizer (FundamentalGroup M x₀) e, g • f r = f r ∧ g • a = a :=
      fun {e u} h hu g hg => ⟨by rw [← hf, (hfix₂ h g hg).1],
        hstep hu g (hfix₂ h g hg).1 (hfix₂ h g hg).2⟩
    have h₁ := hgroup e₁ hra (hle he₁ has)
    have hfin : (stabilizer (FundamentalGroup M x₀) e₁ ⊓
        stabilizer (FundamentalGroup M x₀) e₂).relIndex
          (stabilizer (FundamentalGroup M x₀) e₂) ≠ 0 := by
      rw [Subgroup.inf_relIndex_right]
      refine fun h0 => h₁.2 (Subgroup.relIndex_eq_zero_of_le_right ?_ h0)
      exact fun g hg => hle he₂ hat g hg
    -- the stabiliser of every wall is infinite
    have hinf : ∀ e, C.minus e = r ∨ C.plus e = r →
        Infinite (stabilizer (FundamentalGroup M x₀) e) := fun e _ => by
      have hmp : ∀ {b}, T.Adj (f (C.minus e)) b →
          T.dist b (f (C.plus e)) + 1 = T.dist (f (C.minus e)) (f (C.plus e)) →
          Infinite (stabilizer (FundamentalGroup M x₀) e) := fun {b} hb hd =>
        (hgroup e hb fun g hg => by
          obtain ⟨hm, hp⟩ := hfix₂ (e := e) rfl g hg
          refine ⟨by rw [← hf, hm], ?_⟩
          refine TreeSplitting.eq_of_adj_of_dist_add_one hT (r := f (C.minus e)) ?_ hb ?_ hd
          · have := hadj g hb
            rwa [← hf, hm] at this
          · have := hd
            rwa [← TreePotential.dist_smul hT hadj g b, ← hf, hp] at this).1
      obtain ⟨b, hb, hd⟩ := TreeSplitting.exists_adj_dist_add_one hT.connected (hne e)
      exact hmp hb hd
    have honly := C.eq_or_eq_of_relIndex_ne_zero (manifoldBoundary_eq_empty_iff.1 hbd) hπ₂ hSb
      hinj (hat₁ he₁) (hat₁ he₂) hne₁₂ hinf hfin
    have hnbr : ∀ u, (C.graph x₀).Adj r u → u = s ∨ u = t := fun u hu => by
      obtain ⟨e, he⟩ := hedgeOf hu
      rcases honly e (hat₁ he) with rfl | rfl
      exacts [.inl (Sym2.congr_right.1 (he.symm.trans he₁)),
        .inr (Sym2.congr_right.1 (he.symm.trans he₂))]
    have hga : ∀ g : FundamentalGroup M x₀, g • r = r → g • a = a := fun g hgr => by
      have hgs : (C.graph x₀).Adj r (g • s) := by
        have := C.preservesAdj g hrs
        rwa [hgr] at this
      rcases hnbr _ hgs with h | h
      · exact hstep has g hgr h
      · refine TreeSplitting.eq_of_adj_of_dist_add_one hT (r := f r) ?_ hra ?_ hat
        · have := hadj g hra
          rwa [← hf, hgr] at this
        · have := has
          rwa [← TreePotential.dist_smul hT hadj g a, ← TreePotential.dist_smul hT hadj g (f r),
            ← hf, ← hf, h, hgr] at this
    obtain ⟨f', hf', hlt⟩ := TreeSplitting.exists_equivariant_sum_dist_lt_of_fold hT hinv hadj
      C.preservesAdj hf (fun e => (C.minus e, C.plus e)) R (fun e => C.adj_ends hloc e)
      (fun u v huv => by
        obtain ⟨e, he⟩ := hedgeOf huv
        obtain ⟨e', he', g, rfl⟩ := hR e
        exact ⟨e', he', g, by rw [← he, C.minus_smul, C.plus_smul]⟩)
      hrs hra (fun u hu => (hnbr u hu).elim (fun h => h ▸ has) fun h => h ▸ hat) hga
    exact hfmin f' hf' hlt
  obtain ⟨hfinj, hfadj⟩ := TreeSplitting.injective_and_adj_of_no_fold hT hne' hfold
    (C.isTree_graph hloc).connected hadj C.preservesAdj (C.noInversion hloc) horb hf
  -- the surface is connected
  obtain ⟨x₁, hx₁⟩ : C.surface.Nonempty := hL.nonempty hfix
  have hpath : IsPathConnected C.surface := by
    refine ⟨x₁, hx₁, fun {x} hx => ?_⟩
    obtain ⟨g, hg⟩ := TreeSplitting.exists_smul_sym2_eq_of_no_fold hT hne' hfold
      (C.isTree_graph hloc).connected hadj C.preservesAdj (C.noInversion hloc) horb hf
      (C.adj_ends hloc (Piece.of hx₁ (qmk (PathConnectedSpace.somePath x₀ x₁))))
      (C.adj_ends hloc (Piece.of hx (qmk (PathConnectedSpace.somePath x₀ x))))
    rw [← C.minus_smul, ← C.plus_smul, Piece.smul_of] at hg
    obtain ⟨η, hη, -⟩ := C.exists_path_of_ends_eq hloc x₁ hx₁ _ x hx _ hg.symm
    exact ⟨η, hη⟩
  -- every edge of the tree is the image of a wall
  have h₁ := C.adj_ends hloc (Piece.of hx₁ (qmk (PathConnectedSpace.somePath x₀ x₁)))
  set u₁ := C.minus (Piece.of hx₁ (qmk (PathConnectedSpace.somePath x₀ x₁)))
  set v₁ := C.plus (Piece.of hx₁ (qmk (PathConnectedSpace.somePath x₀ x₁)))
  have himage : ∀ {a b}, T.Adj a b → ∃ g : FundamentalGroup M x₀,
      s(f (g • u₁), f (g • v₁)) = s(a, b) := fun {a b} h => by
    obtain ⟨g, hg⟩ := horb _ _ _ _ (hfadj h₁) h
    exact ⟨g, by rw [hf, hf, hg]⟩
  have hsurj : Function.Surjective f := fun v => by
    have : Nontrivial V := ⟨_, _, (hfadj h₁).ne⟩
    obtain ⟨w, hw⟩ := hT.connected.preconnected.exists_adj_of_nontrivial v
    obtain ⟨g, hg⟩ := himage hw
    rcases Sym2.eq_iff.1 hg with ⟨h, -⟩ | ⟨-, h⟩
    exacts [⟨_, h⟩, ⟨_, h⟩]
  refine ⟨C, hL.smooth, hpath, hinj, ?_, f, hf, ⟨hfinj, hsurj⟩,
    fun u v => ⟨fun h => ?_, fun h => hfadj h⟩⟩
  swap
  · obtain ⟨g, hg⟩ := himage h
    rw [← SimpleGraph.mem_edgeSet,
      ← Sym2.map.injective hfinj (a₁ := s(g • u₁, g • v₁)) (a₂ := s(u, v)) hg,
      SimpleGraph.mem_edgeSet]
    exact C.preservesAdj g h₁
  have hcc : connectedComponentIn C.surface x₁ = C.surface := subset_antisymm
    (connectedComponentIn_subset _ _)
    (hpath.isConnected.isPreconnected.subset_connectedComponentIn hx₁ subset_rfl)
  have h := hsph x₁ hx₁
  rwa [hcc] at h

end Canon

end
