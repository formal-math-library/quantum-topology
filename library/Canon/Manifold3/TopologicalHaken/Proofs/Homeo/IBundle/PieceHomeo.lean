/-
Signed coloured homeomorphisms of pieces that are interval bundles.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.IBundle.PieceDegree

/-!
# Homeomorphisms of interval bundles

Two pieces with boundary groups of finite index have a homeomorphism that keeps the colours and
has a given sign exactly when their groups are isomorphic and they have the same colours.  An
isomorphism carries the orientable double cover to that of the other group, so it is realised
with any matching of the components, and the reversing symmetry changes the sign.

## Main results

* `LowDimensionalTopology.IsPiece.exists_homeomorph_keepsColours`.
* `LowDimensionalTopology.IsPiece.signedHomeo_iff_of_hasFiniteIndexBoundary`.
-/

open Set Topology Function Subgroup
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.BoundarySign LowDimensionalTopology.IBundle
open Manifold3 (tetrahedraSpace)
open Canon (manifoldBoundary)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)

noncomputable section

namespace LowDimensionalTopology

/-- No nonorientable surface group is an orientable one. -/
theorem isEmpty_squares_orientable_iso {k g : ℕ} (hk : k ≠ 0) (hg : g ≠ 0) :
    IsEmpty (PresentedGroup {Port.SurfaceWord.squaresWord k} ≃*
      PresentedGroup {Port.SurfaceWord.orientableWord g}) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨a⟩ := nonempty_squares_iso k
  obtain ⟨b⟩ := nonempty_orientable_iso g
  exact absurd (congrArg Prod.fst
    (eq_of_mulEquiv (c := (false, k)) (d := (true, g)) hk hg ((a.symm.trans e).trans b)))
    Bool.false_ne_true

/-- **A subgroup of index two of a crosscap group without generators is determined.** -/
theorem eq_of_forall_notMem {k : ℕ} {S : Type*} [Group S] {π : FreeGroup (Fin k) →* S}
    (hπ : Surjective π) {H K : Subgroup S} (hH : H.index = 2) (hK : K.index = 2)
    (hHn : ∀ i, π (FreeGroup.of i) ∉ H) (hKn : ∀ i, π (FreeGroup.of i) ∉ K) : H = K := by
  ext s
  obtain ⟨u, rfl⟩ := hπ s
  induction u using FreeGroup.induction_on with
  | C1 => simp
  | of i => exact iff_of_false (hHn i) (hKn i)
  | inv_of i _ => simpa using iff_of_false (hHn i) (hKn i)
  | mul u v hu hv =>
    rw [map_mul, Subgroup.mul_mem_iff_of_index_two hH, Subgroup.mul_mem_iff_of_index_two hK, hu,
      hv]

namespace IsPiece

variable {x y : PieceInput} (hx : IsPiece x) (hy : IsPiece y)

include hx in
/-- **The group of one component avoids the crosscaps**, also after an isomorphism. -/
theorem forall_notMem_map {v : ℕ} {hv : SameMember x.sides v v} {S : Type} [Group S]
    (φ : FundamentalGroup x.space (hx.boundaryPoint hv : x.space) ≃* S)
    (hidx : (FundamentalGroup.map (boundaryIncl x.space) (hx.boundaryPoint hv)).range.index = 2)
    {k : ℕ} {π : FreeGroup (Fin k) →* S} (hπ : Surjective π)
    (hker : π.ker = normalClosure {Port.SurfaceWord.squaresWord k}) (i : Fin k) :
    π (FreeGroup.of i) ∉
      (FundamentalGroup.map (boundaryIncl x.space) (hx.boundaryPoint hv)).range.map
        φ.toMonoidHom := by
  have := hx.compactSpace
  obtain ⟨g, -, ⟨e⟩⟩ := exists_surfaceGroup_of_component hx.isOrientableManifold
    hx.isEmpty_sphere (hx.boundaryPoint hv)
  obtain ⟨π₀, hπ₀, hker₀⟩ := exists_presentation_of_mulEquiv e
  let ι := (MonoidHom.ofInjective (f := FundamentalGroup.map (boundaryIncl x.space)
      (hx.boundaryPoint hv)) (hx.isPi1Injective _)).trans
    (Subgroup.equivMapOfInjective _ φ.toMonoidHom φ.injective)
  refine forall_notMem_of_index_two hπ hker
    ((Subgroup.index_map_equiv _ φ).trans hidx) (fun f => ?_) i
  obtain ⟨F, hF⟩ := exists_lift_of_surjective hπ₀ hker₀ (f.comp ι.toMonoidHom)
  exact ⟨F.comp ι.symm.toMonoidHom, fun h =>
    (congrArg f (ι.apply_symm_apply h)).symm.trans (hF (ι.symm h))⟩

include hx in
/-- The colours of a piece whose sides are joined to one label. -/
theorem range_boundaryColour_of_forall_joined {v : ℕ} {hv : SameMember x.sides v v}
    (hall : ∀ p, Joined (labelVertex hv) p) :
    range hx.boundaryColour = {hx.boundaryColour (hx.boundaryPoint hv)} := by
  refine eq_singleton_iff_unique_mem.2 ⟨mem_range_self _, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact hx.boundaryColour_eq_of_mem_connectedComponent (by
    simpa using hx.mem_connectedComponent_of_joined (hall (hx.boundaryEquiv p)))

include hx in
/-- With two labels each point is in the component of one. -/
theorem mem_connectedComponent_or {v w : ℕ} {hv : SameMember x.sides v v}
    {hw : SameMember x.sides w w}
    (hall : ∀ p, Joined (labelVertex hv) p ∨ Joined (labelVertex hw) p)
    (p : manifoldBoundary 3 x.space) :
    p ∈ connectedComponent (hx.boundaryPoint hv) ∨ p ∈ connectedComponent (hx.boundaryPoint hw) :=
  (hall (hx.boundaryEquiv p)).imp (fun h => by simpa using hx.mem_connectedComponent_of_joined h)
    fun h => by simpa using hx.mem_connectedComponent_of_joined h

include hx in
/-- The colours of a piece whose sides are joined to one of two labels. -/
theorem range_boundaryColour_of_pair {v w : ℕ} {hv : SameMember x.sides v v}
    {hw : SameMember x.sides w w}
    (hall : ∀ p, Joined (labelVertex hv) p ∨ Joined (labelVertex hw) p) :
    range hx.boundaryColour =
      {hx.boundaryColour (hx.boundaryPoint hv), hx.boundaryColour (hx.boundaryPoint hw)} := by
  refine Subset.antisymm ?_ (insert_subset (mem_range_self _)
    (singleton_subset_iff.2 (mem_range_self _)))
  rintro _ ⟨p, rfl⟩
  exact (hx.mem_connectedComponent_or hall p).imp hx.boundaryColour_eq_of_mem_connectedComponent
    hx.boundaryColour_eq_of_mem_connectedComponent

include hx in
/-- Two labels that are not joined choose the components. -/
theorem bijective_cond {v w : ℕ} {hv : SameMember x.sides v v} {hw : SameMember x.sides w w}
    (hvw : ¬ Joined (labelVertex hv) (labelVertex hw))
    (hall : ∀ p, Joined (labelVertex hv) p ∨ Joined (labelVertex hw) p) :
    Bijective fun b : Bool =>
      ConnectedComponents.mk (cond b (hx.boundaryPoint hv) (hx.boundaryPoint hw)) := by
  have hne : ConnectedComponents.mk (hx.boundaryPoint hv) ≠
      ConnectedComponents.mk (hx.boundaryPoint hw) := fun h => hvw (by
    simpa using hx.joined_boundaryEquiv (ConnectedComponents.coe_eq_coe'.1 h.symm))
  refine ⟨fun b b' h => ?_, fun q => ?_⟩
  · cases b <;> cases b' <;> first | rfl | exact absurd h hne | exact absurd h.symm hne
  · obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe q
    rcases hx.mem_connectedComponent_or hall p with h | h
    · exact ⟨true, (ConnectedComponents.coe_eq_coe'.2 h).symm⟩
    · exact ⟨false, (ConnectedComponents.coe_eq_coe'.2 h).symm⟩

include hx hy in
/-- A homeomorphism that carries chosen points to points of their colours keeps the colours. -/
theorem keepsColours_of_forall {ι : Type} (h : x.space ≃ₜ y.space)
    (e : manifoldBoundary 3 x.space ≃ₜ manifoldBoundary 3 y.space)
    (he : ∀ z : manifoldBoundary 3 x.space, h z = e z) (a : ι → manifoldBoundary 3 x.space)
    (a' : ι → manifoldBoundary 3 y.space) (ha : Surjective fun j => ConnectedComponents.mk (a j))
    (hδ : ∀ j, Nonempty (Path (e (a j)) (a' j)))
    (hcol : ∀ j, hy.boundaryColour (a' j) = hx.boundaryColour (a j)) : KeepsColours x y h := by
  refine (keepsColours_iff_boundaryColour hx hy h).2 fun p => ?_
  obtain ⟨j, hj⟩ := ha (ConnectedComponents.mk p)
  obtain ⟨δ⟩ := hδ j
  have hp : p ∈ connectedComponent (a j) := ConnectedComponents.coe_eq_coe'.1 hj.symm
  rw [show boundaryImage h p = e p from Subtype.ext (he p),
    hy.boundaryColour_eq_of_mem_connectedComponent (e.continuous.mapsTo_connectedComponent _ hp),
    ← hy.boundaryColour_eq_of_mem_connectedComponent
      ((isPreconnected_range δ.continuous).subset_connectedComponent ⟨0, δ.source⟩
        ⟨1, δ.target⟩), hcol, hx.boundaryColour_eq_of_mem_connectedComponent hp]

include hx hy in
/-- **An isomorphism of the groups is realised keeping the colours.** -/
theorem exists_homeomorph_keepsColours (hfin : HasFiniteIndexBoundary x.space)
    (hfin' : HasFiniteIndexBoundary y.space) {p : x.space} {q : y.space}
    (φ₀ : FundamentalGroup x.space p ≃* FundamentalGroup y.space q)
    (hcol : range hx.boundaryColour = range hy.boundaryColour) :
    ∃ h : x.space ≃ₜ y.space, KeepsColours x y h := by
  have := hx.compactSpace
  have := hx.connectedSpace
  have := hy.compactSpace
  have := hy.connectedSpace
  have := hx.pathConnectedSpace
  have := hy.pathConnectedSpace
  obtain ⟨v, hv, hcase⟩ := hx.exists_label_bundle hfin
  obtain ⟨v', hv', hcase'⟩ := hy.exists_label_bundle hfin'
  let φ := ((fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (hx.boundaryPoint hv : x.space) p)).trans φ₀).trans
      (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath q
        (hy.boundaryPoint hv' : y.space)))
  rcases hcase with ⟨hall, hidx, hconn⟩ | ⟨hbv, w, hw, hvw, hall, hbw⟩ <;>
    rcases hcase' with ⟨hall', hidx', hconn'⟩ | ⟨hbv', w', hw', hvw', hall', hbw'⟩
  · have : ConnectedSpace (manifoldBoundary 3 x.space) := isConnected_iff_connectedSpace.1 hconn
    have : ConnectedSpace (manifoldBoundary 3 y.space) := isConnected_iff_connectedSpace.1 hconn'
    obtain ⟨k, -, ⟨e'⟩⟩ := hy.exists_surfaceGroup_of_forall_joined hall' hidx' hconn'
    obtain ⟨π, hπ, hker⟩ := exists_presentation_of_mulEquiv e'
    have heq : (FundamentalGroup.map (boundaryIncl x.space) (hx.boundaryPoint hv)).range.map
        φ.toMonoidHom =
          (FundamentalGroup.map (boundaryIncl y.space) (hy.boundaryPoint hv')).range := by
      refine eq_of_forall_notMem hπ ((Subgroup.index_map_equiv _ φ).trans hidx) hidx'
        (hx.forall_notMem_map φ hidx hπ hker) fun i => ?_
      simpa using hy.forall_notMem_map (MulEquiv.refl _) hidx' hπ hker i
    obtain ⟨H, e, he, P, -, hδ⟩ := exists_homeomorph_of_boundary_pairing hx.isIrreducible
      hy.isIrreducible hx.isOrientableManifold hy.isOrientableManifold hx.isPi1Injective
      hy.isPi1Injective hx.isEmpty_sphere φ (fun _ : Unit => hx.boundaryPoint hv)
      (fun _ => Path.refl _) (fun _ => hy.boundaryPoint hv') (fun _ => Path.refl _)
      ⟨fun _ _ _ => rfl, fun q => ⟨(), Subsingleton.elim _ _⟩⟩
      ⟨fun _ _ _ => rfl, fun q => ⟨(), Subsingleton.elim _ _⟩⟩
      fun _ => by rw [peripheralSubgroupB_refl, peripheralSubgroupB_refl, heq]
    rw [hx.range_boundaryColour_of_forall_joined hall,
      hy.range_boundaryColour_of_forall_joined hall', singleton_eq_singleton_iff] at hcol
    exact ⟨H, hx.keepsColours_of_forall hy H e he _ _
      (fun q => ⟨(), Subsingleton.elim _ _⟩) (fun j => ⟨(hδ j).choose⟩) fun _ => hcol.symm⟩
  · exfalso
    obtain ⟨k, hk, ⟨e⟩⟩ := hx.exists_surfaceGroup_of_forall_joined hall hidx hconn
    obtain ⟨g, hg, ⟨e'⟩⟩ := hy.exists_surfaceGroup_of_bijective hbv'
    exact (isEmpty_squares_orientable_iso (by omega) hg).false ((e.symm.trans φ).trans e')
  · exfalso
    obtain ⟨g, hg, ⟨e⟩⟩ := hx.exists_surfaceGroup_of_bijective hbv
    obtain ⟨k, hk, ⟨e'⟩⟩ := hy.exists_surfaceGroup_of_forall_joined hall' hidx' hconn'
    exact (isEmpty_squares_orientable_iso (by omega) hg).false ((e'.symm.trans φ.symm).trans e)
  · rw [hx.range_boundaryColour_of_pair hall, hy.range_boundaryColour_of_pair hall',
      Set.pair_eq_pair_iff] at hcol
    -- the points of the second piece in the order of the colours
    obtain ⟨u, hu, z, hz, huz, hall'', hbu, hbz, hcu, hcz⟩ :
        ∃ (u : ℕ) (hu : SameMember y.sides u u) (z : ℕ) (hz : SameMember y.sides z z),
          ¬ Joined (labelVertex hu) (labelVertex hz) ∧
          (∀ p, Joined (labelVertex hu) p ∨ Joined (labelVertex hz) p) ∧
          Bijective (FundamentalGroup.map (boundaryIncl y.space) (hy.boundaryPoint hu)) ∧
          Bijective (FundamentalGroup.map (boundaryIncl y.space) (hy.boundaryPoint hz)) ∧
          hy.boundaryColour (hy.boundaryPoint hu) = hx.boundaryColour (hx.boundaryPoint hv) ∧
          hy.boundaryColour (hy.boundaryPoint hz) = hx.boundaryColour (hx.boundaryPoint hw) := by
      rcases hcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨v', hv', w', hw', hvw', hall', hbv', hbw', h1.symm, h2.symm⟩
      · exact ⟨w', hw', v', hv', fun h => hvw' h.symm, fun p => (hall' p).symm, hbw', hbv',
          h1.symm, h2.symm⟩
    let bv := hx.boundaryPoint hv
    let bu := hy.boundaryPoint hu
    let ψ := φ.trans (fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath (hy.boundaryPoint hv' : y.space) (bu : y.space)))
    obtain ⟨H, e, he, P, -, hδ⟩ := exists_homeomorph_of_boundary_pairing hx.isIrreducible
      hy.isIrreducible hx.isOrientableManifold hy.isOrientableManifold hx.isPi1Injective
      hy.isPi1Injective hx.isEmpty_sphere ψ
      (fun b : Bool => cond b bv (hx.boundaryPoint hw))
      (fun b => PathConnectedSpace.somePath _ _)
      (fun b : Bool => cond b bu (hy.boundaryPoint hz))
      (fun b => PathConnectedSpace.somePath _ _)
      (hx.bijective_cond hvw hall) (hy.bijective_cond huz hall'') fun b => by
        rw [peripheralSubgroupB_eq_top (by cases b <;> assumption),
          peripheralSubgroupB_eq_top (by cases b <;> assumption)]
        exact Subgroup.map_top_of_surjective _ ψ.surjective
    exact ⟨H, hx.keepsColours_of_forall hy H e he _ _ (hx.bijective_cond hvw hall).2
      (fun j => ⟨(hδ j).choose⟩) fun b => by cases b <;> assumption⟩

include hx hy in
/-- **Signed coloured homeomorphisms of interval bundles**: the groups are isomorphic and the
colours are the same. -/
theorem signedHomeo_iff_of_hasFiniteIndexBoundary (hfin : HasFiniteIndexBoundary x.space)
    (hfin' : HasFiniteIndexBoundary y.space) (p : x.space) (q : y.space) (e : Bool) :
    SignedHomeo x y e ↔ Nonempty (FundamentalGroup x.space p ≃* FundamentalGroup y.space q) ∧
      range hx.boundaryColour = range hy.boundaryColour := by
  have := hy.pathConnectedSpace
  constructor
  · rintro ⟨h, hk, -⟩
    refine ⟨⟨(MulEquiv.ofBijective (FundamentalGroup.map (h : C(x.space, y.space)) p)
      (FundamentalGroup.map_homeomorph_bijective h p)).trans (fundamentalGroupMulEquivOfPath
        (PathConnectedSpace.somePath (h p) q))⟩, ?_⟩
    rw [keepsColours_iff_boundaryColour hx hy] at hk
    refine Subset.antisymm (range_subset_iff.2 fun z => hk z ▸ mem_range_self _) ?_
    refine range_subset_iff.2 fun z => ?_
    have hz : boundaryImage h (boundaryImage h.symm z) = z :=
      Subtype.ext (h.apply_symm_apply _)
    exact ⟨boundaryImage h.symm z, by rw [← hk, hz]⟩
  · rintro ⟨⟨φ⟩, hcol⟩
    obtain ⟨h, hk⟩ := hx.exists_homeomorph_keepsColours hy hfin hfin' φ hcol
    obtain ⟨d, hd, hdeg⟩ := hx.exists_degree_forall hy hfin h
    obtain ⟨e₀, he₀⟩ : ∃ e₀ : Bool, d = signOf e₀ := by
      rcases hd with rfl | rfl
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    have hs : HasSign x y h e₀ := hasSign_of_forall_classPairing hx hy h
      fun v v' hv hv' hj σ τ => he₀ ▸ hdeg v v' hv hv' hj σ τ
    by_cases he : e₀ = e
    · exact ⟨h, hk, he ▸ hs⟩
    · obtain ⟨R, hR, hRs⟩ := hx.exists_reversing hfin
      have hRk : KeepsColours x x R := (keepsColours_iff_boundaryColour hx hx R).2 fun z =>
        hx.boundaryColour_eq_of_mem_connectedComponent (hR z)
      refine ⟨R.trans h, hRk.trans hx hx hy hk, ?_⟩
      have := hRs.trans hx hx hy hs
      revert he this
      cases e₀ <;> cases e <;> simp

end IsPiece

end LowDimensionalTopology

end
