/-
Gluing data of a tree of pieces with realised children, and the tree they live on.
-/
import Canon.Lemmas.Kleinian.Gluing.SolutionOfFixedPoint
import Canon.Lemmas.Kleinian.Gluing.TreeRepresentation
import Canon.Lemmas.Manifold3.Pattern.KeptFaces
import Canon.Lemmas.Manifold3.Pattern.RealisationGroup
import Canon.Lemmas.Manifold3.Pattern.Step.Representatives

/-!
# The model of the gluing step

Let the children of a tree of pieces be realised.  The kept faces and the stabiliser at a
representative vertex generate a discrete group of isometries, isomorphic to the group of the
vertex in the reflection group of the parent.  With discs and maps at the representative edges
these are gluing data; if the discs are moved as the edges are and the maps carry an element to
its conjugate across the edge, the reflection group of the parent, acting on its tree, is a
complete model of them.

## Main definitions

* `Manifold3.Pattern.TreeOfPieces.keptGroup`: the group of the kept faces of a child.
* `Manifold3.Pattern.TreeOfPieces.Representatives.gluingData`: the gluing data.

## Main results

* `Manifold3.Pattern.TreeOfPieces.Representatives.isTreeModel`,
  `Manifold3.Pattern.TreeOfPieces.Representatives.isTreeModel_of_colouring`: the model.
* `Manifold3.Pattern.TreeOfPieces.Representatives.isComplete`: it is complete.
* `Manifold3.Pattern.TreeOfPieces.Representatives.relIndex_stab_eq_zero`: stabilisers of discs
  have infinite index when edge groups do.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open CoxeterExtension Set Hyperbolic Kleinian.Gluing
open scoped MatrixGroups

noncomputable section

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V]
  [MulAction G K] [MulAction G N] (𝒯 : TreeOfPieces G D σ V K N) (hD : IsInvariant G D)
  (R : ∀ x, Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x))

/-- The reflection group of the parent acts on its tree. -/
@[reducible]
def developmentAction : MulAction (Ext hD) (Development D 𝒯.parentFaces) :=
  MulAction.compHom _ (𝒯.treeHom hD)

attribute [local instance] developmentAction

/-- The action on the tree is that of `treeHom`. -/
theorem smul_eq_treeHom (z : Ext hD) (a : Development D 𝒯.parentFaces) :
    z • a = 𝒯.treeHom hD z a := rfl

/-- The group of the piece moves the copy of its own tree as it moves that tree. -/
theorem incl_smul_cell (g : G) (x : V) :
    incl hD g • (Development.cell 1 x : Development D 𝒯.parentFaces) =
      Development.cell 1 (g • x) := by
  rw [smul_eq_treeHom, treeHom, developmentHom_cell]
  simp [incl]

/-- The realisation of a child on the reflection group of its kept faces. -/
def keptHom (x : V) : Ext (𝒯.isInvariant_keptGraph x) →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  ((R x).extHom (𝒯.isInvariant_childGraph x)).comp (𝒯.keptToChild x)

/-- It is faithful. -/
theorem keptHom_injective (x : V) : Function.Injective (𝒯.keptHom R x) :=
  ((R x).extHom_injective _).comp (𝒯.keptToChild_injective x)

/-- The group of the kept faces of a child. -/
def keptGroup (x : V) : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) := (𝒯.keptHom R x).range

/-- It lies in the group of the realisation. -/
theorem keptGroup_le (x : V) : 𝒯.keptGroup R x ≤ (R x).group := by
  rintro _ ⟨z, rfl⟩
  rw [← (R x).range_extHom (𝒯.isInvariant_childGraph x)]
  exact ⟨_, rfl⟩

/-- The group of the kept faces in the reflection group of the parent. -/
def toParent (x : V) : 𝒯.keptGroup R x →* Ext hD :=
  (𝒯.keptToParent hD x).comp (MonoidHom.ofInjective (𝒯.keptHom_injective R x)).symm.toMonoidHom

/-- An element given in the reflection group of the kept faces. -/
theorem toParent_keptHom (x : V) (z : Ext (𝒯.isInvariant_keptGraph x)) :
    𝒯.toParent hD R x ⟨𝒯.keptHom R x z, ⟨z, rfl⟩⟩ = 𝒯.keptToParent hD x z :=
  congrArg (𝒯.keptToParent hD x)
    ((MonoidHom.ofInjective (𝒯.keptHom_injective R x)).symm_apply_apply z)

/-- It is injective. -/
theorem toParent_injective (x : V) : Function.Injective (𝒯.toParent hD R x) :=
  (𝒯.keptToParent_injective hD x).comp (MulEquiv.injective _)

/-- Its image is the stabiliser of the vertex in the tree of the parent. -/
theorem exists_toParent_eq_iff (x : V) (z : Ext hD) :
    (∃ g, 𝒯.toParent hD R x g = z) ↔
      z • (Development.cell 1 x : Development D 𝒯.parentFaces) = Development.cell 1 x := by
  rw [smul_eq_treeHom, ← 𝒯.mem_vertexGroup_iff_treeHom hD, ← 𝒯.range_keptToParent hD]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨_, 𝒯.toParent_keptHom hD R x u⟩

/-- An element of the group of the kept faces preserves the orientation exactly when its image in
the parent has an even number of reflections. -/
theorem mem_orientationPreserving_iff_reflectionSign (x : V) (g : 𝒯.keptGroup R x) :
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ orientationPreserving ↔
      reflectionSign hD (𝒯.toParent hD R x g) = 1 := by
  obtain ⟨_, z, rfl⟩ := g
  rw [𝒯.toParent_keptHom hD R x z]
  show (R x).extHom _ (𝒯.keptToChild x z) ∈ orientationPreserving ↔ _
  rw [(R x).extHom_mem_orientationPreserving_iff]
  have h₁ : (reflectionSign (𝒯.isInvariant_childGraph x)).comp (𝒯.keptToChild x) =
      (reflectionSign hD).comp (𝒯.keptToParent hD x) :=
    CoxeterExtension.hom_ext _ (fun k => by simp) fun g => by simp
  exact Eq.congr_left (DFunLike.congr_fun h₁ z)

namespace Representatives

variable {𝒯} {I J : Type} (r : 𝒯.Representatives I J)
  (U : J → Set (OnePoint ℂ)) (f : J → OnePoint ℂ → OnePoint ℂ)

/-- The gluing data of the representatives with the given discs and maps. -/
abbrev gluingData : GluingData I J where
  G i := 𝒯.keptGroup R (r.vert i)
  piece := r.piece
  U := U
  τ := r.τ
  f := f

/-- The groups of the representatives in the reflection group of the parent. -/
def vertexHom (i : I) : (r.gluingData R U f).G i →* Ext hD := 𝒯.toParent hD R (r.vert i)

/-- The crossing of the edge of a disc. -/
def crossing (j : J) : Ext hD := incl hD (r.move j)⁻¹

/-- The vertex of a representative in the tree of the parent. -/
def cellVert (i : I) : Development D 𝒯.parentFaces := Development.cell 1 (r.vert i)

/-- The crossing leads to the vertex across the edge. -/
theorem inv_crossing_smul (j : J) :
    (r.crossing hD j)⁻¹ • r.cellVert (r.piece (r.τ j)) =
      (Development.cell 1 (r.edge j).2 : Development D 𝒯.parentFaces) := by
  rw [crossing, map_inv, inv_inv, cellVert, incl_smul_cell, ← r.edge_fst]
  exact congrArg (Development.cell 1) (congrArg Prod.fst (r.move_edge j))

variable (hU : ∀ j k (z : Ext (𝒯.isInvariant_keptGraph (r.vert (r.piece j)))),
  r.piece k = r.piece j →
    (𝒯.treeHom hD (𝒯.keptToParent hD _ z) (Development.cell 1 (r.edge k).2) =
        Development.cell 1 (r.edge j).2 ↔
      sphereMap (𝒯.keptHom R _ z) '' U k = U j))
include hU

/-- An element moves an edge to an edge exactly when it moves the disc to the disc. -/
theorem smul_edge_iff_image (j k : J) (g : (r.gluingData R U f).G (r.piece j))
    (hk : r.piece k = r.piece j) :
    r.vertexHom hD R U f _ g • (Development.cell 1 (r.edge k).2 : Development D 𝒯.parentFaces) =
        Development.cell 1 (r.edge j).2 ↔
      sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' U k = U j := by
  obtain ⟨_, z, rfl⟩ := g
  rw [vertexHom, 𝒯.toParent_keptHom hD R _ z]
  exact hU j k z hk

/-- An element is in the stabiliser of a disc exactly when it fixes the edge. -/
theorem mem_stab_iff (j : J) (g : (r.gluingData R U f).G (r.piece j)) :
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ (r.gluingData R U f).stab j ↔
      r.vertexHom hD R U f _ g • (Development.cell 1 (r.edge j).2 : Development D 𝒯.parentFaces) =
        Development.cell 1 (r.edge j).2 := by
  rw [r.smul_edge_iff_image hD R U f hU j j g rfl]
  exact ⟨And.right, fun h => ⟨g.2, h⟩⟩

/-- A disc stabiliser has infinite index when the group of the edge does. -/
theorem relIndex_stab_eq_zero (j : J)
    (h : (𝒯.edgeGroup hD (r.edge j)).relIndex (𝒯.vertexGroup hD (r.edge j).1) = 0) :
    ((r.gluingData R U f).stab j).relIndex
      ((r.gluingData R U f).G ((r.gluingData R U f).piece j)) = 0 := by
  set Gj := (r.gluingData R U f).G (r.piece j)
  set H := ((r.gluingData R U f).stab j).subgroupOf Gj
  set p : Gj →* Ext hD := r.vertexHom hD R U f (r.piece j)
  have hp : Function.Injective p := 𝒯.toParent_injective hD R _
  have hmem : ∀ z, (∃ g, p g = z) ↔ z ∈ 𝒯.vertexGroup hD (r.edge j).1 := fun z => by
    rw [r.edge_fst, 𝒯.mem_vertexGroup_iff_treeHom hD]
    exact 𝒯.exists_toParent_eq_iff hD R _ z
  have htop : (⊤ : Subgroup Gj).map p = 𝒯.vertexGroup hD (r.edge j).1 := by
    ext z
    rw [← hmem z]
    simp
  have hH : H.map p = 𝒯.edgeGroup hD (r.edge j) := by
    ext z
    rw [𝒯.mem_edgeGroup_iff_treeHom hD, ← 𝒯.mem_vertexGroup_iff_treeHom hD, ← hmem]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, rfl⟩, (r.mem_stab_iff hD R U f hU j g).1 hg⟩
    · rintro ⟨⟨g, rfl⟩, h₂⟩
      exact ⟨g, (r.mem_stab_iff hD R U f hU j g).2 h₂, rfl⟩
  rw [← hH, ← htop, Subgroup.relIndex_map_map_of_injective _ _ hp, Subgroup.relIndex_top_right]
    at h
  exact h

variable (hf : ∀ j (z : Ext (𝒯.isInvariant_keptGraph (r.vert (r.piece j))))
  (z' : Ext (𝒯.isInvariant_keptGraph (r.vert (r.piece (r.τ j))))),
  𝒯.treeHom hD (𝒯.keptToParent hD _ z) (Development.cell 1 (r.edge j).2) =
      Development.cell 1 (r.edge j).2 →
    𝒯.keptToParent hD _ z' =
      (incl hD (r.move j))⁻¹ * 𝒯.keptToParent hD _ z * incl hD (r.move j) →
    (r.gluingData R U f).Carries j (𝒯.keptHom R _ z) (𝒯.keptHom R _ z'))
include hf

/-- An element of a disc stabiliser is carried to its conjugate across the edge. -/
theorem exists_carries_crossing (j : J) (g : (r.gluingData R U f).G (r.piece j))
    (hg : (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ (r.gluingData R U f).stab j) :
    ∃ g' : (r.gluingData R U f).G (r.piece (r.τ j)),
      (g' : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ (r.gluingData R U f).stab (r.τ j) ∧
      (r.gluingData R U f).Carries j g g' ∧
      r.vertexHom hD R U f _ g' =
        r.crossing hD j * r.vertexHom hD R U f _ g * (r.crossing hD j)⁻¹ := by
  set w := r.crossing hD j * r.vertexHom hD R U f _ g * (r.crossing hD j)⁻¹ with hw
  have hfix := (r.mem_stab_iff hD R U f hU j g).1 hg
  have hfix₁ := (𝒯.exists_toParent_eq_iff hD R _ (r.vertexHom hD R U f _ g)).1 ⟨g, rfl⟩
  obtain ⟨g', hg'⟩ := (𝒯.exists_toParent_eq_iff hD R (r.vert (r.piece (r.τ j))) w).2 (by
    rw [hw, mul_smul, mul_smul, ← cellVert, inv_crossing_smul, hfix, ← r.inv_crossing_smul hD,
      smul_inv_smul])
  have hmv : (r.crossing hD j)⁻¹ •
      (Development.cell 1 (r.edge (r.τ j)).2 : Development D 𝒯.parentFaces) =
      r.cellVert (r.piece j) := by
    rw [crossing, map_inv, inv_inv, incl_smul_cell, cellVert, ← r.edge_fst]
    exact congrArg (Development.cell 1) (congrArg Prod.snd (r.move_edge j))
  refine ⟨g', (r.mem_stab_iff hD R U f hU (r.τ j) g').2 ?_, ?_, hg'⟩
  · show 𝒯.toParent hD R _ g' • _ = _
    rw [hg', hw, mul_smul, mul_smul, hmv,
      show r.vertexHom hD R U f _ g • r.cellVert (r.piece j) = r.cellVert (r.piece j) from hfix₁,
      ← hmv, smul_inv_smul]
  · obtain ⟨_, z, rfl⟩ := g
    obtain ⟨_, z', rfl⟩ := g'
    rw [𝒯.toParent_keptHom hD R _ z'] at hg'
    rw [vertexHom, 𝒯.toParent_keptHom hD R _ z] at hfix hw
    refine hf j z z' hfix (hg'.trans ?_)
    rw [hw, crossing, map_inv, inv_inv]

/-- The stabilisers of paired discs correspond. -/
theorem exists_carries (j : J) (h : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (hh : h ∈ (r.gluingData R U f).stab j) :
    ∃ h' ∈ (r.gluingData R U f).stab ((r.gluingData R U f).τ j),
      (r.gluingData R U f).Carries j h h' := by
  obtain ⟨g', h₁, h₂, -⟩ := r.exists_carries_crossing hD R U f hU hf j ⟨h, hh.1⟩ hh
  exact ⟨_, h₁, h₂⟩

/-- **The model.**  The reflection group of the parent on its tree is a model of the gluing data,
with any normal subgroup of finite index that meets the groups without torsion and without
reversing elements. -/
theorem isTreeModel (hv : (r.gluingData R U f).IsValid) (M : Subgroup (Ext hD)) (hM : M.Normal)
    (hMi : M.FiniteIndex)
    (hgood : ∀ i (g : (r.gluingData R U f).G i), r.vertexHom hD R U f i g ∈ M →
      (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ orientationPreserving ∧
        (IsOfFinOrder g → g = 1)) :
    (r.gluingData R U f).IsTreeModel (development D 𝒯.parentFaces 𝒯.T)
      (r.vertexHom hD R U f) (r.crossing hD) r.cellVert M where
  isTree := 𝒯.isTreeDecomposition.isTree_development
  adj_smul z _ _ h := development_adj_developmentHom hD _ (fun g => 𝒯.adj_smul g) z h
  injective i := 𝒯.toParent_injective hD R _
  smul_vertex i g := (𝒯.exists_toParent_eq_iff hD R _ _).1 ⟨g, rfl⟩
  t_τ j := by simp [crossing, r.move_τ]
  t_conj j h h' hh hh' hc := by
    obtain ⟨g', hg', hc', he⟩ := r.exists_carries_crossing hD R U f hU hf j h hh
    suffices h' = g' by rw [this, he]
    have hV := hv.isJordanDisc (r.τ j)
    refine Subtype.ext (inv_mul_eq_one.1 ?_).symm
    have hfix : ∀ y ∈ U (r.τ j),
        sphereMap ((g' : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ * h') y = y := fun y hy => by
      have hx : f (r.τ j) y ∈ U j := by
        have := hv.mapsTo (r.τ j) hy
        rwa [hv.τ_τ] at this
      have hy' : f j (f (r.τ j) y) = y := by
        have := hv.leftInv (r.τ j) y hy
        rwa [hv.τ_τ] at this
      have e₁ := (hc _ hx).symm.trans (hc' _ hx)
      change sphereMap _ (f j _) = sphereMap _ (f j _) at e₁
      rw [hy'] at e₁
      rw [sphereMap_mul, e₁, sphereMap_inv_apply]
    refine eq_one_of_fixes_frontier hV.isOpen hV.isConnected.nonempty hV.exterior_nonempty
      hV.exists_three_mem_frontier (fun y hy => ?_) ((image_congr hfix).trans (image_id' _))
    exact (isClosed_eq (continuous_sphereMap _) continuous_id).closure_subset_iff.2 hfix hy.1
  adj j := by
    show (development D _ 𝒯.T).Adj _ ((r.crossing hD j)⁻¹ • r.cellVert (r.piece (r.τ j)))
    rw [inv_crossing_smul]
    exact ⟨1, _, _, r.adj j, congrArg (Development.cell 1) (r.edge_fst j).symm, rfl⟩
  image_eq j k g hk h := by
    refine (r.smul_edge_iff_image hD R U f hU j k g hk).1 ?_
    rw [← inv_crossing_smul, ← inv_crossing_smul]
    exact h
  normal := hM
  finiteIndex := hMi
  good := hgood

/-- The model given by an invariant colouring of the parent faces with finitely many colours. -/
theorem isTreeModel_of_colouring (hv : (r.gluingData R U f).IsValid) {C : Type} [Finite C]
    (c : F → C) (hc : ∀ (g : G) (u : F), c (g • u) = c u)
    (hne : ∀ u u', D.Adj u u' → c u ≠ c u') :
    (r.gluingData R U f).IsTreeModel (development D 𝒯.parentFaces 𝒯.T)
      (r.vertexHom hD R U f) (r.crossing hD) r.cellVert (colourHom hD c hc).ker := by
  refine r.isTreeModel hD R U f hU hf hv _ (MonoidHom.normal_ker _) inferInstance fun i g hg => ?_
  refine ⟨(𝒯.mem_orientationPreserving_iff_reflectionSign hD R _ g).2
    (reflectionSign_eq_one_of_colour hD c hc hg), fun hfin => ?_⟩
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  refine 𝒯.toParent_injective hD R _ ?_
  rw [map_one]
  exact eq_one_of_pow_eq_one_of_colour hD c hc hne 𝒯.torsionFree hg hn.ne'
    (by rw [← map_pow]; exact (congrArg _ hgn).trans (map_one _))

/-- **The model exists**: the parent faces of a tree of pieces have a colouring. -/
theorem exists_isTreeModel (hv : (r.gluingData R U f).IsValid) :
    ∃ M : Subgroup (Ext hD), (r.gluingData R U f).IsTreeModel (development D 𝒯.parentFaces 𝒯.T)
      (r.vertexHom hD R U f) (r.crossing hD) r.cellVert M := by
  obtain ⟨n, c, hne, hc⟩ := 𝒯.exists_colouring_old
  exact ⟨_, r.isTreeModel_of_colouring hD R U f hU hf hv c hc hne⟩

omit hf in
/-- **The model is complete.** -/
theorem isComplete :
    GluingData.IsTreeModel.IsComplete (r.gluingData R U f) (development D 𝒯.parentFaces 𝒯.T)
      (r.vertexHom hD R U f) (r.crossing hD) r.cellVert where
  exists_eq i w hw := (𝒯.exists_toParent_eq_iff hD R _ w).2 hw
  eq_of_smul_eq i i' w hw := by
    rw [cellVert, cellVert, smul_eq_treeHom, treeHom, developmentHom_cell,
      Development.cell_eq_cell] at hw
    exact r.eq_of_smul_vert i i' _ hw.1
  exists_vert a := Quotient.inductionOn a fun ⟨c, x⟩ => by
    obtain ⟨i, g, rfl⟩ := r.exists_vert x
    refine ⟨i, SemidirectProduct.inl c * incl hD g, ?_⟩
    rw [mul_smul, cellVert, incl_smul_cell, smul_eq_treeHom, treeHom, developmentHom_cell]
    simp
    rfl
  exists_edge a b hab := by
    obtain ⟨c, x, y, hxy, rfl, rfl⟩ := hab
    obtain ⟨j, g, hg⟩ := r.exists_edge x y hxy
    refine ⟨j, SemidirectProduct.inl c * incl hD g, ?_, ?_⟩
    · rw [mul_smul, cellVert, incl_smul_cell, ← r.edge_fst,
        show g • (r.edge j).1 = x from congrArg Prod.fst hg, smul_eq_treeHom, treeHom,
        developmentHom_cell]
      simp
    · rw [mul_smul, inv_crossing_smul, incl_smul_cell,
        show g • (r.edge j).2 = y from congrArg Prod.snd hg, smul_eq_treeHom, treeHom,
        developmentHom_cell]
      simp
  smul_eq j k g hk h := by
    show _ • (r.crossing hD k)⁻¹ • r.cellVert (r.piece (r.τ k)) =
      (r.crossing hD j)⁻¹ • r.cellVert (r.piece (r.τ j))
    rw [inv_crossing_smul, inv_crossing_smul]
    exact (r.smul_edge_iff_image hD R U f hU j k g hk).2 h

end Representatives

end Manifold3.Pattern.TreeOfPieces
