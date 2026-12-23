/-
A signed homeomorphism of pieces from an isomorphism of their groups that matches the boundary.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.PathHom
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.IBundle.BoundaryPairing
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Homeomorph
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceSpace.BoundaryColours
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceSpace.Follows

/-!
# Pieces with matching groups

An isomorphism of the groups of two pieces that carries the groups of chosen boundary components,
read along paths, to one another, keeps their colours and multiplies their pairings by a sign is
induced by a homeomorphism with that sign.

## Main results

* `LowDimensionalTopology.signedHomeo_of_mulEquiv`.
-/

open Set Topology
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.BoundarySign
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open Manifold3 (tetrahedraSpace)
open NormalSurfaces (tetraList)
open NormalSurfaces.Conjugacy (mem_tetrahedraSpace labelPoint_mem mem_faceSet)
open Canon (manifoldBoundary)

noncomputable section

namespace LowDimensionalTopology

namespace IsPiece

variable {x : PieceInput} (hx : IsPiece x)

/-- A class of sides in the boundary of a piece. -/
def classToBoundary (v : ℕ) :
    C(classSpace x.1.1 (sideList x.1) v, manifoldBoundary 3 x.space) :=
  ⟨fun p => hx.boundaryEquiv.symm (classInclusion x.1.1 (sideList x.1) v p),
    hx.boundaryEquiv.symm.continuous.comp (classInclusion _ _ _).continuous⟩

variable {v : ℕ} (hv : SameMember x.sides v v)
include hv

/-- A boundary point comes from the class of a label exactly when it is joined to the label. -/
theorem mem_classSpace_iff_joined (p : manifoldBoundary 3 x.space) :
    (hx.boundaryEquiv p : Fin (x.1.1 + 1) → ℝ) ∈ classSpace x.1.1 (sideList x.1) v ↔
      Joined (hx.boundaryPoint hv) p := by
  rw [mem_classSpace_iff hx.isSignedSurface hv]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := h.map hx.boundaryEquiv.symm.continuous
    rwa [hx.boundaryEquiv.symm_apply_apply] at h'
  · have h' := h.map hx.boundaryEquiv.continuous
    rwa [Homeomorph.apply_symm_apply] at h'

/-- A point of a class is joined to its label. -/
theorem joined_classToBoundary (z : classSpace x.1.1 (sideList x.1) v) :
    Joined (hx.boundaryPoint hv) (hx.classToBoundary v z) := by
  refine (hx.mem_classSpace_iff_joined hv _).1 ?_
  rw [classToBoundary, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]
  exact z.2

/-- Paths in the boundary between points of a class lie in the class. -/
theorem exists_path_classToBoundary {z w : classSpace x.1.1 (sideList x.1) v}
    (δ : Path (hx.classToBoundary v z) (hx.classToBoundary v w)) :
    ∃ δ' : Path z w, ∀ t, hx.classToBoundary v (δ' t) = δ t := by
  have hmem : ∀ t, (hx.boundaryEquiv (δ t) : Fin (x.1.1 + 1) → ℝ) ∈
      classSpace x.1.1 (sideList x.1) v := fun t => (hx.mem_classSpace_iff_joined hv _).2
    ((hx.joined_classToBoundary hv z).trans ⟨(δ.subpath 0 t).cast δ.source.symm rfl⟩)
  refine ⟨{ toFun := fun t => ⟨_, hmem t⟩
            continuous_toFun := by fun_prop
            source' := Subtype.ext
              ((congrArg (fun p => (hx.boundaryEquiv p : Fin (x.1.1 + 1) → ℝ)) δ.source).trans
                rfl)
            target' := Subtype.ext
              ((congrArg (fun p => (hx.boundaryEquiv p : Fin (x.1.1 + 1) → ℝ)) δ.target).trans
                rfl) },
    fun t => hx.boundaryEquiv.symm_apply_apply (δ t)⟩

omit hv in
/-- The group of a class read along a path, through the boundary. -/
theorem pathHom_classToSpace (z : classSpace x.1.1 (sideList x.1) v) {a : x.space}
    (γ : Path a (x.classToSpace v z)) (p : FundamentalGroup _ z) :
    pathHom (x.classToSpace v) z γ p = fundamentalGroupMulEquivOfPath γ.symm
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, x.space)) _
        (FundamentalGroup.map (hx.classToBoundary v) z p)) := by
  rw [pathHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_eq]
  have h := FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply γ.symm
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, x.space)) _
      (FundamentalGroup.map (hx.classToBoundary v) z p))
  rw [Path.symm_symm] at h
  refine Eq.trans ?_ h.symm
  induction p using Path.Homotopic.Quotient.ind with | mk p => rfl

/-- **The group of a class read along a path is the peripheral group of its component.** -/
theorem range_pathHom_classToSpace (z : classSpace x.1.1 (sideList x.1) v) {a : x.space}
    (γ : Path a (x.classToSpace v z)) :
    (pathHom (x.classToSpace v) z γ).range =
      FundamentalGroup.peripheralSubgroupB (manifoldBoundary 3 x.space)
        (hx.classToBoundary v z) γ.symm := by
  have key := hx.pathHom_classToSpace z γ
  ext g
  refine Iff.trans ?_ (mem_peripheralSubgroupB_iff (s := manifoldBoundary 3 x.space)
    (a := hx.classToBoundary v z) (γ := γ.symm)).symm
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, (key p).symm⟩
  · rintro ⟨l, rfl⟩
    obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective l
    obtain ⟨δ', hδ'⟩ := hx.exists_path_classToBoundary hv δ
    have hmap : FundamentalGroup.map (hx.classToBoundary v) z
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ')) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) :=
      congrArg (fun q => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
        (Path.ext (funext hδ') : δ'.map (hx.classToBoundary v).continuous = δ)
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ'), (key _).trans ?_⟩
    rw [hmap]
    rfl

omit hv in
/-- A class lies on the boundary in the component of its label. -/
theorem mem_connectedComponent_boundaryPoint (hv : SameMember x.sides v v)
    (z : classSpace x.1.1 (sideList x.1) v) :
    hx.classToBoundary v z ∈ connectedComponent (hx.boundaryPoint hv) :=
  pathComponent_subset_component _ (hx.joined_classToBoundary hv z)

/-- The colour of a point of a class is the colour of its label. -/
theorem boundaryColour_classToBoundary (z : classSpace x.1.1 (sideList x.1) v) :
    hx.boundaryColour (hx.classToBoundary v z) = x.2.2.getD v 0 := by
  rw [hx.boundaryColour_eq_of_mem_connectedComponent
    (hx.mem_connectedComponent_boundaryPoint hv z)]
  obtain ⟨-, -, u, hu, hvu, -⟩ := id hv
  exact (hx.boundaryColour_eq hu (mem_tetrahedraSpace.2 ⟨u, List.mem_singleton_self u,
    mem_faceSet.1 (labelPoint_mem hv.1 hvu)⟩)).trans (hx.colour_side u hu v hvu).symm

omit hv in
/-- Points in classes of labels that meet every walk once meet every component once. -/
theorem bijective_mk_classToBoundary {ι : Type} {v : ι → ℕ}
    (hv : ∀ j, SameMember x.sides (v j) (v j))
    (hall : ∀ w, SameMember x.sides w w → ∃! j, ∃ l, isWalk x.sides (v j) w l)
    (z : ∀ j, classSpace x.1.1 (sideList x.1) (v j)) :
    Function.Bijective fun j => ConnectedComponents.mk (hx.classToBoundary (v j) (z j)) := by
  have := hx.compactSpace
  have := (hx.isOrientableManifold.1.isClosedTopologicalManifold_boundary
    (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  constructor
  · intro i j h
    have hj : Joined (hx.classToBoundary (v j) (z j)) (hx.classToBoundary (v i) (z i)) := by
      have h' := ConnectedComponents.coe_eq_coe'.1 h
      rwa [← pathComponent_eq_connectedComponent] at h'
    have h' := (((hx.joined_classToBoundary (hv j) (z j)).trans hj).trans
      (hx.joined_classToBoundary (hv i) (z i)).symm).symm.map hx.boundaryEquiv.continuous
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at h'
    exact (hall (v j) (hv j)).unique ((joined_iff_exists_walk _ _).1 h')
      ⟨[v j], isWalk_singleton.2 ⟨rfl, rfl, hv j⟩⟩
  · intro c
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨w, hw, hp⟩ := hx.exists_label_mem_connectedComponent p
    obtain ⟨j, hl, -⟩ := hall w hw
    have h' : Joined (hx.classToBoundary (v j) (z j)) (hx.boundaryPoint hw) :=
      (hx.joined_classToBoundary (hv j) (z j)).symm.trans
        (((joined_iff_exists_walk (hv j) hw).2 hl).map hx.boundaryEquiv.symm.continuous)
    refine ⟨j, ConnectedComponents.coe_eq_coe'.2 ?_⟩
    rw [connectedComponent_eq hp]
    exact connectedComponent_eq (pathComponent_subset_component _ h') ▸ mem_connectedComponent

end IsPiece

/-- Labels joined by a walk have one class. -/
theorem classList_eq_of_walk {n : ℕ} {U : List (List ℕ)} {v w : ℕ} {l : List ℕ}
    (h : isWalk (n, U) v w l) : classList n U v = classList n U w := by
  refine List.filter_congr fun u _ => decide_eq_decide.2 ?_
  exact exists_congr fun p => and_congr_right fun _ =>
    ⟨fun ⟨_, hl⟩ => ⟨_, (isWalk_append (isWalk_reverse h).1 hl).1⟩,
      fun ⟨_, hl⟩ => ⟨_, (isWalk_append h hl).1⟩⟩

/-- A homeomorphism carries the loops of a component read along a path to those of its partner. -/
theorem map_equivOfPath_symm_boundary {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {a : M} {b : N} (h : M ≃ₜ N) (e : manifoldBoundary 3 M ≃ₜ manifoldBoundary 3 N)
    (he : ∀ z : manifoldBoundary 3 M, h z = e z) (P : Path (h a) b) {z : manifoldBoundary 3 M}
    {w : manifoldBoundary 3 N} (γ : Path a z) (γ' : Path b w) (δ : Path (e z) w)
    (hδ : Path.Homotopic ((γ.symm.map h.continuous).trans P)
      (((δ.map continuous_subtype_val).trans γ'.symm).cast (he z) rfl))
    (l : FundamentalGroup (manifoldBoundary 3 M) z) :
    fundamentalGroupMulEquivOfPath P (FundamentalGroup.map (h : C(M, N)) a
        (fundamentalGroupMulEquivOfPath γ.symm
          (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M)) z l))) =
      fundamentalGroupMulEquivOfPath γ'.symm
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, N)) w
          (fundamentalGroupMulEquivOfPath δ (FundamentalGroup.map
            (e : C(manifoldBoundary 3 M, manifoldBoundary 3 N)) z l))) := by
  refine (map_equivOfPath_boundary h e he P γ.symm γ'.symm (Path.refl b) δ
    (hδ.trans ⟨((Path.Homotopy.refl _).hcomp (Path.Homotopy.transRefl _).symm).pathCast _ _⟩)
    l).trans ?_
  exact (congrArg₂ (· * ·) (one_mul _) inv_one).trans (mul_one _)

/-- Maps that commute carry transported loops to transported loops. -/
theorem map_equivOfPath_map_of_comm {A B C D : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] {g : C(A, B)} {i : C(A, C)} {j : C(B, D)}
    {F : C(C, D)} (h : ∀ p, j (g p) = F (i p)) {a : A} {b : B} (δ' : Path (g a) b)
    (δ : Path (F (i a)) (j b)) (hδ : ∀ t, j (δ' t) = δ t) (p : FundamentalGroup A a) :
    FundamentalGroup.map j b (fundamentalGroupMulEquivOfPath δ' (FundamentalGroup.map g a p)) =
      fundamentalGroupMulEquivOfPath δ
        (FundamentalGroup.map F (i a) (FundamentalGroup.map i a p)) := by
  obtain ⟨η, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  refine congrArg (fun r => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r))
    (show (δ'.symm.trans ((η.map g.continuous).trans δ')).map j.continuous =
      δ.symm.trans (((η.map i.continuous).map F.continuous).trans δ) from ?_)
  refine Path.ext (funext fun t => ?_)
  simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
  split_ifs <;> first | exact hδ _ | exact h _

/-- A homeomorphism that induces an isomorphism of the groups multiplies the pairing of a component
by the sign by which the isomorphism multiplies it. -/
theorem classPairing_comap_eq_of_mulEquiv {x y : PieceInput} (hx : IsPiece x) (hy : IsPiece y)
    {H : x.space ≃ₜ y.space} {f : manifoldBoundary 3 x.space ≃ₜ manifoldBoundary 3 y.space}
    (hf : ∀ p : manifoldBoundary 3 x.space, H p = f p) {v v' : ℕ} (hv : SameMember x.sides v v)
    (hv' : SameMember y.sides v' v')
    (hj : Joined (labelVertex hv') (hx.sideMap hy H (labelVertex hv)))
    {a : x.space} {b : y.space} {P : Path (H a) b}
    {ψ : FundamentalGroup x.space a ≃* FundamentalGroup y.space b}
    (hψ : ∀ g, ψ g = fundamentalGroupMulEquivOfPath P
      (FundamentalGroup.map (H : C(x.space, y.space)) a g))
    {z : classSpace x.1.1 (sideList x.1) v} {z' : classSpace y.1.1 (sideList y.1) v'}
    (γ : Path a (x.classToSpace v z)) (γ' : Path b (y.classToSpace v' z'))
    {δ : Path (f (hx.classToBoundary v z)) (hy.classToBoundary v' z')}
    (hδ : Path.Homotopic ((γ.symm.map H.continuous).trans P)
      (((δ.map continuous_subtype_val).trans γ'.symm).cast (hf (hx.classToBoundary v z)) rfl))
    (q : ∀ p, Path z p) (q' : ∀ p, Path z' p) {e : Bool}
    (hform : ∀ Ψ : FundamentalGroup _ z →* FundamentalGroup _ z',
      (∀ p, pathHom _ z' γ' (Ψ p) = ψ (pathHom _ z γ p)) → ∀ c c',
      cupPairing (tetraList x.1) x.2.1 (sideList x.1) (classLabel q) (c.comp Ψ) (c'.comp Ψ) =
        signOf e * cupPairing (tetraList y.1) y.2.1 (sideList y.1) (classLabel q') c c')
    (σ τ : PathTransport (tetrahedraSpace y.sides) (Multiplicative ℤ)) :
    x.classPairing v (σ.comap (hx.sideMap hy H : C(_, _)))
        (τ.comap (hx.sideMap hy H : C(_, _))) = signOf e * y.classPairing v' σ τ := by
  obtain ⟨g, hg⟩ := exists_classHomeomorph hx.isSignedSurface hy.isSignedSurface
    (hx.sideMap hy H) hv hv' hj
  let gC : C(classSpace x.1.1 (sideList x.1) v, classSpace y.1.1 (sideList y.1) v') := g
  let G : C(tetrahedraSpace x.sides, tetrahedraSpace y.sides) := hx.sideMap hy H
  have hgb : ∀ p, hy.classToBoundary v' (gC p) = f (hx.classToBoundary v p) := fun p => by
    refine (congrArg hy.boundaryEquiv.symm ((hg p).trans (coe_sideMap_boundary H f hf _))).trans ?_
    exact hy.boundaryEquiv.symm_apply_apply _
  obtain ⟨δ', hδ'⟩ := hy.exists_path_classToBoundary hv'
    (δ.cast (hgb z) rfl : Path (hy.classToBoundary v' (gC z)) (hy.classToBoundary v' z'))
  have hloop := map_equivOfPath_map_of_comm (i := hx.classToBoundary v)
    (F := (f : C(manifoldBoundary 3 x.space, manifoldBoundary 3 y.space))) hgb δ' δ
    fun t => hδ' t
  let Ψ : FundamentalGroup _ z →* FundamentalGroup _ z' :=
    (fundamentalGroupMulEquivOfPath δ').toMonoidHom.comp (FundamentalGroup.map gC z)
  have hΨ : ∀ p, pathHom _ z' γ' (Ψ p) = ψ (pathHom _ z γ p) := fun p => by
    rw [hx.pathHom_classToSpace, hψ]
    refine (hy.pathHom_classToSpace z' γ' (Ψ p)).trans (Eq.trans ?_
      (map_equivOfPath_symm_boundary H f hf P (z := hx.classToBoundary v z)
        (w := hy.classToBoundary v' z') γ γ' δ hδ
        (FundamentalGroup.map (hx.classToBoundary v) z p)).symm)
    exact congrArg _ (congrArg _ (hloop p))
  have hσ : ∀ σ : PathTransport (tetrahedraSpace y.sides) (Multiplicative ℤ),
      loopValueHom ((σ.comap G).comap (classInclusion x.1.1 (sideList x.1) v)) z =
        (loopValueHom (σ.comap (classInclusion y.1.1 (sideList y.1) v')) z').comp Ψ :=
    fun σ => by
      rw [loopValueHom_comap_comap G gC hg]
      exact MonoidHom.ext fun p => (loopValueHom_equivOfPath _ δ' _).symm
  refine (classPairing_eq_cupPairing hx hv q (σ.comap G) (τ.comap G)).trans ?_
  rw [hσ, hσ, hform Ψ hΨ]
  exact congrArg (signOf e * ·) (classPairing_eq_cupPairing hy hv' q' σ τ).symm

/-- **An isomorphism of the groups of two pieces that carries the groups of their boundary
components to one another, keeps the colours and multiplies the pairings by a sign is that of a
homeomorphism with the sign.** -/
theorem signedHomeo_of_mulEquiv {x y : PieceInput} (hx : IsPiece x) (hy : IsPiece y) {k : ℕ}
    [NeZero k] {v v' : Fin k → ℕ} (hv : ∀ j, SameMember x.sides (v j) (v j))
    (hv' : ∀ j, SameMember y.sides (v' j) (v' j))
    (hall : ∀ w, SameMember x.sides w w → ∃! j, ∃ l, isWalk x.sides (v j) w l)
    (hall' : ∀ w, SameMember y.sides w w → ∃! j, ∃ l, isWalk y.sides (v' j) w l)
    {a : x.space} {b : y.space} (ψ : FundamentalGroup x.space a ≃* FundamentalGroup y.space b)
    (z : ∀ j, classSpace x.1.1 (sideList x.1) (v j))
    (z' : ∀ j, classSpace y.1.1 (sideList y.1) (v' j))
    (γ : ∀ j, Path a (x.classToSpace (v j) (z j)))
    (γ' : ∀ j, Path b (y.classToSpace (v' j) (z' j)))
    (hper : ∀ j, (pathHom _ (z j) (γ j)).range.map ψ.toMonoidHom =
      (pathHom _ (z' j) (γ' j)).range)
    (q : ∀ j p, Path (z j) p) (q' : ∀ j p, Path (z' j) p) {e : Bool}
    (hcol : ∀ j, x.2.2.getD (v j) 0 = y.2.2.getD (v' j) 0)
    (hform : ∀ j (Ψ : FundamentalGroup _ (z j) →* FundamentalGroup _ (z' j)),
      (∀ p, pathHom _ (z' j) (γ' j) (Ψ p) = ψ (pathHom _ (z j) (γ j) p)) → ∀ c c',
      cupPairing (tetraList x.1) x.2.1 (sideList x.1) (classLabel (q j)) (c.comp Ψ) (c'.comp Ψ) =
        signOf e * cupPairing (tetraList y.1) y.2.1 (sideList y.1) (classLabel (q' j)) c c') :
    SignedHomeo x y e := by
  have := hx.compactSpace
  have := hy.compactSpace
  have := hx.connectedSpace
  have := hy.connectedSpace
  have ha := hx.bijective_mk_classToBoundary hv hall z
  obtain ⟨H, f, hf, P, hψ, hδ⟩ := exists_homeomorph_of_boundary_pairing hx.isIrreducible
    hy.isIrreducible hx.isOrientableManifold hy.isOrientableManifold hx.isPi1Injective
    hy.isPi1Injective hx.isEmpty_sphere ψ (fun j => hx.classToBoundary (v j) (z j))
    (fun j => (γ j).symm) (fun j => hy.classToBoundary (v' j) (z' j)) (fun j => (γ' j).symm) ha
    (hy.bijective_mk_classToBoundary hv' hall' z') fun j => by
      rw [← hx.range_pathHom_classToSpace (hv j), ← hy.range_pathHom_classToSpace (hv' j)]
      exact hper j
  choose δ hδ using hδ
  refine ⟨H, (keepsColours_iff_boundaryColour hx hy H).2 fun p => ?_,
    hasSign_of_forall_classPairing hx hy H fun w w' hw hw' hj σ τ => ?_⟩
  · obtain ⟨j, hp⟩ := ha.2 (.mk p)
    have hp' : p ∈ connectedComponent (hx.classToBoundary (v j) (z j)) :=
      ConnectedComponents.coe_eq_coe'.1 hp.symm
    rw [show boundaryImage H p = f p from Subtype.ext (hf p),
      hx.boundaryColour_eq_of_mem_connectedComponent hp', hx.boundaryColour_classToBoundary (hv j),
      hy.boundaryColour_eq_of_mem_connectedComponent
        (f.continuous.mapsTo_connectedComponent _ hp'),
      ← hy.boundaryColour_eq_of_mem_connectedComponent
        (pathComponent_subset_component _ ⟨δ j⟩),
      hy.boundaryColour_classToBoundary (hv' j)]
    exact (hcol j).symm
  obtain ⟨j, ⟨l, hl⟩, -⟩ := hall w hw
  have hjj : Joined (labelVertex (hv' j)) (hx.sideMap hy H (labelVertex (hv j))) := by
    have h1 : Joined (hy.boundaryPoint (hv' j)) (f (hx.boundaryPoint (hv j))) :=
      ((hy.joined_classToBoundary (hv' j) (z' j)).trans ⟨(δ j).symm⟩).trans
        ((hx.joined_classToBoundary (hv j) (z j)).symm.map f.continuous)
    have h2 := h1.map hy.boundaryEquiv.continuous
    rw [Homeomorph.apply_symm_apply] at h2
    rwa [coe_sideMap_boundary H f hf]
  obtain ⟨l', hl'⟩ := (joined_iff_exists_walk (hv' j) hw').1 (hjj.trans
    ((((joined_iff_exists_walk (hv j) hw).2 ⟨l, hl⟩).map (hx.sideMap hy H).continuous).trans
      hj.symm))
  rw [PieceInput.classPairing, PieceInput.classPairing, ← classList_eq_of_walk hl,
    ← classList_eq_of_walk hl']
  exact classPairing_comap_eq_of_mulEquiv hx hy hf (hv j) (hv' j) hjj hψ (γ j) (γ' j) (hδ j)
    (q j) (q' j) (hform j) σ τ

end LowDimensionalTopology

end
