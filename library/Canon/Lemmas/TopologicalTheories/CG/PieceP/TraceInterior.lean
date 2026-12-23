/-
The interior of a trace without the sphere: connectedness, charts and one turn of the handle.
-/
import Canon.Lemmas.TopologicalTheories.CG.PieceP.DiscComplement
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.TraceComplement

/-!
# The interior of the trace without the sphere

Let `Q` be a compact connected 4-manifold with a slice disc `D`.  The complement of `D` is path
connected, and so is the interior of the trace without the sphere, which is modelled on convex
sets and contains the turns of the punctured handle: so a cocycle of the complement of the sphere
with a loop value on the turns has cyclic covers over it (`FarTopology.CG.exists_degreeTower`).

## Main results

* `FarTopology.CG.pathConnectedSpace_compl_disc`, `FarTopology.CG.pathConnectedSpace_traceInterior`,
  `FarTopology.CG.convexModel_traceInterior`, `FarTopology.CG.isOpenEmbedding_traceInterior`,
  `FarTopology.CG.exists_traceInterior_loop`.
* `FarTopology.CG.exists_isOpenEmbedding_traceDiscPart`: the part over the filling.
-/

open Set Metric Topology Function TopManifold TopManifold.SolidTorusGluing AlgebraicTopology
  SingularSimplex CassonGordon
open scoped Manifold unitInterval

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

/-- The complement of a slice disc is path connected. -/
theorem pathConnectedSpace_compl_disc {Q Y : Type} [TopologicalSpace Q] [CompactSpace Q]
    [ConnectedSpace Q] [MetricSpace Y] (hQ : IsTopologicalManifold 4 Q) {e : C(Y, Q)}
    (he : IsEmbedding e) (heb : range e = boundary 4 Q) {D K : Set Q} (hD : IsSliceDisc D K) :
    PathConnectedSpace ↥Dᶜ := by
  have := pathConnectedSpace_discComplement hQ hD
  have := (discComplementHomeomorph D).surjective.pathConnectedSpace
    (discComplementHomeomorph D).continuous
  obtain ⟨h, -⟩ := exists_homotopyEquiv_interior_compl (e := e) hQ he heb hD.isProperSubmanifold.2.1
  obtain ⟨H⟩ := h.right_inv
  have hj : ∀ x : ↥Dᶜ, Joined (h.toFun (h.invFun x)) x := fun x => ⟨H.evalAt x⟩
  refine ⟨PathConnectedSpace.nonempty.map h.toFun, fun x y =>
    (hj x).symm.trans (Joined.trans ?_ (hj y))⟩
  exact ⟨(PathConnectedSpace.somePath (h.invFun x) (h.invFun y)).map h.toFun.continuous⟩

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {Q : Type} [TopologicalSpace Q] [CompactSpace Q]
  {e : C(Sphere₃, Q)} {D : Set Q} {k : Fin 1 × Circle → Sphere₃}
  (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e) (heb : range e = boundary 4 Q)
  (hD : IsSliceDisc D (e '' range k)) (hk : ∀ i t, k (i, Circle.exp t) = L i t)

include hQ he heb

/-- The points of the filling off its boundary and off the disc are in the interior of the trace
off the sphere. -/
theorem inlMap_mem_traceInterior {x : Q} (hxb : x ∉ boundary 4 Q) (hxD : x ∉ D) :
    inlMap (e ∘ T.circleTubeMap) handleTorus x ∈ traceInterior T e D := by
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  have hl := (isClosedEmbedding_inlMap hQ hj isTopologicalManifold_handle
    isEmbedding_handleTorus).injective
  have hr : ∀ p, inlMap (e ∘ T.circleTubeMap) handleTorus x ≠ inrMap _ _ p := fun p h => by
    obtain ⟨q, -, hq, -⟩ :=
      (inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).1 h
    exact hxb (hq ▸ heb.subset (mem_range_self _))
  rw [traceInterior, boundary_glued hQ hj ((range_comp_subset_range _ _).trans heb.subset)
    isTopologicalManifold_handle isEmbedding_handleTorus range_handleTorus_subset]
  rintro ((⟨x', hx', h⟩ | ⟨p, -, h⟩) | (⟨x', hx', h⟩ | ⟨p, -, h⟩))
  · exact hxb (hl h ▸ hx'.1)
  · exact hr p h.symm
  · exact hxD (hl h ▸ hx')
  · exact hr p h.symm

/-- **The part of the filling without the disc** lies openly in the interior of the trace without
the sphere. -/
theorem exists_isOpenEmbedding_traceDiscPart (hD : IsClosed D) {A : Set Q}
    (hA : A = (boundary 4 Q ∪ D)ᶜ) :
    ∃ φ : C(↥A, ↥(traceInterior T e D)), IsOpenEmbedding φ ∧ (∀ x, (φ x).1 = inlMap _ _ x.1) ∧
      range φ = traceDiscPart T e D := by
  subst hA
  have := hQ.t2Space
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  set l := inlMap (e ∘ T.circleTubeMap) handleTorus
  have hl : IsClosedEmbedding l :=
    isClosedEmbedding_inlMap hQ hj isTopologicalManifold_handle isEmbedding_handleTorus
  have hr : IsClosedEmbedding (inrMap (e ∘ T.circleTubeMap) handleTorus) :=
    isClosedEmbedding_inrMap hQ hj isTopologicalManifold_handle isEmbedding_handleTorus
  have hmem : ∀ x : ↥(boundary 4 Q ∪ D)ᶜ, l x ∈ traceInterior T e D := fun x =>
    inlMap_mem_traceInterior hQ he heb (fun h => x.2 (Or.inl h)) fun h => x.2 (Or.inr h)
  have hrange : range (fun x => (⟨l x.1, hmem x⟩ : ↥(traceInterior T e D))) =
      traceDiscPart T e D := Set.ext fun y =>
    ⟨fun ⟨x, hx⟩ => ⟨x.1, x.2, congrArg Subtype.val hx⟩,
      fun ⟨x, hx, hxy⟩ => ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have hopen : IsOpen (l '' (boundary 4 Q ∪ D)ᶜ) := by
    rw [show l '' (boundary 4 Q ∪ D)ᶜ = (range (inrMap (e ∘ T.circleTubeMap) handleTorus) ∪
      l '' (boundary 4 Q ∪ D))ᶜ from Set.ext fun y => ?_]
    · exact (hr.isClosed_range.union (hl.isClosedMap _ ((isClosed_boundary_of_forall_exists_chart
        hQ.exists_halfSpace_chart).union hD))).isOpen_compl
    constructor
    · rintro ⟨x, hx, rfl⟩ (⟨p, hp⟩ | ⟨x', hx', hxx⟩)
      · obtain ⟨q, -, hq, -⟩ :=
          (inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).1 hp.symm
        exact hx (Or.inl (hq ▸ heb.subset (mem_range_self _)))
      · exact hx (hl.injective hxx ▸ hx')
    · intro hy
      rcases GluedSpace.exists_inl_or_inr y with ⟨x, rfl⟩ | ⟨p, rfl⟩
      · exact ⟨x, fun hx => hy (Or.inr ⟨x, hx, rfl⟩), rfl⟩
      · exact absurd (Or.inl ⟨p, rfl⟩) hy
  exact ⟨⟨fun x => ⟨l x.1, hmem x⟩, (l.continuous.comp continuous_subtype_val).subtype_mk hmem⟩,
    ⟨IsEmbedding.of_comp ((l.continuous.comp continuous_subtype_val).subtype_mk hmem)
      continuous_subtype_val (hl.isEmbedding.comp IsEmbedding.subtypeVal),
      hrange ▸ hopen.preimage continuous_subtype_val⟩, fun _ => rfl, hrange⟩

include hD hk

/-- The interior of the trace without the sphere is modelled on the Euclidean space. -/
theorem convexModel_traceInterior (x : ↥(traceInterior T e D)) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 4))), Convex ℝ C ∧
      ∃ Φ : OpenPartialHomeomorph ↥(traceInterior T e D) C, x ∈ Φ.source := by
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  have hM := isTopologicalManifold_glued hQ hj ((range_comp_subset_range _ _).trans heb.subset)
    isTopologicalManifold_handle isEmbedding_handleTorus range_handleTorus_subset
  exact convexModel_compl hM
    ((isClosed_boundary_of_forall_exists_chart hM.exists_halfSpace_chart).union
      (hasFlatChartAt_traceSphere hQ he heb hD hk).1) subset_union_left x

/-- The interior of the trace without the sphere is open in the complement of the sphere. -/
theorem isOpenEmbedding_traceInterior : IsOpenEmbedding (ContinuousMap.inclusion
    (compl_subset_compl.2 subset_union_right : traceInterior T e D ⊆ (traceSphere T e D)ᶜ)) := by
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  have hM := isTopologicalManifold_glued hQ hj ((range_comp_subset_range _ _).trans heb.subset)
    isTopologicalManifold_handle isEmbedding_handleTorus range_handleTorus_subset
  exact IsOpenEmbedding.inclusion (compl_subset_compl.2 subset_union_right)
    (((isClosed_boundary_of_forall_exists_chart hM.exists_halfSpace_chart).union
      (hasFlatChartAt_traceSphere hQ he heb hD hk).1).isOpen_compl.preimage continuous_subtype_val)

/-- **The interior of the trace without the sphere is path connected.** -/
theorem pathConnectedSpace_traceInterior [ConnectedSpace Q] :
    PathConnectedSpace ↥(traceInterior T e D) := by
  have := pathConnectedSpace_discComplement hQ hD
  set l := inlMap (e ∘ T.circleTubeMap) handleTorus
  set r := inrMap (e ∘ T.circleTubeMap) handleTorus
  have hmemV := fun x : ↥(D ∪ boundary 4 Q)ᶜ => inlMap_mem_traceInterior (T := T) (D := D) hQ he heb
    (fun h => x.2 (Or.inr h)) fun h => x.2 (Or.inl h)
  let φ : C(↥(D ∪ boundary 4 Q)ᶜ, ↥(traceInterior T e D)) :=
    ⟨fun x => ⟨l x.1, hmemV x⟩, (l.continuous.comp continuous_subtype_val).subtype_mk hmemV⟩
  obtain ⟨z₀⟩ : Nonempty ↥(D ∪ boundary 4 Q)ᶜ := PathConnectedSpace.nonempty
  -- the points of the filling are pushed into the interior
  obtain ⟨G, hG0, hG1, hGb⟩ := exists_push_interior_compl hQ he heb hD.isProperSubmanifold.2.1
  have hleft : ∀ (x : Q) (h : l x ∈ traceInterior T e D), Joined ⟨l x, h⟩ (φ z₀) := fun x h => by
    let x' : ↥Dᶜ := ⟨x, fun hx => h (Or.inr (Or.inl ⟨x, hx, rfl⟩))⟩
    have hm : ∀ s : I, l (G (x', s)).1 ∈ traceInterior T e D := fun s => by
      by_cases hb : ((G (x', s)).1 : Q) ∈ boundary 4 Q
      · rw [hGb _ _ hb]
        exact h
      · exact inlMap_mem_traceInterior hQ he heb hb (G (x', s)).2
    let z : ↥(D ∪ boundary 4 Q)ᶜ := ⟨(G (x', 1)).1, fun h => h.elim (G (x', 1)).2 (hG1 x')⟩
    refine Joined.trans (⟨{ toFun := fun s => ⟨l (G (x', s)).1, hm s⟩
                            continuous_toFun := Continuous.subtype_mk (by fun_prop) _
                            source' := Subtype.ext (by simp only [hG0]; rfl)
                            target' := rfl }⟩ : Joined _ (φ z))
      ⟨(PathConnectedSpace.somePath z z₀).map φ.continuous⟩
  -- the points of the handle run to the seam
  let q : Circle × ℂ := (1, 1 / 2)
  have hq : ‖q.2‖ ≤ 1 := by norm_num [q]
  let p₁ : PuncturedHandle := ⟨handleTorus q, by
    rw [handleTorus_of_norm_le hq]
    norm_num [q]⟩
  let ψ : C(PuncturedHandle, ↥(traceInterior T e D)) :=
    ⟨fun p => ⟨r p.1, mem_traceInterior_of_punctured hQ he heb hD hk p⟩,
      (r.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hseam : l (e (T.circleTubeMap q)) = r p₁.1 :=
    (inlMap_eq_inrMap_iff (he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding).injective
      isEmbedding_handleTorus.injective).2 ⟨q, hq, rfl, rfl⟩
  have hall : ∀ y, Joined y (φ z₀) := fun ⟨y, hy⟩ => by
    rcases GluedSpace.exists_inl_or_inr y with ⟨x, rfl⟩ | ⟨p, rfl⟩
    · exact hleft x hy
    · refine Joined.trans (y := ψ p₁) ?_ ?_
      · exact ⟨(joined_puncturedHandle ⟨p, punctured_of_mem_traceInterior hQ he heb hy⟩
          p₁).somePath.map ψ.continuous⟩
      · rw [show ψ p₁ = ⟨l (e (T.circleTubeMap q)),
          hseam ▸ mem_traceInterior_of_punctured hQ he heb hD hk p₁⟩ from Subtype.ext hseam.symm]
        exact hleft _ _
  exact ⟨⟨φ z₀⟩, fun a b => (hall a).trans (hall b).symm⟩

/-- **One turn inside.**  A cocycle that is one on the loops of one turn of the handle is one on a
loop of the interior of the trace without the sphere. -/
theorem exists_traceInterior_loop {aS : singularCochain ↥(traceSphere T e D)ᶜ ℤ 1}
    (p₀ : PuncturedHandle)
    (hval : ∀ {x : ↥(traceSphere T e D)ᶜ} (c : Path x x),
      (∀ s, (c s).1 = inrMap _ _ (handleTurn 1 (s, p₀)).1) → aS (ofPath c) = 1) :
    ∃ (w : ↥(traceInterior T e D)) (γ : Path w w), aS (ofPath (γ.map (ContinuousMap.inclusion
      (compl_subset_compl.2 subset_union_right :
        traceInterior T e D ⊆ (traceSphere T e D)ᶜ)).continuous)) = 1 := by
  have hmem := mem_traceInterior_of_punctured (T := T) hQ he heb hD hk
  let γ : Path (⟨inrMap _ _ p₀.1, hmem p₀⟩ : ↥(traceInterior T e D)) ⟨inrMap _ _ p₀.1, hmem p₀⟩ :=
    { toFun := fun s => ⟨inrMap _ _ (handleTurn 1 (s, p₀)).1, hmem _⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      source' := Subtype.ext (by rw [handleTurn_zero])
      target' := Subtype.ext (by rw [handleTurn_one]) }
  exact ⟨_, γ, hval _ fun s => rfl⟩

end FarTopology.CG

end
