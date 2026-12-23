/-
The Farey set and the universal cover of a connected surface with an ideal triangulation.
-/
import Canon.Lemmas.FareySet.Development.Lift
import Canon.Lemmas.FareySet.LiftWitness
import Canon.Lemmas.FareySet.IsotopyInvariance
import Canon.Lemmas.QuantumTrace.Components.Restrict
import Canon.Lemmas.QuantumTrace.FareyHiatt.Transfer
import Canon.Lemmas.Surface.IdealRealization.Atlas
import Canon.Lemmas.Manifold.HalfSpaceInverse

/-!
# The universal cover of a connected surface with an ideal triangulation

A connected space `S` with an ideal triangulation `lam` has a Farey set: the development of the
table of sides of `lam` in the Farey tessellation gives a cyclically ordered set `C` of cusps
with an action of a group `G`, and a labelling of the pairs of cusps which is a lift of the
table (`FareySet.Development.exists_isLabelling_isCornerMap`).  Gluing the translates of the
faces gives the universal cover of `S` with its cusps.  This file puts the two together.

## Main statements

* `Surface.IdealTriangulation.locallyCompactSpace`,
  `Surface.IdealTriangulation.locallyConnectedSpace`: a space with an ideal triangulation is
  locally compact and locally connected.
* `FareySet.IdealTriangulation.exists_marking_of_connected`: a connected space with an ideal
  triangulation `lam`, with faces indexed by an initial segment of the integers, carries an
  ideal triangulation on a Farey set, in a universal cover of the space, whose faces are lifts
  of the faces of `lam`.
* `FareySet.IdealTriangulation.exists_isLiftOfSide_hasFaceLifts`: the same for any indexing of
  the faces: the triangulation on the Farey set is a lift of the table of sides of `lam`.
-/

open Filter Topology Surface

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- A space with an ideal triangulation is locally compact. -/
theorem locallyCompactSpace (T : IdealTriangulation S F E) : LocallyCompactSpace S := by
  have : Fact (SideLeTwo T.side) := ⟨T.side_le_two⟩
  have : LocallyCompactSpace (EuclideanHalfSpace 2) :=
    Manifold.HalfSpace.locallyCompactSpace_euclideanHalfSpace 2
  have : LocallyCompactSpace (IdealRealization T.side) :=
    ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) _
  exact T.toHomeomorph.symm.isClosedEmbedding.locallyCompactSpace

/-- A space with an ideal triangulation is locally connected. -/
theorem locallyConnectedSpace (T : IdealTriangulation S F E) : LocallyConnectedSpace S := by
  have : Fact (SideLeTwo T.side) := ⟨T.side_le_two⟩
  have : LocallyConnectedSpace (IdealRealization T.side) :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
  exact T.toHomeomorph.symm.isOpenEmbedding.locallyConnectedSpace

/-- In a connected space, every face of an ideal triangulation is joined to every other face
by a chain of faces with a common edge. -/
theorem reflTransGen_faceLinked [ConnectedSpace S] (T : IdealTriangulation S F E) (f g : F) :
    Relation.ReflTransGen (FaceLinked T.side) f g := by
  obtain ⟨s, hs⟩ := T.faceSet_nonempty f
  refine T.reflTransGen_faceLinked_of_inter_connectedComponent hs ?_
  rw [PreconnectedSpace.connectedComponent_eq_univ, Set.inter_univ]
  exact T.faceSet_nonempty g

end IdealTriangulation

end Surface

namespace FareySet

namespace IdealTriangulation

/-- The neighbourhoods of a vertex of the ideal triangle have a basis of connected sets. -/
theorem exists_isPreconnected_vertexFilter (k : Fin 3) {s : Set idealTriangle}
    (hs : s ∈ vertexFilter k) : ∃ t ∈ vertexFilter k, t ⊆ s ∧ IsPreconnected t := by
  obtain ⟨U, hU, hUs⟩ := mem_comap.1 hs
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨{x : idealTriangle | 1 - ε < (x : Fin 3 → ℝ) k}, ?_, ?_,
    IdealRealization.isPreconnected_corner k ε⟩
  · exact mem_comap.2 ⟨Set.Ioi (1 - ε), Ioi_mem_nhds (by linarith), fun x hx => hx⟩
  · intro x hx
    refine hUs (hεU ?_)
    have h1 : (x : Fin 3 → ℝ) k < 1 := idealTriangle_lt_one x.2 k
    have hx' : 1 - ε < (x : Fin 3 → ℝ) k := hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- **The Farey set of a connected surface with an ideal triangulation.**  Let `lam` be an ideal
triangulation of a connected space `S`, with faces indexed by an initial segment of the
integers.  Then there are a group `G` acting on a cyclically ordered set `C`, a simply connected
space `X` with an action of `G`, a map `p : X → S` and filters `cusp c` on `X`, with an ideal
triangulation `T` on the Farey set `C` in the universal cover `p`, and a map `π` of the corners
of the lifted faces of `T` onto the corners of the faces of `lam` with the four properties of a
lift, such that every lifted face of `T` is a lift of a face of `lam` which runs into the
cusps. -/
theorem exists_marking_of_connected {S : Type*} [TopologicalSpace S] [ConnectedSpace S] {n : ℕ}
    {ι : Type*} (lam : Surface.IdealTriangulation S (Fin n) ι) :
    ∃ (G C X : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C)
      (_ : TopologicalSpace X) (_ : MulAction G X) (_ : SimplyConnectedSpace X) (p : X → S)
      (cusp : C → Filter X) (T : FareySet.IdealTriangulation G p cusp ι)
      (π : C × C × C → Fin n × Fin 3),
      IsCornerMap G T.label lam.side π ∧ HasFaceLifts p cusp T.label lam π := by
  obtain ⟨s₀⟩ : Nonempty S := inferInstance
  obtain ⟨g₀, -, -⟩ := lam.exists_faceMap_eq s₀
  obtain ⟨G, C, _, _, _, _, label, π, hlab, hπ⟩ :=
    Development.exists_isLabelling_isCornerMap lam.side lam.side_le_two g₀
      (fun g => lam.reflTransGen_faceLinked g₀ g)
  obtain ⟨X, _, _, _, p, cusp, hp, hne, hdis, hsmul, htend, hend, hconn, hdisc, hlift⟩ :=
    exists_universalCover_of_corner_map hlab.label_smul hlab.exists_smul_eq
      hlab.label_eq_none_of_isDiag hlab.not_crosses hlab.finite_crosses hlab.exists_crosses
      hlab.exists_three lam π hπ.label_eq hπ.rotate hπ.surj hπ.eq_iff
  exact ⟨G, C, X, _, _, _, _, _, _, p, cusp,
    { disjoint_cusp := hdis
      cusp_neBot := hne
      tendsto_cusp := htend
      exists_isPreconnected_cusp := hconn
      map_smul_cusp := hsmul
      exists_le_cusp := fun F hF ht hc => hend F hF hc ht
      isQuotientCoveringMap := hp
      exists_disc := hdisc
      eq_one_of_smul_eq := IsFareyAction.eq_one_of_smul_eq
      eq_one_of_pow_eq_one := IsFareyAction.eq_one_of_pow_eq_one C
      btw_smul := IsFareyAction.btw_smul
      label := label
      label_smul := hlab.label_smul
      exists_smul_eq := hlab.exists_smul_eq
      exists_label_eq := fun i => by
        obtain ⟨g, k, hgk⟩ := lam.side_surjective i
        obtain ⟨v, x, y, hc, hq⟩ := hπ.surj (g, k)
        exact ⟨s(v, x), by rw [hπ.label_eq v x y hc, hq, hgk]⟩
      label_eq_none_of_isDiag := hlab.label_eq_none_of_isDiag
      not_crosses := hlab.not_crosses
      finite_crosses := hlab.finite_crosses
      exists_crosses := hlab.exists_crosses
      exists_three := hlab.exists_three
      exists_surface := ⟨n, lam, π, hπ.label_eq, hπ.rotate, hπ.surj, hπ.eq_iff, hlift⟩ },
    π, hπ, hlift⟩

/-- **The Farey set of a connected surface, for any indexing of the faces.**  Let `lam` be an
ideal triangulation of a connected space `S`.  Then there are a group `G` acting on a cyclically
ordered set `C`, a simply connected space `X` with an action of `G`, a map `p : X → S` and
filters `cusp c` on `X`, with an ideal triangulation `T` on the Farey set `C` in the universal
cover `p`, such that `T` is a lift of the table of sides of `lam`, and the faces of `T` are
lifts of the faces of `lam` with the faces indexed by an initial segment of the integers: the
triangulation `lam₀` has the edges of `lam`, a map of corners and lifts of its faces which run
into the cusps. -/
theorem exists_isLiftOfSide_hasFaceLifts {S : Type*} [TopologicalSpace S] [ConnectedSpace S]
    {F E : Type*} (lam : Surface.IdealTriangulation S F E) :
    ∃ (G C X : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C)
      (_ : TopologicalSpace X) (_ : MulAction G X) (_ : SimplyConnectedSpace X) (p : X → S)
      (cusp : C → Filter X) (T : FareySet.IdealTriangulation G p cusp E) (n : ℕ)
      (lam₀ : Surface.IdealTriangulation S (Fin n) E) (π : C × C × C → Fin n × Fin 3),
      T.IsLiftOfSide lam.side ∧ IsCornerMap G T.label lam₀.side π ∧
        HasFaceLifts p cusp T.label lam₀ π ∧ ∀ e, lam₀.edgeSet e = lam.edgeSet e := by
  have := lam.finite_faces
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin F
  set lam₀ : Surface.IdealTriangulation S (Fin n) E := lam.reindexBoth ε.symm (Equiv.refl E)
    with hlam₀
  obtain ⟨G, C, X, _, _, _, _, _, _, p, cusp, T, π, hπ, hlift⟩ := exists_marking_of_connected lam₀
  refine ⟨G, C, X, _, _, _, _, _, _, p, cusp, T, n, lam₀, π, ?_, hπ, hlift, fun e => ?_⟩
  · refine ⟨fun q => (ε.symm (π q).1, (π q).2), ?_, ?_, ?_, ?_⟩
    · intro v x y hc
      exact hπ.label_eq v x y hc
    · intro v x y hc
      simp only [hπ.rotate v x y hc]
    · intro q
      obtain ⟨v, x, y, hc, hq⟩ := hπ.surj (ε q.1, q.2)
      exact ⟨v, x, y, hc, by simp only [hq, Equiv.symm_apply_apply]⟩
    · intro v x y v' x' y' hc hc'
      rw [← hπ.eq_iff v x y v' x' y' hc hc']
      constructor
      · intro he
        exact Prod.ext (ε.symm.injective (Prod.mk.inj he).1) (Prod.mk.inj he).2
      · intro he
        simp only [he]
  · rw [hlam₀, Surface.IdealTriangulation.reindexBoth_edgeSet]
    rfl

end IdealTriangulation

end FareySet
