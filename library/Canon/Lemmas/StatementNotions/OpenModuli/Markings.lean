/-
Markings of the boundary of a surface.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.CutSystem
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.ArcPairs
import Canon.Lemmas.Topology.ConvexPuncture

/-!
# Markings of the boundary

A marking of the boundary of a surface is a locally constant function that distinguishes its parts.
In a simply connected surface the class of an arc is determined by the marks of its ends. When two
simply connected surfaces are glued along a strip, the result is simply connected, and markings that
agree only on the parts that meet give a marking.

## Main definitions

* `StatementNotions.OpenModuli.IsMarking`: markings.
* `StatementNotions.OpenModuli.arcMarks`: the marks of the ends of an arc.

## Main results

* `StatementNotions.OpenModuli.IsMarking.injective_arcMarks`: these marks determine the class.
* `StatementNotions.OpenModuli.IsMarking.glue`: gluing along a strip.
-/

open Set Filter Function Topology Manifold
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {V : Type*}

/-- A locally constant function on the boundary that distinguishes its components. -/
structure IsMarking (v : (𝓡∂ 2).boundary S → V) : Prop where
  isLocallyConstant : IsLocallyConstant v
  joinedIn : ∀ x y, v x = v y → JoinedIn ((𝓡∂ 2).boundary S) x y

/-- The marks of the ends of an arc. -/
def arcMarks {v : (𝓡∂ 2).boundary S → V} (hv : IsLocallyConstant v) :
    ArcClass ((𝓡∂ 2).boundary S) → V × V :=
  ZerothHomotopy.lift (fun γ => (v ⟨γ.1 0, γ.2.1⟩, v ⟨γ.1 1, γ.2.2⟩)) fun γ γ' p => by
    have h0 : Continuous fun γ : Arcs ((𝓡∂ 2).boundary S) =>
        (⟨γ.1 0, γ.2.1⟩ : (𝓡∂ 2).boundary S) := by fun_prop
    have h1 : Continuous fun γ : Arcs ((𝓡∂ 2).boundary S) =>
        (⟨γ.1 1, γ.2.2⟩ : (𝓡∂ 2).boundary S) := by fun_prop
    have h := (((hv.comp_continuous h0).prodMk (hv.comp_continuous h1)).comp_continuous
      p.continuous).apply_eq_of_preconnectedSpace 0 1
    simpa using h

/-- In a simply connected surface the marks of the ends determine the class of an arc. -/
theorem IsMarking.injective_arcMarks [SimplyConnectedSpace S] {v : (𝓡∂ 2).boundary S → V}
    (hv : IsMarking v) : Injective (arcMarks hv.isLocallyConstant) := by
  intro c c' h
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective c
  obtain ⟨γ', rfl⟩ := ZerothHomotopy.mk_surjective c'
  exact ArcClass.mk_eq_mk_of_joinedIn (hv.joinedIn _ _ (Prod.ext_iff.1 h).1)
    (hv.joinedIn _ _ (Prod.ext_iff.1 h).2)

variable {T U : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [TopologicalSpace U] [ChartedSpace (EuclideanHalfSpace 2) U] {v : (𝓡∂ 2).boundary S → V}
  {w : (𝓡∂ 2).boundary T → V} {u : (𝓡∂ 2).boundary U → V} {i : S → U} {j : T → U}

/-- The marks of the image of an arc. -/
theorem arcMarks_mapArcs (hv : IsLocallyConstant v) (hu : IsLocallyConstant u)
    (hi : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ i)
    (h : ∀ (x : (𝓡∂ 2).boundary S) (z : (𝓡∂ 2).boundary U), i x = z → u z = v x)
    (c : ArcClass ((𝓡∂ 2).boundary S)) : arcMarks hu (mapArcs hi c) = arcMarks hv c := by
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective c
  exact Prod.ext (h ⟨γ.1 0, γ.2.1⟩ _ rfl) (h ⟨γ.1 1, γ.2.2⟩ _ rfl)

/-- A function on the boundary is locally constant in the image of a piece on which it is. -/
theorem eventually_eq_of_isLocalDiffeomorph (hv : IsLocallyConstant v)
    (hi : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ i)
    (h : ∀ (x : (𝓡∂ 2).boundary S) (z : (𝓡∂ 2).boundary U), i x = z → u z = v x)
    {x : (𝓡∂ 2).boundary S} {z : (𝓡∂ 2).boundary U} (hz : i x = z) : ∀ᶠ z' in 𝓝 z, u z' = u z := by
  have hb : ∀ x, i x ∈ (𝓡∂ 2).boundary U → x ∈ (𝓡∂ 2).boundary S := fun x hx =>
    (hi.preimage_boundary (by simp)).le hx
  have h1 : ∀ᶠ y in 𝓝 x.1, ∀ h : y ∈ (𝓡∂ 2).boundary S, v ⟨y, h⟩ = v x := by
    have h2 := hv.eventually_eq x
    rw [nhds_subtype_eq_comap, eventually_comap] at h2
    exact h2.mono fun y hy h => hy ⟨y, h⟩ rfl
  have h2 : ∀ᶠ z' in 𝓝 z.1, ∀ h : z' ∈ (𝓡∂ 2).boundary U, u ⟨z', h⟩ = u z := by
    rw [← hz, ← hi.isLocalHomeomorph.map_nhds_eq, eventually_map]
    exact h1.mono fun y hy h' => (h ⟨y, hb y h'⟩ _ rfl).trans ((hy _).trans (h x z hz).symm)
  exact (continuous_subtype_val.continuousAt.eventually h2).mono fun z' hz' => hz' z'.2

/-- Markings of two pieces of a surface that agree only on the parts of the boundary that meet give
a marking. -/
theorem IsMarking.glue (hv : IsMarking v) (hw : IsMarking w)
    (hi : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ i) (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j)
    (hij : ∀ z, z ∈ range i ∨ z ∈ range j)
    (huv : ∀ (x : (𝓡∂ 2).boundary S) (z : (𝓡∂ 2).boundary U), i x = z → u z = v x)
    (huw : ∀ (y : (𝓡∂ 2).boundary T) (z : (𝓡∂ 2).boundary U), j y = z → u z = w y)
    (hvw : ∀ x y, v x = w y → ∃ (x' : (𝓡∂ 2).boundary S) (y' : (𝓡∂ 2).boundary T),
      i x' = j y' ∧ v x' = v x ∧ w y' = w y) : IsMarking u := by
  have hbi : ∀ x, i x ∈ (𝓡∂ 2).boundary U ↔ x ∈ (𝓡∂ 2).boundary S := fun x => by
    rw [← hi.preimage_boundary (by simp), mem_preimage]
  have hbj : ∀ x, j x ∈ (𝓡∂ 2).boundary U ↔ x ∈ (𝓡∂ 2).boundary T := fun x => by
    rw [← hj.preimage_boundary (by simp), mem_preimage]
  refine ⟨(IsLocallyConstant.iff_eventually_eq u).2 fun z => ?_, ?_⟩
  · obtain ⟨x, hx⟩ | ⟨y, hy⟩ := hij z
    · exact eventually_eq_of_isLocalDiffeomorph hv.isLocallyConstant hi huv
        (x := ⟨x, (hbi x).1 (hx ▸ z.2)⟩) hx
    · exact eventually_eq_of_isLocalDiffeomorph hw.isLocallyConstant hj huw
        (x := ⟨y, (hbj y).1 (hy ▸ z.2)⟩) hy
  have h1 : ∀ x x', v x = v x' → JoinedIn ((𝓡∂ 2).boundary U) (i x) (i x') := fun x x' h => by
    obtain ⟨p, hp⟩ := hv.joinedIn x x' h
    exact ⟨p.map hi.contMDiff.continuous, fun t => (hbi _).2 (hp t)⟩
  have h2 : ∀ y y', w y = w y' → JoinedIn ((𝓡∂ 2).boundary U) (j y) (j y') := fun y y' h => by
    obtain ⟨p, hp⟩ := hw.joinedIn y y' h
    exact ⟨p.map hj.contMDiff.continuous, fun t => (hbj _).2 (hp t)⟩
  have h3 : ∀ x y, v x = w y → JoinedIn ((𝓡∂ 2).boundary U) (i x) (j y) := fun x y h => by
    obtain ⟨x', y', hxy, hx, hy⟩ := hvw x y h
    exact (h1 x x' hx.symm).trans (hxy ▸ h2 y' y hy)
  rintro ⟨z, hz⟩ ⟨z', hz'⟩ h
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hij z <;> obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := hij z'
  · rw [huv ⟨x, (hbi x).1 hz⟩ _ rfl, huv ⟨y, (hbi y).1 hz'⟩ _ rfl] at h
    exact h1 _ _ h
  · rw [huv ⟨x, (hbi x).1 hz⟩ _ rfl, huw ⟨y, (hbj y).1 hz'⟩ _ rfl] at h
    exact h3 _ _ h
  · rw [huw ⟨x, (hbj x).1 hz⟩ _ rfl, huv ⟨y, (hbi y).1 hz'⟩ _ rfl] at h
    exact (h3 _ _ h.symm).symm
  · rw [huw ⟨x, (hbj x).1 hz⟩ _ rfl, huw ⟨y, (hbj y).1 hz'⟩ _ rfl] at h
    exact h2 _ _ h

/-- Two simply connected pieces with a connected intersection form a simply connected space. -/
theorem simplyConnectedSpace_of_pieces {S T U : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace U] [SimplyConnectedSpace S] [SimplyConnectedSpace T] {i : S → U} {j : T → U}
    (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j) (hij : ∀ z, z ∈ range i ∨ z ∈ range j)
    (h : IsPathConnected (range i ∩ range j)) : SimplyConnectedSpace U :=
  .of_isOpen_union hi.isOpen_range hj.isOpen_range (eq_univ_of_forall hij)
    hi.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
    hj.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace h

end StatementNotions.OpenModuli
