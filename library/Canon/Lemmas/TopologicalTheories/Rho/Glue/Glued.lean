/-
Two compact manifolds with the same boundary glued to a closed manifold with a seam.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Seam
import Canon.Lemmas.TopManifold.GlueCobordism

/-!
# The closed manifold of two bounding manifolds

Two compact manifolds of dimension four whose boundaries are copies of one space glue to a closed
manifold, in which the copies of the two manifolds are the pieces of a seam.

## Main results

* `FarTopology.Rho.Glued`: a closed four-manifold with a seam and the two pieces.
* `FarTopology.Rho.exists_glued`: two bounding manifolds have one.
-/

open Set Function Topology TopManifold
open scoped NNReal

noncomputable section

namespace FarTopology.Rho

/-- A closed four-manifold made of a copy of `V` and a copy of `W` meeting in a seam along `M`. -/
structure Glued {M V W : Type} [TopologicalSpace M] [TopologicalSpace V] [TopologicalSpace W]
    (iV : C(M, V)) (iW : C(M, W)) (X : Type) [TopologicalSpace X] where
  /-- The seam. -/
  seam : Seam X M
  /-- The copy of the first manifold. -/
  eA : C(V, X)
  /-- The copy of the second manifold. -/
  eB : C(W, X)
  /-- The first copy is embedded. -/
  isEmbedding_eA : IsEmbedding eA
  /-- The second copy is embedded. -/
  isEmbedding_eB : IsEmbedding eB
  /-- The first copy is the first piece. -/
  range_eA : range eA = seam.A
  /-- The second copy is the second piece. -/
  range_eB : range eB = seam.B
  /-- The boundary of the first copy is the middle level. -/
  eA_comp : eA.comp iV = seam.mid
  /-- The boundary of the second copy is the middle level. -/
  eB_comp : eB.comp iW = seam.mid
  /-- The space has charts to `ℝ⁴`. -/
  exists_chart : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4)), x ∈ Φ.source

/-- Two compact four-manifolds bounded by copies of `M` glue to a closed four-manifold. -/
theorem exists_glued {M V W : Type} [TopologicalSpace M] [TopologicalSpace V] [TopologicalSpace W]
    [CompactSpace V] [CompactSpace W] (hV : IsTopologicalManifold 4 V)
    (hW : IsTopologicalManifold 4 W) {iV : C(M, V)} {iW : C(M, W)} (hiV : IsEmbedding iV)
    (hiW : IsEmbedding iW) (hbV : range iV = boundary 4 V) (hbW : range iW = boundary 4 W) :
    ∃ (X : Type) (_ : TopologicalSpace X), CompactSpace X ∧ T2Space X ∧
      SecondCountableTopology X ∧ Nonempty (Glued iV iW X) := by
  have := hV.t2Space
  have := hW.t2Space
  have := compactSpace_of_range_eq_boundary (n := 3) hW hiW hbW
  have hdisj : Disjoint (range iV) (range (PEmpty.elim.{1} : PEmpty.{1} → V)) := by
    simp [range_eq_empty]
  have hb : range iV ∪ range (PEmpty.elim.{1} : PEmpty.{1} → V) = boundary 4 V := by
    simp [hbV, range_eq_empty]
  have hm := isTopologicalManifold_gluedSpace (n := 3) hW hiW hbW hV hiV hdisj hb
  have hbd := boundary_gluedSpace (n := 3) hW hiW hbW hV hiV hdisj hb
  obtain ⟨c₁, c₂, hc₁, hc₂, h₁, h₂, -⟩ :=
    exists_seamCollars (n := 3) hW hiW hbW hV hiV hdisj hb
  have hic : IsClosedEmbedding iW := iW.continuous.isClosedEmbedding hiW.injective
  have hjc : IsClosedEmbedding iV := iV.continuous.isClosedEmbedding hiV.injective
  refine ⟨GluedSpace iW iV, inferInstance, inferInstance, GluedSpace.t2Space hic hjc, hm.1, ⟨?_⟩⟩
  have hbi := GluedSpace.isOpenEmbedding_bicollar hiW.injective hiV.injective hc₁ hc₂ h₁ h₂
  refine
    { seam :=
        { A := range (GluedSpace.inr iW iV)
          B := range (GluedSpace.inl iW iV)
          collar := ⟨_, hbi.continuous⟩
          isOpenEmbedding := hbi
          isClosed_A := (GluedSpace.isClosedEmbedding_inr hic hjc).isClosed_range
          isClosed_B := (GluedSpace.isClosedEmbedding_inl hic hjc).isClosed_range
          union := eq_univ_of_forall fun x => (GluedSpace.exists_inl_or_inr x).symm.imp
            (fun ⟨q, hq⟩ => ⟨q, hq.symm⟩) fun ⟨p, hp⟩ => ⟨p, hp.symm⟩
          inter := ?_
          mem_A := fun s y => ⟨?_, fun hs => ?_⟩
          mem_B := fun s y => ⟨?_, fun hs => ?_⟩ }
      eA := ⟨_, GluedSpace.continuous_inr⟩
      eB := ⟨_, GluedSpace.continuous_inl⟩
      isEmbedding_eA := (GluedSpace.isClosedEmbedding_inr hic hjc).isEmbedding
      isEmbedding_eB := (GluedSpace.isClosedEmbedding_inl hic hjc).isEmbedding
      range_eA := rfl
      range_eB := rfl
      eA_comp := ContinuousMap.ext fun y => ?_
      eB_comp := ContinuousMap.ext fun y => (GluedSpace.bicollar_zero h₁ y).symm
      exists_chart := fun x => ?_ }
  · rintro x ⟨⟨q, rfl⟩, ⟨p, hp⟩⟩
    obtain ⟨y, rfl, rfl⟩ := (GluedSpace.inl_eq_inr_iff hiW.injective hiV.injective).1 hp
    exact ⟨y, (GluedSpace.bicollar_zero h₁ y).trans (GluedSpace.inl_seam y)⟩
  · rintro ⟨q, hq⟩
    exact ((GluedSpace.inr_eq_bicollar_iff hiW.injective hiV.injective hc₁.injective h₁ h₂).1
      hq).1
  · exact ⟨_, (GluedSpace.bicollar_of_nonneg h₁ h₂ hs y).symm⟩
  · rintro ⟨q, hq⟩
    exact ((GluedSpace.inl_eq_bicollar_iff hiW.injective hiV.injective hc₂.injective h₂).1 hq).1
  · exact ⟨_, (GluedSpace.bicollar_of_nonpos hs y).symm⟩
  · exact (GluedSpace.inl_seam y).symm.trans (GluedSpace.bicollar_zero h₁ y).symm
  · rcases hm.2.2 x with h | ⟨_, Φ, hx, h0⟩
    · exact h
    · have : x ∈ boundary 4 (GluedSpace iW iV) := ⟨Φ, hx, h0⟩
      rw [hbd] at this
      obtain ⟨e, -⟩ := this
      exact e.elim

end FarTopology.Rho
