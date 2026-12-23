import Canon.Lemmas.Port.Manifold.IdealTriangulation.IdealArc
import Canon.Lemmas.Port.Manifold.IdealTriangulation.Cusp
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Cusp pairs of the edges of the base triangulation

The parameter of an edge along a side of a face runs bijectively between the two ends, and the
lifts of an edge join the two corners at the ends of any side along it, on each sheet of the face.
-/

noncomputable section

open scoped Topology
open Set Filter

namespace Port.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- Along a side the parameter of the edge runs from one end to the other and maps the open
interval onto itself. -/
lemma sideParam_bijOn_and_ends (f : Fin T.numFaces) (k : Fin 3) :
    BijOn (T.sideParam f k) (Ioo 0 1) (Ioo 0 1) ∧
      (T.sideParam f k 0 = 0 ∧ T.sideParam f k 1 = 1 ∨
        T.sideParam f k 0 = 1 ∧ T.sideParam f k 1 = 0) := by
  have hq : ContinuousOn (fun s => T.face f (sidePath k s)) (Icc 0 1) :=
    (T.face_continuousOn f).comp (continuous_sidePath k).continuousOn
      fun s hs => sidePath_mem_stdTriangle k hs
  have hqi : InjOn (fun s => T.face f (sidePath k s)) (Ioo 0 1) :=
    (T.face_side f k).injOn.comp ((sidePath_injective k).injOn)
      fun s hs => sidePath_image k ▸ mem_image_of_mem _ hs
  obtain ⟨g, hg, hgm, hgI, hgi, hends, hgq⟩ := IdealArc.exists_reparam
    (T.edge (T.side f k)).continuousOn (T.edge (T.side f k)).injOn
    (T.edge (T.side f k)).zero_mem (T.edge (T.side f k)).one_mem hq hqi
    (fun s hs => (T.edge (T.side f k)).notMem_marked s hs)
    (by rw [← image_image (T.face f) (sidePath k), sidePath_image, (T.face_side f k).image_eq]; rfl)
  have hI : ∀ s ∈ Ioo (0 : ℝ) 1, g s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    hgI ▸ mem_image_of_mem g hs
  have heq : EqOn (T.sideParam f k) g (Ioo 0 1) := by
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have e := (T.edge_sideParam f k hs').trans (hgq s hs').symm
    have hm : T.edge (T.side f k) (g s) ∉ S.marked := (T.edge _).notMem_marked _ (hI s hs)
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc
      ((T.exists_side_parameter f k).choose_spec.2.1 hs') with a | a | a
    · rw [show T.sideParam f k s = 0 from a] at e
      exact (hm (e ▸ (T.edge _).zero_mem)).elim
    · rw [show T.sideParam f k s = 1 from a] at e
      exact (hm (e ▸ (T.edge _).one_mem)).elim
    · exact (T.edge _).injOn a (hI s hs) e
  have heq' : EqOn (T.sideParam f k) g (Icc 0 1) :=
    heq.of_subset_closure (T.continuousOn_sideParam f k) hg Ioo_subset_Icc_self
      (closure_Ioo (zero_ne_one' ℝ)).ge
  refine ⟨⟨fun s hs => heq hs ▸ hI s hs, hgi.congr heq.symm,
    fun u hu => heq.image_eq ▸ hgI.symm ▸ hu⟩, ?_⟩
  rwa [heq' (left_mem_Icc.2 zero_le_one), heq' (right_mem_Icc.2 zero_le_one)]

/-- The two ends of a side are at different ends of the edge. -/
lemma sideEnd_succ (f : Fin T.numFaces) (k : Fin 3) :
    T.sideEnd f k (k + 1) = 1 - T.sideEnd f k k := by
  have hne : k + 1 ≠ k := by revert k; decide
  rw [sideEnd, sideEnd, if_neg hne, if_pos rfl]
  rcases (T.sideParam_bijOn_and_ends f k).2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> norm_num

end Port.IdealTriangulation

end
