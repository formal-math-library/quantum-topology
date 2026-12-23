/-
Lifting a deformation with support in an evenly covered open set.
-/
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifting deformations along a branched covering

A deformation of the base which moves only the points of a closed subset of an open set over which
a map is a covering, and keeps that open set, lifts to the total space: it is the lifted homotopy
over the open set and the identity off the closed one.

## Main results

* `FarTopology.CG.exists_homotopic_id_lift`: the end of the lifted deformation.
-/

open Set Function Topology unitInterval

namespace FarTopology.CG

/-- **Lifting a deformation.**  If `q` is a covering over the open set `U` and the deformation `P`
keeps `U` and moves only points of the closed `K ⊆ U`, then some map homotopic to the identity
lies over the end of `P`. -/
theorem exists_homotopic_id_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (q : C(Y, X)) {U K : Set X} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hq : IsCoveringMapOn q U) (P : C(I × X, X)) (h0 : ∀ x, P (0, x) = x)
    (hsupp : ∀ t, ∀ x ∉ K, P (t, x) = x) (hUP : ∀ t, ∀ x ∈ U, P (t, x) ∈ U) :
    ∃ h : C(Y, Y), h.Homotopic (ContinuousMap.id Y) ∧ ∀ y, q (h y) = P (1, q y) := by
  classical
  have hc : IsCoveringMap (U.restrictPreimage q) := hq.isCoveringMap_restrictPreimage
  let H : C(I × (q ⁻¹' U), U) := ⟨fun p => ⟨P (p.1, q p.2), hUP _ _ p.2.2⟩, by fun_prop⟩
  have hH0 : ∀ e, H (0, e) = U.restrictPreimage q (ContinuousMap.id _ e) := fun e =>
    Subtype.ext (h0 _)
  let F := hc.liftHomotopy H (ContinuousMap.id _) hH0
  have hFlift : ∀ t e, q (F (t, e)) = P (t, q (e : Y)) := fun t e =>
    congrArg Subtype.val (congrFun (hc.liftHomotopy_lifts H _ hH0) (t, e))
  have hFout : ∀ (t : I) (e : q ⁻¹' U), q (e : Y) ∉ K → F (t, e) = e := fun t e he => by
    refine (hc.const_of_comp (g := fun s : I => F (s, e)) (by fun_prop)
      (fun s s' => Subtype.ext ?_) t 0).trans (hc.liftHomotopy_zero H _ hH0 e)
    show q (F (s, e)) = q (F (s', e))
    rw [hFlift, hFlift, hsupp s _ he, hsupp s' _ he]
  let G : I × Y → Y := fun p => if hp : q p.2 ∈ U then (F (p.1, ⟨p.2, hp⟩) : Y) else p.2
  have hGin : ∀ (t : I) (e : q ⁻¹' U), G (t, e) = F (t, e) := fun t e => dif_pos e.2
  have hGout : ∀ t, ∀ y : Y, q y ∉ K → G (t, y) = y := fun t y hy => by
    by_cases hyU : q y ∈ U
    · exact (hGin t ⟨y, hyU⟩).trans (congrArg Subtype.val (hFout t ⟨y, hyU⟩ hy))
    · exact dif_neg hyU
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun ⟨t, y⟩ => by
    by_cases hyU : q y ∈ U
    · have he : IsOpenEmbedding (Prod.map id Subtype.val : I × (q ⁻¹' U) → I × Y) :=
        IsOpenEmbedding.id.prodMap (hU.preimage q.continuous).isOpenEmbedding_subtypeVal
      refine (he.continuousAt_iff (x := (t, ⟨y, hyU⟩))).1 ?_
      rw [show G ∘ Prod.map id Subtype.val = fun p => (F p : Y) from funext fun p => hGin p.1 p.2]
      exact (continuous_subtype_val.comp F.continuous).continuousAt
    · refine continuous_snd.continuousAt.congr (Filter.eventually_of_mem
        ((isOpen_univ.prod (hK.isOpen_compl.preimage q.continuous)).mem_nhds
          ⟨trivial, fun h => hyU (hKU h)⟩) fun p hp => (hGout p.1 p.2 hp.2).symm)
  have hG0 : ∀ y, G (0, y) = y := fun y => by
    by_cases hyU : q y ∈ U
    · exact (hGin 0 ⟨y, hyU⟩).trans (congrArg Subtype.val (hc.liftHomotopy_zero H _ hH0 _))
    · exact dif_neg hyU
  have hG : ∀ t y, q (G (t, y)) = P (t, q y) := fun t y => by
    by_cases hyU : q y ∈ U
    · exact (congrArg q (hGin t ⟨y, hyU⟩)).trans (hFlift t ⟨y, hyU⟩)
    · rw [hGout t y fun h => hyU (hKU h), hsupp t _ fun h => hyU (hKU h)]
  exact ⟨⟨fun y => G (1, y), hGc.comp (by fun_prop)⟩,
    ContinuousMap.Homotopic.symm ⟨⟨⟨G, hGc⟩, hG0, fun _ => rfl⟩⟩, hG 1⟩

end FarTopology.CG
