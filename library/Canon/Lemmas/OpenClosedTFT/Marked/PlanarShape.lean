/-
Connected marked surfaces of genus zero.
-/
import Canon.Lemmas.OpenClosedTFT.Marked.ExistsDatum
import Canon.Lemmas.OpenClosedTFT.Marked.DatumTransport
import Canon.Lemmas.OpenClosedTFT.Data.Generation
import Canon.Lemmas.SingularHomology.EulerOpenUnion

/-!
# Connected marked surfaces of genus zero

A connected marked surface whose Euler characteristic is two less its marked circles and less one
more if it has intervals is planar without windows and all its intervals lie on one boundary
cycle.  Two intervals follow each other when a connected part of the free boundary joins the last
point of the first to the first point of the second.

## Main results

* `OpenClosedTFT.MarkedSurface.exists_hasDatum_connected`.
* `OpenClosedTFT.MarkedSurface.HasDatum.succ_eq_of_isPreconnected`.
-/

open Set

noncomputable section

namespace OpenClosedTFT.MarkedSurface

variable {γ α : Type} {M : MarkedSurface γ α}

/-- A connected part of the free boundary from the last point of `a` to the first point of `b`
shows that `b` follows `a`. -/
theorem HasDatum.succ_eq_of_isPreconnected {d : SurfaceDatum.{0, 0, 0} γ α} (h : M.HasDatum d)
    {a b : α} {S : Set M.carrier} (hS : IsPreconnected S) (hSF : S ⊆ M.free)
    (ha : M.intervalEnd a 1 ∈ S) (hb : M.intervalEnd b 0 ∈ S) : d.succ a = b := by
  obtain ⟨e, A, hs, hf, hsucc, -⟩ := h
  rw [← hsucc, BoundaryArcs.succ_eq_iff, ConnectedComponents.coe_eq_coe']
  have hpre : IsPreconnected ((Subtype.val : M.free → M.carrier) ⁻¹' S) :=
    Topology.IsInducing.subtypeVal.isPreconnected_image.1
      (by rwa [image_preimage_eq_of_subset (Subtype.range_coe.symm ▸ hSF)])
  exact hpre.subset_connectedComponent (show (A.start b : M.carrier) ∈ S from (hs b).symm ▸ hb)
    (show (A.finish a : M.carrier) ∈ S from (hf a).symm ▸ ha)

variable [Finite γ] [Finite α] [ConnectedSpace M.carrier]

/-- **Connected marked surfaces of genus zero.**  The number `c` is zero, or one and there is an
interval. -/
theorem exists_hasDatum_connected {c : ℕ} (hc : c = 0 ∨ c = 1 ∧ Nonempty α)
    (hχ : AlgebraicTopology.eulerCharacteristic M.carrier = 2 - ((Nat.card γ + c : ℕ) : ℤ)) :
    ∃ σ : Equiv.Perm α, M.HasDatum (SurfaceDatum.connected γ σ 0 0) ∧
      SurfaceDatum.cycleCount σ univ = c := by
  obtain ⟨d, hd⟩ := M.exists_hasDatum
  obtain ⟨e, A, -, -, -, -, -, hp⟩ := id hd
  have : Subsingleton (ConnectedComponents M.carrier) :=
    ⟨fun x y => by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe y
      rw [ConnectedComponents.coe_eq_coe', PreconnectedSpace.connectedComponent_eq_univ]
      trivial⟩
  have : Subsingleton d.Comp := e.subsingleton
  obtain ⟨x⟩ := ConnectedSpace.toNonempty (α := M.carrier)
  let p : d.Comp := e.symm (ConnectedComponents.mk x)
  have hall : ∀ q, q = p := fun q => Subsingleton.elim q p
  obtain ⟨hw, he⟩ := hp p
  have hu : M.component (e p) = univ := eq_univ_of_forall fun z => Subsingleton.elim _ _
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
    ((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ _)), hχ] at he
  simp only [SurfaceDatum.eulerChar, SurfaceDatum.boundaryCount,
    show d.circ ⁻¹' {p} = univ from eq_univ_of_forall fun z => hall _,
    show d.intv ⁻¹' {p} = univ from eq_univ_of_forall fun z => hall _, ncard_univ] at he
  have hle : c ≤ SurfaceDatum.cycleCount d.succ univ := by
    rcases hc with rfl | ⟨rfl, hne⟩
    · exact Nat.zero_le _
    · rw [SurfaceDatum.cycleCount, Nat.one_le_iff_ne_zero, Ne, ncard_eq_zero (toFinite _)]
      exact (univ_nonempty.image _).ne_empty
  have h : d.windows p = 0 ∧ d.genus p = 0 ∧ SurfaceDatum.cycleCount d.succ univ = c := by omega
  refine ⟨d.succ, MarkedSurface.HasDatum.of_iso hd (SurfaceDatum.Iso.symm ?_), h.2.2⟩
  have i := SurfaceDatum.isoConnected d p hall
  rwa [h.1, h.2.1] at i

end OpenClosedTFT.MarkedSurface
