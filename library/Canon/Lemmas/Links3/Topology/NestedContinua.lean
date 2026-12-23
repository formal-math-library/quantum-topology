import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Nested intersections of compact connected sets

The intersection of a decreasing sequence of compact connected sets in a Hausdorff space is
connected.  So two points are in one component of the intersection of a decreasing sequence of
compact sets if and only if they are in one component of every set of the sequence.
-/

namespace Published3

open Set

variable {X : Type*} [TopologicalSpace X] [T2Space X] {K : ℕ → Set X}

theorem isPreconnected_iInter_of_antitone (hK : Antitone K) (hc : ∀ n, IsCompact (K n))
    (hp : ∀ n, IsPreconnected (K n)) : IsPreconnected (⋂ n, K n) := by
  rw [isPreconnected_closed_iff]
  rintro s t hs ht hst ⟨x, hx, hxs⟩ ⟨y, hy, hyt⟩
  by_contra h
  have hC : IsCompact (⋂ n, K n) :=
    (hc 0).of_isClosed_subset (isClosed_iInter fun n => (hc n).isClosed) (iInter_subset K 0)
  obtain ⟨u, v, hu, hv, hsu, htv, huv⟩ := SeparatedNhds.of_isCompact_isCompact
    (hC.inter_right hs) (hC.inter_right ht) (disjoint_left.2 fun z hz hz' =>
      h ⟨z, hz.1, hz.2, hz'.2⟩)
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact hK.directed_ge hc (U := u ∪ v) fun z hz =>
    (hu.union hv).mem_nhds ((hst hz).imp (fun h => hsu ⟨hz, h⟩) fun h => htv ⟨hz, h⟩)
  obtain ⟨z, -, hz, hz'⟩ := hp n u v hu hv hn ⟨x, mem_iInter.1 hx n, hsu ⟨hx, hxs⟩⟩
    ⟨y, mem_iInter.1 hy n, htv ⟨hy, hyt⟩⟩
  exact disjoint_left.1 huv hz hz'

omit [T2Space X] in
theorem isClosed_connectedComponentIn {F : Set X} (hF : IsClosed F) (x : X) :
    IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · exact isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure
      |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal (connectedComponentIn_subset F x) hF))
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

theorem mem_connectedComponentIn_iInter_iff (hK : Antitone K) (hc : ∀ n, IsCompact (K n))
    {x y : X} :
    y ∈ connectedComponentIn (⋂ n, K n) x ↔ ∀ n, y ∈ connectedComponentIn (K n) x := by
  refine ⟨fun h n => connectedComponentIn_mono x (iInter_subset K n) h, fun h => ?_⟩
  have hx : ∀ n, x ∈ K n := fun n => connectedComponentIn_nonempty_iff.1 ⟨y, h n⟩
  have h1 : IsPreconnected (⋂ n, connectedComponentIn (K n) x) :=
    isPreconnected_iInter_of_antitone (fun m n hmn => connectedComponentIn_mono x (hK hmn))
      (fun n => (hc n).of_isClosed_subset (isClosed_connectedComponentIn (hc n).isClosed x)
        (connectedComponentIn_subset _ _)) fun n => isPreconnected_connectedComponentIn
  exact h1.subset_connectedComponentIn (mem_iInter.2 fun n => mem_connectedComponentIn (hx n))
    (iInter_mono fun n => connectedComponentIn_subset _ _) (mem_iInter.2 h)

end Published3
