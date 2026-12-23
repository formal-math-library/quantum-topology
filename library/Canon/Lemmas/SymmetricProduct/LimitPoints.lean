/-
Limits of points of tuples.
-/
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# Limits of points of tuples

Points of convergent tuples tend to points of the limit of the tuples.

## Main results

* `SymmetricProductSpace.mem_points_of_tendsto`
-/

open Filter Set Topology

namespace SymmetricProductSpace

variable {S : Type*} [TopologicalSpace S] [T2Space S] {d : ℕ}

/-- A limit of entries is an entry of the limit of the tuples. -/
theorem mem_points_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {s : α → SymmetricProductSpace S d} {a : α → S} {s₀ : SymmetricProductSpace S d} {a₀ : S}
    (hs : Tendsto s l (𝓝 s₀)) (ha : Tendsto a l (𝓝 a₀)) (h : ∀ᶠ i in l, a i ∈ points (s i)) :
    a₀ ∈ points s₀ := by
  classical
  by_contra hmem
  obtain ⟨U, W, hU, hW, hsU, haW, hUW⟩ := SeparatedNhds.of_finset_finset
    (points s₀).toFinset ({a₀} : Finset S) (by simpa using hmem)
  obtain ⟨i, hi, hiU, hiW⟩ := (h.and ((hs.eventually ((isOpen_setOf_forall_mem hU).mem_nhds
    fun x hx => hsU (by simpa using hx))).and (ha.eventually (hW.mem_nhds
      (haW (by simp)))))).exists
  exact disjoint_left.1 hUW (hiU _ hi) hiW

end SymmetricProductSpace
