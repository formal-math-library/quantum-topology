/-
Circles with a strip around them that turns over are one-sided.
-/
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# One-sided circles

A strip around a circle that turns over once round it, as around the core of a Möbius band, has a
connected complement of the circle.  So removing the circle from any connected open set around it
leaves a connected set.

## Main results

* `Topology.isPreconnected_sdiff_of_glide`
-/

open Set

namespace Topology

variable {X : Type*} [TopologicalSpace X] {q : ℝ × ℝ → X} {C U : Set X}

/-- **One-sided circles.**  Let the open map `q` of the plane be invariant under the glide reflection
`(t, y) ↦ (t + 1, -y)` and send the axis onto the closed set `C` and the other points off `C`.
Removing `C` from a connected open set around it leaves a connected set. -/
theorem isPreconnected_sdiff_of_glide (hq : Continuous q) (ho : IsOpenMap q)
    (hg : ∀ t y, q (t + 1, -y) = q (t, y)) (hC : IsClosed C) (h0 : range (fun t => q (t, 0)) = C)
    (hne : ∀ t y, y ≠ 0 → q (t, y) ∉ C) (hU : IsOpen U) (hCU : C ⊆ U) (hUc : IsConnected U) :
    IsPreconnected (U \ C) := by
  have hper : ∀ y, Function.Periodic (fun t => q (t, y)) 2 := fun y t => by
    show q (t + 2, y) = q (t, y)
    rw [show t + 2 = t + 1 + 1 by ring, ← neg_neg y, hg, neg_neg, ← hg t y]
  obtain ⟨u₀, v₀, -, hv₀, hI, h0', hsub⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 2)) (isCompact_singleton (x := (0 : ℝ)))
    (hU.preimage hq) (by
      rintro ⟨t, y⟩ ⟨-, rfl⟩
      exact hCU (h0.subset ⟨t, rfl⟩))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv₀ 0 (h0' rfl)
  have hmem : ∀ t y : ℝ, |y| < ε → q (t, y) ∈ U := by
    intro t y hy
    obtain ⟨t', ht', h⟩ := (hper y).exists_mem_Ico₀ two_pos t
    rw [show q (t, y) = q (t', y) from h]
    exact hsub ⟨hI ⟨ht'.1, ht'.2.le⟩, hball (by simpa [Real.dist_eq] using hy)⟩
  set N := q '' (univ ×ˢ Ioo 0 ε) with hN
  set N₀ := q '' (univ ×ˢ Ioo (-ε) ε) with hN₀
  have hNsub : N ⊆ U \ C := by
    rintro _ ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩
    exact ⟨hmem t y (abs_lt.2 ⟨by linarith [hy.1], hy.2⟩), hne t y hy.1.ne'⟩
  have hN₀sub : ∀ x ∈ N₀, x ∈ C ∨ x ∈ N := by
    rintro _ ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩
    rcases lt_trichotomy y 0 with h | rfl | h
    · exact Or.inr ⟨(t + 1, -y), ⟨trivial, by linarith, by linarith [hy.1]⟩, hg t y⟩
    · exact Or.inl (h0.subset ⟨t, rfl⟩)
    · exact Or.inr ⟨(t, y), ⟨trivial, h, hy.2⟩, rfl⟩
  have hcore : C ⊆ N₀ := by
    rw [← h0]
    rintro _ ⟨t, rfl⟩
    exact ⟨(t, 0), ⟨trivial, by linarith, hε⟩, rfl⟩
  have hconn : IsPreconnected N :=
    (isPreconnected_univ.prod isPreconnected_Ioo).image _ hq.continuousOn
  refine fun u v hu hv huv ⟨a, haU, hau⟩ ⟨b, hbU, hbv⟩ => ?_
  by_contra hno
  have hno' : ∀ x ∈ U \ C, x ∈ u → x ∈ v → False := fun x hx h₁ h₂ => hno ⟨x, hx, h₁, h₂⟩
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → U \ C ⊆ u ∪ v →
      (∀ x ∈ U \ C, x ∈ u → x ∈ v → False) → (U \ C ∩ v).Nonempty → N ⊆ u → False := by
    rintro u v hu hv huv hno ⟨b, hbU, hbv⟩ hNu
    obtain ⟨x, hxU, hxu | hxN, hxv, hxC⟩ := hUc.isPreconnected (u ∪ N₀) (v \ C)
      (hu.union (ho _ (isOpen_univ.prod isOpen_Ioo))) (hv.sdiff hC)
      (fun x hx => by
        by_cases hxC : x ∈ C
        · exact Or.inl (Or.inr (hcore hxC))
        · exact (huv ⟨hx, hxC⟩).imp (fun h => Or.inl h) fun h => ⟨h, hxC⟩)
      ⟨q (0, 0), hCU (h0.subset ⟨0, rfl⟩), Or.inr (hcore (h0.subset ⟨0, rfl⟩))⟩
      ⟨b, hbU.1, hbv, hbU.2⟩
    · exact hno x ⟨hxU, hxC⟩ hxu hxv
    · exact hno x ⟨hxU, hxC⟩ (hNu ((hN₀sub x hxN).resolve_left hxC)) hxv
  by_cases hNv : (N ∩ v).Nonempty
  · refine key v u hv hu (by rwa [union_comm]) (fun x hx h₁ h₂ => hno' x hx h₂ h₁)
      ⟨a, haU, hau⟩ fun x hx => ?_
    refine (huv (hNsub hx)).resolve_left fun hxu => ?_
    obtain ⟨y, hy, h₁, h₂⟩ := hconn u v hu hv (hNsub.trans huv) ⟨x, hx, hxu⟩ hNv
    exact hno' y (hNsub hy) h₁ h₂
  · exact key u v hu hv huv hno' ⟨b, hbU, hbv⟩ fun x hx =>
      (huv (hNsub hx)).resolve_right fun hxv => hNv ⟨x, hx, hxv⟩

end Topology
