import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval

/-!
# Subsets of the cube cut out by one coordinate, and velocities of curves in level sets

Facts used by the examples of progressive diagrams in the cube `[0,1]ⁿ`.
-/

open scoped ContDiff Topology

namespace CubeSlab

variable {n : ℕ}

/-- The differential of a map smooth on an open set kills the velocity of a curve along which the
map vanishes. -/
theorem fderiv_eq_zero_of_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → E} {x v : Fin n → ℝ} (hU : IsOpen U) (hx : x ∈ U)
    (hg : ContDiffOn ℝ ∞ g U) {γ : ℝ → Fin n → ℝ} (hγ : HasDerivAt γ v 0) (h0 : γ 0 = x)
    (hz : ∀ᶠ t in 𝓝 0, g (γ t) = 0) : fderiv ℝ g x v = 0 := by
  have hd : DifferentiableAt ℝ g x :=
    (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have h1 : HasDerivAt (g ∘ γ) (fderiv ℝ g x v) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h0.symm
  have h2 : HasDerivAt (g ∘ γ) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : E)).congr_of_eventuallyEq hz
  exact h1.unique h2

/-- An order-connected nonempty subset of the unit interval is connected. -/
theorem isConnected_of_ordConnected {I : Set unitInterval} (hI : I.OrdConnected)
    (hne : I.Nonempty) : IsConnected I :=
  ⟨hne, hI.isPreconnected⟩

/-- A slab of the cube over a connected set of values of one coordinate is connected. -/
theorem isConnected_slab (k : Fin n) {I : Set unitInterval} (hI : IsConnected I) :
    IsConnected {p : Fin n → unitInterval | p k ∈ I} := by
  classical
  have h : {p : Fin n → unitInterval | p k ∈ I} =
      Set.univ.pi (Function.update (fun _ => Set.univ) k I) := by
    ext p
    simp [Function.update_apply]
  rw [h]
  refine isConnected_univ_pi.2 fun i => ?_
  rcases eq_or_ne i k with rfl | hi
  · simpa using hI
  · simpa [Function.update_of_ne hi] using isConnected_univ (α := unitInterval)

/-- The closure of a slab of the cube is the slab over the closure. -/
theorem closure_slab (k : Fin n) (I : Set unitInterval) :
    closure {p : Fin n → unitInterval | p k ∈ I} = {p | p k ∈ closure I} :=
  ((isOpenMap_eval (X := fun _ : Fin n => unitInterval) k).preimage_closure_eq_closure_preimage
    (continuous_apply (A := fun _ : Fin n => unitInterval) k) I).symm

/-- The cube of dimension at least two stays connected without an interior point. -/
theorem isConnected_compl_singleton {c : Fin n → unitInterval} (hn : 2 ≤ n)
    (hc : ∀ k, c k ≠ 0 ∧ c k ≠ 1) : IsConnected ({c}ᶜ : Set (Fin n → unitInterval)) := by
  have lo : ∀ k, IsConnected {p : Fin n → unitInterval | p k ∈ Set.Iio (c k)} := fun k =>
    isConnected_slab k (isConnected_of_ordConnected Set.ordConnected_Iio
      ⟨0, unitInterval.pos_iff_ne_zero.2 (hc k).1⟩)
  have hi : ∀ k, IsConnected {p : Fin n → unitInterval | p k ∈ Set.Ioi (c k)} := fun k =>
    isConnected_slab k (isConnected_of_ordConnected Set.ordConnected_Ioi
      ⟨1, unitInterval.lt_one_iff_ne_one.2 (hc k).2⟩)
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin n, a ≠ b := ⟨⟨0, by omega⟩, ⟨1, hn⟩, by simp⟩
  let corner (t : unitInterval) : Fin n → unitInterval := fun _ => t
  have hcorner : ∀ t : unitInterval, t = 0 ∨ t = 1 → corner t ∈ ({c}ᶜ : Set _) := by
    intro t ht h
    have hh : t = c a := congrFun (Set.mem_singleton_iff.1 h) a
    rcases ht with rfl | rfl
    · exact (hc a).1 hh.symm
    · exact (hc a).2 hh.symm
  refine ⟨⟨_, hcorner 0 (Or.inl rfl)⟩, isPreconnected_of_forall (corner 0) fun q hq => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, q k ≠ c k := by
    by_contra h
    push Not at h
    exact hq (funext h)
  have sub : ∀ (k : Fin n) (I : Set unitInterval), c k ∉ I →
      {p : Fin n → unitInterval | p k ∈ I} ⊆ {c}ᶜ := by
    intro k I hI p hp h
    rw [Set.mem_singleton_iff] at h
    exact hI (by simpa [h] using hp)
  have zero_mem : ∀ k, corner 0 ∈ {p : Fin n → unitInterval | p k ∈ Set.Iio (c k)} := fun k =>
    unitInterval.pos_iff_ne_zero.2 (hc k).1
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · exact ⟨_, sub k _ (lt_irrefl (c k)), zero_mem k, hlt, (lo k).isPreconnected⟩
  · obtain ⟨m, hm⟩ : ∃ m, m ≠ k := by
      rcases eq_or_ne a k with rfl | h
      · exact ⟨b, hab.symm⟩
      · exact ⟨a, h⟩
    classical
    refine ⟨{p | p m ∈ Set.Iio (c m)} ∪ {p | p k ∈ Set.Ioi (c k)},
      Set.union_subset (sub m _ (lt_irrefl (c m))) (sub k _ (lt_irrefl (c k))),
      Or.inl (zero_mem m), Or.inr (show q k ∈ Set.Ioi (c k) from hgt), IsPreconnected.union
        (Function.update (corner 0) k 1) ?_ ?_ (lo m).isPreconnected (hi k).isPreconnected⟩
    · show Function.update (corner 0) k 1 m < c m
      rw [Function.update_of_ne hm]
      exact zero_mem m
    · show c k < Function.update (corner 0) k 1 k
      rw [Function.update_self]
      exact unitInterval.lt_one_iff_ne_one.2 (hc k).2

end CubeSlab
