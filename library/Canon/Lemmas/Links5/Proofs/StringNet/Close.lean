/-
Functions with nearby graphs over a set.
-/
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.NhdsSet
import Mathlib.Order.Filter.SmallSets
import Mathlib.Data.Set.Prod

/-!
# Nearby functions on a set

Two functions are close on a set when their graphs over it are. On a compact set and for continuous
functions this is nearness in the compact-open topology.

## Main definitions

* `Links5.closeOn f K`: the functions close to `f` on `K`.

## Main results

* `Links5.eventually_closeOn`: closeness in terms of open sets.
* `Links5.eventually_mapsTo`: nearby functions map closed parts into given open sets.
* `Links5.tendsto_closeOn`: continuous families.
-/

open Set Filter Topology Function

namespace Links5

variable {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The functions whose graphs over `K` are near the graph of `f`. -/
def closeOn (f : X → Y) (K : Set X) : Filter (X → Y) :=
  (𝓝ˢ (K.graphOn f)).smallSets.comap fun g => K.graphOn g

theorem eventually_closeOn {f : X → Y} {K : Set X} {P : (X → Y) → Prop} :
    (∀ᶠ g in closeOn f K, P g) ↔ ∃ O, IsOpen O ∧ (∀ x ∈ K, (x, f x) ∈ O) ∧
      ∀ g : X → Y, (∀ x ∈ K, (x, g x) ∈ O) → P g := by
  simp only [closeOn, eventually_comap, eventually_smallSets]
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨O, hO, hfO, hOs⟩ := mem_nhdsSet_iff_exists.1 hs
    refine ⟨O, hO, fun x hx => hfO ⟨x, hx, rfl⟩, fun g hg => h _ ?_ g rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hOs (hg x hx)
  · rintro ⟨O, hO, hfO, h⟩
    refine ⟨O, hO.mem_nhdsSet.2 ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hfO x hx
    · rintro t ht g rfl
      exact h g fun x hx => ht ⟨x, hx, rfl⟩

/-- A function is close to itself. -/
theorem pure_le_closeOn (f : X → Y) (K : Set X) : pure f ≤ closeOn f K := fun _ hs => by
  obtain ⟨O, -, hf, hP⟩ := eventually_closeOn.1 hs
  exact hP f hf

/-- What holds near `f` holds near all functions near `f`. -/
theorem eventually_eventually_closeOn {f : X → Y} {K : Set X} {P : (X → Y) → Prop}
    (h : ∀ᶠ g in closeOn f K, P g) : ∀ᶠ g in closeOn f K, ∀ᶠ g' in closeOn g K, P g' := by
  obtain ⟨O, hO, hf, hP⟩ := eventually_closeOn.1 h
  exact eventually_closeOn.2 ⟨O, hO, hf, fun g hg => eventually_closeOn.2 ⟨O, hO, hg, hP⟩⟩

/-- Nearby functions map closed parts into given open sets. -/
theorem eventually_mapsTo {f : X → Y} {K A : Set X} (hA : IsClosed A) {W : Set Y} (hW : IsOpen W)
    (hf : MapsTo f (K ∩ A) W) : ∀ᶠ g in closeOn f K, MapsTo g (K ∩ A) W := by
  refine eventually_closeOn.2 ⟨Prod.fst ⁻¹' Aᶜ ∪ Prod.snd ⁻¹' W,
    (hA.isOpen_compl.preimage continuous_fst).union (hW.preimage continuous_snd), fun x hx => ?_,
    fun g hg x hx => (hg x hx.1).resolve_left fun h => h hx.2⟩
  by_cases hxA : x ∈ A
  exacts [.inr (hf ⟨hx, hxA⟩), .inl hxA]

/-- Continuous families of functions on a compact set are close at near times. -/
theorem tendsto_closeOn [TopologicalSpace T] {F : T → X → Y} {A : Set T} {K : Set X}
    (hK : IsCompact K) (hF : ContinuousOn (uncurry F) (A ×ˢ K)) {t : T} (ht : t ∈ A) :
    Tendsto F (𝓝[A] t) (closeOn (F t) K) := by
  intro s hs
  obtain ⟨O, hO, hf, hP⟩ := eventually_closeOn.1 hs
  have key : {y : T × X | y ∈ A ×ˢ K → (y.2, uncurry F y) ∈ O} ∈ 𝓝[A] t ×ˢ 𝓝ˢ K := by
    refine hK.mem_prod_nhdsSet_of_forall fun x hx => ?_
    have h1 : ContinuousWithinAt (fun y : T × X => (y.2, uncurry F y)) (A ×ˢ K) (t, x) :=
      continuousWithinAt_snd.prodMk (hF (t, x) ⟨ht, hx⟩)
    have h2 := eventually_nhdsWithin_iff.1 (h1 (hO.mem_nhds (hf x hx)))
    rw [nhds_prod_eq] at h2
    exact Filter.prod_mono_left _ nhdsWithin_le_nhds h2
  obtain ⟨a, ha, b, hb, hab⟩ := mem_prod_iff.1 key
  rw [mem_map]
  filter_upwards [ha, self_mem_nhdsWithin] with r hr hrA
  exact hP _ fun x hx => hab (mk_mem_prod hr (subset_of_mem_nhdsSet hb hx)) ⟨hrA, hx⟩

end Links5
