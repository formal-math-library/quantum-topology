/-
Decompositions given by nested compact stages.
-/
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UnitInterval
import Canon.Lemmas.TopologicalFour.Decomposition.Quotient

/-!
# Decompositions into components of nested stages

A decreasing sequence of compact stages defines the decomposition whose nondegenerate elements are
the components of the intersection of the components of the stages.  A map whose fibres are these
elements meets Bing's condition as soon as, for every stage, homeomorphisms supported in it make
the components of a deeper stage small.

* `TopologicalFour.isClosed_rel_componentIn`: sharing a component of a compact set is closed;
* `TopologicalFour.exists_metric_quotient_of_nested`: the decomposition space;
* `TopologicalFour.exists_forall_dist_lt_of_antitone`: closed relations shrinking into the fibres;
* `TopologicalFour.apply_mem_connectedComponentIn_of_isotopy`: isotopies preserve components;
* `TopologicalFour.exists_homeomorph_shrink_of_nested`: Bing's condition.
-/

open Metric Set

namespace TopologicalFour

universe u

/-- In a compact subset of a Hausdorff space, having the same component is a closed relation. -/
theorem isClosed_rel_componentIn {X : Type*} [TopologicalSpace X] [T2Space X] {S : Set X}
    (hS : IsCompact S) :
    IsClosed {p : X × X | p.1 ∈ S ∧ p.2 ∈ connectedComponentIn S p.1} := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hc : IsClosed {q : S × S | (q.1 : ConnectedComponents S) = q.2} :=
    isClosed_eq (ConnectedComponents.continuous_coe.comp continuous_fst)
      (ConnectedComponents.continuous_coe.comp continuous_snd)
  convert (hc.isCompact.image (continuous_subtype_val.prodMap continuous_subtype_val)).isClosed
    using 1
  ext ⟨a, b⟩
  constructor
  · rintro ⟨ha, hb⟩
    rw [connectedComponentIn_eq_image ha] at hb
    obtain ⟨b', hb', rfl⟩ := hb
    exact ⟨(⟨a, ha⟩, b'), (ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hb')), rfl⟩
  · rintro ⟨⟨a', b'⟩, h, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine ⟨a'.2, ?_⟩
    rw [connectedComponentIn_eq_image a'.2]
    exact ⟨b', by rw [ConnectedComponents.coe_eq_coe.1 h]; exact mem_connectedComponent, rfl⟩

/-- The decomposition space of a decreasing sequence of compact stages: a surjection onto a
compact metric space which identifies two points exactly when every stage has a component
containing both. -/
theorem exists_metric_quotient_of_nested {X : Type u} [MetricSpace X] [CompactSpace X]
    {T : ℕ → Set X} (hT : ∀ k, IsClosed (T k)) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : CompactSpace Y) (f : X → Y),
      Continuous f ∧ Function.Surjective f ∧
      ∀ x x', f x = f x' ↔ x = x' ∨ ∀ k, x ∈ T k ∧ x' ∈ connectedComponentIn (T k) x := by
  let r : Setoid X :=
    { r := fun x x' => x = x' ∨ ∀ k, x ∈ T k ∧ x' ∈ connectedComponentIn (T k) x
      iseqv := ⟨fun _ => Or.inl rfl, fun {x y} h => h.imp Eq.symm fun h k =>
          ⟨connectedComponentIn_subset _ _ (h k).2,
            by rw [← connectedComponentIn_eq (h k).2]; exact mem_connectedComponentIn (h k).1⟩,
        fun {x y z} h h' => by
          rcases h with rfl | h
          · exact h'
          rcases h' with rfl | h'
          · exact Or.inr h
          exact Or.inr fun k => ⟨(h k).1, by
            rw [connectedComponentIn_eq (h k).2]; exact (h' k).2⟩⟩ }
  refine exists_metric_quotient r ?_
  have : {p : X × X | r p.1 p.2} = {p : X × X | p.1 = p.2} ∪
      ⋂ k, {p : X × X | p.1 ∈ T k ∧ p.2 ∈ connectedComponentIn (T k) p.1} := by
    ext p
    simp only [mem_ofPred_eq, mem_union, mem_iInter]
    exact Iff.rfl
  rw [this]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_iInter fun k => isClosed_rel_componentIn (hT k).isCompact)

/-- A decreasing sequence of closed relations whose intersection lies in the kernel of a
continuous map is eventually in any uniform neighbourhood of the kernel. -/
theorem exists_forall_dist_lt_of_antitone {Z Y : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [T2Space Z] [MetricSpace Y] {f : Z → Y} (hf : Continuous f) {R : ℕ → Set (Z × Z)}
    (hR : ∀ k, IsClosed (R k)) (hanti : Antitone R)
    (hker : ∀ p : Z × Z, (∀ k, p ∈ R k) → f p.1 = f p.2) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, ∀ p ∈ R k, dist (f p.1) (f p.2) < ε := by
  by_contra! hne
  have hc : IsClosed {p : Z × Z | ε ≤ dist (f p.1) (f p.2)} :=
    isClosed_le continuous_const ((hf.comp continuous_fst).dist (hf.comp continuous_snd))
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k => R k ∩ {p | ε ≤ dist (f p.1) (f p.2)})
    (fun k => inter_subset_inter_left _ (hanti k.le_succ))
    (fun k => (hne k).imp fun _ h => ⟨h.1, h.2⟩) ((hR 0).inter hc).isCompact
    fun k => (hR k).inter hc
  rw [mem_iInter] at hp
  have := (hp 0).2
  rw [mem_ofPred_eq, hker p fun k => (hp k).1, dist_self] at this
  exact hε.not_ge this

/-- An isotopy of bijections which fix the points off a set carries each point of the set within
its component. -/
theorem apply_mem_connectedComponentIn_of_isotopy {X : Type*} [TopologicalSpace X] {S : Set X}
    {H : unitInterval → X → X} (hH : Continuous fun p : unitInterval × X => H p.1 p.2)
    (hbij : ∀ s, Function.Injective (H s)) (h0 : H 0 = id) (hS : ∀ s x, x ∉ S → H s x = x) {x : X}
    (hx : x ∈ S) (s : unitInterval) : H s x ∈ connectedComponentIn S x := by
  have hc : Continuous fun s => H s x := hH.comp (continuous_id.prodMk continuous_const)
  have hin : range (fun s => H s x) ⊆ S := by
    rintro - ⟨t, rfl⟩
    by_contra hn
    exact hn (by simpa [show H t x = x from hbij t (hS t _ hn)] using hx)
  exact (isPreconnected_range hc).subset_connectedComponentIn ⟨0, congrFun h0 x⟩ hin ⟨s, rfl⟩

/-- Bing's condition for nested stages: if for every stage and every bound some homeomorphism
supported in the stage and preserving each of its components makes all components of a deeper
stage smaller than the bound, then a map with the components of the intersection for fibres can
be shrunk by homeomorphisms supported in any given stage. -/
theorem exists_homeomorph_shrink_of_nested {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] {T : ℕ → Set X} (hT : ∀ k, IsClosed (T k)) (hanti : Antitone T) {f : X → Y}
    (hf : Continuous f)
    (hfib : ∀ x x', f x = f x' ↔ x = x' ∨ ∀ k, x ∈ T k ∧ x' ∈ connectedComponentIn (T k) x)
    (hsh : ∀ k, ∀ ε > 0, ∃ h : X ≃ₜ X, (∀ x, x ∉ T k → h x = x) ∧
      (∀ x ∈ T k, h x ∈ connectedComponentIn (T k) x) ∧
      ∃ m, ∀ x ∈ T m, diam (h '' connectedComponentIn (T m) x) < ε)
    (k₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ X, (∀ x, x ∉ T k₀ → h x = x) ∧ (∀ x, dist (f (h x)) (f x) < ε) ∧
      ∀ y, diam (h '' (f ⁻¹' {y})) < ε := by
  obtain ⟨k, hk⟩ := exists_forall_dist_lt_of_antitone hf
    (fun k => isClosed_rel_componentIn (hT k).isCompact)
    (fun _ _ hij p hp => ⟨hanti hij hp.1, connectedComponentIn_mono _ (hanti hij) hp.2⟩)
    (fun p hp => (hfib _ _).2 (Or.inr fun k => hp k)) hε
  obtain ⟨h, hfix, hcomp, m, hm⟩ := hsh (max k k₀) ε hε
  refine ⟨h, fun x hx => hfix x fun hx' => hx (hanti (le_max_right _ _) hx'), fun x => ?_,
    fun y => ?_⟩
  · by_cases hx : x ∈ T (max k k₀)
    · rw [dist_comm]
      exact hk (x, h x) ⟨hanti (le_max_left _ _) hx,
        connectedComponentIn_mono _ (hanti (le_max_left _ _)) (hcomp x hx)⟩
    · simpa [hfix x hx] using hε
  · by_cases hy : (h '' (f ⁻¹' {y})).Subsingleton
    · rwa [diam_subsingleton hy]
    obtain ⟨-, ⟨a, ha, rfl⟩, -, ⟨b, hb, rfl⟩, hab⟩ := not_subsingleton_iff.1 hy
    have hab' := ((hfib a b).1 ((mem_singleton_iff.1 ha).trans hb.symm)).resolve_left
      fun e => hab (e ▸ rfl)
    refine lt_of_le_of_lt (diam_mono (image_mono fun z hz => ?_) (Bornology.IsBounded.all _))
      (hm a (hab' m).1)
    rcases (hfib a z).1 ((mem_singleton_iff.1 ha).trans (mem_singleton_iff.1 hz).symm) with e | e
    · exact e ▸ mem_connectedComponentIn (hab' m).1
    · exact (e m).2

end TopologicalFour
