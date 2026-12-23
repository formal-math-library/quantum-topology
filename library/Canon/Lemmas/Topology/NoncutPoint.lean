/-
A compact connected space has a point whose complement is connected.
-/
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Points that do not cut a continuum

The complement of some point of a compact connected space is connected.

## Main results

* `Topology.exists_isPreconnected_compl_singleton`: spaces.
* `Topology.exists_isPreconnected_sdiff_singleton`: sets.
-/

open Set

namespace Topology

variable {X : Type*} [TopologicalSpace X]

/-- If a set and the rest of a connected space less a point are open, then the complement of the set
is connected. -/
theorem isPreconnected_compl_of_isOpen_of_isOpen [PreconnectedSpace X] {x : X} {A : Set X}
    (hA : IsOpen A) (hB : IsOpen (insert x A)ᶜ) : IsPreconnected Aᶜ := by
  classical
  refine isPreconnected_of_forall_constant fun f hf y hy z hz => ?_
  have hg : Continuous fun w => if w ∈ A then f x else f w := by
    have h2 : ContinuousOn (fun w => if w ∈ A then f x else f w) (insert x A) :=
      (continuousOn_const (c := f x)).congr fun w hw => by
        rcases hw with rfl | hw
        · exact ite_self _
        · exact if_pos hw
    have h1 := (hf.congr fun w hw => if_neg hw).union_of_isClosed h2 hA.isClosed_compl
      (isOpen_compl_iff.1 hB)
    rwa [eq_univ_of_subset (union_subset_union_right _ (subset_insert _ _)) (compl_union_self A),
      continuousOn_univ] at h1
  simpa [show y ∉ A from hy, show z ∉ A from hz] using
    PreconnectedSpace.constant ‹_› hg (x := y) (y := z)

/-- **The complement of some point** of a compact connected space is connected. -/
theorem exists_isPreconnected_compl_singleton (X : Type*) [TopologicalSpace X] [T1Space X]
    [CompactSpace X] [ConnectedSpace X] : ∃ x : X, IsPreconnected ({x}ᶜ : Set X) := by
  by_contra! h
  obtain ⟨p⟩ := ‹ConnectedSpace X›.toNonempty
  have h1 x : ∃ f : X → Bool, ContinuousOn f {x}ᶜ ∧ ∃ y ≠ x, f y ≠ f p := by
    by_contra! h2
    exact h x (isPreconnected_of_forall_constant fun f hf y hy z hz =>
      (h2 f hf y hy).trans (h2 f hf z hz).symm)
  choose f hf g hg hfg using h1
  -- the side of a point `x` away from `p`
  let B : X → Set X := fun x => {y | y ≠ x ∧ f x y ≠ f x p}
  have ho x (s : Set Bool) : IsOpen ({x}ᶜ ∩ f x ⁻¹' s) :=
    (hf x).isOpen_inter_preimage isOpen_compl_singleton (isOpen_discrete s)
  have hB x : IsOpen (insert x (B x))ᶜ := by
    convert ho x {f x p} using 1
    ext y
    simp only [B, mem_compl_iff, mem_insert_iff, mem_ofPred_eq]
    grind
  -- the sides of the points in a side lie in it
  have hsub {x y} (hy : y ∈ B x) : insert y (B y) ⊆ B x := by
    refine insert_subset hy fun z hz => ?_
    by_contra hzx
    exact hz.2 ((isPreconnected_compl_of_isOpen_of_isOpen (ho x {f x p}ᶜ) (hB x)).constant
      ((hf y).mono fun w hw (h : w = y) => hw (h ▸ hy)) hzx fun h => h.2 rfl)
  -- a smallest side
  obtain ⟨_, ⟨x, hx, rfl⟩, hmin⟩ := zorn_superset ((fun x => insert x (B x)) '' {p}ᶜ)
    fun c hc hchain => by
      rcases c.eq_empty_or_nonempty with rfl | hne
      · exact ⟨_, mem_image_of_mem _ (hg p), by simp⟩
      have : Nonempty c := hne.to_subtype
      have hcl s (hs : s ∈ c) : IsClosed s := by
        obtain ⟨x, -, rfl⟩ := hc hs
        exact isOpen_compl_iff.1 (hB x)
      obtain ⟨q, hq⟩ := IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (fun s hs t ht => (hchain.total hs ht).elim (fun h => ⟨s, hs, subset_rfl, h⟩)
          fun h => ⟨t, ht, h, subset_rfl⟩) (fun s hs => by
          obtain ⟨x, -, rfl⟩ := hc hs
          exact insert_nonempty _ _) (fun s hs => (hcl s hs).isCompact) hcl
      refine ⟨_, mem_image_of_mem _ (?_ : q ≠ p), fun s hs => ?_⟩
      · rintro rfl
        obtain ⟨s, hs⟩ := hne
        obtain ⟨x, hx, rfl⟩ := hc hs
        rcases hq _ hs with rfl | h
        exacts [hx rfl, h.2 rfl]
      · have hqs := hq s hs
        obtain ⟨x, -, rfl⟩ := hc hs
        rcases hqs with rfl | h
        exacts [subset_rfl, (hsub h).trans (subset_insert _ _)]
  have hy : insert (g x) (B (g x)) ⊆ B x := hsub ⟨hg x, hfg x⟩
  exact (hy (hmin (mem_image_of_mem _ fun h : g x = p => hfg x (h ▸ rfl))
    (hy.trans (subset_insert _ _)) (mem_insert _ _))).1 rfl

/-- **The rest of a compact connected set less some point** is connected. -/
theorem exists_isPreconnected_sdiff_singleton [T1Space X] {K : Set X} (hK : IsCompact K)
    (hc : IsConnected K) : ∃ x ∈ K, IsPreconnected (K \ {x}) := by
  have := isCompact_iff_compactSpace.1 hK
  have := isConnected_iff_connectedSpace.1 hc
  obtain ⟨x, hx⟩ := exists_isPreconnected_compl_singleton K
  refine ⟨x, x.2, ?_⟩
  convert hx.image _ continuous_subtype_val.continuousOn using 1
  ext y
  simp [and_comm]

end Topology
