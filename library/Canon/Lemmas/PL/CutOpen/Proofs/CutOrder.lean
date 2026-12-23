/-
Ordered sets cut open, and the links in the complexes of their chains.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SphereDisc
import Canon.Lemmas.PL.CutOpen.Proofs.CutSurface
import Mathlib.Data.Fintype.Powerset

/-!
# Ordered sets cut open

Let the complex of the chains of a finite ordered set `O₀` be a three-manifold with boundary, and
`R` an upper set in `O₀`, for instance the simplices of a triangulated three-manifold outside a
surface.  A map `f : O → O₀` cuts `O₀` open along the complement of `R` if it is bijective on the
elements below each element, and if the elements of `O` are the sides of `R`.  The complex of the
chains of `O` is then a three-manifold with boundary again, provided that the complement of `R` has
connected links.

## Main definitions

* `PL.chainLink a`: the triangles opposite `a` in the complex of chains.
* `PL.IsChainManifold O`: the complex of the chains of `O` is a three-manifold with boundary.
* `PL.IsOrderCut R f`: the map `f` cuts its target open along the complement of `R`.
* `PL.IsCutSet R`: the set `R` is such that what is cut open along its complement is a manifold.

## Main results

* `PL.IsOrderCut.isChainManifold`: the complex cut open is a three-manifold with boundary.
* `PL.IsOrderCut.degree_eq_one_iff`: its boundary lies over the complement of `R`.
-/

open Finset Canon.TriangleSurface

noncomputable section

namespace PL

variable {O O₀ : Type*} [PartialOrder O] [PartialOrder O₀] {R : Set O₀} {f : O → O₀} {a b m : O}

/-- The monotone map `f` cuts its target open along the complement of the upper set `R`: it is an
isomorphism on the elements below each element and on those above an element over `R`, and the
elements over `R` above each element are connected. -/
structure IsOrderCut (R : Set O₀) (f : O → O₀) : Prop where
  monotone : Monotone f
  exists_le : ∀ a, ∀ x ≤ f a, ∃ b ≤ a, f b = x
  le_of_le : ∀ {a b c}, a ≤ c → b ≤ c → f a ≤ f b → a ≤ b
  isUpperSet : IsUpperSet R
  eq_of_eq : ∀ {a b}, f a ∈ R → f a = f b → a = b
  exists_ge : ∀ a, f a ∈ R → ∀ x, f a ≤ x → ∃ b, a ≤ b ∧ f b = x
  exists_mem : ∀ a, ∃ b, a ≤ b ∧ f b ∈ R
  joined : ∀ {a b c}, a ≤ b → a ≤ c → f b ∈ R → f c ∈ R →
    Relation.EqvGen (fun x y => a ≤ x ∧ x ≤ y ∧ f x ∈ R) b c

/-- The triangles opposite `a` in the complex of chains. -/
def chainLink [Fintype O] (a : O) : Finset (Finset O) :=
  (Set.toFinite {t : Finset O |
    t.card = 3 ∧ a ∉ t ∧ IsChain (· ≤ ·) (insert a (t : Set O))}).toFinset

theorem mem_chainLink [Fintype O] [DecidableEq O] {t : Finset O} : t ∈ chainLink a ↔
    t.card = 3 ∧ a ∉ t ∧ ∀ x ∈ insert a t, ∀ y ∈ insert a t, x ≤ y ∨ y ≤ x := by
  rw [chainLink, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ← coe_insert]
  exact and_congr_right' (and_congr_right' ⟨fun h x hx y hy => h.total hx hy,
    fun h x hx y hy _ => h x hx y hy⟩)

/-- A chain has a greatest element. -/
theorem exists_forall_le {c : Finset O} (hne : c.Nonempty)
    (hc : ∀ x ∈ c, ∀ y ∈ c, x ≤ y ∨ y ≤ x) : ∃ m ∈ c, ∀ x ∈ c, x ≤ m := by
  obtain ⟨m, hm⟩ := c.exists_maximal hne
  exact ⟨m, hm.prop, fun x hx => (hc x hx m hm.prop).elim id fun h => hm.le_of_ge hx h⟩

/-- Above a chain there is room for a further element. -/
theorem forall_insert [DecidableEq O] {c : Finset O} (hc : ∀ x ∈ c, ∀ y ∈ c, x ≤ y ∨ y ≤ x) {m : O}
    (hm : ∀ x ∈ c, x ≤ m) : ∀ x ∈ insert m c, ∀ y ∈ insert m c, x ≤ y ∨ y ≤ x := by
  simp only [mem_insert, forall_eq_or_imp, le_refl, or_self, true_and]
  exact ⟨fun x hx => .inr (hm x hx), fun x hx => ⟨.inl (hm x hx), hc x hx⟩⟩

/-- The complex of the chains of `O` is a three-manifold with boundary: all chains lie in chains of
four elements, and the links are discs and spheres. -/
structure IsChainManifold (O : Type*) [PartialOrder O] [Fintype O] [DecidableEq O] : Prop where
  exists_mem : ∀ (a : O) (c : Finset O), a ∉ c →
    (∀ x ∈ insert a c, ∀ y ∈ insert a c, x ≤ y ∨ y ≤ x) → ∃ t ∈ chainLink a, c ⊆ t
  isDisc_or : ∀ a : O, IsDisc (chainLink a) ∨ IsSurface (chainLink a) ∧
    IsConnected (chainLink a) ∧ boundary (chainLink a) = ∅ ∧ eulerChar (chainLink a) = 2

/-- The links are surfaces. -/
theorem IsChainManifold.isSurface [Fintype O] [DecidableEq O] (hO : IsChainManifold O) (a : O) :
    IsSurface (chainLink a) ∧ IsConnected (chainLink a) :=
  (hO.isDisc_or a).elim (fun h => ⟨h.toIsSurface, h.connected⟩) fun h => ⟨h.1, h.2.1⟩

/-- The link of `a` in the complement of `R`. -/
def wallLink [Fintype O] [DecidableEq O] (R : Set O) (a : O) : Finset (Finset O) :=
  open scoped Classical in (edges (chainLink a)).filter fun e => ∀ x ∈ e, x ∉ R

theorem mem_wallLink [Fintype O] [DecidableEq O] {R : Set O} {e : Finset O} :
    e ∈ wallLink R a ↔ e ∈ edges (chainLink a) ∧ ∀ x ∈ e, x ∉ R := by
  classical exact mem_filter

/-- The complement of `R` is a surface with connected links, and contains the boundary. -/
structure IsCutSet [Fintype O] [DecidableEq O] (R : Set O) : Prop where
  exists_mem : ∀ a, ∀ t ∈ chainLink a, ∃ x ∈ insert a t, x ∈ R
  degree_eq : ∀ a, ∀ e ∈ edges (chainLink a), (∃ x ∈ insert a e, x ∈ R) →
    degree (chainLink a) e = 2
  exists_mem_wallLink : ∀ (a : O) (c : Finset O), a ∉ c →
    (∀ x ∈ insert a c, ∀ y ∈ insert a c, x ≤ y ∨ y ≤ x) → (∀ x ∈ insert a c, x ∉ R) →
    ∃ e ∈ wallLink R a, c ⊆ e
  joined : ∀ a ∉ R, ∀ v ∈ vertices (wallLink R a), ∀ w ∈ vertices (wallLink R a),
    Relation.ReflTransGen (fun x y => ({x, y} : Finset O) ∈ wallLink R a) v w

namespace IsOrderCut

variable (h : IsOrderCut R f)
include h

/-- Comparable elements with the same image are equal. -/
theorem eq_of_comparable (hab : a ≤ b ∨ b ≤ a) (e : f a = f b) : a = b := by
  rcases hab with hab | hab
  · exact le_antisymm hab (h.le_of_le le_rfl hab e.ge)
  · exact le_antisymm (h.le_of_le le_rfl hab e.le) hab

/-- Near an element over `R` the map has an inverse. -/
theorem exists_inverse (hm : f m ∈ R) : ∃ g : O₀ → O,
    (∀ x, x ≤ f m ∨ f m ≤ x → f (g x) = x) ∧ (∀ b, b ≤ m ∨ m ≤ b → g (f b) = b) ∧
      ∀ x y, x ≤ f m ∨ f m ≤ x → y ≤ f m ∨ f m ≤ y → x ≤ y → g x ≤ g y := by
  have hu {b b' : O} (hb : b ≤ m ∨ m ≤ b) (hb' : b' ≤ m ∨ m ≤ b') (e : f b = f b') : b = b' := by
    rcases hb with hb | hb
    · rcases hb' with hb' | hb'
      · exact le_antisymm (h.le_of_le hb hb' e.le) (h.le_of_le hb' hb e.ge)
      · exact (h.eq_of_eq (h.isUpperSet (h.monotone hb') hm) e.symm).symm
    · exact h.eq_of_eq (h.isUpperSet (h.monotone hb) hm) e
  have hex (x : O₀) (hx : x ≤ f m ∨ f m ≤ x) : ∃ b, (b ≤ m ∨ m ≤ b) ∧ f b = x := by
    rcases hx with hx | hx
    · obtain ⟨b, hb, e⟩ := h.exists_le m x hx
      exact ⟨b, .inl hb, e⟩
    · obtain ⟨b, hb, e⟩ := h.exists_ge m hm x hx
      exact ⟨b, .inr hb, e⟩
  have : Nonempty O := ⟨m⟩
  choose! g hg using hex
  refine ⟨g, fun x hx => (hg x hx).2, fun b hb => ?_, fun x y hx hy hxy => ?_⟩
  · have h1 := hg (f b) (hb.imp (fun h' => h.monotone h') fun h' => h.monotone h')
    exact hu h1.1 hb h1.2
  · obtain ⟨hgx, ex⟩ := hg x hx
    obtain ⟨hgy, ey⟩ := hg y hy
    obtain ⟨b, hb, e⟩ := h.exists_le (g y) x (hxy.trans_eq ey.symm)
    suffices g x = b from this ▸ hb
    refine hu hgx ?_ (ex.trans e.symm)
    rcases hgy with hgy | hgy
    · exact .inl (hb.trans hgy)
    · rcases hx with hx | hx
      · exact .inl (h.le_of_le hb hgy (e ▸ hx))
      · exact .inr (h.le_of_le hgy hb (e ▸ hx))

variable [Fintype O] [Fintype O₀] [DecidableEq O] [DecidableEq O₀] {c e t t' : Finset O}

/-- Chains go to chains. -/
theorem image_mem_chainLink (ht : t ∈ chainLink a) : t.image f ∈ chainLink (f a) := by
  obtain ⟨hc, ha, ht⟩ := mem_chainLink.1 ht
  refine mem_chainLink.2 ⟨?_, fun hf => ?_, ?_⟩
  · rw [card_image_of_injOn, hc]
    intro x hx y hy e
    exact h.eq_of_comparable (ht x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)) e
  · obtain ⟨x, hx, e⟩ := mem_image.1 hf
    exact ha (h.eq_of_comparable (ht x (mem_insert_of_mem hx) a (mem_insert_self a t)) e ▸ hx)
  · rw [← image_insert]
    intro x' hx' y' hy'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hy'
    exact (ht x hx y hy).imp (fun h' => h.monotone h') fun h' => h.monotone h'

/-- The chains through an element over `R` correspond to the chains through its image. -/
theorem exists_lift (hm : f m ∈ R) (ham : a ≤ m ∨ m ≤ a) : ∃ g : O₀ → O,
    (∀ c : Finset O, (∀ x ∈ c, x ≤ m ∨ m ≤ x) → (c.image f).image g = c) ∧
      ∀ s ∈ chainLink (f a), f m ∈ insert (f a) s → s.image g ∈ chainLink a ∧
        ∀ d ⊆ s, (d.image g).image f = d := by
  obtain ⟨g, hfg, hgf, hg⟩ := h.exists_inverse hm
  refine ⟨g, fun c hc => ?_, fun s hs hms => ?_⟩
  · rw [image_image]
    exact (image_congr fun x hx => hgf x (hc x hx)).trans image_id
  · obtain ⟨hsc, has, hs⟩ := mem_chainLink.1 hs
    have hcm : ∀ x ∈ insert (f a) s, x ≤ f m ∨ f m ≤ x := fun x hx => hs x hx _ hms
    have hd : ∀ d ⊆ s, (d.image g).image f = d := fun d hd => by
      rw [image_image]
      exact (image_congr fun x hx => hfg x (hcm x (mem_insert_of_mem (hd hx)))).trans image_id
    refine ⟨mem_chainLink.2 ⟨?_, fun ha => ?_, ?_⟩, hd⟩
    · rw [card_image_of_injOn, hsc]
      intro x hx y hy e
      rw [← hfg x (hcm x (mem_insert_of_mem hx)), e, hfg y (hcm y (mem_insert_of_mem hy))]
    · obtain ⟨x, hx, e⟩ := mem_image.1 ha
      exact has (e ▸ (hfg x (hcm x (mem_insert_of_mem hx))).symm ▸ hx)
    · nth_rw 1 2 [← hgf a ham]
      rw [← image_insert]
      intro x' hx' y' hy'
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hy'
      exact (hs x hx y hy).imp (hg x y (hcm x hx) (hcm y hy)) (hg y x (hcm y hy) (hcm x hx))

/-- An edge with a corner over `R` lies in as many triangles as its image. -/
theorem degree_eq (he : e ∈ edges (chainLink a)) (hme : m ∈ insert a e) (hm : f m ∈ R) :
    degree (chainLink a) e = degree (chainLink (f a)) (e.image f) := by
  obtain ⟨-, t₀, ht₀, het₀⟩ := mem_edges.1 he
  have hcm {t : Finset O} (ht : t ∈ chainLink a) (het : e ⊆ t) : ∀ x ∈ insert a t, x ≤ m ∨ m ≤ x :=
    fun x hx => (mem_chainLink.1 ht).2.2 x hx m (insert_subset_insert a het hme)
  obtain ⟨g, hgf, hg⟩ := h.exists_lift hm (hcm ht₀ het₀ a (mem_insert_self a t₀))
  have hfm {s : Finset O₀} (hes : e.image f ⊆ s) : f m ∈ insert (f a) s := by
    refine insert_subset_insert (f a) hes ?_
    rw [← image_insert]
    exact mem_image_of_mem f hme
  refine card_nbij' (image f) (image g) (fun t ht => ?_) (fun s hs => ?_) (fun t ht => ?_)
    fun s hs => ?_
  · obtain ⟨ht, het⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨h.image_mem_chainLink ht, image_subset_image het⟩
  · obtain ⟨hs, hes⟩ := mem_filter.1 hs
    refine mem_filter.2 ⟨(hg s hs (hfm hes)).1, ?_⟩
    rw [← hgf e fun x hx => hcm ht₀ het₀ x (mem_insert_of_mem (het₀ hx))]
    exact image_subset_image hes
  · obtain ⟨ht, het⟩ := mem_filter.1 ht
    exact hgf t fun x hx => hcm ht het x (mem_insert_of_mem hx)
  · obtain ⟨hs, hes⟩ := mem_filter.1 hs
    exact (hg s hs (hfm hes)).2 s subset_rfl

/-- Edges go to edges. -/
theorem image_mem_edges (he : e ∈ edges (chainLink a)) :
    e.image f ∈ edges (chainLink (f a)) := by
  obtain ⟨hec, t, ht, het⟩ := mem_edges.1 he
  refine mem_edges.2 ⟨?_, _, h.image_mem_chainLink ht, image_subset_image het⟩
  rw [card_image_of_injOn, hec]
  exact fun x hx y hy e => h.eq_of_comparable ((mem_chainLink.1 ht).2.2 x
    (mem_insert_of_mem (het hx)) y (mem_insert_of_mem (het hy))) e

variable (hO : IsChainManifold O₀)
include hO

/-- The chains of four elements through a chain with an element over `R` are joined. -/
theorem reflTransGen_adj_of_mem (hc : c.card ≤ 2) (ht : t ∈ chainLink a) (ht' : t' ∈ chainLink a)
    (hct : c ⊆ t) (hct' : c ⊆ t') (hmc : m ∈ insert a c) (hm : f m ∈ R) :
    Relation.ReflTransGen (Adj (chainLink a) (c ⊆ ·)) t t' := by
  have hcm {t : Finset O} (ht : t ∈ chainLink a) (hct : c ⊆ t) : ∀ x ∈ insert a t, x ≤ m ∨ m ≤ x :=
    fun x hx => (mem_chainLink.1 ht).2.2 x hx m (insert_subset_insert a hct hmc)
  obtain ⟨g, hgf, hg⟩ := h.exists_lift hm (hcm ht hct a (mem_insert_self a t))
  have hw := Canon.TriangleSurface.reflTransGen_adj (hO.isSurface (f a)).1 (hO.isSurface (f a)).2
    (card_image_le.trans hc) (h.image_mem_chainLink ht) (h.image_mem_chainLink ht')
    (image_subset_image hct) (image_subset_image hct')
  have h1 := Relation.ReflTransGen.lift (p := Adj (chainLink a) (c ⊆ ·)) (image g) ?_ _ _ hw
  · rwa [Function.onFun, hgf t fun x hx => hcm ht hct x (mem_insert_of_mem hx),
      hgf t' fun x hx => hcm ht' hct' x (mem_insert_of_mem hx)] at h1
  · rintro s s' ⟨hs, hs', e, he, hce, hes, hes'⟩
    have hfm {s : Finset O₀} (hes : c.image f ⊆ s) : f m ∈ insert (f a) s := by
      refine insert_subset_insert (f a) hes ?_
      rw [← image_insert]
      exact mem_image_of_mem f hmc
    obtain ⟨h2, h3⟩ := hg s hs (hfm (hce.trans hes))
    refine ⟨h2, (hg s' hs' (hfm (hce.trans hes'))).1, e.image g, mem_edges.2 ⟨?_, _, h2,
      image_subset_image hes⟩, ?_, image_subset_image hes, image_subset_image hes'⟩
    · refine le_antisymm (card_image_le.trans (mem_edges.1 he).1.le) ?_
      rw [← (mem_edges.1 he).1]
      nth_rw 1 [← h3 e hes]
      exact card_image_le
    · rw [← hgf c fun x hx => hcm ht hct x (mem_insert_of_mem (hct hx))]
      exact image_subset_image hce

/-- A chain with an element over `R` lies in a chain of four elements. -/
theorem exists_mem_chainLink_of_mem (hac : a ∉ c)
    (hc : ∀ x ∈ insert a c, ∀ y ∈ insert a c, x ≤ y ∨ y ≤ x) (hmc : m ∈ insert a c) (hm : f m ∈ R) :
    ∃ t ∈ chainLink a, c ⊆ t := by
  obtain ⟨g, hgf, hg⟩ := h.exists_lift hm (hc a (mem_insert_self a c) m hmc)
  have hac' : f a ∉ c.image f := fun hf => by
    obtain ⟨x, hx, e⟩ := mem_image.1 hf
    exact hac (h.eq_of_comparable (hc x (mem_insert_of_mem hx) a (mem_insert_self a c)) e ▸ hx)
  obtain ⟨s, hs, hcs⟩ := hO.exists_mem (f a) (c.image f) hac' <| by
    rw [← image_insert]
    intro x' hx' y' hy'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hy'
    exact (hc x hx y hy).imp (fun h' => h.monotone h') fun h' => h.monotone h'
  refine ⟨s.image g, (hg s hs (insert_subset_insert (f a) hcs ?_)).1, ?_⟩
  · rw [← image_insert]
    exact mem_image_of_mem f hmc
  · rw [← hgf c fun x hx => hc x (mem_insert_of_mem hx) m hmc]
    exact image_subset_image hcs

/-- Every chain lies in a chain of four elements. -/
theorem exists_mem_chainLink (hac : a ∉ c)
    (hc : ∀ x ∈ insert a c, ∀ y ∈ insert a c, x ≤ y ∨ y ≤ x) : ∃ t ∈ chainLink a, c ⊆ t := by
  by_cases hex : ∃ m ∈ insert a c, f m ∈ R
  · obtain ⟨m, hm, hmR⟩ := hex
    exact h.exists_mem_chainLink_of_mem hO hac hc hm hmR
  obtain ⟨m, hm, hcm⟩ := exists_forall_le (insert_nonempty a c) hc
  obtain ⟨x, hmx, hxR⟩ := h.exists_mem m
  have hax : a ∉ insert x c := fun hax => by
    rcases mem_insert.1 hax with rfl | hax
    exacts [hex ⟨a, mem_insert_self a c, hxR⟩, hac hax]
  have hch : ∀ y ∈ insert a (insert x c), ∀ z ∈ insert a (insert x c), y ≤ z ∨ z ≤ y := by
    rw [insert_comm]
    exact forall_insert hc fun y hy => (hcm y hy).trans hmx
  obtain ⟨t, ht, hct⟩ := h.exists_mem_chainLink_of_mem hO hax hch
    (mem_insert_of_mem (mem_insert_self x c)) hxR
  exact ⟨t, ht, (subset_insert x c).trans hct⟩

variable (hR : IsCutSet R)
include hR

/-- The chains of four elements through a chain are joined. -/
theorem reflTransGen_adj (hc : c.card ≤ 1) (ht : t ∈ chainLink a) (ht' : t' ∈ chainLink a)
    (hct : c ⊆ t) (hct' : c ⊆ t') : Relation.ReflTransGen (Adj (chainLink a) (c ⊆ ·)) t t' := by
  by_cases hex : ∃ m ∈ insert a c, f m ∈ R
  · obtain ⟨m, hm, hmR⟩ := hex
    exact h.reflTransGen_adj_of_mem hO (hc.trans one_le_two) ht ht' hct hct' hm hmR
  have hchain : ∀ x ∈ insert a c, ∀ y ∈ insert a c, x ≤ y ∨ y ≤ x := fun x hx y hy =>
    (mem_chainLink.1 ht).2.2 x (insert_subset_insert a hct hx) y (insert_subset_insert a hct hy)
  have hac : a ∉ c := fun h => (mem_chainLink.1 ht).2.1 (hct h)
  obtain ⟨m, hm, hcm⟩ := exists_forall_le (insert_nonempty a c) hchain
  -- each chain has an element over `R`, above the given ones
  have hup {t : Finset O} (ht : t ∈ chainLink a) (hct : c ⊆ t) : ∃ x ∈ t, m ≤ x ∧ f x ∈ R := by
    obtain ⟨y, hy, hyR⟩ := hR.exists_mem (f a) _ (h.image_mem_chainLink ht)
    rw [← image_insert] at hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    refine ⟨x, (mem_insert.1 hx).resolve_left ?_, ?_, hyR⟩
    · rintro rfl
      exact hex ⟨x, mem_insert_self x c, hyR⟩
    · exact ((mem_chainLink.1 ht).2.2 m (insert_subset_insert a hct hm) x hx).elim id fun h' =>
        absurd ⟨m, hm, h.isUpperSet (h.monotone h') hyR⟩ hex
  have hJ {x : O} (hxR : f x ∈ R) {t t' : Finset O} (ht : t ∈ chainLink a) (ht' : t' ∈ chainLink a)
      (hct : insert x c ⊆ t) (hct' : insert x c ⊆ t') :
      Relation.ReflTransGen (Adj (chainLink a) (c ⊆ ·)) t t' := by
    refine Relation.ReflTransGen.mono (fun _ _ h => ?_) _ _ (h.reflTransGen_adj_of_mem hO
      ((card_insert_le x c).trans (Nat.succ_le_succ hc)) ht ht' hct hct'
      (mem_insert_of_mem (mem_insert_self x c)) hxR)
    obtain ⟨h1, h2, e, he, hce, h3⟩ := h
    exact ⟨h1, h2, e, he, (subset_insert x c).trans hce, h3⟩
  have hQ {y z : O} (hyz : Relation.EqvGen (fun x y => m ≤ x ∧ x ≤ y ∧ f x ∈ R) y z) :
      (m ≤ y ∧ f y ∈ R ∧ ∀ u ∈ chainLink a, insert y c ⊆ u →
        Relation.ReflTransGen (Adj (chainLink a) (c ⊆ ·)) t u) ↔
      (m ≤ z ∧ f z ∈ R ∧ ∀ u ∈ chainLink a, insert z c ⊆ u →
        Relation.ReflTransGen (Adj (chainLink a) (c ⊆ ·)) t u) := by
    induction hyz with
    | rel y z hyz =>
      obtain ⟨hmy, hyz, hyR⟩ := hyz
      have hzR := h.isUpperSet (h.monotone hyz) hyR
      have ha : a ∉ insert y (insert z c) := fun ha => by
        rcases mem_insert.1 ha with rfl | ha
        · exact hex ⟨a, mem_insert_self a c, hyR⟩
        rcases mem_insert.1 ha with rfl | ha
        exacts [hex ⟨a, mem_insert_self a c, hzR⟩, hac ha]
      have hch : ∀ u ∈ insert a (insert y (insert z c)), ∀ v ∈ insert a (insert y (insert z c)),
          u ≤ v ∨ v ≤ u := by
        have h1 : ∀ u ∈ insert a c, u ≤ y := fun u hu => (hcm u hu).trans hmy
        rw [insert_comm y, insert_comm a, insert_comm a]
        refine forall_insert (forall_insert hchain h1) fun u hu => ?_
        exact (mem_insert.1 hu).elim (fun hu => hu.trans_le hyz) fun hu => (h1 u hu).trans hyz
      obtain ⟨w, hw, hcw⟩ := h.exists_mem_chainLink hO ha hch
      have hyw : insert y c ⊆ w := (insert_subset_insert y (subset_insert z c)).trans hcw
      have hzw : insert z c ⊆ w := (subset_insert y _).trans hcw
      exact ⟨fun hy => ⟨hmy.trans hyz, hzR, fun u hu hcu => (hy.2.2 w hw hyw).trans
        (hJ hzR hw hu hzw hcu)⟩, fun hz => ⟨hmy, hyR, fun u hu hcu => (hz.2.2 w hw hzw).trans
        (hJ hyR hw hu hyw hcu)⟩⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨x, hxt, hmx, hxR⟩ := hup ht hct
  obtain ⟨x', hxt', hmx', hxR'⟩ := hup ht' hct'
  exact ((hQ (h.joined hmx hmx' hxR hxR')).1 ⟨hmx, hxR, fun u hu hcu => hJ hxR ht hu
    (insert_subset hxt hct) hcu⟩).2.2 t' ht' (insert_subset hxt' hct')

/-- An edge over the complement of `R` lies in one triangle. -/
theorem degree_eq_one (he : e ∈ edges (chainLink a)) (heR : ∀ x ∈ insert a e, f x ∉ R) :
    degree (chainLink a) e = 1 := by
  obtain ⟨hec, t₀, ht₀, het₀⟩ := mem_edges.1 he
  refine card_eq_one.2 ⟨t₀, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨ht₀, het₀⟩,
    fun t ht => ?_⟩⟩
  obtain ⟨ht, het⟩ := mem_filter.1 ht
  obtain ⟨hac, -, hchain⟩ := mem_chainLink.1 ht₀
  have hch : ∀ x ∈ insert a e, ∀ y ∈ insert a e, x ≤ y ∨ y ≤ x := fun x hx y hy =>
    hchain x (insert_subset_insert a het₀ hx) y (insert_subset_insert a het₀ hy)
  have hae : a ∉ e := fun h => (mem_chainLink.1 ht₀).2.1 (het₀ h)
  obtain ⟨m, hm, hcm⟩ := exists_forall_le (insert_nonempty a e) hch
  have hup {t : Finset O} (ht : t ∈ chainLink a) (het : e ⊆ t) :
      ∃ x, t = insert x e ∧ m ≤ x ∧ f x ∈ R := by
    obtain ⟨y, hy, hyR⟩ := hR.exists_mem (f a) _ (h.image_mem_chainLink ht)
    rw [← image_insert] at hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    have hxe : x ∉ insert a e := fun h => heR x h hyR
    have hxt : x ∈ t := (mem_insert.1 hx).resolve_left fun h => hxe (h ▸ mem_insert_self a e)
    refine ⟨x, (eq_of_subset_of_card_le (insert_subset hxt het) ?_).symm, ?_, hyR⟩
    · rw [card_insert_of_notMem fun h => hxe (mem_insert_of_mem h), hec, (mem_chainLink.1 ht).1]
    · exact ((mem_chainLink.1 ht).2.2 m (insert_subset_insert a het hm) x hx).elim id fun h' =>
        absurd (h.isUpperSet (h.monotone h') hyR) (heR m hm)
  obtain ⟨x₀, rfl, hmx₀, hx₀R⟩ := hup ht₀ het₀
  obtain ⟨x, rfl, hmx, hxR⟩ := hup ht het
  suffices hxx : ∀ {y z : O}, Relation.EqvGen (fun x y => m ≤ x ∧ x ≤ y ∧ f x ∈ R) y z → y = z by
    rw [hxx (h.joined hmx hmx₀ hxR hx₀R)]
  intro y z hyz
  induction hyz with
  | rel y z hyz =>
    obtain ⟨hmy, hyz, hyR⟩ := hyz
    by_contra hne
    have hzR := h.isUpperSet (h.monotone hyz) hyR
    have hye : y ∉ insert a e := fun h => heR y h hyR
    have hze : z ∉ insert a e := fun h => heR z h hzR
    have h1 : ∀ u ∈ insert a e, u ≤ y := fun u hu => (hcm u hu).trans hmy
    obtain ⟨t, ht, hct⟩ := h.exists_mem_chainLink hO (a := a) (c := insert z (insert y e))
      (by
        simp only [mem_insert, not_or]
        exact ⟨fun h => hze (h ▸ mem_insert_self a e), fun h => hye (h ▸ mem_insert_self a e),
          hae⟩) (by
        rw [insert_comm a, insert_comm a]
        refine forall_insert (forall_insert hch h1) fun u hu => ?_
        exact (mem_insert.1 hu).elim (fun hu => hu.trans_le hyz) fun hu => (h1 u hu).trans hyz)
    have h2 := card_le_card hct
    rw [(mem_chainLink.1 ht).1, card_insert_of_notMem, card_insert_of_notMem, hec] at h2
    · omega
    · exact fun h => hye (mem_insert_of_mem h)
    · simp only [mem_insert, not_or]
      exact ⟨fun h => hne h.symm, fun h => hze (mem_insert_of_mem h)⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The boundary edges are those over the complement of `R`. -/
theorem degree_eq_one_iff (he : e ∈ edges (chainLink a)) :
    degree (chainLink a) e = 1 ↔ ∀ x ∈ insert a e, f x ∉ R := by
  refine ⟨fun hd m hm hmR => ?_, h.degree_eq_one hO hR he⟩
  rw [h.degree_eq he hm hmR, hR.degree_eq (f a) _ (h.image_mem_edges he)
    ⟨f m, image_insert f a e ▸ mem_image_of_mem f hm, hmR⟩] at hd
  exact absurd hd (by norm_num)

/-- The links are connected surfaces. -/
theorem isSurface_chainLink (a : O) : IsSurface (chainLink a) ∧ IsConnected (chainLink a) := by
  refine ⟨⟨fun t ht => (mem_chainLink.1 ht).1, fun e he => ?_, fun v s hs hvs t ht hvt => ?_⟩, ?_,
    fun s hs t ht => ?_⟩
  · by_cases hex : ∀ x ∈ insert a e, f x ∉ R
    · exact (h.degree_eq_one hO hR he hex).trans_le one_le_two
    · push Not at hex
      obtain ⟨m, hm, hmR⟩ := hex
      exact (h.degree_eq he hm hmR).trans_le
        ((hO.isSurface (f a)).1.degree_le _ (h.image_mem_edges he))
  · simpa only [singleton_subset_iff] using h.reflTransGen_adj hO hR (card_singleton v).le hs ht
      (singleton_subset_iff.2 hvs) (singleton_subset_iff.2 hvt)
  · obtain ⟨t, ht, -⟩ := h.exists_mem_chainLink hO (notMem_empty a) (by simp)
    exact ⟨t, ht⟩
  · simpa only [empty_subset] using h.reflTransGen_adj hO hR (card_empty.trans_le zero_le_one) hs ht
      (empty_subset s) (empty_subset t)

/-- The links at the elements over `R` are spheres. -/
theorem isSphere_chainLink (ha : f a ∈ R) :
    boundary (chainLink a) = ∅ ∧ eulerChar (chainLink a) = 2 := by
  obtain ⟨g, hgf, hg⟩ := h.exists_lift ha (.inl le_rfl)
  have himg : (chainLink a).image (image f) = chainLink (f a) := by
    ext s
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
      exact h.image_mem_chainLink ht
    · obtain ⟨h1, h2⟩ := hg s hs (mem_insert_self _ s)
      exact mem_image.2 ⟨_, h1, h2 s subset_rfl⟩
  have hinj : Set.InjOn f (vertices (chainLink a)) := by
    have h1 {v : O} (hv : v ∈ vertices (chainLink a)) : g (f v) = v := by
      obtain ⟨t, ht, hvt⟩ := mem_vertices.1 hv
      have h2 := hgf {v} fun x hx => (mem_chainLink.1 ht).2.2 x
        (mem_insert_of_mem (mem_singleton.1 hx ▸ hvt)) a (mem_insert_self a t)
      rwa [image_singleton, image_singleton, singleton_inj] at h2
    intro v hv w hw e
    rw [← h1 hv, e, h1 hw]
  refine ⟨eq_empty_of_forall_notMem fun e he => ?_, ?_⟩
  · obtain ⟨he, hd⟩ := mem_boundary.1 he
    exact (h.degree_eq_one_iff hO hR he).1 hd a (mem_insert_self a e) ha
  · rw [← eulerChar_image hinj, himg]
    rcases hO.isDisc_or (f a) with hD | hS
    · obtain ⟨e, he⟩ := hD.boundary_nonempty
      obtain ⟨he, hd⟩ := mem_boundary.1 he
      rw [hR.degree_eq (f a) e he ⟨f a, mem_insert_self _ e, ha⟩] at hd
      exact absurd hd (by norm_num)
    · exact hS.2.2.2

/-- The link of the image of an element over the complement of `R` is cut open. -/
theorem isCut (ha : f a ∉ R) : IsCut (chainLink (f a)) (wallLink R (f a)) (chainLink a) f := by
  classical
  refine ⟨fun t ht => h.image_mem_chainLink ht, fun t ht t' ht' e => ?_, fun e he => ?_⟩
  · obtain ⟨y, hy, hyR⟩ := hR.exists_mem (f a) _ (h.image_mem_chainLink ht)
    have hy := (mem_insert.1 hy).resolve_left fun e => ha (e ▸ hyR)
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    obtain ⟨x', hx', e'⟩ := mem_image.1 (show f x ∈ t'.image f from e ▸ hy)
    obtain rfl := h.eq_of_eq hyR e'.symm
    have h1 {t : Finset O} (ht : t ∈ chainLink a) (hx : x ∈ t) : ∀ y ∈ insert a t, y ≤ x ∨ x ≤ y :=
      fun y hy => (mem_chainLink.1 ht).2.2 y hy x (mem_insert_of_mem hx)
    obtain ⟨g, hgf, -⟩ := h.exists_lift hyR (h1 ht hx a (mem_insert_self a t))
    rw [← hgf t fun y hy => h1 ht hx y (mem_insert_of_mem hy), show t.image f = t'.image f from e,
      hgf t' fun y hy => h1 ht' hx' y (mem_insert_of_mem hy)]
  · rw [mem_boundary, and_iff_right he, h.degree_eq_one_iff hO hR he, wallLink, mem_filter,
      and_iff_right (h.image_mem_edges he), forall_mem_insert, and_iff_right ha, forall_mem_image]

/-- Every chain over the complement of `R` lies in a triangle of the boundary. -/
theorem exists_mem_boundary (hac : a ∉ c)
    (hc : ∀ x ∈ insert a c, ∀ y ∈ insert a c, x ≤ y ∨ y ≤ x) (hcR : ∀ x ∈ insert a c, f x ∉ R) :
    ∃ e ∈ boundary (chainLink a), c ⊆ e := by
  obtain ⟨t, ht, hct⟩ := h.exists_mem_chainLink hO hac hc
  have himg : ∀ y ∈ insert (f a) (c.image f), ∃ x ∈ insert a c, f x = y := by
    rw [← image_insert]
    exact fun y hy => mem_image.1 hy
  obtain ⟨d, hd, hcd⟩ := hR.exists_mem_wallLink (f a) (c.image f)
    (fun hf => (mem_chainLink.1 (h.image_mem_chainLink ht)).2.1 (image_subset_image hct hf))
    (fun x' hx' y' hy' => by
      obtain ⟨x, hx, rfl⟩ := himg x' hx'
      obtain ⟨y, hy, rfl⟩ := himg y' hy'
      exact (hc x hx y hy).imp (fun h' => h.monotone h') fun h' => h.monotone h')
    fun x' hx' => by
      obtain ⟨x, hx, rfl⟩ := himg x' hx'
      exact hcR x hx
  exact (h.isCut hO hR (hcR a (mem_insert_self a c))).exists_mem_boundary (hO.isSurface (f a)).1
    (h.isSurface_chainLink hO hR a).1 (hO.isSurface (f a)).2 (fun _ he => (mem_wallLink.1 he).1) hd
    hcd ht hct

/-- **The complex cut open is a three-manifold with boundary.** -/
theorem isChainManifold : IsChainManifold O := by
  refine ⟨fun a c => h.exists_mem_chainLink hO, fun a => ?_⟩
  obtain ⟨hT, hT'⟩ := h.isSurface_chainLink hO hR a
  by_cases ha : f a ∈ R
  · exact .inr ⟨hT, hT', h.isSphere_chainLink hO hR ha⟩
  obtain ⟨hS, hS'⟩ := hO.isSurface (f a)
  have hac : IsAcyclic (chainLink (f a)) := by
    rcases hO.isDisc_or (f a) with hD | hD
    · exact (isAcyclic_iff_eulerChar_eq_one hS.card_eq hS.degree_le hS' hD.boundary_nonempty).2
        hD.eulerChar_eq
    · exact hS.isAcyclic_of_eulerChar_eq_two hS' hD.2.2.1 hD.2.2.2
  obtain ⟨e, he, -⟩ := h.exists_mem_boundary hO hR (notMem_empty a) (by simp) (by simpa using ha)
  exact .inl ((h.isCut hO hR ha).isDisc hS hT hac (fun _ he => (mem_wallLink.1 he).1)
    (hR.joined (f a) ha) hT' ⟨e, he⟩)

end IsOrderCut

end PL
