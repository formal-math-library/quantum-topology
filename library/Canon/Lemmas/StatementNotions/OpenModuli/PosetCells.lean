/-
The cellular chains of a poset whose links are spheres.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.NerveMorse
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# Cellular chains of a poset

Let the elements of a poset have dimensions that decrease from `a` to `b > a`, and let the elements
above `a` form a sphere for every `a`: without one of them, they are an acyclic set. Then the chains
of maximal length above `a` that are cycles are the multiples of one of them, `z`, and the cones of
these `z` over all `a` span a subcomplex of the chains of the poset with the same homology.

## Main definitions

* `StatementNotions.OpenModuli.HasSphericalLinks`: the condition on the dimension.
* `StatementNotions.OpenModuli.linkCycles`: the top cycles above an element.
* `StatementNotions.OpenModuli.cellChains`: the span of their cones.

## Main results

* `StatementNotions.OpenModuli.HasSphericalLinks.exists_eq_smul`: the top cycles form a line.
* `StatementNotions.OpenModuli.HasSphericalLinks.exists_sub_mem_cellChains`: a chain whose boundary is
  cellular is cellular up to a boundary.
-/

noncomputable section

namespace StatementNotions.OpenModuli

open Finsupp

variable {P : Type*} (K : Type*) [CommRing K]

/-- The lists that begin with `a`, without this element. -/
def listTail (a : P) : (List P →₀ K) →ₗ[K] List P →₀ K :=
  lcomapDomain (List.cons a) List.cons_injective

variable {K}

theorem listTail_apply (a : P) (z : List P →₀ K) (σ : List P) : listTail K a z σ = z (a :: σ) :=
  rfl

theorem listCone_cons (a : P) (z : List P →₀ K) (σ : List P) : listCone K a z (a :: σ) = z σ :=
  mapDomain_apply List.cons_injective z σ

theorem listCone_nil (a : P) (z : List P →₀ K) : listCone K a z [] = 0 :=
  mapDomain_of_notMem_range _ _ (by simp)

theorem listCone_cons_of_ne {a b : P} (h : a ≠ b) (z : List P →₀ K) (σ : List P) :
    listCone K a z (b :: σ) = 0 :=
  mapDomain_of_notMem_range _ _ (by simp [h])

theorem listTail_listCone (a : P) (z : List P →₀ K) : listTail K a (listCone K a z) = z :=
  Finsupp.ext fun σ => listCone_cons a z σ

theorem listTail_listCone_of_ne {a b : P} (h : b ≠ a) (z : List P →₀ K) :
    listTail K a (listCone K b z) = 0 :=
  Finsupp.ext fun σ => listCone_cons_of_ne h z σ

theorem listTail_single_nil (a : P) (k : K) : listTail K a (single [] k) = 0 :=
  Finsupp.ext fun _ => single_eq_of_ne (List.cons_ne_nil _ _)

/-- A combination of lists is the sum of its parts with a given first element. -/
theorem eq_single_add_sum (z : List P →₀ K) :
    ∃ s : Finset P, z = single [] (z []) + ∑ a ∈ s, listCone K a (listTail K a z) := by
  classical
  refine ⟨z.support.biUnion fun σ => σ.head?.toFinset, Finsupp.ext fun σ => ?_⟩
  rw [add_apply, finsetSum_apply]
  cases σ with
  | nil => simp [listCone_nil]
  | cons a σ =>
    rw [single_eq_of_ne (by simp), zero_add]
    by_cases h : z (a :: σ) = 0
    · rw [h, Finset.sum_eq_zero]
      intro b _
      by_cases hb : b = a
      · rw [hb, listCone_cons, listTail_apply, h]
      · exact listCone_cons_of_ne hb _ _
    · rw [Finset.sum_eq_single a (fun b _ hb => listCone_cons_of_ne hb _ _), listCone_cons,
        listTail_apply]
      exact fun ha => (ha (Finset.mem_biUnion.2 ⟨a :: σ, mem_support_iff.2 h, by simp⟩)).elim

theorem listCone_mem_supported {p q : ℕ → Prop} (h : ∀ n, p n → q (n + 1)) (x : P)
    {z : List P →₀ K} (hz : z ∈ supported K K {σ | p σ.length}) :
    listCone K x z ∈ supported K K {σ : List P | q σ.length} := by
  rw [supported_eq_span_single] at hz
  refine (Submodule.span_le (p := (supported K K _).comap (listCone K x))).2 ?_ hz
  rintro _ ⟨σ, hσ, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, listCone_single]
  exact single_mem_supported K _ (h _ hσ)

/-- The boundary shortens lists by one element. -/
theorem listBoundary_mem_supported {p q : ℕ → Prop} (h : ∀ n, p (n + 1) → q n) {z : List P →₀ K}
    (hz : z ∈ supported K K {σ | p σ.length}) :
    listBoundary K z ∈ supported K K {σ : List P | q σ.length} := by
  rw [supported_eq_span_single] at hz
  refine (Submodule.span_le (p := (supported K K _).comap (listBoundary K))).2 ?_ hz
  rintro _ ⟨σ, hσ, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, listBoundary_single]
  clear hz
  change p σ.length at hσ
  induction σ generalizing p q with
  | nil => exact zero_mem _
  | cons x σ ih =>
    exact sub_mem (single_mem_supported K _ (h _ hσ)) (listCone_mem_supported (fun _ => id) x
      (ih (p := fun n => p (n + 1)) (q := fun n => q (n + 1)) (fun n => h (n + 1)) hσ))

/-- In an acyclic set, a cycle of lists of length `n` is the boundary of lists of length `n + 1`. -/
theorem IsAcyclicSet.exists_length [Preorder P] {X : Set P} (hX : IsAcyclicSet K X) {n : ℕ}
    {z : List P →₀ K} (hz : z ∈ chainsOn K X) (hn : z ∈ supported K K {σ | σ.length = n})
    (h0 : listBoundary K z = 0) : ∃ w ∈ chainsOn K X,
      w ∈ supported K K {σ : List P | σ.length = n + 1} ∧ listBoundary K w = z := by
  obtain ⟨w, hw, rfl⟩ := hX z hz h0
  have hf (p : List P → Prop) [DecidablePred p] : ∀ σ ∈ (w.filter p).support, σ ∈ w.support ∧ p σ :=
    fun σ hσ => Finset.mem_filter.1 (support_filter p w ▸ hσ)
  refine ⟨w.filter fun σ => σ.length = n + 1, (mem_supported K _).2 fun σ hσ =>
    (mem_supported K w).1 hw (hf _ σ hσ).1, (mem_supported K _).2 fun σ hσ => (hf _ σ hσ).2, ?_⟩
  have e := congrArg (listBoundary K) (filter_add_filter_not w fun σ => σ.length = n + 1)
  have h₁ := listBoundary_mem_supported (p := fun k => k = n + 1) (q := fun k => k = n)
    (fun k => Nat.succ.inj)
    ((mem_supported K _).2 fun σ hσ => (hf (fun σ => σ.length = n + 1) σ hσ).2)
  have h₂ := listBoundary_mem_supported (p := fun k => ¬ k = n + 1) (q := fun k => k ≠ n)
    (fun k h h' => h (by rw [h'])) ((mem_supported K _).2 fun σ hσ =>
      (hf (fun σ => ¬ σ.length = n + 1) σ hσ).2)
  rw [map_add] at e
  have hd := disjoint_supported_supported (R := K) (M := K) (s := {σ : List P | σ.length = n})
    (t := {σ | σ.length ≠ n}) (Set.disjoint_left.2 fun σ h h' => h' h)
  have h₃ := Submodule.disjoint_def.1 hd _ (eq_sub_of_add_eq' e ▸ sub_mem hn h₁) h₂
  rw [← e, h₃, add_zero]

section Map

variable {P' : Type*} (f : P → P')

theorem lmapDomain_listCone (x : P) (z : List P →₀ K) :
    lmapDomain K K (List.map f) (listCone K x z) =
      listCone K (f x) (lmapDomain K K (List.map f) z) := by
  refine LinearMap.congr_fun (f := lmapDomain K K (List.map f) ∘ₗ listCone K x)
    (g := listCone K (f x) ∘ₗ lmapDomain K K (List.map f))
    (lhom_ext' fun σ => LinearMap.ext_ring ?_) z
  simp only [LinearMap.comp_apply, lsingle_apply, listCone_single, lmapDomain_apply,
    mapDomain_single, List.map_cons]

theorem listBoundary_lmapDomain (z : List P →₀ K) : listBoundary K (lmapDomain K K (List.map f) z) =
    lmapDomain K K (List.map f) (listBoundary K z) := by
  refine LinearMap.congr_fun (f := listBoundary K ∘ₗ lmapDomain K K (List.map f))
    (g := lmapDomain K K (List.map f) ∘ₗ listBoundary K)
    (lhom_ext' fun σ => LinearMap.ext_ring ?_) z
  simp only [LinearMap.comp_apply, lsingle_apply, lmapDomain_apply, mapDomain_single]
  rw [listBoundary_single, listBoundary_single, ← lmapDomain_apply K K]
  induction σ with
  | nil => simp [faces]
  | cons x σ ih =>
    rw [List.map_cons, faces, faces, map_sub, lmapDomain_listCone, ← ih, lmapDomain_apply,
      mapDomain_single]

variable {f}

theorem listTail_lmapDomain (hf : Function.Injective f) (x : P) (z : List P →₀ K) :
    listTail K (f x) (lmapDomain K K (List.map f) z) =
      lmapDomain K K (List.map f) (listTail K x z) := by
  have hf' := List.map_injective_iff.2 hf
  ext σ
  rw [listTail_apply, lmapDomain_apply, lmapDomain_apply]
  by_cases h : σ ∈ Set.range (List.map f)
  · obtain ⟨σ, rfl⟩ := h
    rw [← List.map_cons, mapDomain_apply hf', mapDomain_apply hf', listTail_apply]
  · rw [mapDomain_of_notMem_range _ _ h, mapDomain_of_notMem_range]
    rintro ⟨_ | ⟨y, τ⟩, hτ⟩
    · exact List.cons_ne_nil _ _ hτ.symm
    · exact h ⟨τ, (List.cons_eq_cons.1 hτ).2⟩

theorem lmapDomain_mem_chainsOn [Preorder P] [Preorder P'] (hf : StrictMono f) {X : Set P}
    {Y : Set P'} (hXY : ∀ x ∈ X, f x ∈ Y) {z : List P →₀ K} (hz : z ∈ chainsOn K X) :
    lmapDomain K K (List.map f) z ∈ chainsOn K Y := by
  classical
  refine (mem_supported K _).2 fun σ hσ => ?_
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hσ)
  obtain ⟨h₁, h₂⟩ := (mem_supported K z).1 hz hτ
  refine ⟨List.pairwise_map.2 (h₁.imp fun h => hf h), fun x hx => ?_⟩
  obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
  exact hXY x (h₂ x hx')

theorem IsAcyclicSet.of_orderIso [Preorder P] [Preorder P'] (e : P ≃o P') {X : Set P} {Y : Set P'}
    (h : IsAcyclicSet K Y) (hXY : ∀ x, e x ∈ Y ↔ x ∈ X) : IsAcyclicSet K X := by
  intro z hz h0
  obtain ⟨w, hw, hw'⟩ := h _ (lmapDomain_mem_chainsOn e.strictMono (fun x => (hXY x).2) hz)
    (by rw [listBoundary_lmapDomain, h0, map_zero])
  refine ⟨_, lmapDomain_mem_chainsOn e.symm.strictMono (fun y hy => (hXY _).1 (by simpa)) hw, ?_⟩
  have he : List.map e.symm ∘ List.map e = id := funext fun σ => by simp [Function.comp_def]
  rw [listBoundary_lmapDomain, hw', lmapDomain_apply, lmapDomain_apply, ← mapDomain_comp, he,
    mapDomain_id]

end Map

section Links

variable [PartialOrder P] {X : Set P} {dim : P → ℕ} {a b c : P} {y z : List P →₀ K}

theorem listTail_eq_zero (hz : z ∈ chainsOn K X) (hb : b ∉ X) : listTail K b z = 0 := by
  ext σ
  by_contra h
  exact hb (((mem_supported K z).1 hz (mem_support_iff.2 h)).2 b List.mem_cons_self)

/-- The part of a chain that begins with a minimal element, and the rest. -/
theorem listTail_mem_chainsOn (hb : ∀ x ∈ X, ¬ x < b) (hz : z ∈ chainsOn K X) :
    listTail K b z ∈ chainsOn K {x ∈ X | b < x} ∧
      z - listCone K b (listTail K b z) ∈ chainsOn K (X \ {b}) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := exists_eq_listCone_add hb hz
  rw [map_add, listTail_listCone, listTail_eq_zero hv fun h => h.2 rfl, add_zero,
    add_sub_cancel_left]
  exact ⟨hu, hv⟩

theorem listTail_listBoundary (hb : ∀ x ∈ X, ¬ x < b) (hz : z ∈ chainsOn K X) :
    listTail K b (listBoundary K z) = -listBoundary K (listTail K b z) := by
  obtain ⟨h, h'⟩ := listTail_mem_chainsOn hb hz
  generalize listTail K b z = u at *
  obtain ⟨v, rfl⟩ : ∃ v, z = listCone K b u + v := ⟨_, (add_sub_cancel _ _).symm⟩
  rw [add_sub_cancel_left] at h'
  rw [map_add, listBoundary_listCone, map_add, map_sub, listTail_listCone,
    listTail_eq_zero h fun h => lt_irrefl b h.2,
    listTail_eq_zero (listBoundary_mem_chainsOn h') fun h => h.2 rfl, zero_sub, add_zero]

variable (K) in
/-- The dimension decreases along the order, and the elements above an element `b` of positive
dimension become an acyclic set if one that is next above `b` is removed. -/
structure HasSphericalLinks (dim : P → ℕ) : Prop where
  dim_lt : ∀ {a b}, a < b → dim b < dim a
  exists_isAcyclicSet : ∀ b, dim b ≠ 0 →
    ∃ c, b < c ∧ dim c + 1 = dim b ∧ IsAcyclicSet K {x | b < x ∧ x ≠ c}

variable (K dim) in
/-- The cycles among the combinations of lists of length `dim b` above `b`. -/
def linkCycles (b : P) : Submodule K (List P →₀ K) :=
  chainsOn K (Set.Ioi b) ⊓ supported K K {σ | σ.length = dim b} ⊓ LinearMap.ker (listBoundary K)

variable (K dim) in
/-- The combinations of lists whose parts that begin with `a` are cones of top cycles above `a`. -/
def cellChains : Submodule K (List P →₀ K) :=
  ⨅ a, (linkCycles K dim a).comap (listTail K a)

theorem mem_linkCycles : y ∈ linkCycles K dim b ↔ y ∈ chainsOn K (Set.Ioi b) ∧
    y ∈ supported K K {σ | σ.length = dim b} ∧ listBoundary K y = 0 := and_assoc

theorem mem_cellChains : z ∈ cellChains K dim ↔ ∀ a, listTail K a z ∈ linkCycles K dim a := by
  simp [cellChains]

theorem listCone_mem_cellChains (hy : y ∈ linkCycles K dim b) :
    listCone K b y ∈ cellChains K dim := by
  refine mem_cellChains.2 fun a => ?_
  by_cases h : b = a
  · rwa [← h, listTail_listCone]
  · rw [listTail_listCone_of_ne h]
    exact zero_mem _

section Map

variable {P' : Type*} [PartialOrder P'] {dim' : P' → ℕ} {f : P → P'} (hf : StrictMono f)
  (hdim : ∀ x, dim' (f x) = dim x)

include hf hdim

theorem lmapDomain_mem_linkCycles (hy : y ∈ linkCycles K dim b) :
    lmapDomain K K (List.map f) y ∈ linkCycles K dim' (f b) := by
  classical
  obtain ⟨hy, hy', h0⟩ := mem_linkCycles.1 hy
  refine mem_linkCycles.2 ⟨lmapDomain_mem_chainsOn hf (fun x hx => hf hx) hy,
    (mem_supported K _).2 fun σ hσ => ?_, by rw [listBoundary_lmapDomain, h0, map_zero]⟩
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hσ)
  exact (List.length_map f).trans (((mem_supported K y).1 hy' hτ : τ.length = _).trans
    (hdim b).symm)

theorem lmapDomain_mem_cellChains (hf' : Function.Bijective f) (hz : z ∈ cellChains K dim) :
    lmapDomain K K (List.map f) z ∈ cellChains K dim' := mem_cellChains.2 fun a => by
  obtain ⟨a, rfl⟩ := hf'.2 a
  rw [listTail_lmapDomain hf'.1]
  exact lmapDomain_mem_linkCycles hf hdim (mem_cellChains.1 hz a)

end Map

namespace HasSphericalLinks

theorem of_orderIso {P' : Type*} [PartialOrder P'] {dim : P' → ℕ} (h : HasSphericalLinks K dim)
    (e : P ≃o P') : HasSphericalLinks K fun b => dim (e b) where
  dim_lt hab := h.dim_lt (e.strictMono hab)
  exists_isAcyclicSet b hb := by
    obtain ⟨c, hbc, hc, hac⟩ := h.exists_isAcyclicSet (e b) hb
    refine ⟨e.symm c, e.lt_symm_apply.2 hbc, by simpa using hc, hac.of_orderIso e fun x => ?_⟩
    simp [e.eq_symm_apply]

variable (h : HasSphericalLinks K dim)

include h

theorem length_le {σ : List P} (hσ : σ.Pairwise (· < ·)) (hb : ∀ x ∈ σ, b < x) :
    σ.length ≤ dim b := by
  induction σ generalizing b with
  | nil => exact Nat.zero_le _
  | cons x σ ih =>
    rw [List.pairwise_cons] at hσ
    exact (ih hσ.2 hσ.1).trans_lt (h.dim_lt (hb x List.mem_cons_self))

theorem not_lt_of_dim (hc : dim c + 1 = dim b) : ∀ x ∈ Set.Ioi b, ¬ x < c := fun x hx hxc => by
  have := h.dim_lt hxc
  have := h.dim_lt (Set.mem_Ioi.1 hx)
  omega

/-- Combinations of lists above `b` that are too long are zero. -/
theorem eq_zero_of_length {n : ℕ} (hn : dim b < n) (hz : z ∈ chainsOn K (Set.Ioi b))
    (hz' : z ∈ supported K K {σ : List P | σ.length = n}) : z = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  have h₁ := (mem_supported K z).1 hz hσ
  have h₂ : σ.length = n := (mem_supported K z).1 hz' hσ
  exact (h.length_le h₁.1 h₁.2).not_gt (h₂ ▸ hn)

theorem listTail_mem_linkCycles (hc : dim c + 1 = dim b) (hy : y ∈ linkCycles K dim b) :
    listTail K c y ∈ linkCycles K dim c := by
  obtain ⟨hy, hy', h0⟩ := mem_linkCycles.1 hy
  refine mem_linkCycles.2 ⟨chainsOn_mono (listTail_mem_chainsOn (h.not_lt_of_dim hc) hy).1
    fun x hx => hx.2, (mem_supported K _).2 fun σ hσ => ?_, ?_⟩
  · exact Nat.succ_injective (((mem_supported K y).1 hy' (mem_support_iff.2
      (mem_support_iff.1 hσ :) : c :: σ ∈ y.support) : (c :: σ).length = dim b).trans hc.symm)
  · rw [← neg_eq_zero, ← listTail_listBoundary (h.not_lt_of_dim hc) hy, h0, map_zero]

/-- A top cycle is determined by its part that begins with a vertex whose removal leaves an acyclic
set. -/
theorem eq_zero_of_listTail (hc : dim c + 1 = dim b) (hac : IsAcyclicSet K {x | b < x ∧ x ≠ c})
    (hy : y ∈ linkCycles K dim b) (h0 : listTail K c y = 0) : y = 0 := by
  obtain ⟨hy, hy', hy''⟩ := mem_linkCycles.1 hy
  have h₁ := (listTail_mem_chainsOn (h.not_lt_of_dim hc) hy).2
  rw [h0, map_zero, sub_zero] at h₁
  obtain ⟨w, hw, hw', rfl⟩ := hac.exists_length h₁ hy' hy''
  rw [h.eq_zero_of_length (Nat.lt_succ_self _) (chainsOn_mono hw fun x hx => hx.1) hw', map_zero]

omit h in
/-- The top cycles above `c` extend to top cycles above `b`. -/
theorem exists_listTail_eq (hbc : b < c) (hc : dim c + 1 = dim b)
    (hac : IsAcyclicSet K {x | b < x ∧ x ≠ c}) (hz : z ∈ linkCycles K dim c) :
    ∃ y ∈ linkCycles K dim b, listTail K c y = z := by
  obtain ⟨hz, hz', h0⟩ := mem_linkCycles.1 hz
  obtain ⟨w, hw, hw', h1⟩ := hac.exists_length (z := -z)
    (neg_mem (chainsOn_mono hz fun x hx => ⟨hbc.trans hx, ne_of_gt hx⟩)) (neg_mem hz')
    (by rw [map_neg, h0, neg_zero])
  refine ⟨listCone K c z + w, mem_linkCycles.2 ⟨add_mem (listCone_mem_chainsOn hz hbc fun x hx =>
    ⟨hbc.trans hx, hx⟩) (chainsOn_mono hw fun x hx => hx.1), add_mem
      (listCone_mem_supported (p := fun n => n = dim c) (q := fun n => n = dim b)
        (fun n hn => by rw [hn, hc]) c hz') (hc ▸ hw'), ?_⟩, ?_⟩
  · rw [map_add, listBoundary_listCone, h0, map_zero, h1, sub_zero, add_neg_cancel]
  · rw [map_add, listTail_listCone, listTail_eq_zero hw fun h => h.2 rfl, add_zero]

theorem eq_single_nil (hb : dim b = 0) (hy : y ∈ chainsOn K (Set.Ioi b)) :
    y = single [] (y []) := by
  ext σ
  by_cases hσ : σ = []
  · rw [hσ, single_eq_same]
  · rw [single_eq_of_ne hσ]
    by_contra h0
    have h₁ := (mem_supported K y).1 hy (mem_support_iff.2 h0)
    exact hσ (List.length_eq_zero_iff.1 (Nat.le_zero.1 (hb ▸ h.length_le h₁.1 h₁.2)))

/-- A cycle above `b` is a top cycle up to a boundary. -/
theorem exists_sub_mem_linkCycles (hy : y ∈ chainsOn K (Set.Ioi b)) (h0 : listBoundary K y = 0) :
    ∃ w ∈ chainsOn K (Set.Ioi b), y - listBoundary K w ∈ linkCycles K dim b := by
  induction hn : dim b using Nat.strong_induction_on generalizing b y with
  | _ n ih =>
    subst hn
    by_cases hb : dim b = 0
    · refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero, sub_zero]
      refine mem_linkCycles.2 ⟨hy, ?_, h0⟩
      rw [h.eq_single_nil hb hy]
      exact single_mem_supported K _ hb.symm
    · obtain ⟨c, hbc, hc, hac⟩ := h.exists_isAcyclicSet b hb
      have hcb := h.not_lt_of_dim hc
      obtain ⟨w, hw, h₁⟩ := ih (dim c) (by omega)
        (chainsOn_mono (Y := Set.Ioi c) (listTail_mem_chainsOn hcb hy).1 fun x hx => hx.2) (by
          rw [← neg_eq_zero, ← listTail_listBoundary hcb hy, h0, map_zero]) rfl
      obtain ⟨z, hz, hz'⟩ := exists_listTail_eq hbc hc hac h₁
      have hcw : listCone K c w ∈ chainsOn K (Set.Ioi b) :=
        listCone_mem_chainsOn hw hbc fun x hx => ⟨hbc.trans hx, hx⟩
      have h₂ := (listTail_mem_chainsOn hcb (add_mem (sub_mem hy (mem_linkCycles.1 hz).1)
        (listBoundary_mem_chainsOn hcw))).2
      rw [map_add, map_sub, hz', listTail_listBoundary hcb hcw, listTail_listCone, sub_sub_cancel,
        add_neg_cancel, map_zero, sub_zero] at h₂
      obtain ⟨w', hw', h₃⟩ := hac _ h₂ (by
        rw [map_add, map_sub, h0, (mem_linkCycles.1 hz).2.2, listBoundary_listBoundary, sub_zero,
          add_zero])
      refine ⟨w' - listCone K c w, sub_mem (chainsOn_mono hw' fun x hx => hx.1) hcw, ?_⟩
      rw [map_sub, h₃]
      convert hz using 1
      abel

/-- The top cycles above an element are the multiples of one of them. -/
theorem exists_eq_smul (b : P) : ∃ y ∈ linkCycles K dim b, (∀ k : K, k • y = 0 → k = 0) ∧
    ∀ z ∈ linkCycles K dim b, ∃ k : K, z = k • y := by
  induction hn : dim b using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    subst hn
    by_cases hb : dim b = 0
    · refine ⟨single [] 1, mem_linkCycles.2 ⟨single_mem_chainsOn List.Pairwise.nil (by simp) 1,
        single_mem_supported K _ hb.symm, ?_⟩, fun k hk => ?_, fun z hz => ⟨z [], ?_⟩⟩
      · rw [listBoundary_single, faces]
      · simpa using hk
      · rw [smul_single, smul_eq_mul, mul_one]
        exact h.eq_single_nil hb (mem_linkCycles.1 hz).1
    · obtain ⟨c, hbc, hc, hac⟩ := h.exists_isAcyclicSet b hb
      obtain ⟨u, hu, hu', hu''⟩ := ih (dim c) (by omega) c rfl
      obtain ⟨y, hy, rfl⟩ := exists_listTail_eq hbc hc hac hu
      refine ⟨y, hy, fun k hk => hu' k (by rw [← map_smul, hk, map_zero]), fun z hz => ?_⟩
      obtain ⟨k, hk⟩ := hu'' _ (h.listTail_mem_linkCycles hc hz)
      refine ⟨k, sub_eq_zero.1 (h.eq_zero_of_listTail hc hac (sub_mem hz
        (Submodule.smul_mem _ k hy)) ?_)⟩
      rw [map_sub, map_smul, hk, sub_self]

/-- The dimension is the length of a longest chain of greater elements. -/
theorem exists_length_eq [Nontrivial K] (b : P) :
    ∃ σ : List P, σ.Pairwise (· < ·) ∧ (∀ x ∈ σ, b < x) ∧ σ.length = dim b := by
  obtain ⟨y, hy, hy', -⟩ := h.exists_eq_smul b
  have hne : y ≠ 0 := fun h0 => one_ne_zero (hy' 1 (by rw [h0, smul_zero]))
  obtain ⟨σ, hσ⟩ := support_nonempty_iff.2 hne
  obtain ⟨h₁, h₂⟩ := (mem_supported K y).1 (mem_linkCycles.1 hy).1 hσ
  exact ⟨σ, h₁, h₂, (mem_supported K y).1 (mem_linkCycles.1 hy).2.1 hσ⟩

/-- The dimension is determined by the greater elements. -/
theorem dim_eq_of_orderEmbedding [Nontrivial K] {P' : Type*} [PartialOrder P'] {dim' : P' → ℕ}
    (h' : HasSphericalLinks K dim') (e : P ↪o P') (he : IsUpperSet (Set.range e)) (b : P) :
    dim' (e b) = dim b := by
  refine le_antisymm ?_ ?_
  · obtain ⟨σ, h₁, h₂, h₃⟩ := h'.exists_length_eq (e b)
    obtain ⟨σ, rfl⟩ : σ ∈ Set.range (List.map e) := by
      rw [Set.range_list_map]
      exact fun x hx => he (h₂ x hx).le ⟨b, rfl⟩
    rw [← h₃, List.length_map]
    exact h.length_le ((List.pairwise_map.1 h₁).imp e.lt_iff_lt.1) fun x hx =>
      e.lt_iff_lt.1 (h₂ _ (List.mem_map_of_mem hx))
  · obtain ⟨σ, h₁, h₂, h₃⟩ := h.exists_length_eq b
    rw [← h₃, ← List.length_map e]
    refine h'.length_le (List.pairwise_map.2 (h₁.imp e.lt_iff_lt.2)) fun x hx => ?_
    obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
    exact e.lt_iff_lt.2 (h₂ x hx')

/-- Top cycles are cellular chains. -/
theorem mem_cellChains_of_mem_linkCycles (hy : y ∈ linkCycles K dim b) :
    y ∈ cellChains K dim := by
  refine mem_cellChains.2 fun a => ?_
  by_cases ha : dim a + 1 = dim b
  · exact h.listTail_mem_linkCycles ha hy
  · convert zero_mem (linkCycles K dim a)
    ext σ
    by_contra h0
    obtain ⟨hy, hy', -⟩ := mem_linkCycles.1 hy
    have h₁ := (mem_supported K y).1 hy (mem_support_iff.2 h0)
    have h₂ : (a :: σ).length = dim b := (mem_supported K y).1 hy' (mem_support_iff.2 h0)
    have h₃ := List.pairwise_cons.1 h₁.1
    have h₄ := h.length_le h₃.2 h₃.1
    have h₅ := h.dim_lt (h₁.2 a List.mem_cons_self)
    rw [List.length_cons] at h₂
    omega

/-- The boundary of a cellular chain is a cellular chain. -/
theorem listBoundary_mem_cellChains (hz : z ∈ cellChains K dim) :
    listBoundary K z ∈ cellChains K dim := by
  obtain ⟨s, hs⟩ := eq_single_add_sum z
  rw [hs, map_add, map_sum]
  refine add_mem ?_ (sum_mem fun a _ => ?_)
  · rw [← mul_one (z []), ← smul_eq_mul, ← smul_single, map_smul, listBoundary_single, faces,
      smul_zero]
    exact zero_mem _
  · have ha := mem_cellChains.1 hz a
    rw [listBoundary_listCone, (mem_linkCycles.1 ha).2.2, map_zero, sub_zero]
    exact h.mem_cellChains_of_mem_linkCycles ha

theorem listBoundary_eq_zero (hy : y ∈ chainsOn K (Set.Ioi b))
    (hy' : listBoundary K y ∈ linkCycles K dim b) : listBoundary K y = 0 := by
  refine Submodule.disjoint_def.1 (disjoint_supported_supported (R := K) (M := K)
    (s := {σ : List P | σ.length + 1 ≤ dim b}) (t := {σ | σ.length = dim b})
    (Set.disjoint_left.2 fun σ h h' => ?_)) _ ?_ (mem_linkCycles.1 hy').2.1
  · simp only [Set.mem_ofPred_eq] at h h'
    omega
  · refine listBoundary_mem_supported (p := fun k => k ≤ dim b) (q := fun k => k + 1 ≤ dim b)
      (fun _ => id) ((mem_supported K y).2 fun σ hσ => ?_)
    have h₁ := (mem_supported K y).1 hy hσ
    exact h.length_le h₁.1 h₁.2

/-- A chain whose boundary is cellular is cellular up to a boundary. -/
theorem exists_sub_mem_cellChains (hz : z ∈ chainsOn K Set.univ)
    (hz' : listBoundary K z ∈ cellChains K dim) :
    ∃ w ∈ chainsOn K Set.univ, z - listBoundary K w ∈ cellChains K dim := by
  have step (n : ℕ) (ih : ∀ z ∈ chainsOn K {x | dim x < n}, listBoundary K z ∈ cellChains K dim →
      ∃ w ∈ chainsOn K Set.univ, z - listBoundary K w ∈ cellChains K dim) (B : Set P)
      (hB : B.Finite) (hn : ∀ b ∈ B, dim b = n) : ∀ z ∈ chainsOn K ({x | dim x < n} ∪ B),
      listBoundary K z ∈ cellChains K dim →
        ∃ w ∈ chainsOn K Set.univ, z - listBoundary K w ∈ cellChains K dim := by
    induction B, hB using Set.Finite.induction_on with
    | empty => simpa using ih
    | @insert b B hb _ ihB =>
      intro z hz hz'
      have hbn := hn b (Or.inl rfl)
      have hbX : ∀ x ∈ {x | dim x < n} ∪ insert b B, ¬ x < b := fun x hx hxb => by
        have := h.dim_lt hxb
        rcases hx with hx | hx
        · have : dim x < n := hx
          omega
        · have := hn x hx
          omega
      obtain ⟨h₁, h₂⟩ := listTail_mem_chainsOn hbX hz
      replace h₁ := chainsOn_mono (Y := Set.Ioi b) h₁ fun x hx => hx.2
      have h₃ := neg_mem (mem_cellChains.1 hz' b)
      rw [listTail_listBoundary hbX hz, neg_neg] at h₃
      obtain ⟨w, hw, h₄⟩ := h.exists_sub_mem_linkCycles h₁ (h.listBoundary_eq_zero h₁ h₃)
      have h₅ := listCone_mem_cellChains h₄
      have h₆ : z - listCone K b (listTail K b z) + w ∈ chainsOn K ({x | dim x < n} ∪ B) := by
        refine add_mem (chainsOn_mono h₂ ?_)
          (chainsOn_mono hw fun x hx => Or.inl ((h.dim_lt hx).trans_eq hbn))
        rintro x ⟨hx | hx, hxb⟩
        · exact Or.inl hx
        · exact Or.inr (hx.resolve_left hxb)
      obtain ⟨w', hw', h₇⟩ := ihB (fun b hb => hn b (Or.inr hb)) _ h₆ (by
        convert sub_mem hz' (h.listBoundary_mem_cellChains h₅) using 1
        rw [map_add, map_sub, listBoundary_listCone, listBoundary_listCone, map_sub,
          listBoundary_listBoundary, sub_zero]
        abel)
      refine ⟨w' - listCone K b w, sub_mem hw' (listCone_mem_chainsOn hw trivial
        fun x hx => ⟨trivial, hx⟩), ?_⟩
      convert add_mem h₇ h₅ using 1
      rw [map_sub, map_sub, listBoundary_listCone]
      abel
  have key (n : ℕ) : ∀ z ∈ chainsOn K {x | dim x < n}, listBoundary K z ∈ cellChains K dim →
      ∃ w ∈ chainsOn K Set.univ, z - listBoundary K w ∈ cellChains K dim := by
    induction n with
    | zero =>
      intro z hz _
      refine ⟨0, zero_mem _, mem_cellChains.2 fun a => ?_⟩
      rw [map_zero, sub_zero, listTail_eq_zero hz (Nat.not_lt_zero _)]
      exact zero_mem _
    | succ n ih =>
      intro z hz hz'
      obtain ⟨Y, hY, hYf, hzY⟩ := exists_finite_of_mem_chainsOn hz
      refine step n ih {x ∈ Y | dim x = n} (hYf.subset fun x hx => hx.1) (fun x hx => hx.2) z
        (chainsOn_mono hzY fun x hx => ?_) hz'
      rcases (Nat.lt_succ_iff.1 (hY hx)).lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
  obtain ⟨Y, -, hYf, hzY⟩ := exists_finite_of_mem_chainsOn hz
  obtain ⟨n, hn⟩ := (hYf.image dim).bddAbove
  exact key (n + 1) z (chainsOn_mono hzY fun x hx => Nat.lt_succ_of_le (hn ⟨x, hx, rfl⟩)) hz'

end HasSphericalLinks

end Links

end StatementNotions.OpenModuli
