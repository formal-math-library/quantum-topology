/-
Sequences of flips and the stacks of flat tetrahedra that they build.
-/
import Canon.Lemmas.SpineCalculus.Filling.Flip
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Stacks of flat tetrahedra

A sequence of flips of triangulations of one plane configuration lays one flat tetrahedron per
flip. Each triangle exposed at a stage belongs to the tetrahedron laid down last on it, or to
the base. Above a point of the cone the stack has the sum of the thicknesses as height; two
systems of weights in it at one height are equal and lie in tetrahedra glued around them.

## Main definitions

* `SpineCalculus.Filling.IsFlipSequence`: sequences of flips.
* `SpineCalculus.Filling.owner`, `exposedNode`: the owner of an exposed triangle.
* `SpineCalculus.Filling.offset`: the height of a stage.
* `SpineCalculus.Filling.IsLayRel`: relations containing the gluings of a stack.

## Main results

* `SpineCalculus.Filling.IsFlipSequence.rel_flat`: one height, one point.
* `SpineCalculus.Filling.IsFlipSequence.exists_flat`: every height is taken.
* `SpineCalculus.Filling.IsFlipSequence.exists_inCone_sub`: thick points are deep inside.
-/

noncomputable section

open Finsupp Set

namespace SpineCalculus.Filling

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℝ V]

/-- The flat tetrahedron laid down last on a triangle exposed at a stage, if there is one. -/
def owner (q : ℕ → Fin 4 → ι) : ℕ → Finset ι → Option ℕ
  | 0, _ => none
  | k + 1, t => if t ∈ newPair (q k) then some k else owner q k t

/-- The carrier of an exposed triangle: a triangle of the base or a flat tetrahedron. -/
def exposedNode (q : ℕ → Fin 4 → ι) (k : ℕ) (t : Finset ι) : Finset ι ⊕ ℕ :=
  (owner q k t).elim (Sum.inl t) Sum.inr

/-- The owner was laid down before, with the triangle on its top. -/
theorem owner_lt {q : ℕ → Fin 4 → ι} {k j : ℕ} {t : Finset ι} (ho : owner q k t = some j) :
    j < k ∧ t ∈ newPair (q j) := by
  induction k with
  | zero => simp [owner] at ho
  | succ k ih =>
    rw [owner] at ho
    split at ho
    next hm => exact ⟨(Option.some.inj ho) ▸ k.lt_succ_self, (Option.some.inj ho) ▸ hm⟩
    next => exact ⟨(ih ho).1.trans k.lt_succ_self, (ih ho).2⟩

/-- The triangulations `T 0, …, T n` of the configuration `F` follow one another by the flips `q`;
the vector `e` is off the plane. -/
structure IsFlipSequence (w : ι → V) (det : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (e : V) (F : Finset ι) (n : ℕ)
    (q : ℕ → Fin 4 → ι) (T : ℕ → Finset (Finset ι)) : Prop where
  isTriangulation : ∀ j ≤ n, IsConeTriangulation w F (T j)
  isFlip : ∀ j < n, IsFlip w (T j) (T (j + 1)) (q j)
  det_ne : ∀ j < n, det ![w (q j 0), w (q j 1), w (q j 2), e] ≠ 0

/-- The height of the stage `k` over a point. -/
def offset (w : ι → V) (det : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (e : V) (q : ℕ → Fin 4 → ι) (k : ℕ) (z : V) :
    ℝ :=
  ∑ j ∈ Finset.range k, thickness w det (q j) e z

/-- A family of equivalences of carriers that contains the gluings around each support: at a
support all base triangles around it are related, and each flat tetrahedron to the carriers of
the exposed triangles on which it is laid. -/
structure IsLayRel (q : ℕ → Fin 4 → ι) (n : ℕ) (T : ℕ → Finset (Finset ι))
    (R : Finset ι → Finset ι ⊕ ℕ → Finset ι ⊕ ℕ → Prop) : Prop where
  equivalence : ∀ σ, Equivalence (R σ)
  base : ∀ σ, ∀ t ∈ T 0, ∀ t' ∈ T 0, σ ⊆ t → σ ⊆ t' → R σ (Sum.inl t) (Sum.inl t')
  lay : ∀ σ, ∀ k < n, ∀ t ∈ oldPair (q k), σ ⊆ t → R σ (exposedNode q k t) (Sum.inr k)

namespace IsFlipSequence

variable {w : ι → V} {det : V [⋀^Fin 4]→ₗ[ℝ] ℝ} {e : V} {F : Finset ι} {n : ℕ}
  {q : ℕ → Fin 4 → ι} {T : ℕ → Finset (Finset ι)} (h : IsFlipSequence w det e F n q T)

include h

/-- The new triangles are exposed after their flip and not before. -/
theorem mem_newPair {k : ℕ} (hk : k < n) {t : Finset ι} (ht : t ∈ newPair (q k)) :
    t ∈ T (k + 1) ∧ t ∉ T k :=
  ⟨(h.isFlip k hk).eq_union ▸ Finset.mem_union_right _ ht,
    (h.isFlip k hk).notMem_of_mem_newPair (h.det_ne k hk) (h.isTriangulation k hk.le) ht⟩

/-- A triangle that stays has the same carrier. -/
theorem owner_succ {k : ℕ} (hk : k < n) {t : Finset ι} (ht : t ∈ T k) :
    owner q (k + 1) t = owner q k t :=
  if_neg fun hnew => (h.mem_newPair hk hnew).2 ht

/-- A triangle that reappears has a later owner. -/
theorem owner_of_notMem {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) {t : Finset ι} (hi : t ∉ T i)
    (ht : t ∈ T k) : ∃ j, i ≤ j ∧ owner q k t = some j := by
  induction k, hik using Nat.le_induction with
  | base => exact absurd ht hi
  | succ k hik ih =>
    by_cases hnew : t ∈ newPair (q k)
    · exact ⟨k, hik, if_pos hnew⟩
    have ht' : t ∈ T k := by
      rw [(h.isFlip k hk).eq_union, Finset.mem_union, Finset.mem_sdiff] at ht
      exact (ht.resolve_right hnew).1
    obtain ⟨j, hj, ho⟩ := ih (by omega) ht'
    exact ⟨j, hj, by rw [h.owner_succ hk ht', ho]⟩

/-- An exposed side is covered only once. -/
theorem owner_ne {i k : ℕ} (hik : i < k) (hk : k ≤ n) {t : Finset ι} (hi : t ∈ oldPair (q i))
    (ht : t ∈ T k) : owner q k t ≠ owner q i t := by
  have hnot : t ∉ T (i + 1) := by
    rw [(h.isFlip i (by omega)).eq_union, Finset.mem_union, Finset.mem_sdiff, not_or]
    exact ⟨fun h' => h'.2 hi, fun h' =>
      (h.mem_newPair (by omega) h').2 ((h.isFlip i (by omega)).old_subset hi)⟩
  obtain ⟨j, hj, ho⟩ := h.owner_of_notMem hik hk hnot ht
  rw [ho]
  intro he
  have := (owner_lt he.symm).1
  omega

/-- An exposed triangle is covered by a later flip or stays to the end. -/
theorem fate {i : ℕ} (hi : i ≤ n) {t : Finset ι} (ht : t ∈ T i) :
    (∃ k, i ≤ k ∧ k < n ∧ t ∈ oldPair (q k) ∧ owner q k t = owner q i t) ∨
      t ∈ T n ∧ owner q n t = owner q i t := by
  induction hi using Nat.decreasingInduction with
  | self => exact Or.inr ⟨ht, rfl⟩
  | of_succ i hin ih =>
    by_cases hold : t ∈ oldPair (q i)
    · exact Or.inl ⟨i, le_rfl, hin, hold, rfl⟩
    have ht' : t ∈ T (i + 1) :=
      (h.isFlip i hin).eq_union ▸ Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨ht, hold⟩)
    rw [← h.owner_succ hin ht]
    exact (ih ht').imp (fun ⟨k, h1, h2, h3, h4⟩ => ⟨k, by omega, h2, h3, h4⟩) id

/-- Points of the cone lie in the plane of the first three vertices of each flip. -/
theorem mem_span_flip {k : ℕ} (hk : k < n) {z : V}
    (hz : z ∈ Submodule.span ℝ (w '' F)) :
    z ∈ Submodule.span ℝ {w (q k 0), w (q k 1), w (q k 2)} := by
  have hmem : ({q k 0, q k 1, q k 2} : Finset ι) ∈ T k :=
    (h.isFlip k hk).old_subset (by simp [oldPair])
  rw [← (h.isTriangulation k hk.le).span_eq _ hmem] at hz
  simpa [Set.image_insert_eq] using hz

/-- The vertices of a flip are sites of the configuration. -/
theorem quadSet_subset {k : ℕ} (hk : k < n) : quadSet (q k) ⊆ F := by
  have h1 := (h.isTriangulation k hk.le).subset _
    ((h.isFlip k hk).old_subset (show ({q k 0, q k 1, q k 2} : Finset ι) ∈ oldPair (q k) by
      simp [oldPair]))
  have h2 := (h.isTriangulation k hk.le).subset _
    ((h.isFlip k hk).old_subset (show ({q k 0, q k 2, q k 3} : Finset ι) ∈ oldPair (q k) by
      simp [oldPair]))
  rw [quadSet_eq]
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at h1 h2 ⊢
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.2.2⟩

/-- Weights on the quadrilateral without height are those of the stage before. -/
theorem eq_weightsAt_of_height_eq_zero {k : ℕ} (hk : k < n) {c : ι →₀ ℝ}
    (hc : IsWeights (quadSet (q k)) c) (hs : flipHeight w det (q k) e c = 0) :
    weightsAt w (T k) (linearCombination ℝ w c) = c := by
  obtain ⟨t, ht, hct⟩ := ((h.isFlip k hk).height_eq_zero_iff (h.det_ne k hk) hc).1 hs
  exact (h.isTriangulation k hk.le).weightsAt_eq ((h.isFlip k hk).old_subset ht)
    ⟨hc.nonneg, hct⟩ rfl

/-- Weights on the quadrilateral without depth are those of the stage after. -/
theorem eq_weightsAt_of_depth_eq_zero {k : ℕ} (hk : k < n) {c : ι →₀ ℝ}
    (hc : IsWeights (quadSet (q k)) c) (hs : flipDepth w det (q k) e c = 0) :
    weightsAt w (T (k + 1)) (linearCombination ℝ w c) = c := by
  obtain ⟨t, ht, hct⟩ := ((h.isFlip k hk).depth_eq_zero_iff (h.det_ne k hk) hc).1 hs
  exact (h.isTriangulation (k + 1) hk).weightsAt_eq (h.mem_newPair hk ht).1 ⟨hc.nonneg, hct⟩ rfl

/-- A flip without thickness over a point keeps its weights. -/
theorem weightsAt_succ {k : ℕ} (hk : k < n) {z : V} (hz : InCone w F z)
    (hℓ : thickness w det (q k) e z = 0) : weightsAt w (T (k + 1)) z = weightsAt w (T k) z := by
  obtain ⟨⟨t, ht, hc⟩, e'⟩ := (h.isTriangulation k hk.le).weightsAt_spec hz
  set c := weightsAt w (T k) z
  by_cases hkeep : t ∈ oldPair (q k)
  · have hq : IsWeights (quadSet (q k)) c := hc.mono (by
      simp only [oldPair, Finset.mem_insert, Finset.mem_singleton] at hkeep
      rcases hkeep with rfl | rfl <;> simp [quadSet_eq, Finset.insert_subset_iff])
    have h1 := (h.isFlip k hk).thickness_eq (h.det_ne k hk) hq
    have h2 := (h.isFlip k hk).height_nonneg (h.det_ne k hk) hq
    rw [e', hℓ] at h1
    have := h.eq_weightsAt_of_depth_eq_zero hk hq (by linarith)
    rwa [e'] at this
  · exact (h.isTriangulation (k + 1) hk).weightsAt_eq
      ((h.isFlip k hk).eq_union ▸ Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨ht, hkeep⟩)) hc e'

variable {R : Finset ι → Finset ι ⊕ ℕ → Finset ι ⊕ ℕ → Prop} (hR : IsLayRel q n T R)

include hR

/-- A flat tetrahedron is related to what it is laid on, around any common point. -/
theorem rel_flat_old {k : ℕ} (hk : k < n) {σ t : Finset ι} (ht : t ∈ oldPair (q k))
    (hσ : σ ⊆ t)
    (ih : ∀ t t', t ∈ T k → t' ∈ T k → σ ⊆ t → σ ⊆ t' →
      R σ (exposedNode q k t) (exposedNode q k t'))
    {u : Finset ι} (hu : u ∈ T k) (hσu : σ ⊆ u) : R σ (exposedNode q k u) (Sum.inr k) :=
  (hR.equivalence σ).trans (ih u t hu ((h.isFlip k hk).old_subset ht) hσu hσ)
    (hR.lay σ k hk t ht hσ)

/-- **The exposed triangles around a point are related.** -/
theorem rel_exposed {k : ℕ} (hk : k ≤ n) {z : V} (hz : InCone w F z) {t t' : Finset ι}
    (ht : t ∈ T k) (ht' : t' ∈ T k) (hσ : (weightsAt w (T k) z).support ⊆ t)
    (hσ' : (weightsAt w (T k) z).support ⊆ t') :
    R (weightsAt w (T k) z).support (exposedNode q k t) (exposedNode q k t') := by
  induction k generalizing t t' with
  | zero => exact hR.base _ t ht t' ht' hσ hσ'
  | succ k ih =>
    have hk' : k < n := hk
    set σ := (weightsAt w (T (k + 1)) z).support
    have hspec := (h.isTriangulation (k + 1) hk).weightsAt_spec hz
    -- a triangle that stays has the same weights
    have hkeep : ∀ u ∈ T (k + 1), u ∉ newPair (q k) → σ ⊆ u →
        u ∈ T k ∧ weightsAt w (T k) z = weightsAt w (T (k + 1)) z ∧
          exposedNode q (k + 1) u = exposedNode q k u := fun u hu hnu hσu => by
      rw [(h.isFlip k hk').eq_union, Finset.mem_union, Finset.mem_sdiff] at hu
      obtain ⟨hu, -⟩ := hu.resolve_right hnu
      exact ⟨hu, (h.isTriangulation k hk'.le).weightsAt_eq hu
        ⟨fun a => (((h.isTriangulation (k + 1) hk).isWeights_weightsAt hz).nonneg a), hσu⟩ hspec.2,
        by rw [exposedNode, exposedNode, h.owner_succ hk' hu]⟩
    have hnode : ∀ u ∈ newPair (q k), exposedNode q (k + 1) u = Sum.inr k := fun u hu => by
      rw [exposedNode, owner, if_pos hu]
      rfl
    by_cases hold : ∃ u ∈ T (k + 1), u ∉ newPair (q k) ∧ σ ⊆ u
    · obtain ⟨u₀, hu₀, hnu₀, hσ₀⟩ := hold
      have hc := (hkeep u₀ hu₀ hnu₀ hσ₀).2.1
      have ih' : ∀ t t', t ∈ T k → t' ∈ T k → σ ⊆ t → σ ⊆ t' →
          R σ (exposedNode q k t) (exposedNode q k t') := fun t t' ht ht' h1 h2 => by
        have := ih hk'.le ht ht' (hc ▸ h1) (hc ▸ h2)
        rwa [hc] at this
      have key : ∀ u ∈ T (k + 1), σ ⊆ u →
          R σ (exposedNode q (k + 1) u) (exposedNode q k u₀) := fun u hu hσu => by
        by_cases hnu : u ∈ newPair (q k)
        · rw [hnode u hnu]
          have hq : IsWeights (quadSet (q k)) (weightsAt w (T (k + 1)) z) :=
            ⟨((h.isTriangulation (k + 1) hk).isWeights_weightsAt hz).nonneg, hσu.trans (by
              simp only [newPair, Finset.mem_insert, Finset.mem_singleton] at hnu
              rcases hnu with rfl | rfl <;> simp [quadSet_eq, Finset.insert_subset_iff])⟩
          obtain ⟨c, hc', e', h0⟩ := (h.isFlip k hk').exists_bottom (h.det_ne k hk') hq
            ((h.isFlip k hk').mem_span hq.support_subset) le_rfl (le_max_left _ _)
          obtain ⟨t₀, ht₀, hct⟩ := ((h.isFlip k hk').height_eq_zero_iff (h.det_ne k hk') hc').1 h0
          have hσc : c = weightsAt w (T (k + 1)) z := by
            have := h.eq_weightsAt_of_height_eq_zero hk' hc' h0
            rw [e', hspec.2, hc] at this
            exact this.symm
          exact (hR.equivalence σ).symm (h.rel_flat_old hR hk' ht₀
            (show σ ⊆ t₀ by rw [show σ = c.support by rw [hσc]]; exact hct) ih'
            (hkeep u₀ hu₀ hnu₀ hσ₀).1 hσ₀)
        · obtain ⟨hu', -, e'⟩ := hkeep u hu hnu hσu
          exact e' ▸ ih' u u₀ hu' (hkeep u₀ hu₀ hnu₀ hσ₀).1 hσu hσ₀
      exact (hR.equivalence σ).trans (key t ht hσ) ((hR.equivalence σ).symm (key t' ht' hσ'))
    · push Not at hold
      have hn : ∀ u ∈ T (k + 1), σ ⊆ u → u ∈ newPair (q k) := fun u hu hσu =>
        by_contra fun hnu => hold u hu hnu hσu
      rw [hnode t (hn t ht hσ), hnode t' (hn t' ht' hσ')]
      exact (hR.equivalence σ).refl _

/-- The top of a flat tetrahedron is exposed after it, its bottom before. -/
theorem rel_flat_bottom {k : ℕ} (hk : k < n) {c : ι →₀ ℝ} (hc : IsWeights (quadSet (q k)) c)
    (hcF : InCone w F (linearCombination ℝ w c))
    (hs : flipHeight w det (q k) e c = 0) {t : Finset ι} (ht : t ∈ T k) (hct : c.support ⊆ t) :
    R c.support (exposedNode q k t) (Sum.inr k) := by
  obtain ⟨t₀, ht₀, hct₀⟩ := ((h.isFlip k hk).height_eq_zero_iff (h.det_ne k hk) hc).1 hs
  have he := h.eq_weightsAt_of_height_eq_zero hk hc hs
  refine (hR.equivalence _).trans ?_ (hR.lay _ k hk t₀ ht₀ hct₀)
  have := h.rel_exposed hR hk.le hcF ht ((h.isFlip k hk).old_subset ht₀)
    (by rwa [he]) (by rwa [he])
  rwa [he] at this

/-- **Where stages have one height the weights and the carriers agree.** -/
theorem rel_of_offset_eq {z : V} (hz : InCone w F z) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n)
    (ho : offset w det e q i z = offset w det e q k z) {t t' : Finset ι} (ht : t ∈ T i)
    (ht' : t' ∈ T k) (hσ : (weightsAt w (T i) z).support ⊆ t)
    (hσ' : (weightsAt w (T k) z).support ⊆ t') :
    weightsAt w (T k) z = weightsAt w (T i) z ∧
      R (weightsAt w (T i) z).support (exposedNode q i t) (exposedNode q k t') := by
  induction k, hik using Nat.le_induction generalizing t' with
  | base => exact ⟨rfl, h.rel_exposed hR hk hz ht ht' hσ hσ'⟩
  | succ k hik ih =>
    have hk' : k < n := hk
    have hnn : 0 ≤ thickness w det (q k) e z := le_max_left _ _
    have hmono : offset w det e q i z ≤ offset w det e q k z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hik) fun _ _ _ => le_max_left _ _
    have hsucc : offset w det e q (k + 1) z = offset w det e q k z + thickness w det (q k) e z :=
      Finset.sum_range_succ _ _
    have hℓ : thickness w det (q k) e z = 0 := by linarith
    have hoi : offset w det e q i z = offset w det e q k z := by linarith
    obtain ⟨⟨u, hu, hcu⟩, ez⟩ := (h.isTriangulation k hk'.le).weightsAt_spec hz
    obtain ⟨he, hrel⟩ := ih hk'.le hoi hu hcu.support_subset
    have hsame := h.weightsAt_succ hk' hz hℓ
    refine ⟨hsame.trans he, (hR.equivalence _).trans hrel ?_⟩
    rw [hsame] at hσ'
    rw [← he]
    by_cases hnu : t' ∈ newPair (q k)
    · have hq : IsWeights (quadSet (q k)) (weightsAt w (T k) z) :=
        ⟨hcu.nonneg, hσ'.trans (by
          simp only [newPair, Finset.mem_insert, Finset.mem_singleton] at hnu
          rcases hnu with rfl | rfl <;> simp [quadSet_eq, Finset.insert_subset_iff])⟩
      have hsd := (h.isFlip k hk').thickness_eq (h.det_ne k hk') hq
      have hn2 := (h.isFlip k hk').height_nonneg (h.det_ne k hk') hq
      rw [ez, hℓ] at hsd
      have := h.rel_flat_bottom hR hk' hq (by rwa [ez]) (by linarith) hu hcu.support_subset
      rwa [show exposedNode q (k + 1) t' = Sum.inr k by rw [exposedNode, owner, if_pos hnu]; rfl]
    · have ht'' : t' ∈ T k := by
        rw [(h.isFlip k hk').eq_union, Finset.mem_union, Finset.mem_sdiff] at ht'
        exact (ht'.resolve_right hnu).1
      rw [show exposedNode q (k + 1) t' = exposedNode q k t' by
        rw [exposedNode, exposedNode, h.owner_succ hk' ht'']]
      exact h.rel_exposed hR hk'.le hz hu ht'' hcu.support_subset hσ'

/-- The top of a flat tetrahedron at the height of a later stage is exposed there. -/
theorem rel_flat_exposed {j k : ℕ} (hjk : j < k) (hk : k ≤ n) {c : ι →₀ ℝ}
    (hc : IsWeights (quadSet (q j)) c)
    (hh : offset w det e q j (linearCombination ℝ w c) + flipHeight w det (q j) e c =
      offset w det e q k (linearCombination ℝ w c)) :
    weightsAt w (T k) (linearCombination ℝ w c) = c ∧ ∀ t ∈ T k, c.support ⊆ t →
      R c.support (Sum.inr j) (exposedNode q k t) := by
  have hj : j < n := hjk.trans_le hk
  set z := linearCombination ℝ w c
  have hz : InCone w F z := ⟨c, hc.mono (h.quadSet_subset hj), rfl⟩
  have hsd : thickness w det (q j) e z = _ := (h.isFlip j hj).thickness_eq (h.det_ne j hj) hc
  have hn2 := (h.isFlip j hj).height_nonneg (h.det_ne j hj) hc
  have hmono : offset w det e q (j + 1) z ≤ offset w det e q k z :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk) fun _ _ _ => le_max_left _ _
  have hsucc : offset w det e q (j + 1) z = offset w det e q j z + thickness w det (q j) e z :=
    Finset.sum_range_succ _ _
  have hd : flipDepth w det (q j) e c = 0 := by linarith
  have he := h.eq_weightsAt_of_depth_eq_zero hj hc hd
  obtain ⟨t₀, ht₀, hct₀⟩ := ((h.isFlip j hj).depth_eq_zero_iff (h.det_ne j hj) hc).1 hd
  obtain ⟨⟨u, hu, hcu⟩, -⟩ := (h.isTriangulation k hk).weightsAt_spec hz
  have key : ∀ t ∈ T k, (weightsAt w (T k) z).support ⊆ t →
      weightsAt w (T k) z = c ∧ R c.support (Sum.inr j) (exposedNode q k t) := fun t ht hct => by
    have := h.rel_of_offset_eq hR hz hjk hk (by linarith) (h.mem_newPair hj ht₀).1 ht
      (by rwa [he]) hct
    rwa [he, show exposedNode q (j + 1) t₀ = Sum.inr j by
      rw [exposedNode, owner, if_pos ht₀]; rfl] at this
  have hw := (key u hu hcu.support_subset).1
  exact ⟨hw, fun t ht hct => (key t ht (by rwa [hw])).2⟩

/-- **In a stack one height over one point is one point.** -/
theorem rel_flat {i j : ℕ} (hi : i < n) (hj : j < n) {c c' : ι →₀ ℝ}
    (hc : IsWeights (quadSet (q i)) c) (hc' : IsWeights (quadSet (q j)) c')
    (hz : linearCombination ℝ w c = linearCombination ℝ w c')
    (hh : offset w det e q i (linearCombination ℝ w c) + flipHeight w det (q i) e c =
      offset w det e q j (linearCombination ℝ w c) + flipHeight w det (q j) e c') :
    c = c' ∧ R c.support (Sum.inr i) (Sum.inr j) := by
  wlog hij : i ≤ j generalizing i j c c'
  · obtain ⟨e', hr⟩ := this hj hi hc' hc hz.symm (by rw [← hz]; exact hh.symm) (le_of_not_ge hij)
    exact ⟨e'.symm, e' ▸ (hR.equivalence _).symm hr⟩
  rcases hij.eq_or_lt with rfl | hij
  · exact ⟨(h.isFlip i hi).eq_of_height_eq (h.det_ne i hi) hc.support_subset hc'.support_subset
      hz (by linarith), (hR.equivalence _).refl _⟩
  set z := linearCombination ℝ w c
  have h1 := (h.isFlip i hi).thickness_eq (h.det_ne i hi) hc
  have h2 := (h.isFlip i hi).height_nonneg (h.det_ne i hi) hc
  have h3 := (h.isFlip j hj).height_nonneg (h.det_ne j hj) hc'
  have hmono : offset w det e q (i + 1) z ≤ offset w det e q j z :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) fun _ _ _ => le_max_left _ _
  have hsucc : offset w det e q (i + 1) z = offset w det e q i z + thickness w det (q i) e z :=
    Finset.sum_range_succ _ _
  obtain ⟨hw, hrel⟩ := h.rel_flat_exposed hR hij hj.le hc (by linarith)
  have hs' : flipHeight w det (q j) e c' = 0 := by linarith
  have hw' := h.eq_weightsAt_of_height_eq_zero hj hc' hs'
  rw [← hz, hw] at hw'
  subst hw'
  obtain ⟨t, ht, hct⟩ := ((h.isFlip j hj).height_eq_zero_iff (h.det_ne j hj) hc').1 hs'
  exact ⟨rfl, (hR.equivalence _).trans (hrel t ((h.isFlip j hj).old_subset ht) hct)
    (hR.lay _ j hj t ht hct)⟩

/-- **At height zero a flat tetrahedron is at the base.** -/
theorem rel_flat_zero {j : ℕ} (hj : j < n) {c : ι →₀ ℝ} (hc : IsWeights (quadSet (q j)) c)
    (hh : offset w det e q j (linearCombination ℝ w c) + flipHeight w det (q j) e c = 0) :
    weightsAt w (T 0) (linearCombination ℝ w c) = c ∧ ∀ t ∈ T 0, c.support ⊆ t →
      R c.support (Sum.inl t) (Sum.inr j) := by
  set z := linearCombination ℝ w c
  have hz : InCone w F z := ⟨c, hc.mono (h.quadSet_subset hj), rfl⟩
  have h2 := (h.isFlip j hj).height_nonneg (h.det_ne j hj) hc
  have h0 : 0 ≤ offset w det e q j z := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hs : flipHeight w det (q j) e c = 0 := by linarith
  have hw := h.eq_weightsAt_of_height_eq_zero hj hc hs
  have ho : offset w det e q 0 z = offset w det e q j z := by
    rw [show offset w det e q j z = 0 by linarith]
    rfl
  obtain ⟨t, ht, hct⟩ := ((h.isFlip j hj).height_eq_zero_iff (h.det_ne j hj) hc).1 hs
  obtain ⟨⟨u, hu, hcu⟩, -⟩ := (h.isTriangulation 0 (Nat.zero_le n)).weightsAt_spec hz
  have key : ∀ u ∈ T 0, (weightsAt w (T 0) z).support ⊆ u →
      weightsAt w (T 0) z = c ∧ R c.support (Sum.inl u) (Sum.inr j) := fun u hu hcu => by
    obtain ⟨e', hr⟩ := h.rel_of_offset_eq hR hz (Nat.zero_le j) hj.le ho hu
      ((h.isFlip j hj).old_subset ht) hcu (by rwa [hw])
    rw [hw] at e'
    rw [← e'] at hr
    exact ⟨e'.symm, (hR.equivalence _).trans hr (hR.lay _ j hj t ht hct)⟩
  have hw0 := (key u hu hcu.support_subset).1
  exact ⟨hw0, fun t ht hct => (key t ht (by rwa [hw0])).2⟩

omit hR

/-- **Every positive height up to the total is taken.** -/
theorem exists_flat {z : V} (hz : z ∈ Submodule.span ℝ (w '' F)) {s : ℝ} (hs : 0 < s)
    (hsn : s ≤ offset w det e q n z) :
    ∃ j < n, ∃ c, IsWeights (quadSet (q j)) c ∧ linearCombination ℝ w c = z ∧
      offset w det e q j z + flipHeight w det (q j) e c = s := by
  classical
  have hex : ∃ m, s ≤ offset w det e q m z := ⟨n, hsn⟩
  have hne : Nat.find hex ≠ 0 := fun h0 => by
    have := Nat.find_spec hex
    rw [h0] at this
    simp [offset] at this
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hjn : j < n := by
    have := Nat.find_min' hex hsn
    omega
  have h1 : offset w det e q j z < s := by
    have := Nat.find_min hex (m := j) (by omega)
    exact lt_of_not_ge this
  have h2 : s ≤ offset w det e q j z + thickness w det (q j) e z := by
    have := Nat.find_spec hex
    rwa [hj, offset, Finset.sum_range_succ] at this
  obtain ⟨c, hc, ec, hh⟩ := (h.isFlip j hjn).exists_weights_of_pos (h.det_ne j hjn)
    (h.mem_span_flip hjn hz) (t := s - offset w det e q j z) (by linarith) (by linarith)
    (by linarith)
  exact ⟨j, hjn, c, hc, ec, by linarith⟩

/-- A point of positive total thickness lies in the cone. -/
theorem inCone_of_offset_pos {z : V} (hz : z ∈ Submodule.span ℝ (w '' F))
    (hpos : 0 < offset w det e q n z) : InCone w F z := by
  obtain ⟨j, hj, c, hc, ec, -⟩ := h.exists_flat hz hpos le_rfl
  exact ⟨c, hc.mono (h.quadSet_subset hj), ec⟩

/-- **Thick points are deep inside the cone.** -/
theorem exists_inCone_sub {f : V} (hf : f ∈ Submodule.span ℝ (w '' F)) :
    ∃ ε > 0, ∀ r, 0 ≤ r → r ≤ ε → ∀ z, InCone w F z →
      InCone w F (z - (r * offset w det e q n z) • f) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact ⟨1, one_pos, fun r _ _ z hz => by simpa [offset, hn] using hz⟩
  have hex : ∀ j : Fin n, ∃ ε > 0, ∀ r, 0 ≤ r → r ≤ ε → ∀ z, InCone w F z →
      InCone w F (z - (r * thickness w det (q j) e z) • f) := fun j => by
    obtain ⟨ε, hε, hsub⟩ := (h.isFlip j j.2).exists_inCone_sub (h.det_ne j j.2)
      (h.mem_span_flip j.2 hf)
    refine ⟨ε, hε, fun r hr0 hr z hz => ?_⟩
    rcases (le_max_left _ _ : 0 ≤ thickness w det (q j) e z).eq_or_lt with h0 | h0
    · rw [show thickness w det (q j) e z = 0 from h0.symm, mul_zero, zero_smul, sub_zero]
      exact hz
    · exact (hsub r hr0 hr z (h.mem_span_flip j.2 hz.mem_span) h0).mono (h.quadSet_subset j.2)
  choose ε hε hsub using hex
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min ε
  refine ⟨ε j₀ / n, div_pos (hε j₀) (Nat.cast_pos.2 hn), fun r hr0 hr z hz => ?_⟩
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hrn : r * n ≤ ε j₀ := (le_div_iff₀ hnr).1 hr
  have hsum : InCone w F ((n : ℝ)⁻¹ •
      ∑ j : Fin n, (z - (r * n * thickness w det (q j) e z) • f)) :=
    (InCone.sum _ fun j _ => hsub j _ (mul_nonneg hr0 hnr.le) (hrn.trans (hj₀ j)) z hz).smul
      (inv_nonneg.2 hnr.le)
  convert hsum using 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hnr.ne', one_smul, ← Finset.sum_smul,
    smul_smul, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => thickness w det (q j) e z),
    offset]
  congr 2
  field_simp

end IsFlipSequence

end SpineCalculus.Filling
