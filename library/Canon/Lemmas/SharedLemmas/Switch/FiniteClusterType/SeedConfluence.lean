import Canon.Lemmas.SharedLemmas.Switch.FiniteClusterType.FramePolygon
import Canon.Lemmas.SharedLemmas.Switch.FiniteClusterType.FrameWeight
import Canon.Lemmas.SharedLemmas.Switch.FiniteClusterType.SeedRelabel
import Canon.Lemmas.Cluster.SemifieldSeed.Basic

/-!
# A seed is determined by the columns of its frame

Mutations of a seed at positive columns of its frame terminate, and two of them are completed by a
polygon, so all maximal sequences of them end at one seed up to relabelling. It follows that a seed
reached from a seed with a frame is determined by its columns, so that only finitely many seeds are
reached.

## Main declarations

* `SharedLemmas.ClusterType.seedStep`: the mutation of a seed together with columns.
* `SharedLemmas.ClusterType.Ends`: maximal sequences of mutations at positive columns.
* `SharedLemmas.ClusterType.finite_reachable`: finitely many seeds are reached from a seed with a
  frame.
-/

open Cluster QuantumGroup ClusterAlgebra

namespace SharedLemmas.ClusterType

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The mutation of a seed together with columns. -/
noncomputable def seedStep (x : SemifieldSeed P F ι × (ι → ι → ℤ)) (k : ι) :
    SemifieldSeed P F ι × (ι → ι → ℤ) :=
  (x.1.mutate k, columnMutation x.1.B k x.2)

/-- The exchange matrix and the columns of a word of steps are the word of frame steps. -/
theorem frameStep_foldl (w : List ι) (x : SemifieldSeed P F ι × (ι → ι → ℤ)) :
    w.foldl frameStep (x.1.B, x.2) = ((w.foldl seedStep x).1.B, (w.foldl seedStep x).2) := by
  induction w generalizing x with
  | nil => rfl
  | cons k w ih => exact ih (seedStep x k)

/-- The seed of a word of steps is the seed of the word of mutations. -/
theorem foldl_seedStep_fst (w : List ι) (x : SemifieldSeed P F ι × (ι → ι → ℤ)) :
    (w.foldl seedStep x).1 = w.foldl SemifieldSeed.mutate x.1 := by
  induction w generalizing x with
  | nil => rfl
  | cons k w ih => exact ih (seedStep x k)

/-- Two seeds that a word sends to one seed are equal. -/
theorem foldl_mutate_injective (w : List ι) {s s' : SemifieldSeed P F ι}
    (h : w.foldl SemifieldSeed.mutate s = w.foldl SemifieldSeed.mutate s') : s = s' := by
  induction w generalizing s s' with
  | nil => exact h
  | cons k w ih => rw [← s.mutate_mutate k, ih h, SemifieldSeed.mutate_mutate]

/-- The relabelling of a seed together with columns. -/
def relabelState (σ : Equiv.Perm ι) (x : SemifieldSeed P F ι × (ι → ι → ℤ)) :
    SemifieldSeed P F ι × (ι → ι → ℤ) :=
  (relabel σ x.1, x.2 ∘ σ)

omit [Fintype ι] [DecidableEq ι] in
/-- Relabelling twice is relabelling by the product. -/
theorem relabelState_relabelState (σ τ : Equiv.Perm ι) (x : SemifieldSeed P F ι × (ι → ι → ℤ)) :
    relabelState σ (relabelState τ x) = relabelState (τ * σ) x :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Relabelling by the identity changes nothing. -/
theorem relabelState_one (x : SemifieldSeed P F ι × (ι → ι → ℤ)) : relabelState 1 x = x :=
  rfl

/-- Steps commute with relabellings. -/
theorem seedStep_relabelState (σ : Equiv.Perm ι) (x : SemifieldSeed P F ι × (ι → ι → ℤ)) (k : ι) :
    seedStep (relabelState σ x) k = relabelState σ (seedStep x (σ k)) := by
  refine Prod.ext (mutate_relabel σ x.1 k) (funext fun j => ?_)
  by_cases hj : j = k
  · subst hj; simp [seedStep, relabelState, columnMutation]
  · simp [seedStep, relabelState, columnMutation, hj, σ.injective.ne hj, relabel]

/-- Some sequence of mutations at positive columns leads from `x` to `t`, where no column is
positive. -/
inductive Ends : SemifieldSeed P F ι × (ι → ι → ℤ) → SemifieldSeed P F ι × (ι → ι → ℤ) → Prop
  | top (x : SemifieldSeed P F ι × (ι → ι → ℤ)) : (∀ j, ¬ 0 ≤ x.2 j) → Ends x x
  | up (x : SemifieldSeed P F ι × (ι → ι → ℤ)) (k : ι) {t : SemifieldSeed P F ι × (ι → ι → ℤ)} :
      0 ≤ x.2 k → Ends (seedStep x k) t → Ends x t

variable {x t t' : SemifieldSeed P F ι × (ι → ι → ℤ)}

/-- Relabellings carry such sequences along. -/
theorem Ends.relabelState (h : Ends x t) (σ : Equiv.Perm ι) :
    Ends (relabelState σ x) (relabelState σ t) := by
  induction h with
  | top x hx => exact .top _ fun j => hx (σ j)
  | up x k hk _ ih =>
    refine .up _ (σ.symm k) (by simpa [ClusterType.relabelState] using hk) ?_
    rw [seedStep_relabelState, σ.apply_symm_apply]
    exact ih

/-- An upward word may be put before an upward sequence. -/
theorem Ends.of_upWord {w : List ι} (hw : UpWord w (x.1.B, x.2))
    (h : Ends (w.foldl seedStep x) t) : Ends x t := by
  induction w generalizing x with
  | nil => exact h
  | cons k w ih => exact .up x k hw.1 (ih hw.2 h)

/-- An upward sequence is given by an upward word. -/
theorem Ends.exists_word (h : Ends x t) :
    ∃ w : List ι, UpWord w (x.1.B, x.2) ∧ w.foldl seedStep x = t := by
  induction h with
  | top x _ => exact ⟨[], trivial, rfl⟩
  | up x k hk _ ih =>
    obtain ⟨w, hw, e⟩ := ih
    exact ⟨k :: w, ⟨hk, hw⟩, e⟩

/-- At its end a sequence has no positive column. -/
theorem Ends.not_nonneg (h : Ends x t) (j : ι) : ¬ 0 ≤ t.2 j := by
  induction h with
  | top x hx => exact hx j
  | up x k _ _ ih => exact ih

section Frame

variable {r : ι → ℕ} {C : CartanDatum ι} (hC : C.IsFiniteType) (hr : r.Injective)
include hC hr

/-- Words of steps keep frames. -/
theorem frame_foldl (w : List ι) (x : SemifieldSeed P F ι × (ι → ι → ℤ))
    (h : Frame r C x.1.B x.2) : Frame r C (w.foldl seedStep x).1.B (w.foldl seedStep x).2 := by
  induction w generalizing x with
  | nil => exact h
  | cons k w ih => exact ih (seedStep x k) (h.mutation hC hr k)

omit hr in
/-- Stepping twice in one direction gives the state back. -/
theorem seedStep_seedStep (h : Frame r C x.1.B x.2) (k : ι) : seedStep (seedStep x k) k = x := by
  refine Prod.ext (x.1.mutate_mutate k) (funext fun j => ?_)
  show columnMutation (matrixMutation id x.1.B k) k (columnMutation x.1.B k x.2) j = _
  by_cases hj : j = k
  · subst hj; simp [columnMutation]
  · have hB : matrixMutation id x.1.B k k j = -x.1.B k j := by simp [matrixMutation]
    by_cases hk : 0 ≤ x.2 k
    · have hk' : ¬ 0 ≤ -x.2 k := fun h' => (nonneg_neg_iff hC (h.root k)).1 h' hk
      rw [columnMutation_of_not_nonneg _ _ (by rwa [columnMutation_self]) hj, columnMutation_self,
        columnMutation_of_nonneg _ _ hk hj, hB]
      simp
    · rw [columnMutation_of_nonneg _ _ (by
        rw [columnMutation_self]
        exact (nonneg_neg_iff hC (h.root k)).2 hk) hj, columnMutation_self,
        columnMutation_of_not_nonneg _ _ hk hj, hB]
      simp

/-- Every state with a frame has an upward sequence to the top. -/
theorem exists_ends (x : SemifieldSeed P F ι × (ι → ι → ℤ)) (h : Frame r C x.1.B x.2) :
    ∃ t, Ends x t := by
  obtain ⟨μ, N, hN, hμ⟩ := exists_weight hC hr
  induction hn : N - μ x.2 using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hx : ∀ j, ¬ 0 ≤ x.2 j
    · exact ⟨x, .top x hx⟩
    push Not at hx
    obtain ⟨k, hk⟩ := hx
    have h' := h.mutation hC hr k
    obtain ⟨t, ht⟩ := ih _ (by
      have : μ x.2 < μ (seedStep x k).2 := hμ _ x.2 k h hk
      have := hN _ _ h'
      simp only [seedStep] at *
      omega) (seedStep x k) h' rfl
    exact ⟨t, .up x k hk ht⟩

/-- Two positive columns are completed by a polygon to upward words whose ends are relabellings
of one another. -/
theorem local_confluence (h : Frame r C x.1.B x.2) {k l : ι} (hkl : k ≠ l) (hk : 0 ≤ x.2 k)
    (hl : 0 ≤ x.2 l) :
    ∃ (u v : List ι) (σ : Equiv.Perm ι), UpWord (k :: u) (x.1.B, x.2) ∧
      UpWord (l :: v) (x.1.B, x.2) ∧
      (l :: v).foldl seedStep x = relabelState σ ((k :: u).foldl seedStep x) := by
  suffices key : ∀ k l : ι, k ≠ l → 0 ≤ x.2 k → 0 ≤ x.2 l → 0 ≤ x.1.B k l →
      ∃ (u v : List ι) (σ : Equiv.Perm ι), UpWord (k :: u) (x.1.B, x.2) ∧
        UpWord (l :: v) (x.1.B, x.2) ∧
        (l :: v).foldl seedStep x = relabelState σ ((k :: u).foldl seedStep x) by
    by_cases hb : 0 ≤ x.1.B k l
    · exact key k l hkl hk hl hb
    · obtain ⟨u, v, σ, hu, hv, he⟩ := key l k hkl.symm hl hk ((h.pos_iff l k).2 (not_le.1 hb)).le
      refine ⟨v, u, σ⁻¹, hv, hu, ?_⟩
      rw [he, relabelState_relabelState, mul_inv_cancel, relabelState_one]
  intro k l hkl hk hl hb
  rcases hb.lt_or_eq with hb | hb
  · obtain ⟨hc, hprod⟩ := h.entries_bound hC hr hkl hk hb
    obtain ⟨hu, hv⟩ := h.polygon_upWord hC hr hkl hk hl hb
    have hseed := relabel_polygon x.1 hkl hb (by omega) hprod
    obtain ⟨m, hm⟩ : ∃ m, polygonLength x.1.B k l = m + 1 := by
      unfold polygonLength; split_ifs <;> exact ⟨_, rfl⟩
    have hB : ((polygonWord k l (polygonLength x.1.B k l)).foldl frameStep
          (x.1.B, x.2)).1.submatrix (polygonPerm x.1.B k l) (polygonPerm x.1.B k l) =
        ([l, k].foldl frameStep (x.1.B, x.2)).1 := by
      rw [frameStep_foldl, frameStep_foldl, foldl_seedStep_fst, foldl_seedStep_fst]
      exact congrArg SemifieldSeed.B hseed
    have hcol := h.polygon_columns hC hr hkl hk hl hb hB
    rw [frameStep_foldl, frameStep_foldl] at hcol
    rw [hm] at hu
    refine ⟨polygonWord l k m, [k], polygonPerm x.1.B k l, hu, hv, Prod.ext ?_ ?_⟩
    · show ([l, k].foldl seedStep x).1 = relabel _ _
      rw [foldl_seedStep_fst, foldl_seedStep_fst, ← show polygonWord k l (m + 1) =
        k :: polygonWord l k m from rfl, ← hm, hseed]
      rfl
    · rw [hm] at hcol
      exact hcol.symm
  · have hc : x.1.B l k = 0 := by
      have h1 := h.pos_iff k l
      have h2 := h.pos_iff l k
      omega
    obtain ⟨hu, hv, he⟩ := Frame.polygon_commute hkl hk hl hb.symm hc
    rw [frameStep_foldl, frameStep_foldl] at he
    refine ⟨[l], [k], 1, hu, hv, Prod.ext ?_ he.symm⟩
    exact (mutate_comm x.1 hkl hb.symm hc).symm

/-- The top of a state with a frame is unique up to relabelling. -/
theorem ends_unique (x : SemifieldSeed P F ι × (ι → ι → ℤ)) (h : Frame r C x.1.B x.2)
    {t t' : SemifieldSeed P F ι × (ι → ι → ℤ)} (ht : Ends x t) (ht' : Ends x t') :
    ∃ σ, t' = relabelState σ t := by
  obtain ⟨μ, N, hN, hμ⟩ := exists_weight hC hr
  induction hn : N - μ x.2 using Nat.strong_induction_on generalizing x t t' with
  | _ n ih =>
    have hlt : ∀ k, 0 ≤ x.2 k → N - μ (seedStep x k).2 < n := fun k hk => by
      have : μ x.2 < μ (seedStep x k).2 := hμ _ x.2 k h hk
      have : μ (seedStep x k).2 ≤ N := hN _ _ (h.mutation hC hr k)
      omega
    cases ht with
    | top _ hx =>
      cases ht' with
      | top _ _ => exact ⟨1, rfl⟩
      | up _ l hl _ => exact absurd hl (hx l)
    | up _ k hk ht₁ =>
      cases ht' with
      | top _ hx => exact absurd hk (hx k)
      | up _ l hl ht₂ =>
        rcases eq_or_ne k l with rfl | hkl
        · exact ih _ (hlt k hk) (seedStep x k) (h.mutation hC hr k) ht₁ ht₂ rfl
        obtain ⟨u, v, τ, hu, hv, he⟩ := local_confluence hC hr h hkl hk hl
        obtain ⟨s, hs⟩ := exists_ends hC hr _ (frame_foldl hC hr (k :: u) x h)
        have hs₁ : Ends (seedStep x k) s := Ends.of_upWord hu.2 hs
        have hs₂ : Ends (seedStep x l) (relabelState τ s) := by
          refine Ends.of_upWord hv.2 ?_
          rw [← List.foldl_cons, he]
          exact hs.relabelState τ
        obtain ⟨σ₁, e₁⟩ := ih _ (hlt k hk) (seedStep x k) (h.mutation hC hr k) ht₁ hs₁ rfl
        obtain ⟨σ₂, e₂⟩ := ih _ (hlt l hl) (seedStep x l) (h.mutation hC hr l) hs₂ ht₂ rfl
        exact ⟨σ₁ * (τ * σ₂), by rw [e₂, e₁]; rfl⟩

/-- Only finitely many seeds are reached by mutations from a seed with a frame. -/
theorem finite_reachable (s₀ : SemifieldSeed P F ι) (c₀ : ι → ι → ℤ) (h₀ : Frame r C s₀.B c₀) :
    {s | s₀.Reachable s}.Finite := by
  obtain ⟨T, hT⟩ := exists_ends hC hr (s₀, c₀) h₀
  have key : ∀ s, s₀.Reachable s → ∃ c, Frame r C s.B c ∧ ∃ σ, Ends (s, c) (relabelState σ T) := by
    intro s hs
    induction hs with
    | refl => exact ⟨c₀, h₀, 1, hT⟩
    | @tail a b _ hstep ih =>
      obtain ⟨k, rfl⟩ := hstep
      obtain ⟨c, hc, σ, hσ⟩ := ih
      have hstep := hc.mutation hC hr k
      refine ⟨(seedStep (a, c) k).2, hstep, ?_⟩
      by_cases hk : 0 ≤ c k
      · obtain ⟨t, ht⟩ := exists_ends hC hr (seedStep (a, c) k) hstep
        obtain ⟨τ, rfl⟩ := ends_unique hC hr (a, c) hc hσ (.up (a, c) k hk ht)
        exact ⟨σ * τ, ht⟩
      · refine ⟨σ, .up (seedStep (a, c) k) k ?_ ?_⟩
        · show 0 ≤ columnMutation a.B k c k
          rw [columnMutation_self]
          exact (nonneg_neg_iff hC (hc.root k)).2 hk
        · rw [seedStep_seedStep hC (x := (a, c)) hc k]
          exact hσ
  choose c hc σ hσ using key
  have : Finite {p : Matrix ι ι ℤ × (ι → ι → ℤ) | Frame r C p.1 p.2} :=
    (finite_setOf_frame r hC).to_subtype
  rw [← Set.finite_coe_iff]
  refine Finite.of_injective (fun s : {s | s₀.Reachable s} =>
    (⟨(s.1.B, c s.1 s.2), hc s.1 s.2⟩ :
      {p : Matrix ι ι ℤ × (ι → ι → ℤ) | Frame r C p.1 p.2})) ?_
  rintro ⟨s, hs⟩ ⟨s', hs'⟩ e
  simp only [Subtype.mk.injEq, Prod.mk.injEq] at e
  obtain ⟨w, hw, ew⟩ := (hσ s hs).exists_word
  have hw' : UpWord w (s'.B, c s' hs') := by rw [← e.1, ← e.2]; exact hw
  have h2 : (w.foldl seedStep (s', c s' hs')).2 = (relabelState (σ s hs) T).2 := by
    rw [← ew]
    have f := congrArg (w.foldl frameStep) (Prod.ext e.1 e.2 :
      (s.B, c s hs) = (s'.B, c s' hs'))
    rw [frameStep_foldl w (s, c s hs), frameStep_foldl w (s', c s' hs')] at f
    exact (congrArg Prod.snd f).symm
  have htop : Ends (s', c s' hs') (w.foldl seedStep (s', c s' hs')) := by
    refine Ends.of_upWord hw' (.top _ fun j => ?_)
    rw [h2]
    exact (hσ s hs).not_nonneg j
  obtain ⟨τ, et⟩ := ends_unique hC hr _ (hc s' hs') (hσ s' hs') htop
  have hTframe : Function.Injective T.2 := by
    obtain ⟨wT, -, eT⟩ := hT.exists_word
    intro a b hab
    by_contra hne
    have hf := frame_foldl hC hr wT (s₀, c₀) h₀
    rw [eT] at hf
    exact (hf.ne_and_ne_neg hne 0).1 (by simp [hab])
  have hperm : σ s' hs' * τ = σ s hs := by
    have e2 := h2
    rw [et] at e2
    exact Equiv.ext fun j => hTframe (congrFun e2 j)
  have h1 : (w.foldl seedStep (s', c s' hs')).1 = (w.foldl seedStep (s, c s hs)).1 := by
    rw [et, ew, relabelState_relabelState, hperm]
  rw [foldl_seedStep_fst, foldl_seedStep_fst] at h1
  exact Subtype.ext (foldl_mutate_injective w h1).symm

end Frame

end SharedLemmas.ClusterType
