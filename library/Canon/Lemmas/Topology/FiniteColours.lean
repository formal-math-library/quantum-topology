/-
Covers of spaces of finite dimension by finitely many disjoint families.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Data.ZMod.Basic

/-!
# Covers with finitely many colours

Let `X` be a locally compact Hausdorff space, a countable union of compact sets, in which every
point has a neighbourhood that goes injectively into a fixed space `ℝᵈ`.  Then `X` has covers with
finitely many colours: every open cover of `X` has a refinement by open sets, each with one of
finitely many colours, such that the sets of one colour are disjoint and locally finite.

On a compact piece of `ℝᵈ` the colours are those of a grid of cubes, two for each coordinate.  Two
compact sets with covers in the same colours have one together: the sets of the second cover are
taken so small that they can be joined to the sets of the first cover which they meet.  So compact
sets of `X` need `2ᵈ` colours, and the shells of an exhaustion need three times as many.

## Main result

* `exists_colours`
-/

open Set Filter Topology Function

namespace FiniteColours

variable {X : Type*} [TopologicalSpace X] {κ : Type*}

/-- The set `A` has covers in the colours `κ`: for every choice of neighbourhoods of the points
finitely many open sets cover `A`, each contained in a chosen neighbourhood, and those of one
colour are disjoint. -/
def IsColoured (κ : Type*) (A : Set X) : Prop :=
  ∀ V : X → Set X, (∀ x, V x ∈ 𝓝 x) → ∃ (ι : Type) (_ : Finite ι) (O : κ → ι → Set X),
    (∀ k i, IsOpen (O k i)) ∧ (∀ k i, ∃ x, O k i ⊆ V x) ∧ (∀ k, Pairwise (Disjoint on O k)) ∧
      A ⊆ ⋃ k, ⋃ i, O k i

/-- A subset of a set with covers in the colours `κ` has such covers. -/
theorem IsColoured.mono {A B : Set X} (hB : IsColoured κ B) (h : A ⊆ B) : IsColoured κ A :=
  fun V hV =>
    let ⟨ι, hι, O, h₁, h₂, h₃, h₄⟩ := hB V hV
    ⟨ι, hι, O, h₁, h₂, h₃, h.trans h₄⟩

/-- An open cover of a compact set in finitely many colours contains compact sets that still cover
it. -/
theorem exists_compact_cover [T2Space X] [Finite κ] {ι : Type*} [Finite ι] {A : Set X}
    (hA : IsCompact A) {O : κ → ι → Set X} (hO : ∀ k i, IsOpen (O k i))
    (h : A ⊆ ⋃ k, ⋃ i, O k i) :
    ∃ K : κ → ι → Set X, (∀ k i, IsCompact (K k i)) ∧ (∀ k i, K k i ⊆ O k i) ∧
      A ⊆ ⋃ k, ⋃ i, K k i := by
  cases nonempty_fintype κ
  cases nonempty_fintype ι
  obtain ⟨K, h₁, h₂, h₃⟩ := hA.finite_compact_cover Finset.univ (fun p : κ × ι => O p.1 p.2)
    (fun p _ => hO p.1 p.2) fun x hx => by
      obtain ⟨k, i, hi⟩ := by simpa using h hx
      exact mem_iUnion₂.2 ⟨(k, i), Finset.mem_univ _, hi⟩
  refine ⟨fun k i => K (k, i), fun k i => h₁ _, fun k i => h₂ (k, i), fun x hx => ?_⟩
  rw [h₃] at hx
  obtain ⟨⟨k, i⟩, -, hi⟩ := mem_iUnion₂.1 hx
  exact mem_iUnion₂.2 ⟨k, i, hi⟩

/-- **The union of two sets with covers in the colours `κ`**, one of them compact, has such
covers. -/
theorem IsColoured.union [T2Space X] [LocallyCompactSpace X] [Finite κ] {A B : Set X}
    (hA : IsColoured κ A) (hB : IsColoured κ B) (hc : IsCompact B) : IsColoured κ (A ∪ B) := by
  classical
  intro V hV
  obtain ⟨ι, _, O, hO, hOV, hd, hcov⟩ := hB V hV
  obtain ⟨K, hK, hKO, hKB⟩ := exists_compact_cover hc hO hcov
  choose M hM hKM hMO using fun k i => exists_compact_between (hK k i) (hO k i) (hKO k i)
  -- small neighbourhoods: whatever meets `M k i` lies in `O k i`
  let W : X → Set X := fun x => V x ∩ ⋂ p : κ × ι,
    if x ∈ M p.1 p.2 then O p.1 p.2 else (M p.1 p.2)ᶜ
  have hW : ∀ x, W x ∈ 𝓝 x := fun x => inter_mem (hV x) <| iInter_mem.2 fun p => by
    split_ifs with h
    · exact (hO _ _).mem_nhds (hMO _ _ h)
    · exact (hM _ _).isClosed.isOpen_compl.mem_nhds h
  have hWO : ∀ {x k i}, ¬ Disjoint (W x) (M k i) → W x ⊆ O k i := fun {x k i} h y hy => by
    obtain ⟨z, hz, hzM⟩ := not_disjoint_iff.1 h
    have hz := mem_iInter.1 hz.2 (k, i)
    have hy := mem_iInter.1 hy.2 (k, i)
    by_cases hx : x ∈ M k i
    · simpa [hx] using hy
    · simp [hx, hzM] at hz
  obtain ⟨ι', _, P, hP, hPW, hPd, hPA⟩ := hA W hW
  have hPO : ∀ {k j i}, ¬ Disjoint (P k j) (M k i) → P k j ⊆ O k i := fun {k j i} h =>
    let ⟨x, hx⟩ := hPW k j
    hx.trans (hWO fun h' => h (h'.mono_left hx))
  refine ⟨ι ⊕ ι', inferInstance, fun k => Sum.elim
    (fun i => interior (M k i) ∪ ⋃ j, ⋃ (_ : ¬ Disjoint (P k j) (M k i)), P k j)
    (fun j => ⋃ (_ : ∀ i, Disjoint (P k j) (M k i)), P k j), ?_, ?_, ?_, ?_⟩
  · rintro k (i | j)
    · exact isOpen_interior.union (isOpen_iUnion fun j => isOpen_iUnion fun _ => hP k j)
    · exact isOpen_iUnion fun _ => hP k j
  · rintro k (i | j)
    · obtain ⟨x, hx⟩ := hOV k i
      exact ⟨x, union_subset ((interior_subset.trans (hMO k i)).trans hx)
        (iUnion₂_subset fun j h => (hPO h).trans hx)⟩
    · obtain ⟨x, hx⟩ := hPW k j
      exact ⟨x, iUnion_subset fun _ => hx.trans inter_subset_left⟩
  · have hl : ∀ k i, (interior (M k i) ∪ ⋃ j, ⋃ (_ : ¬ Disjoint (P k j) (M k i)), P k j) ⊆ O k i :=
      fun k i => union_subset (interior_subset.trans (hMO k i)) (iUnion₂_subset fun j h => hPO h)
    have hlr : ∀ k i j, Disjoint (interior (M k i) ∪ ⋃ j, ⋃ (_ : ¬ Disjoint (P k j) (M k i)), P k j)
        (⋃ (_ : ∀ i, Disjoint (P k j) (M k i)), P k j) := fun k i j => by
      refine disjoint_iUnion_right.2 fun h => disjoint_union_left.2
        ⟨((h i).mono_right interior_subset).symm, disjoint_iUnion₂_left.2 fun j' h' => hPd k ?_⟩
      rintro rfl
      exact h' (h i)
    rintro k (i | j) (i' | j') h
    · exact (hd k fun h' => h (congrArg Sum.inl h')).mono (hl k i) (hl k i')
    · exact hlr k i j'
    · exact (hlr k i' j).symm
    · exact (hPd k fun h' => h (congrArg Sum.inr h')).mono (iUnion_subset fun _ => subset_rfl)
        (iUnion_subset fun _ => subset_rfl)
  · rintro x (hx | hx)
    · obtain ⟨k, j, hj⟩ := mem_iUnion₂.1 (hPA hx)
      by_cases h : ∀ i, Disjoint (P k j) (M k i)
      · exact mem_iUnion₂.2 ⟨k, Sum.inr j, mem_iUnion.2 ⟨h, hj⟩⟩
      · obtain ⟨i, hi⟩ := not_forall.1 h
        exact mem_iUnion₂.2 ⟨k, Sum.inl i, Or.inr (mem_iUnion₂.2 ⟨j, hi, hj⟩)⟩
    · obtain ⟨k, i, hi⟩ := mem_iUnion₂.1 (hKB hx)
      exact mem_iUnion₂.2 ⟨k, Sum.inl i, Or.inl (hKM k i hi)⟩

/-- **Grids of cubes.**  The cubes of radius `s` around the points of `s ℤᵈ` have `2ᵈ` colours:
those of one colour are disjoint. -/
theorem disjoint_ball_grid {d : ℕ} {s : ℝ} (hs : 0 < s) {z z' : Fin d → ℤ} (h : z ≠ z')
    (hz : ∀ i, (z i : ZMod 2) = z' i) :
    Disjoint (Metric.ball (fun i => s * z i : Fin d → ℝ) s)
      (Metric.ball (fun i => s * z' i : Fin d → ℝ) s) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine Metric.ball_disjoint_ball (le_trans ?_ (dist_le_pi_dist _ _ i))
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 (hz i)
  have : (2 : ℝ) ≤ |(z i : ℝ) - z' i| := by
    have : 2 ≤ |z i - z' i| := by
      rcases abs_cases (z i - z' i) with h | h <;> push_cast at hm <;> omega
    exact_mod_cast this
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hs]
  nlinarith

/-- The cubes of a grid cover the space. -/
theorem exists_mem_ball_grid {d : ℕ} {s : ℝ} (hs : 0 < s) (x : Fin d → ℝ) :
    ∃ z : Fin d → ℤ, x ∈ Metric.ball (fun i => s * z i : Fin d → ℝ) s := by
  refine ⟨fun i => round (x i / s), (dist_pi_lt_iff hs).2 fun i => ?_⟩
  have h := abs_sub_round (x i / s)
  have : x i - s * round (x i / s) = s * (x i / s - round (x i / s)) := by
    rw [mul_sub, mul_div_cancel₀ _ hs.ne']
  rw [Real.dist_eq, this, abs_mul, abs_of_pos hs]
  nlinarith

/-- A set in the interior of a compact set that goes injectively into `ℝᵈ` has covers in `2ᵈ`
colours. -/
theorem isColoured_of_injOn [T2Space X] {d : ℕ} {A C : Set X} (hA : IsCompact A)
    (hC : IsCompact C) (hAC : A ⊆ interior C) {f : X → Fin d → ℝ} (hf : ContinuousOn f C)
    (hi : InjOn f C) : IsColoured (Fin d → ZMod 2) A := by
  intro V hV
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, -⟩
  · exact ⟨Empty, inferInstance, fun _ => Empty.elim, fun _ => Empty.rec, fun _ => Empty.rec,
      fun _ => fun i => i.elim, empty_subset _⟩
  -- balls of radius `δ` around the image come from small sets
  obtain ⟨δ, hδ, hb⟩ := lebesgue_number_lemma_of_metric (hC.image_of_continuousOn hf)
    (c := fun x => (f '' (C \ interior (V x)))ᶜ)
    (fun x => ((hC.diff isOpen_interior).image_of_continuousOn
      (hf.mono sdiff_subset)).isClosed.isOpen_compl) (by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_iUnion.2 ⟨x, ?_⟩
    rintro ⟨y, hy, h⟩
    obtain rfl := hi hy.1 hx h
    exact hy.2 (mem_interior_iff_mem_nhds.2 (hV y)))
  let Q : (Fin d → ℤ) → Set X := fun z =>
    interior C ∩ f ⁻¹' Metric.ball (fun i => δ / 2 * z i : Fin d → ℝ) (δ / 2)
  have hQ : ∀ z, IsOpen (Q z) := fun z =>
    (hf.mono interior_subset).isOpen_inter_preimage isOpen_interior Metric.isOpen_ball
  have hQV : ∀ z, ∃ x, Q z ⊆ V x := fun z => by
    rcases (Q z).eq_empty_or_nonempty with h | ⟨y, hy⟩
    · exact ⟨x₀, h ▸ empty_subset _⟩
    obtain ⟨x, hx⟩ := hb (f y) (mem_image_of_mem f (interior_subset hy.1))
    refine ⟨x, fun w hw => by_contra fun h => hx (?_ : f w ∈ Metric.ball (f y) δ)
      ⟨w, ⟨interior_subset hw.1, fun h' => h (interior_subset h')⟩, rfl⟩⟩
    have h₁ := Metric.mem_ball.1 hw.2
    have h₂ := Metric.mem_ball'.1 hy.2
    exact Metric.mem_ball.2 ((dist_triangle _ _ _).trans_lt (by linarith))
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover Q hQ fun x hx =>
    let ⟨z, hz⟩ := exists_mem_ball_grid (half_pos hδ) (f x)
    mem_iUnion.2 ⟨z, hAC hx, hz⟩
  refine ⟨t, inferInstance, fun k z => ⋃ (_ : ∀ i, (z.1 i : ZMod 2) = k i), Q z,
    fun k z => isOpen_iUnion fun _ => hQ z, fun k z => ?_, fun k z z' h => ?_, fun x hx => ?_⟩
  · obtain ⟨x, hx⟩ := hQV z
    exact ⟨x, iUnion_subset fun _ => hx⟩
  · refine disjoint_iUnion_left.2 fun h₁ => disjoint_iUnion_right.2 fun h₂ => ?_
    exact ((disjoint_ball_grid (half_pos hδ) (Subtype.coe_injective.ne h)
      fun i => (h₁ i).trans (h₂ i).symm).preimage f).mono inter_subset_right inter_subset_right
  · obtain ⟨z, hz, hx⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion₂.2 ⟨fun i => z i, ⟨z, hz⟩, mem_iUnion.2 ⟨fun _ => rfl, hx⟩⟩

/-- **Compact sets have covers in `2ᵈ` colours.** -/
theorem isColoured_of_isCompact [T2Space X] [LocallyCompactSpace X] {d : ℕ}
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, ∃ f : X → Fin d → ℝ, ContinuousOn f U ∧ InjOn f U) {A : Set X}
    (hA : IsCompact A) : IsColoured (Fin d → ZMod 2) A := by
  suffices ∃ B, IsCompact B ∧ A ⊆ B ∧ IsColoured (Fin d → ZMod 2) B from
    let ⟨B, _, hB, h⟩ := this
    h.mono hB
  refine hA.induction_on (p := fun A => ∃ B, IsCompact B ∧ A ⊆ B ∧ IsColoured (Fin d → ZMod 2) B)
    ⟨∅, isCompact_empty, subset_rfl, isColoured_of_injOn isCompact_empty isCompact_empty
      (empty_subset _) (f := 0) (continuousOn_empty _) (injOn_empty _)⟩
    (fun A A' h ⟨B, hB, hAB, hc⟩ => ⟨B, hB, h.trans hAB, hc⟩)
    (fun A A' ⟨B, hB, hAB, hc⟩ ⟨B', hB', hAB', hc'⟩ =>
      ⟨B ∪ B', hB.union hB', union_subset_union hAB hAB', hc.union hc' hB'⟩) fun x _ => ?_
  obtain ⟨U, hU, f, hf, hi⟩ := h x
  obtain ⟨C, hC, hCU, hCc⟩ := local_compact_nhds hU
  obtain ⟨B, hB, hBC, hBc⟩ := local_compact_nhds (interior_mem_nhds.2 hC)
  exact ⟨B, mem_nhdsWithin_of_mem_nhds hB, B, hBc, subset_rfl,
    isColoured_of_injOn hBc hCc hBC (hf.mono hCU) (hi.mono hCU)⟩

/-- A compact set with covers in finitely many colours has such covers inside every open set around
it, numbered by the natural numbers and with smaller compact sets that still cover it. -/
theorem IsColoured.exists_numbered [Nonempty X] [T2Space X] [Finite κ] {A G : Set X}
    (hA : IsColoured κ A) (hc : IsCompact A) (hG : IsOpen G) (hAG : A ⊆ G) {V : X → Set X}
    (hV : ∀ x, V x ∈ 𝓝 x) :
    ∃ O K : κ → ℕ → Set X, (∀ k n, IsOpen (O k n) ∧ IsCompact (K k n) ∧ K k n ⊆ O k n) ∧
      (∀ k n, O k n ⊆ G) ∧ (∀ k n, ∃ x, O k n ⊆ V x) ∧
      (∀ k, Pairwise (Disjoint on O k)) ∧ (∃ N, ∀ k n, (O k n).Nonempty → n < N) ∧
      ∀ x ∈ A, ∃ k n, x ∈ K k n := by
  obtain ⟨ι, _, O, hO, hOV, hd, hcov⟩ := hA V hV
  obtain ⟨K, hK, hKO, hKA⟩ := exists_compact_cover hc (O := fun k i => O k i ∩ G)
    (fun k i => (hO k i).inter hG) fun x hx => by
      obtain ⟨k, i, hi⟩ := mem_iUnion₂.1 (hcov hx)
      exact mem_iUnion₂.2 ⟨k, i, hi, hAG hx⟩
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨fun k n => if h : n < N then O k (e.symm ⟨n, h⟩) ∩ G else ∅,
    fun k n => if h : n < N then K k (e.symm ⟨n, h⟩) else ∅, fun k n => ?_, fun k n => ?_,
    fun k n => ?_, fun k n n' h => ?_, ⟨N, fun k n h => ?_⟩, fun x hx => ?_⟩
  · by_cases h : n < N
    · simp only [h, dif_pos]
      exact ⟨(hO _ _).inter hG, hK _ _, hKO _ _⟩
    · simp [h]
  · by_cases h : n < N <;> simp [h]
  · by_cases h : n < N
    · simp only [h, dif_pos]
      exact let ⟨x, hx⟩ := hOV k (e.symm ⟨n, h⟩); ⟨x, inter_subset_left.trans hx⟩
    · simp [h]
  · by_cases h₁ : n < N <;> by_cases h₂ : n' < N <;> simp only [onFun, h₁, h₂, dif_pos, dif_neg,
      not_false_eq_true, disjoint_empty, empty_disjoint]
    exact (hd k (e.symm.injective.ne fun h' => h (congrArg Fin.val h'))).mono inter_subset_left
      inter_subset_left
  · by_contra h'
    simp [h'] at h
  · obtain ⟨k, i, hi⟩ := mem_iUnion₂.1 (hKA hx)
    exact ⟨k, e i, by simpa using hi⟩

/-- **Covers with finitely many colours.**  Let every point of a locally compact Hausdorff space,
a countable union of compact sets, have a neighbourhood that goes injectively into the
finite-dimensional space `E`.  Then every open cover `U` has a refinement by open sets `O k n` in
finitely many colours `k`: those of one colour are disjoint and locally finite.  Compact sets
`K k n` in them still cover the space. -/
theorem exists_colours [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, ∃ f : X → E, ContinuousOn f U ∧ InjOn f U) {ι : Type*}
    {U : ι → Set X} (hU : ∀ a, IsOpen (U a)) (hc : ⋃ a, U a = univ) :
    ∃ (c : ℕ) (O K : Fin c → ℕ → Set X),
      (∀ k n, IsOpen (O k n) ∧ IsCompact (K k n) ∧ K k n ⊆ O k n) ∧
      (∀ k n, ∃ a, O k n ⊆ U a) ∧ (∀ k, Pairwise (Disjoint on O k)) ∧
      (∀ k, LocallyFinite (O k)) ∧ ∀ x, ∃ k n, x ∈ K k n := by
  classical
  cases isEmpty_or_nonempty X
  · exact ⟨0, finZeroElim, finZeroElim, by simp⟩
  let e := (Module.finBasis ℝ E).equivFunL
  have h' : ∀ x : X, ∃ U ∈ 𝓝 x, ∃ f : X → Fin (Module.finrank ℝ E) → ℝ,
      ContinuousOn f U ∧ InjOn f U := fun x =>
    let ⟨U, hU, f, hf, hi⟩ := h x
    ⟨U, hU, e ∘ f, e.continuous.comp_continuousOn hf, e.injective.comp_injOn hi⟩
  choose a ha using fun x => mem_iUnion.1 (hc ▸ mem_univ x)
  -- the shells `A n` of an exhaustion and open sets `G n` around them
  let L := (CompactExhaustion.choice X).shiftr
  let A : ℕ → Set X := fun n => L (n + 1) \ interior (L n)
  let G : ℕ → Set X := fun n => interior (L (n + 2)) \ L (n - 1)
  have hA : ∀ n, IsCompact (A n) := fun n => (L.isCompact _).diff isOpen_interior
  have hG : ∀ n, IsOpen (G n) := fun n => isOpen_interior.sdiff (L.isCompact _).isClosed
  have hAG : ∀ n, A n ⊆ G n := fun n x hx => by
    refine ⟨L.subset_interior_succ _ hx.1, fun h => ?_⟩
    cases n with
    | zero => exact h
    | succ n => exact hx.2 (L.subset_interior_succ _ h)
  have hGG : ∀ {n n'}, n + 3 ≤ n' → Disjoint (G n) (G n') := fun {n n'} h =>
    disjoint_left.2 fun x hx hx' => hx'.2 (L.subset (by omega) (interior_subset hx.1))
  choose O K hO hOG hOU hd hN hK using fun n =>
    (isColoured_of_isCompact h' (hA n)).exists_numbered (hA n) (hG n) (hAG n)
      (V := fun x => U (a x)) fun x => (hU _).mem_nhds (ha x)
  choose N hN using hN
  obtain ⟨c, ⟨ε⟩⟩ := Finite.exists_equiv_fin ((Fin (Module.finrank ℝ E) → ZMod 2) × ZMod 3)
  -- shells whose numbers differ by a multiple of three share their colours
  refine ⟨c, fun k m => if (m.unpair.1 : ZMod 3) = (ε.symm k).2 then
      O m.unpair.1 (ε.symm k).1 m.unpair.2 else ∅,
    fun k m => if (m.unpair.1 : ZMod 3) = (ε.symm k).2 then
      K m.unpair.1 (ε.symm k).1 m.unpair.2 else ∅, fun k m => ?_, fun k m => ?_,
    fun k m m' h => ?_, fun k x => ?_, fun x => ?_⟩
  · dsimp only
    split_ifs
    · exact hO _ _ _
    · simp
  · dsimp only
    split_ifs
    · exact let ⟨x, hx⟩ := hOU _ _ _; ⟨a x, hx⟩
    · exact ⟨a (Classical.arbitrary X), empty_subset _⟩
  · simp only [onFun]
    split_ifs with h₁ h₂
    · rcases eq_or_ne m.unpair.1 m'.unpair.1 with h₃ | h₃
      · rw [← h₃]
        exact hd _ _ fun h₄ => h (Nat.pairEquiv.symm.injective (Prod.ext h₃ h₄))
      · have h₄ := (ZMod.natCast_eq_natCast_iff' _ _ 3).1 (h₁.trans h₂.symm)
        rcases lt_or_gt_of_ne h₃ with h₅ | h₅
        · exact (hGG (by omega)).mono (hOG _ _ _) (hOG _ _ _)
        · exact ((hGG (by omega)).mono (hOG _ _ _) (hOG _ _ _)).symm
    all_goals simp
  · obtain ⟨n, hn⟩ := L.exists_mem x
    refine ⟨interior (L (n + 1)), isOpen_interior.mem_nhds (L.subset_interior_succ _ hn),
      ((finite_Iic (n + 1)).biUnion fun i _ => (finite_Iio (N i)).image (Nat.pair i)).subset ?_⟩
    rintro m ⟨y, hy, hyL⟩
    dsimp only at hy
    split_ifs at hy
    · refine mem_iUnion₂.2 ⟨m.unpair.1, ?_, m.unpair.2, hN _ _ _ ⟨y, hy⟩, m.pair_unpair⟩
      by_contra h
      exact (hOG _ _ _ hy).2 (L.subset (by simp at h; omega) (interior_subset hyL))
    · exact hy.elim
  · have hx := (CompactExhaustion.choice X).mem_sdiff_shiftr_find x
    set i := (CompactExhaustion.choice X).find x
    obtain ⟨k, n, hn⟩ := hK i x ⟨hx.1, fun h => hx.2 (interior_subset h)⟩
    exact ⟨ε (k, i), Nat.pair i n, by simpa using hn⟩

end FiniteColours
