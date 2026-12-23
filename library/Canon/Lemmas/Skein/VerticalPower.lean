/-
Copies of a vertical annulus at different heights are powers for the stacking product.
-/
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.StackUnion
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# Copies of a vertical annulus at different heights are powers

Let `γ` be a simple closed curve of a surface `F`, and let `[a j, b j]`, `j < k`, be intervals
of heights of positive length that lie one above the other. In the thickened surface `F × ℝ` the
products of `γ` with these intervals are `k` vertical annuli over `γ`, which together form a
framed link. Its class in the skein algebra of `F` is the `k`-th power of the class of a single
vertical annulus over `γ`, whatever the interval of heights of that annulus.  For pairwise
disjoint simple closed curves `γ i`, with `k i` annuli over `γ i`, the class is the product, in
the order of the curves, of the `k i`-th powers of the classes of single annuli.

## Main statements

* `Skein.exists_framedLink_prod_iUnion_Icc`: the `k` annuli form a framed link.
* `Skein.bandIsotopic_stack_prod_iUnion_Icc`: stacking `k` annuli above one annulus gives a link
  that is joined to `k + 1` annuli by an isotopy of bands.
* `Skein.mk_prod_iUnion_Icc_eq_pow`: the class of the `k` annuli is the `k`-th power of the class
  of one annulus.
* `Skein.exists_framedLink_iUnion_prod_iUnion_Icc`: the annuli over disjoint curves form a framed
  link.
* `Skein.mk_iUnion_prod_iUnion_Icc_eq_prod`: their class is the product of the powers.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

open Height

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

omit [TopologicalSpace F] in
/-- The product of a set with a union of `k` intervals of heights, as a union indexed by
`Fin k`. -/
theorem prod_iUnion_range_Icc (S : Set F) (k : ℕ) (a b : ℕ → ℝ) :
    S ×ˢ ⋃ j ∈ Finset.range k, Icc (a j) (b j) = ⋃ j : Fin k, S ×ˢ Icc (a j) (b j) := by
  ext ⟨x, t⟩
  simp only [mem_prod, mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨hx, j, hj, ht⟩
    exact ⟨⟨j, hj⟩, hx, ht⟩
  · rintro ⟨j, hx, ht⟩
    exact ⟨hx, j, j.2, ht⟩

/-- The vertical annuli over a simple closed curve of `F` at `k` intervals of heights of positive
length, one above the other, form a framed link of the thickened surface. -/
theorem exists_framedLink_prod_iUnion_Icc [T2Space F] [IsManifold I ∞ F] {γ : ℝ → F}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hγp : Function.Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) (hint : ∀ t, I.IsInteriorPoint (γ t))
    (k : ℕ) (a b : ℕ → ℝ) (hab : ∀ j < k, a j < b j) (hord : ∀ j' < k, ∀ j < j', b j < a j') :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = range γ ×ˢ ⋃ j ∈ Finset.range k, Icc (a j) (b j) := by
  obtain ⟨n, β, hβ, h⟩ := exists_isBandFamily_iUnion_prod_Icc (I := I) (γ := fun _ : Fin k => γ)
    (a := fun j => a j) (b := fun j => b j) (fun j => hab j j.2) (fun _ => hγ) (fun _ => hγp)
    (fun _ => himm) (fun _ => hinj)
    (fun i j hij _ => by
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ j) with h | h
      · exact Or.inl (hord j j.2 i h)
      · exact Or.inr (hord i i.2 j h))
    (fun _ => hint)
  refine ⟨⟨_, n, β, hβ, h⟩, ?_⟩
  rw [prod_iUnion_range_Icc]
  rfl

/-- Stacking the vertical annuli over a simple closed curve at `k` intervals of heights above a
vertical annulus over the same curve gives a framed link that is joined, by an isotopy of bands,
to the vertical annuli at any `k + 1` intervals of heights, one above the other. -/
theorem bandIsotopic_stack_prod_iUnion_Icc {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hγp : Function.Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) (hint : ∀ t, I.IsInteriorPoint (γ t))
    {a₀ b₀ : ℝ} (h₀ : a₀ < b₀) (k : ℕ) (a b a' b' : ℕ → ℝ) (hab : ∀ j < k, a j < b j)
    (hord : ∀ j' < k, ∀ j < j', b j < a j') (hab' : ∀ j < k + 1, a' j < b' j)
    (hord' : ∀ j' < k + 1, ∀ j < j', b' j < a' j')
    {K Lk L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hK : (K : Set (F × ℝ)) = range γ ×ˢ Icc a₀ b₀)
    (hLk : (Lk : Set (F × ℝ)) = range γ ×ˢ ⋃ j ∈ Finset.range k, Icc (a j) (b j))
    (hL : (L : Set (F × ℝ)) = range γ ×ˢ ⋃ j ∈ Finset.range (k + 1), Icc (a' j) (b' j)) :
    (Lk.stack K).BandIsotopic L := by
  refine FramedLink.bandIsotopic_of_iUnion_prod_Icc (γ := fun _ : Fin (k + 1) => γ)
    (a := Fin.cases (down a₀) fun j : Fin k => up (a j))
    (b := Fin.cases (down b₀) fun j : Fin k => up (b j))
    (a' := fun j => a' j) (b' := fun j => b' j)
    ?_ (fun j => hab' j j.2) (fun _ => hγ) (fun _ => hγp) (fun _ => himm)
    (fun _ => hinj) ?_ (fun _ => hint) ?_ ?_
  · intro i
    induction i using Fin.cases with
    | zero => exact strictMono_down h₀
    | succ j => exact strictMono_up (hab j j.2)
  · have key : ∀ i j : Fin (k + 1), i < j →
        (Fin.cases (down b₀) (fun j : Fin k => up (b j)) i : ℝ) <
          (Fin.cases (down a₀) (fun j : Fin k => up (a j)) j : ℝ) ∧
        b' i < a' j := by
      intro i j hij
      refine ⟨?_, hord' j j.2 i hij⟩
      induction j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero i)
      | succ j =>
        induction i using Fin.cases with
        | zero => exact (down_neg b₀).trans (up_pos _)
        | succ i => exact strictMono_up (hord j j.2 i (Fin.succ_lt_succ_iff.1 hij))
    intro i j hij _
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (key i j h)
    · exact Or.inr (key j i h)
  · rw [FramedLink.coe_stack, hLk, hK, prodMap_image_prod, prodMap_image_prod, image_id,
      contDiff_down.continuous.image_Icc_of_strictMono strictMono_down]
    ext ⟨x, y⟩
    simp only [mem_union, mem_prod, mem_image, mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro (⟨hx, t, ⟨j, hj, ht⟩, rfl⟩ | ⟨hx, hy⟩)
      · refine ⟨Fin.succ ⟨j, hj⟩, hx, ?_⟩
        have h := mem_image_of_mem up ht
        rw [contDiff_up.continuous.image_Icc_of_strictMono strictMono_up] at h
        exact h
      · exact ⟨0, hx, hy⟩
    · rintro ⟨i, hx, hy⟩
      induction i using Fin.cases with
      | zero => exact Or.inr ⟨hx, hy⟩
      | succ j =>
        have h : y ∈ up '' Icc (a j) (b j) := by
          rw [contDiff_up.continuous.image_Icc_of_strictMono strictMono_up]
          exact hy
        obtain ⟨t, ht, rfl⟩ := h
        exact Or.inl ⟨hx, t, ⟨j, j.2, ht⟩, rfl⟩
  · rw [hL, prod_iUnion_range_Icc]

/-- The vertical annuli over pairwise disjoint simple closed curves `γ i` of `F`, taken over the
curve `γ i` at `k i` intervals of heights of positive length, one above the other, form a framed
link of the thickened surface. -/
theorem exists_framedLink_iUnion_prod_iUnion_Icc [T2Space F] [IsManifold I ∞ F] {n : ℕ}
    {γ : Fin n → ℝ → F}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (hγp : ∀ i, Function.Periodic (γ i) 1)
    (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0)
    (hinj : ∀ i j t t', γ i t = γ j t' → i = j ∧ ∃ k : ℤ, t' = t + k)
    (hint : ∀ i t, I.IsInteriorPoint (γ i t)) (k : Fin n → ℕ) (a b : Fin n → ℕ → ℝ)
    (hab : ∀ i, ∀ j < k i, a i j < b i j) (hord : ∀ i, ∀ j' < k i, ∀ j < j', b i j < a i j') :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) =
        ⋃ i, range (γ i) ×ˢ ⋃ j ∈ Finset.range (k i), Icc (a i j) (b i j) := by
  induction n with
  | zero => exact ⟨∅, by rw [FramedLink.coe_empty]; simp⟩
  | succ n ih =>
    obtain ⟨L₀, h₀⟩ := exists_framedLink_prod_iUnion_Icc (hγ 0) (hγp 0) (himm 0)
      (fun t t' h => (hinj 0 0 t t' h).2) (hint 0) (k 0) (a 0) (b 0) (hab 0) (hord 0)
    obtain ⟨L', h'⟩ := ih (γ := fun i => γ i.succ) (fun i => hγ i.succ) (fun i => hγp i.succ)
      (fun i => himm i.succ)
      (fun i j t t' h => ⟨Fin.succ_injective n (hinj _ _ t t' h).1, (hinj _ _ t t' h).2⟩)
      (fun i => hint i.succ) (fun i => k i.succ) (fun i => a i.succ) (fun i => b i.succ)
      (fun i => hab i.succ) (fun i => hord i.succ)
    have hd : Disjoint (L₀ : Set (F × ℝ)) (L' : Set (F × ℝ)) := by
      rw [h₀, h', Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨⟨s, hs⟩, -⟩ hq
      simp only [mem_iUnion, mem_prod, mem_range] at hq
      obtain ⟨i, ⟨s', hs'⟩, -⟩ := hq
      exact Fin.succ_ne_zero i (hinj _ _ s' s (hs'.trans hs.symm)).1
    obtain ⟨m, β, hβ, hβL⟩ := L₀.exists_bands
    obtain ⟨m', β', hβ', hβL'⟩ := L'.exists_bands
    have e₀ : (L₀ : Set (F × ℝ)) = bandSet β := hβL
    have e' : (L' : Set (F × ℝ)) = bandSet β' := hβL'
    refine ⟨⟨_, m + m', Fin.append β β', hβ.append hβ' (by rw [← e₀, ← e']; exact hd),
      (bandSet_append β β').symm⟩, ?_⟩
    show bandSet β ∪ bandSet β' = _
    rw [← e₀, ← e', h₀, h']
    ext p
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (hp | ⟨i, hp⟩)
      · exact ⟨0, hp⟩
      · exact ⟨i.succ, hp⟩
    · rintro ⟨i, hp⟩
      induction i using Fin.cases with
      | zero => exact Or.inl hp
      | succ i => exact Or.inr ⟨i, hp⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F]

/-- In the skein algebra of a surface, the class of the vertical annuli over a simple closed
curve at `k` intervals of heights of positive length, one above the other, is the `k`-th power of
the class of one vertical annulus over the curve. -/
theorem mk_prod_iUnion_Icc_eq_pow [T2Space F] (o : Manifold.Orientation I F) (R : Type*)
    [CommRing R]
    (A : Rˣ) {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγp : Function.Periodic γ 1)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k)
    (hint : ∀ t, I.IsInteriorPoint (γ t)) {K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {a₀ b₀ : ℝ} (h₀ : a₀ < b₀) (hK : (K : Set (F × ℝ)) = range γ ×ˢ Icc a₀ b₀) (k : ℕ)
    (a b : ℕ → ℝ) (hab : ∀ j < k, a j < b j) (hord : ∀ j' < k, ∀ j < j', b j < a j')
    (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hL : (L : Set (F × ℝ)) = range γ ×ˢ ⋃ j ∈ Finset.range k, Icc (a j) (b j)) :
    SkeinModule.mk (thickenedOrientation o) R A L =
      SkeinModule.mk (thickenedOrientation o) R A K ^ k := by
  induction k generalizing L with
  | zero =>
    have h : L = ∅ := FramedLink.ext (by rw [hL]; simp)
    rw [h, pow_zero, SkeinAlgebra.one_def]
  | succ k ih =>
    have hab' : ∀ j < k, a j < b j := fun j hj => hab j (Nat.lt_succ_of_lt hj)
    have hord' : ∀ j' < k, ∀ j < j', b j < a j' := fun j' hj' => hord j' (Nat.lt_succ_of_lt hj')
    obtain ⟨Lk, hLk⟩ := exists_framedLink_prod_iUnion_Icc hγ hγp himm hinj hint k a b hab' hord'
    rw [pow_succ, ← ih hab' hord' Lk hLk, SkeinAlgebra.mk_mul_mk]
    exact (SkeinModule.mk_eq_of_isotopic (thickenedOrientation o) R A
      (bandIsotopic_stack_prod_iUnion_Icc hγ hγp himm hinj hint h₀ k a b a b hab' hord' hab hord
        hK hLk hL).isotopic).symm

/-- In the skein algebra of a surface, the class of the vertical annuli over pairwise disjoint
simple closed curves `γ i`, taken over `γ i` at `k i` intervals of heights of positive length,
one above the other, is the product, in the order of the curves, of the `k i`-th powers of the
classes of single vertical annuli over the curves. -/
theorem mk_iUnion_prod_iUnion_Icc_eq_prod [T2Space F] (o : Manifold.Orientation I F) (R : Type*)
    [CommRing R] (A : Rˣ) {n : ℕ} {γ : Fin n → ℝ → F} (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (hγp : ∀ i, Function.Periodic (γ i) 1) (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0)
    (hinj : ∀ i j t t', γ i t = γ j t' → i = j ∧ ∃ k : ℤ, t' = t + k)
    (hint : ∀ i t, I.IsInteriorPoint (γ i t))
    {K : Fin n → FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {a₀ b₀ : Fin n → ℝ}
    (h₀ : ∀ i, a₀ i < b₀ i) (hK : ∀ i, (K i : Set (F × ℝ)) = range (γ i) ×ˢ Icc (a₀ i) (b₀ i))
    (k : Fin n → ℕ) (a b : Fin n → ℕ → ℝ) (hab : ∀ i, ∀ j < k i, a i j < b i j)
    (hord : ∀ i, ∀ j' < k i, ∀ j < j', b i j < a i j')
    (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hL : (L : Set (F × ℝ)) =
      ⋃ i, range (γ i) ×ˢ ⋃ j ∈ Finset.range (k i), Icc (a i j) (b i j)) :
    SkeinModule.mk (thickenedOrientation o) R A L =
      (List.ofFn fun i => SkeinModule.mk (thickenedOrientation o) R A (K i) ^ k i).prod := by
  induction n generalizing L with
  | zero =>
    have h : L = ∅ := FramedLink.ext (by rw [hL]; simp)
    rw [h, List.ofFn_zero, List.prod_nil, SkeinAlgebra.one_def]
  | succ n ih =>
    have hinj' : ∀ i j : Fin n, ∀ t t', γ i.succ t = γ j.succ t' →
        i = j ∧ ∃ k : ℤ, t' = t + k := fun i j t t' h =>
      ⟨Fin.succ_injective n (hinj _ _ t t' h).1, (hinj _ _ t t' h).2⟩
    obtain ⟨L₀, hL₀⟩ := exists_framedLink_prod_iUnion_Icc (hγ 0) (hγp 0) (himm 0)
      (fun t t' h => (hinj 0 0 t t' h).2) (hint 0) (k 0) (a 0) (b 0) (hab 0) (hord 0)
    obtain ⟨L', hL'⟩ := exists_framedLink_iUnion_prod_iUnion_Icc (γ := fun i => γ i.succ)
      (fun i => hγ i.succ) (fun i => hγp i.succ) (fun i => himm i.succ) hinj'
      (fun i => hint i.succ) (fun i => k i.succ) (fun i => a i.succ) (fun i => b i.succ)
      (fun i => hab i.succ) (fun i => hord i.succ)
    rw [List.ofFn_succ, List.prod_cons,
      ← ih (γ := fun i => γ i.succ) (fun i => hγ i.succ) (fun i => hγp i.succ)
        (fun i => himm i.succ) hinj' (fun i => hint i.succ) (K := fun i => K i.succ)
        (a₀ := fun i => a₀ i.succ) (b₀ := fun i => b₀ i.succ) (fun i => h₀ i.succ)
        (fun i => hK i.succ) (fun i => k i.succ) (fun i => a i.succ) (fun i => b i.succ)
        (fun i => hab i.succ) (fun i => hord i.succ) L' hL',
      ← mk_prod_iUnion_Icc_eq_pow o R A (hγ 0) (hγp 0) (himm 0)
        (fun t t' h => (hinj 0 0 t t' h).2) (hint 0) (h₀ 0) (hK 0) (k 0) (a 0) (b 0) (hab 0)
        (hord 0) L₀ hL₀,
      SkeinAlgebra.mk_mul_mk]
    refine (SkeinModule.mk_eq_of_isotopic (thickenedOrientation o) R A
      (FramedLink.bandIsotopic_stack_union ?_ (FramedLink.coe_stack _ _) ?_).isotopic).symm
    · rw [hL₀, hL', Set.disjoint_left]
      rintro x ⟨⟨x', y⟩, hp, rfl⟩ ⟨⟨x'', y'⟩, hq, hx⟩
      simp only [mem_iUnion, mem_prod, mem_range] at hp hq
      obtain ⟨⟨s, rfl⟩, -⟩ := hp
      obtain ⟨i, ⟨s', hs'⟩, -⟩ := hq
      exact Fin.succ_ne_zero i (hinj _ _ s' s (hs'.trans hx)).1
    · rw [hL, hL₀, hL']
      ext p
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hp⟩
        induction i using Fin.cases with
        | zero => exact Or.inl hp
        | succ i => exact Or.inr ⟨i, hp⟩
      · rintro (hp | ⟨i, hp⟩)
        · exact ⟨0, hp⟩
        · exact ⟨i.succ, hp⟩

end Skein
