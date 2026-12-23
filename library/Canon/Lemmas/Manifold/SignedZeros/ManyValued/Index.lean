/-
The sum over the zeros of a path of many-valued maps.
-/
import Canon.Lemmas.Manifold.SignedZeros.ManyValued.Number

/-!
# The index of a path of many-valued maps

Let the zeros of a path of `N`-valued maps have values, which are constant near each zero and vanish
off a compact set.  The sum of the values, counted with signs, is additive, and does not change with
the time.

## Main definitions

* `SignedZeros.manyZeros`: the zeros of a path of many-valued maps.
* `SignedZeros.IsSteadyAt`: functions that are constant near the zeros.

## Main result

* `SignedZeros.IsOrientedAtlas.exists_manyIndex`: the sum of the values of such a function.
-/

open Filter Function Set
open scoped Topology

noncomputable section

namespace SignedZeros

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
  {κ : X → OpenPartialHomeomorph X E} {F : ℝ → X → Fin N → E} {Ω C : Set (ℝ × X)}

omit [NormedSpace ℝ E] in
/-- Where a many-valued map has no zero it has none nearby. -/
theorem IsManyContinuousAt.eventually_ne_zero {F : X → Fin N → E} {x : X}
    (hF : IsManyContinuousAt F x) (h : ∀ k, F x k ≠ 0) : ∀ᶠ y in 𝓝 x, ∀ k, F y k ≠ 0 := by
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k, r < ‖F x k‖ := eventually_all.2 fun k =>
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (norm_pos_iff.2 (h k)))
  obtain ⟨r, hr, hr'⟩ := (h1.and self_mem_nhdsWithin).exists
  filter_upwards [hF r hr'] with y ⟨π, hπ⟩ k hk
  have h2 := hπ (π.symm k)
  rw [π.apply_symm_apply, hk, zero_sub, norm_neg] at h2
  exact (hr _).not_gt h2

variable (F Ω) in
/-- The zeros over `[0, 1]` of the path `F` of `N`-valued maps on the set `Ω`. -/
def manyZeros : Set (ℝ × X) :=
  {q ∈ Ω | q.1 ∈ Icc (0 : ℝ) 1 ∧ ∃ k, F q.1 q.2 k = 0}

variable (F Ω C) in
/-- Near the zeros of `F` at the time `t` the function `f` is constant, and it is zero at those that
are not in `C`. -/
def IsSteadyAt (t : ℝ) (f : ℝ × X → ℚ) : Prop :=
  ∀ x, (t, x) ∈ manyZeros F Ω → (∀ᶠ q in 𝓝[manyZeros F Ω] (t, x), f q = f (t, x)) ∧
    (f (t, x) ≠ 0 → (t, x) ∈ C)

variable (κ F Ω) in
/-- The number of zeros at the time `t` at which `f` has the value `c`. -/
def levelNumber (f : ℝ × X → ℚ) (t : ℝ) (c : ℚ) : ℤ :=
  Classical.epsilon (HasManyNumber κ
    (interior {x | (t, x) ∈ Ω ∧ ((t, x) ∈ manyZeros F Ω → f (t, x) = c)}) (F t))

namespace IsOrientedAtlas

variable [FiniteDimensional ℝ E] [T2Space X] (hκ : IsOrientedAtlas κ) (hΩ : IsOpen Ω)
  (hF : ∀ q ∈ Ω, IsManyContinuousAt (fun q : ℝ × X => F q.1 q.2) q) (hC : IsCompact C) (hCΩ : C ⊆ Ω)

include hκ hF in
/-- The sum of the values of `f`, if they are `c i` on open sets `V i` with `n i` zeros, and zero
elsewhere. -/
private theorem finsum_levelNumber {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {f : ℝ × X → ℚ} {ι : Type*}
    [Fintype ι] {V : ι → Set X} {n : ι → ℤ} {c : ι → ℚ} (hV : ∀ i, IsOpen (V i))
    (hVΩ : ∀ i, ∀ x ∈ V i, (t, x) ∈ Ω) (hd : Pairwise (Disjoint on V))
    (hn : ∀ i, HasManyNumber κ (V i) (F t) (n i))
    (hc : ∀ i, ∀ x ∈ V i, (t, x) ∈ manyZeros F Ω → f (t, x) = c i)
    (h0 : ∀ x, (t, x) ∈ manyZeros F Ω → f (t, x) ≠ 0 → ∃ i, x ∈ V i) :
    ∑ᶠ e, levelNumber κ F Ω f t e * e = ∑ i, n i * c i := by
  classical
  have hF' {x} (hx : (t, x) ∈ Ω) : IsManyContinuousAt (F t) x := fun ε hε =>
    ((Continuous.prodMk_right t).tendsto x).eventually (hF (t, x) hx ε hε)
  have key (e : ℚ) (he : e ≠ 0) : levelNumber κ F Ω f t e = ∑ i with c i = e, n i := by
    have h1 := hκ.hasManyNumber_iUnion (V := fun i : {i // c i = e} => V i) (n := fun i => n i)
      (fun i x hx => hF' (hVΩ i x hx)) (fun i j hij => hd fun h => hij (Subtype.ext h))
      fun i => hn i
    have h2 := h1.mono (V' := interior {x | (t, x) ∈ Ω ∧ ((t, x) ∈ manyZeros F Ω → f (t, x) = e)})
      (iUnion_subset fun i => interior_maximal (fun x hx => ⟨hVΩ i x hx, fun hx' =>
        (hc i x hx hx').trans i.2⟩) (hV i)) fun x hx k hk => by
      have hx' := interior_subset hx
      have hz : (t, x) ∈ manyZeros F Ω := ⟨hx'.1, ht, k, hk⟩
      obtain ⟨i, hi⟩ := h0 x hz (by rwa [hx'.2 hz])
      exact mem_iUnion.2 ⟨⟨i, (hc i x hi hz).symm.trans (hx'.2 hz)⟩, hi⟩
    rw [levelNumber, hκ.hasManyNumber_unique (fun x hx => hF' (interior_subset hx).1)
      (Classical.epsilon_spec ⟨_, h2⟩) h2, ← Finset.sum_subtype_eq_sum_filter]
    simp
  have h3 (e : ℚ) : levelNumber κ F Ω f t e * e = ∑ i with c i = e, n i * c i := by
    obtain rfl | he := eq_or_ne e 0
    · rw [mul_zero]
      exact (Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.1 hi).2, mul_zero]).symm
    · rw [key e he, Int.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  rw [finsum_congr h3, finsum_eq_sum_of_support_subset (s := Finset.univ.image c) _
    fun e he => ?_]
  · exact Finset.sum_fiberwise_of_maps_to
      (fun i _ => Finset.mem_image_of_mem c (Finset.mem_univ i)) _
  · obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    exact Finset.mem_coe.2
      ((Finset.mem_filter.1 hi).2 ▸ Finset.mem_image_of_mem c (Finset.mem_univ i))

include hκ hΩ hF hC hCΩ

/-- Let `φ` be constant near the zeros at the times in `I`, and equal to `b₀` off a compact set.
The other values of `φ` are taken on disjoint open sets, in which the number of zeros is constant
for times near `t`. -/
private theorem exists_pieces {β : Type*}
    {φ : ℝ × X → β} {b₀ : β} {I : Set ℝ} (hI : IsClosed I) (hI' : I ⊆ Icc 0 1)
    (hφ : ∀ q ∈ manyZeros F Ω, q.1 ∈ I →
      (∀ᶠ q' in 𝓝[manyZeros F Ω] q, φ q' = φ q) ∧ (φ q ≠ b₀ → q ∈ C)) {t : ℝ} (ht : t ∈ I) :
    ∃ (A : Finset β) (n : A → ℤ) (W : A → Set (ℝ × X)), (∀ b, IsOpen (W b)) ∧ (∀ b, W b ⊆ Ω) ∧
      Pairwise (Disjoint on W) ∧ (∀ b, ∀ q ∈ W b, q ∈ manyZeros F Ω → φ q = b) ∧
      (∀ q ∈ manyZeros F Ω, q.1 ∈ I → φ q ≠ b₀ → ∃ b, q ∈ W b) ∧
      ∀ᶠ s in 𝓝[I] t, ∀ b, HasManyNumber κ {x | (s, x) ∈ W b} (F s) (n b) := by
  let D (B : Set β) : Set (ℝ × X) := {q ∈ manyZeros F Ω | q.1 ∈ I ∧ φ q ∈ B}
  have hD (B : Set β) (hB : b₀ ∉ B) : IsCompact (D B) := by
    have h1 : D B = C ∩ closure (D B) := by
      refine Subset.antisymm (fun q hq => ⟨(hφ q hq.1 hq.2.1).2 fun h => hB (h ▸ hq.2.2),
        subset_closure hq⟩) fun q ⟨hqC, hq⟩ => ?_
      have h2 := mem_closure_iff_frequently.1 hq
      have hqI : q.1 ∈ I := by
        by_contra h
        obtain ⟨q', h3, h4⟩ := (h2.and_eventually (continuous_fst.continuousAt.eventually
          (hI.isOpen_compl.mem_nhds h))).exists
        exact h4 h3.2.1
      have hqZ : q ∈ manyZeros F Ω := by
        refine ⟨hCΩ hqC, hI' hqI, ?_⟩
        by_contra! h
        obtain ⟨q', h3, h4⟩ := (h2.and_eventually ((hF q (hCΩ hqC)).eventually_ne_zero h)).exists
        obtain ⟨k, hk⟩ := h3.1.2.2
        exact h4 k hk
      obtain ⟨q', h3, h4⟩ := (h2.and_eventually
        (eventually_nhdsWithin_iff.1 (hφ q hqZ hqI).1)).exists
      exact ⟨hqZ, hqI, h4 h3.1 ▸ h3.2.2⟩
    rw [h1]
    exact hC.inter_right isClosed_closure
  have hfin : (φ '' D {b₀}ᶜ).Finite := by
    refine (hD {b₀}ᶜ (by simp)).induction_on (p := fun s => (φ '' s).Finite) (by simp)
      (fun s s' hs hs' => hs'.subset (image_mono hs)) (fun s s' hs hs' => by
        rw [image_union]
        exact hs.union hs') fun q hq => ?_
    refine ⟨{q' | φ q' = φ q}, nhdsWithin_mono q (fun q' hq' => hq'.1) (hφ q hq.1 hq.2.1).1,
      (finite_singleton (φ q)).subset ?_⟩
    rintro _ ⟨q', hq', rfl⟩
    exact hq'
  let A := hfin.toFinset
  have hA (b : A) : (b : β) ≠ b₀ := by
    obtain ⟨q, hq, hb⟩ := hfin.mem_toFinset.1 b.2
    exact hb ▸ hq.2.2
  have hDb (b : A) := hD {(b : β)} fun h => hA b (mem_singleton_iff.1 h).symm
  have hdisj : Pairwise (Disjoint on fun b : A => 𝓝ˢ (D {(b : β)})) := fun b b' hb =>
    (SeparatedNhds.of_isCompact_isCompact (hDb b) (hDb b') (disjoint_left.2 fun q hq hq' =>
      hb (Subtype.ext (hq.2.2.symm.trans hq'.2.2)))).disjoint_nhdsSet
  obtain ⟨s, hs, hs'⟩ := hdisj.exists_mem_filter_of_disjoint
  let U (b : A) : Set (ℝ × X) := {q | q ∈ Ω ∧ (q ∈ manyZeros F Ω → φ q = b)}
  have hU (b : A) : U b ∈ 𝓝ˢ (D {(b : β)}) := eventually_nhdsSet_iff_forall.2 fun q hq => by
    filter_upwards [hΩ.mem_nhds hq.1.1, eventually_nhdsWithin_iff.1 (hφ q hq.1 hq.2.1).1]
      with q' h h' using ⟨h, fun hz => (h' hz).trans hq.2.2⟩
  let W (b : A) : Set (ℝ × X) := interior (s b ∩ U b)
  have hDW (b : A) : D {(b : β)} ⊆ W b :=
    subset_interior_iff_mem_nhdsSet.2 (inter_mem (hs b) (hU b))
  have hWU (b : A) : W b ⊆ U b := interior_subset.trans inter_subset_right
  have hnum (b : A) : ∃ n, ∀ᶠ s in 𝓝[I] t, HasManyNumber κ {x | (s, x) ∈ W b} (F s) n := by
    refine hκ.exists_eventually_hasManyNumber isOpen_interior (fun q hq => hF q (hWU b hq).1) ht ?_
    convert hDb b using 1
    ext q
    exact ⟨fun ⟨hq, hqI, hk⟩ => ⟨⟨(hWU b hq).1, hI' hqI, hk⟩, hqI,
      (hWU b hq).2 ⟨(hWU b hq).1, hI' hqI, hk⟩⟩, fun hq => ⟨hDW b hq, hq.2.1, hq.1.2.2⟩⟩
  choose n hn using hnum
  exact ⟨A, n, W, fun b => isOpen_interior, fun b q hq => (hWU b hq).1, fun b b' hb =>
    (hs' hb).mono (interior_subset.trans inter_subset_left)
      (interior_subset.trans inter_subset_left), fun b q hq => (hWU b hq).2, fun q hq hqI hq0 =>
    ⟨⟨φ q, hfin.mem_toFinset.2 ⟨q, ⟨hq, hqI, hq0⟩, rfl⟩⟩, hDW _ ⟨hq, hqI, rfl⟩⟩,
    eventually_all.2 hn⟩

/-- **The index** of a path of many-valued maps: the sum of the values of `f` at the zeros, counted
with signs. -/
theorem exists_manyIndex : ∃ I : (ℝ × X → ℚ) → ℝ → ℚ,
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ f g, IsSteadyAt F Ω C t f → IsSteadyAt F Ω C t g →
        I (f + g) t = I f t + I g t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ f, (∀ᶠ s in 𝓝[Icc 0 1] t, IsSteadyAt F Ω C s f) →
        ∀ᶠ s in 𝓝[Icc 0 1] t, I f s = I f t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ f, IsSteadyAt F Ω C t f → ∀ {ι : Type} [Fintype ι] (U : ι → Set X)
        (c : ι → ℚ) (n : ι → ℤ), (∀ i, IsOpen (U i)) → (∀ i, ∀ x ∈ U i, (t, x) ∈ Ω) →
        Pairwise (Disjoint on U) → (∀ i, HasManyNumber κ (U i) (F t) (n i)) →
        (∀ i, ∀ x ∈ U i, (t, x) ∈ manyZeros F Ω → f (t, x) = c i) →
        (∀ x, (t, x) ∈ manyZeros F Ω → f (t, x) ≠ 0 → ∃ i, x ∈ U i) → I f t = ∑ i, n i * c i := by
  have ho {W : Set (ℝ × X)} (hW : IsOpen W) (t : ℝ) : IsOpen {x | (t, x) ∈ W} :=
    hW.preimage (Continuous.prodMk_right t)
  refine ⟨fun f t => ∑ᶠ c, levelNumber κ F Ω f t c * c, fun t ht f g hf hg => ?_,
    fun t ht f hf => ?_, fun t ht f _ _ _ U c n => hκ.finsum_levelNumber hF ht⟩
  · obtain ⟨A, n, W, hW, hWΩ, hd, hc, h0, hn⟩ := hκ.exists_pieces hΩ hF hC hCΩ
      (φ := fun q => (f q, g q)) (b₀ := 0) (isClosed_singleton (x := t)) (by simpa using ht) (by
        rintro ⟨s, x⟩ hx (rfl : s = t)
        refine ⟨((hf x hx).1.and (hg x hx).1).mono fun q hq => Prod.ext hq.1 hq.2, fun h => ?_⟩
        by_cases h1 : f (s, x) = 0
        · exact (hg x hx).2 fun h2 => h (Prod.ext h1 h2)
        · exact (hf x hx).2 h1) rfl
    have hn' := hn.self_of_nhdsWithin rfl
    have hsum (p : ℝ × X → ℚ) (c : ℚ × ℚ → ℚ) (hp : ∀ q, p q = c (f q, g q)) (hc0 : c 0 = 0) :
        ∑ᶠ e, levelNumber κ F Ω p t e * e = ∑ b, n b * c b :=
      hκ.finsum_levelNumber hF ht (fun b => ho (hW b) t) (fun b x hx => hWΩ b hx)
        (fun b b' hb => disjoint_left.2 fun x hx => disjoint_left.1 (hd hb) hx) hn'
        (fun b x hx hz => (hp _).trans (congrArg c (hc b _ hx hz)))
        fun x hx hpx => h0 _ hx rfl fun h => hpx ((hp _).trans ((congrArg c h).trans hc0))
    refine (hsum (f + g) (fun b => b.1 + b.2) (fun _ => rfl) (add_zero 0)).trans
      (.trans ?_ (congrArg₂ (· + ·) (hsum f Prod.fst (fun _ => rfl) rfl)
        (hsum g Prod.snd (fun _ => rfl) rfl)).symm)
    simp only [mul_add, Finset.sum_add_distrib]
  · obtain ⟨N, hN, hNf⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hf
    obtain ⟨N', hN', hNc, hNN⟩ := exists_mem_nhds_isClosed_subset hN
    have hI : 𝓝[N' ∩ Icc 0 1] t = 𝓝[Icc 0 1] t :=
      nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hN')
    obtain ⟨A, n, W, hW, hWΩ, hd, hc, h0, hn⟩ := hκ.exists_pieces hΩ hF hC hCΩ (φ := f) (b₀ := 0)
      (hNc.inter isClosed_Icc) inter_subset_right (fun q hq hqI => hNf ⟨hNN hqI.1, hqI.2⟩ q.2 hq)
      ⟨mem_of_mem_nhds hN', ht⟩
    have hsum : ∀ᶠ s in 𝓝[Icc 0 1] t, ∑ᶠ e, levelNumber κ F Ω f s e * e = ∑ b, n b * (b : ℚ) := by
      rw [← hI]
      filter_upwards [hn, self_mem_nhdsWithin] with s hs hsI
      exact hκ.finsum_levelNumber hF hsI.2 (fun b => ho (hW b) s) (fun b x hx => hWΩ b hx)
        (fun b b' hb => disjoint_left.2 fun x hx => disjoint_left.1 (hd hb) hx) hs
        (fun b x hx hz => hc b _ hx hz) fun x hx hpx => h0 _ hx hsI hpx
    exact hsum.mono fun s hs => hs.trans (hsum.self_of_nhdsWithin ht).symm

end IsOrientedAtlas

end SignedZeros
