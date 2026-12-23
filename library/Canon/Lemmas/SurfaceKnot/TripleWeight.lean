/-
The weights of the triple points near those over one point, at nearby times.
-/
import Canon.Lemmas.SurfaceKnot.ColourNear
import Canon.Lemmas.SurfaceKnot.Isolated
import Canon.Lemmas.SurfaceKnot.Quadruple
import Canon.Algebra.Quandle.Cocycle
import Canon.Lemmas.Quandle.QuadruplePoint
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Weights near the triple points over one point

Three sheets through a point, or four, give at nearby regular times triple points whose weights
multiply to one value: for three sheets the colours are constant and the signs add up to a
constant, for four this is the identity of a `3`-cocycle.

## Main results

* `SurfaceKnot.Family.IsGenericAt.fibre_cases`: three or four sheets through a triple point.
* `SurfaceKnot.Family.IsGenericAt.exists_fibreValue`: the product of the weights.
-/

noncomputable section

open scoped RealInnerProductSpace
open Set Filter Topology Quandles

namespace SurfaceKnot

/-- A power with a sum as exponent is the product of the powers. -/
theorem zpow_sum {G ι : Type*} [CommGroup G] (w : G) (s : Finset ι) (f : ι → ℤ) :
    w ^ (∑ i ∈ s, f i) = ∏ i ∈ s, w ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]

/-- The flips by one sheet of a list. -/
theorem flipProduct_single {ι X : Type*} [Quandle X] [DecidableEq ι] {l : List ι} (hl : l.Nodup)
    (k : ι) (b : Bool) (c : ι → X) (x : X) :
    Quandle.flipProduct l (fun j => if j = k then b else false) c x =
      if b ∧ k ∈ l then c k ◃ x else x := by
  induction l with
  | nil => simp [Quandle.flipProduct]
  | cons i l ih =>
    obtain ⟨hil, hl'⟩ := List.nodup_cons.1 hl
    rcases eq_or_ne i k with rfl | hne
    · rw [Quandle.flipProduct, Quandle.flipProduct_eq_one fun j hj =>
        if_neg fun h : j = i => hil (h ▸ hj)]
      cases b <;> simp
    · rw [Quandle.flipProduct, if_neg hne, if_neg (by simp), mul_one, ih hl']
      simp [hne.symm]

/-- Strictly increasing maps of `Fin 3` to `Fin 4` omit one value. -/
theorem exists_eq_succAbove {ι : Fin 3 → Fin 4} (hι : StrictMono ι) : ∃ k, ι = Fin.succAbove k := by
  obtain ⟨k, hk⟩ : ∃ k, ∀ i, ι i ≠ k := by
    by_contra! h
    have := Fintype.card_le_of_surjective ι h
    simp at this
  refine ⟨k, (hι.range_inj (Fin.strictMono_succAbove k)).1 ?_⟩
  rw [Fin.range_succAbove]
  refine Set.eq_of_subset_of_ncard_le (fun x ⟨i, hi⟩ => hi ▸ hk i) ?_
  rw [Set.ncard_range_of_injective hι.injective, Set.ncard_compl, Set.ncard_singleton]
  simp

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} {e : Family A} {t : ℝ}

/-- The three or four sheets through a triple point, by height. -/
theorem IsGenericAt.fibre_cases (h : e.IsGenericAt t) {s : Fin 3 → M} (hs : s ∈ e.triples t) :
    (∀ d, e.shadow t d = e.shadow t (s 0) → d ∈ range s) ∨
      ∃ q : Fin 4 → M, e.IsMultiple t q ∧ StrictMono (fun i => e.level t (q i)) ∧
        (∀ d, e.shadow t d = e.shadow t (q 0) → d ∈ range q) ∧
        e.shadow t (q 0) = e.shadow t (s 0) := by
  refine or_iff_not_imp_left.2 fun hne => ?_
  push Not at hne
  obtain ⟨d₀, hd₀, hd₀r⟩ := hne
  set q₀ : Fin 4 → M := Fin.snoc s d₀ with hq₀
  have hinj : Function.Injective q₀ := Fin.snoc_injective_iff.2 ⟨hs.1.1, hd₀r⟩
  have hall : ∀ i, e.shadow t (q₀ i) = e.shadow t (s 0) := fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [hq₀, Fin.snoc_last]; exact hd₀
    · rw [hq₀, Fin.snoc_castSucc]; exact hs.1.2 i 0
  set π := Tuple.sort fun i => e.level t (q₀ i)
  have hm : Monotone fun i => e.level t (q₀ (π i)) :=
    Tuple.monotone_sort fun i => e.level t (q₀ i)
  refine ⟨q₀ ∘ π, ⟨hinj.comp π.injective, fun i j => (hall _).trans (hall _).symm⟩,
    hm.strictMono_of_injective fun i j hij => π.injective (hinj ?_), fun d hd => ?_, hall _⟩
  · exact e.eq_of_shadow_level ((hall _).trans (hall _).symm) hij
  · by_contra hdr
    rw [Set.range_comp, π.surjective.range_eq, Set.image_univ] at hdr
    refine h.no_quintuple (Fin.snoc q₀ d) ⟨Fin.snoc_injective_iff.2 ⟨hinj, hdr⟩, fun i j => ?_⟩
    have hall' : ∀ i, e.shadow t ((Fin.snoc q₀ d : Fin 5 → M) i) = e.shadow t (s 0) := fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; exact hd.trans (hall _)
      · rw [Fin.snoc_castSucc]; exact hall i
    rw [hall', hall']

/-- The triple points over the point of finitely many sheets are those made of them. -/
theorem exists_comp_eq_of_mem_triples {n : ℕ} {q : Fin n → M}
    (hmono : StrictMono fun i => e.level t (q i)) {p : Fin 3 → M} (hp : p ∈ e.triples t)
    (hr : ∀ i, p i ∈ range q) : ∃ ι : Fin 3 → Fin n, StrictMono ι ∧ p = q ∘ ι := by
  choose ι hι using hr
  refine ⟨ι, Fin.strictMono_iff_lt_succ.2 fun i => hmono.lt_iff_lt.1 ?_,
    funext fun i => (hι i).symm⟩
  fin_cases i <;> simp [hι, hp.2.1, hp.2.2]

/-- Sheets that are strictly increasing in height give triple points. -/
theorem comp_mem_triples {n : ℕ} {q : Fin n → M} (hq : e.IsMultiple t q)
    (hmono : StrictMono fun i => e.level t (q i)) {ι : Fin 3 → Fin n} (hι : StrictMono ι) :
    q ∘ ι ∈ e.triples t :=
  ⟨⟨hq.1.comp hι.injective, fun i j => hq.2 _ _⟩, hmono (hι (by decide)), hmono (hι (by decide))⟩

variable [CompactSpace M] [T2Space M] {R : ℝ} {X : Type*} [Quandle X] [Nonempty X]
  (H : e.Ambient) {J : Set ℝ} (hJ : Convex ℝ J) (hbelow : e.IsBelow J R) (ht : t ∈ J)

include H hJ hbelow ht

/-- The colour of a point near one of the sheets through a point, if at most one sheet above it is
passed on the positive side. -/
theorem eventually_colour_fibre {n : ℕ} {q : Fin n → M} (hq : e.IsMultiple t q)
    (hmono : StrictMono fun i => e.level t (q i)) (himm : ∀ i, e.IsImmersedAt t (q i)) (m : Fin n)
    (hfull : ∀ d, e.shadow t d = e.shadow t (q m) → d ∈ range q) :
    ∀ᶠ z in 𝓝 (t, q m), ∀ hz : z.1 ∈ J, ∀ (k : Fin n) (b : Bool),
      (∀ j, m < j → decide (0 < (e.sheetData t (himm j)).side (z.1, e.shadow z.1 z.2)) =
        if j = k then b else false) →
      ∀ K : e.Colouring t R X, (H.moveColouring hJ hbelow ht hz K).colour z.2 =
        if b ∧ m < k then K.colour (q k) ◃ K.colour (q m) else K.colour (q m) := by
  classical
  set l₀ := (List.finRange n).filter fun j => decide (m < j) with hl₀
  have hmem : ∀ d, d ∈ l₀.map q ↔ d ∈ e.above t (q m) := fun d => by
    simp only [hl₀, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hq.2 j m, hmono hj⟩
    · intro hd
      obtain ⟨j, rfl⟩ := hfull d hd.1
      exact ⟨j, hmono.lt_iff_lt.1 hd.2, rfl⟩
  have hsort : (l₀.map q).Pairwise fun d d' => e.level t d < e.level t d' := by
    rw [List.pairwise_map]
    exact ((List.pairwise_lt_finRange n).filter _).imp fun h => hmono h
  have himm' : ∀ d ∈ l₀.map q, e.IsImmersedAt t d := fun d hd => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hd
    exact himm j
  filter_upwards [H.eventually_hasColour (X := X) hJ hbelow ht (himm m) (l₀.map q) hsort hmem
    himm'] with z hz hzJ k b hbits K
  refine Colouring.colour_eq ?_
  convert hz hzJ (fun d => decide (d = q k) && b) (fun d hd => ?_) K using 1
  · rw [Quandle.flipProduct_map, Quandle.flipProduct_congr (s := _ ∘ q)
      (s' := fun j => if j = k then b else false) (c := K.colour ∘ q) (c' := K.colour ∘ q)
      fun j _ => ⟨?_, fun _ => rfl⟩, flipProduct_single ((List.nodup_finRange n).filter _)]
    · simp
    · by_cases hjk : j = k
      · simp [hjk]
      · simp [hjk, hq.1.ne hjk]
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hd
    have hmj : m < j := by simpa [hl₀] using hj
    rw [hbits j hmj]
    by_cases hjk : j = k
    · simp [hjk]
    · simp [hjk, hq.1.ne hjk]

omit H hJ hbelow ht

variable {G : Type*} [CommGroup G] {θ : X → X → X → G}

/-- Near an isolated triple point the weights multiply to a power of the common value of the
cocycle. -/
theorem IsGenericAt.exists_prod_weight (hgen : e.IsGenericAt t) {s : Fin 3 → M}
    (hs : s ∈ e.triples t) :
    ∃ U ∈ 𝓝 s, ∃ N : ℤ,
      (det₃ (e.normal t (s 2)) (e.normal t (s 1)) (e.normal t (s 0)) ≠ 0 →
        N = e.tripleSign t s) ∧
      ∀ V ∈ 𝓝 s, V ⊆ U → ∀ᶠ τ in 𝓝 t, e.IsRegularAt τ → ∀ (L : e.Colouring τ R X) (w : G),
        (∀ p ∈ e.triples τ ∩ V, θ (L.colour (p 0)) (L.colour (p 1)) (L.colour (p 2)) = w) →
          (e.triples τ ∩ V).Finite ∧ ∏ᶠ p ∈ e.triples τ ∩ V, e.tripleWeight θ L p = w ^ N := by
  have hmult : e.IsMultiple t (s ∘ ![1, 0, 2]) :=
    ⟨hs.1.1.comp (by decide), fun i j => hs.1.2 _ _⟩
  obtain ⟨U, hU, N, hN, hcount⟩ := exists_signedCount hs
    (fun i => hgen.isImmersedAt (n := 0) hs.1 i) (by simpa using hgen.pairwise _ hmult)
    (hgen.eventually_triples_eq hs)
  refine ⟨U, hU, N, hN, fun V hV hVU => ?_⟩
  filter_upwards [hcount V hV hVU] with τ hτ hreg L w hw
  obtain ⟨hfin, hsum⟩ := hτ fun p hp => by
    simpa using hreg.triple (p ∘ ![2, 1, 0]) ⟨hp.1.1.1.comp (by decide), fun i j => hp.1.1.2 _ _⟩
  refine ⟨hfin, ?_⟩
  rw [← hsum, finprod_mem_eq_finite_toFinset_prod _ hfin,
    finsum_mem_eq_finite_toFinset_sum _ hfin, zpow_sum]
  exact Finset.prod_congr rfl fun p hp => by
    rw [tripleWeight, hw p (hfin.mem_toFinset.1 hp)]

include H hJ hbelow ht

/-- **The weights near the triple points over one point** multiply to one value at all nearby
regular times. -/
theorem IsGenericAt.exists_fibreValue (hgen : e.IsGenericAt t) (hθ : Quandle.IsThreeCocycle θ)
    {s₀ : Fin 3 → M} (hs₀ : s₀ ∈ e.triples t) :
    ∃ S : Finset (Fin 3 → M),
      (∀ s, s ∈ S ↔ s ∈ e.triples t ∧ e.shadow t (s 0) = e.shadow t (s₀ 0)) ∧
      ∃ U : (Fin 3 → M) → Set (Fin 3 → M), (∀ s ∈ S, U s ∈ 𝓝 s) ∧
        ∀ V : (Fin 3 → M) → Set (Fin 3 → M), (∀ s ∈ S, V s ∈ 𝓝 s ∧ V s ⊆ U s) →
          ∃ c : e.Colouring t R X → G, ∀ᶠ τ in 𝓝 t, ∀ hτ : τ ∈ J, e.IsRegularAt τ →
            ∀ K : e.Colouring t R X, (∀ s ∈ S, (e.triples τ ∩ V s).Finite) ∧
              ∏ s ∈ S, ∏ᶠ p ∈ e.triples τ ∩ V s,
                e.tripleWeight θ (H.moveColouring hJ hbelow ht hτ K) p = c K := by
  classical
  rcases hgen.fibre_cases hs₀ with hfull | ⟨q, hq, hmono, hfull, hq0⟩
  · -- three sheets
    have hmono : StrictMono fun i => e.level t (s₀ i) := Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i
      exacts [hs₀.2.1, hs₀.2.2]
    have himm := fun i => hgen.isImmersedAt (n := 0) hs₀.1 i
    obtain ⟨U, hU, N, -, hprod⟩ := hgen.exists_prod_weight (R := R) (θ := θ) hs₀
    have hgood : ∀ᶠ z : ℝ × (Fin 3 → M) in 𝓝 (t, s₀), ∀ hz : z.1 ∈ J, z.2 ∈ e.triples z.1 →
        ∀ K : e.Colouring t R X, ∀ m,
          (H.moveColouring hJ hbelow ht hz K).colour (z.2 m) = K.colour (s₀ m) := by
      have hc := fun m => eventually_colour_fibre (X := X) H hJ hbelow ht hs₀.1 hmono himm m
        fun d hd => hfull d (hd.trans (hs₀.1.2 m 0))
      have hzero : ∀ j, ∀ᶠ z : ℝ × (Fin 3 → M) in 𝓝 (t, s₀),
          (e.sheetData t (himm j)).side (z.1, e.shadow z.1 (z.2 j)) = 0 := fun j =>
        (((continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)).tendsto
          (t, s₀)).eventually (e.sheetData t (himm j)).eventually_point).mono fun z hz => hz.2.1
      have hcol : ∀ m, ∀ᶠ z : ℝ × (Fin 3 → M) in 𝓝 (t, s₀), _ := fun m =>
        ((continuous_fst.prodMk ((continuous_apply m).comp continuous_snd)).tendsto
          (t, s₀)).eventually (hc m)
      filter_upwards [eventually_all.2 hzero, eventually_all.2 hcol] with z hz0 hzc hz hm K m
      refine (hzc m hz m false (fun j _ => ?_) K).trans (if_neg fun h => Bool.noConfusion h.1)
      have hside := hz0 j
      rw [hm.1.2 j m] at hside
      simp [hside]
    rw [nhds_prod_eq] at hgood
    obtain ⟨T, hT, W, hW, hTW⟩ := Filter.eventually_prod_iff.1 hgood
    refine ⟨{s₀}, fun s => ?_, fun _ => U ∩ {p | W p}, fun s hs => ?_, fun V hV => ?_⟩
    · rw [Finset.mem_singleton]
      refine ⟨?_, fun ⟨hs, hsx⟩ => ?_⟩
      · rintro rfl; exact ⟨hs₀, rfl⟩
      obtain ⟨ι, hι, rfl⟩ := exists_comp_eq_of_mem_triples hmono hs fun i =>
        hfull _ ((hs.1.2 i 0).trans hsx)
      rw [(hι.range_inj strictMono_id).1 (by
        rw [Set.range_id]; exact (Finite.injective_iff_surjective.1 hι.injective).range_eq)]
      rfl
    · rw [Finset.mem_singleton.1 hs]
      exact inter_mem hU hW
    obtain ⟨hV₀, hVU⟩ := hV s₀ (Finset.mem_singleton_self s₀)
    refine ⟨fun K => θ (K.colour (s₀ 0)) (K.colour (s₀ 1)) (K.colour (s₀ 2)) ^ N, ?_⟩
    filter_upwards [hprod (V s₀) hV₀ (hVU.trans inter_subset_left), hT] with τ hτ hτT hτJ hreg K
    obtain ⟨hfin, hval⟩ := hτ hreg (H.moveColouring hJ hbelow ht hτJ K) _ fun p hp => by
      have h := hTW hτT (hVU hp.2).2 hτJ hp.1 K
      rw [h 0, h 1, h 2]
    refine ⟨fun s hs => ?_, by rw [Finset.prod_singleton]; exact hval⟩
    rwa [Finset.mem_singleton.1 hs]
  · -- four sheets
    have himm := fun i => hgen.isImmersedAt (n := 1) hq i
    obtain ⟨κ, a, hsign, hray⟩ := hgen.exists_raySide hq himm
    have htr : ∀ k : Fin 4, q ∘ k.succAbove ∈ e.triples t := fun k =>
      comp_mem_triples hq hmono (Fin.strictMono_succAbove k)
    choose U hU N hN hprod using fun k => hgen.exists_prod_weight (R := R) (θ := θ) (htr k)
    have hNsign : ∀ k, N k = κ * ((-1) ^ (k : ℕ) * if a k then 1 else -1) := fun k => by
      refine (hN k ?_).trans (hsign k)
      rw [det₃_reverse, neg_ne_zero]
      have hperm : ∀ k : Fin 4, Function.Injective (Fin.snoc k.succAbove k : Fin 4 → Fin 4) := by
        intro k
        refine Fin.snoc_injective_iff.2 ⟨Fin.succAbove_right_injective, ?_⟩
        rintro ⟨i, hi⟩
        exact Fin.succAbove_ne k i hi
      exact hgen.quadruple_triple (q ∘ Fin.snoc k.succAbove k)
        ⟨hq.1.comp (hperm k), fun i j => hq.2 _ _⟩
    have hgood : ∀ k : Fin 4, ∀ᶠ z : ℝ × (Fin 3 → M) in 𝓝 (t, q ∘ k.succAbove),
        ∀ hz : z.1 ∈ J, z.2 ∈ e.triples z.1 → z.1 ≠ t → ∀ K : e.Colouring t R X,
          θ ((H.moveColouring hJ hbelow ht hz K).colour (z.2 0))
            ((H.moveColouring hJ hbelow ht hz K).colour (z.2 1))
            ((H.moveColouring hJ hbelow ht hz K).colour (z.2 2)) =
          Quandle.quadrupleWeight θ (K.colour (q 0)) (K.colour (q 1)) (K.colour (q 2))
            (K.colour (q 3)) k (if t < z.1 then a k else !a k) := by
      intro k
      have hcol : ∀ i, ∀ᶠ z : ℝ × (Fin 3 → M) in 𝓝 (t, q ∘ k.succAbove), _ := fun i =>
        ((continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)).tendsto
          (t, q ∘ k.succAbove)).eventually (eventually_colour_fibre (X := X) H hJ hbelow ht hq hmono
            himm (k.succAbove i) fun d hd => hfull d (hd.trans (hq.2 _ 0)))
      have hzero : ∀ i, ∀ᶠ z : ℝ × (Fin 3 → M) in 𝓝 (t, q ∘ k.succAbove),
          (e.sheetData t (himm (k.succAbove i))).side (z.1, e.shadow z.1 (z.2 i)) = 0 := fun i =>
        (((continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)).tendsto
          (t, q ∘ k.succAbove)).eventually
            (e.sheetData t (himm (k.succAbove i))).eventually_point).mono fun z hz => hz.2.1
      have hsh : Tendsto (fun z : ℝ × (Fin 3 → M) => (z.1, e.shadow z.1 (z.2 0)))
          (𝓝 (t, q ∘ k.succAbove)) (𝓝 (t, e.shadow t (q 0))) :=
        (continuous_fst.prodMk (e.continuous_shadow.comp
          (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)))).tendsto' _ _
          (by simp [hq.2 (k.succAbove 0) 0])
      filter_upwards [eventually_all.2 hcol, eventually_all.2 hzero, hsh.eventually hray]
        with z hzc hz0 hzr hz hm hne K
      set b : Bool := if t < z.1 then a k else !a k
      have hsame : ∀ i, e.shadow z.1 (z.2 i) = e.shadow z.1 (z.2 0) := fun i => hm.1.2 i 0
      have hside : ∀ j, j ≠ k →
          (e.sheetData t (himm j)).side (z.1, e.shadow z.1 (z.2 0)) = 0 := fun j hj => by
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [← hsame i]; exact hz0 i
      have hk := hzr k hside hne
      have hbits : ∀ i j, k.succAbove i < j →
          decide (0 < (e.sheetData t (himm j)).side (z.1, e.shadow z.1 (z.2 i))) =
            if j = k then b else false := fun i j _ => by
        rw [hsame i]
        rcases eq_or_ne j k with rfl | hj
        · rw [if_pos rfl, hk]
        · rw [if_neg hj, hside j hj]; simp
      have e0 := hzc 0 hz k b (hbits 0) K
      have e1 := hzc 1 hz k b (hbits 1) K
      have e2 := hzc 2 hz k b (hbits 2) K
      simp only [Function.comp_apply] at e0 e1 e2
      rw [e0, e1, e2]
      fin_cases k <;> cases b <;>
        simp [Quandle.quadrupleWeight, Shelf.rightAct, Fin.succAbove, Fin.lt_def]
    have hprodW : ∀ k : Fin 4, ∃ T : ℝ → Prop, (∀ᶠ τ in 𝓝 t, T τ) ∧
        ∃ W : (Fin 3 → M) → Prop, (∀ᶠ p in 𝓝 (q ∘ k.succAbove), W p) ∧ _ := fun k =>
      Filter.eventually_prod_iff.1 (nhds_prod_eq (x := t) (y := q ∘ k.succAbove) ▸ hgood k)
    choose T hT W hW hTW using hprodW
    have hinj : Function.Injective fun k : Fin 4 => q ∘ k.succAbove := fun k k' h => by
      refine Fin.succAbove_left_injective (funext fun i => hq.1 ?_)
      exact congr_fun h i
    refine ⟨Finset.univ.image fun k : Fin 4 => q ∘ k.succAbove, fun s => ?_,
      fun s => {p | ∀ k, s = q ∘ k.succAbove → p ∈ U k ∧ W k p}, fun s hs => ?_, fun V hV => ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨htr k, (hq.2 _ 0).trans hq0⟩
      · rintro ⟨hs, hsx⟩
        obtain ⟨ι, hι, rfl⟩ := exists_comp_eq_of_mem_triples hmono hs fun i =>
          hfull _ (((hs.1.2 i 0).trans hsx).trans hq0.symm)
        obtain ⟨k, rfl⟩ := exists_eq_succAbove hι
        exact ⟨k, rfl⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs
      filter_upwards [hU k, hW k] with p h1 h2 k' hk'
      obtain rfl := hinj hk'
      exact ⟨h1, h2⟩
    refine ⟨fun K => (∏ k, Quandle.quadrupleWeight θ (K.colour (q 0)) (K.colour (q 1))
      (K.colour (q 2)) (K.colour (q 3)) k (a k) ^ ((-1 : ℤ) ^ (k : ℕ) * if a k then 1 else -1)) ^ κ,
      ?_⟩
    have hV' : ∀ k : Fin 4, V (q ∘ k.succAbove) ∈ 𝓝 (q ∘ k.succAbove) ∧
        V (q ∘ k.succAbove) ⊆ U k ∧ ∀ p ∈ V (q ∘ k.succAbove), W k p := fun k => by
      obtain ⟨h1, h2⟩ := hV _ (Finset.mem_image_of_mem (fun k : Fin 4 => q ∘ k.succAbove)
        (Finset.mem_univ k))
      exact ⟨h1, fun p hp => (h2 hp k rfl).1, fun p hp => (h2 hp k rfl).2⟩
    filter_upwards [eventually_all.2 fun k => hprod k _ (hV' k).1 (hV' k).2.1, eventually_all.2 hT]
      with τ hτ hτT hτJ hreg K
    have hne : τ ≠ t := fun h => (h ▸ hreg).no_quadruple q hq
    have hval : ∀ k, (e.triples τ ∩ V (q ∘ k.succAbove)).Finite ∧
        ∏ᶠ p ∈ e.triples τ ∩ V (q ∘ k.succAbove),
          e.tripleWeight θ (H.moveColouring hJ hbelow ht hτJ K) p =
          (Quandle.quadrupleWeight θ (K.colour (q 0)) (K.colour (q 1)) (K.colour (q 2))
            (K.colour (q 3)) k (if t < τ then a k else !a k) ^
              ((-1 : ℤ) ^ (k : ℕ) * if a k then 1 else -1)) ^ κ := fun k => by
      obtain ⟨hfin, hv⟩ := hτ k hreg (H.moveColouring hJ hbelow ht hτJ K)
        (Quandle.quadrupleWeight θ (K.colour (q 0)) (K.colour (q 1)) (K.colour (q 2))
          (K.colour (q 3)) k (if t < τ then a k else !a k)) fun p hp =>
        hTW k (hτT k) ((hV' k).2.2 p hp.2) hτJ hp.1 hne K
      refine ⟨hfin, hv.trans ?_⟩
      rw [← zpow_mul, hNsign, mul_comm κ]
    refine ⟨fun s hs => ?_, ?_⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs
      exact (hval k).1
    rw [Finset.prod_image hinj.injOn, Finset.prod_congr rfl fun k _ => (hval k).2,
      Finset.prod_zpow]
    congr 1
    by_cases h : t < τ
    · simp [h]
    · simp only [h, if_false]
      exact (Quandle.quadruplePoint_prod_eq (fun p q r s => by
        simpa [Shelf.rightAct] using hθ.2 p q r s) _ _ _ _ a).symm

end Family

end SurfaceKnot
