import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth bundles over products of intervals are trivial

A fibre bundle with smooth transition maps over a product of intervals, each of which is the line or
the half-open interval from `0` to `1`, is a product.  The fibres need not be compact, and so no
connection is used: two trivialisations over neighbouring boxes are glued after the transition map
has been composed with a smooth map of the base that is the identity near the first box and takes
the second one to the overlap.

What a trivialisation is at a point `x` of the base, an isomorphism of the fibre over `x` with a
fixed one, is left open: an element of a type `E x`.  All that is used of these isomorphisms is that
two at `y` and one at `x` give one at `x`.

## Main definitions

* `BoxBundle.IsTrivialisation`: the laws of a notion of smooth trivialisations.

## Main results

* `BoxBundle.IsTrivialisation.exists_univ`: if there are trivialisations near every point, there is
  one over the whole base.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BoxBundle

/-- A smooth function that is the identity up to `b` and has no value beyond `b'`. -/
def cap (b b' s : ℝ) : ℝ :=
  s + Real.smoothTransition ((s - b) / (b' - b)) * (b - s)

/-- It is smooth. -/
theorem contDiff_cap (b b' : ℝ) : ContDiff ℝ ∞ (cap b b') := by
  unfold cap
  have h1 : ContDiff ℝ ∞ fun s : ℝ => (s - b) / (b' - b) := by fun_prop
  exact contDiff_id.add ((Real.smoothTransition.contDiff.comp h1).mul (by fun_prop))

/-- Up to `b` it is the identity. -/
theorem cap_of_le {b b' s : ℝ} (hb : b < b') (h : s ≤ b) : cap b b' s = s := by
  have h1 : (s - b) / (b' - b) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [cap, Real.smoothTransition.zero_of_nonpos h1]
  ring

/-- Beyond `b` it increases no number, and has values between `b` and `b'`. -/
theorem cap_of_ge {b b' s : ℝ} (hb : b < b') (h : b ≤ s) : cap b b' s ∈ Icc b (min s b') := by
  rw [cap]
  have h0 := Real.smoothTransition.nonneg ((s - b) / (b' - b))
  have h1 := Real.smoothTransition.le_one ((s - b) / (b' - b))
  refine ⟨by nlinarith, le_min (by nlinarith) ?_⟩
  rcases le_total s b' with h' | h'
  · nlinarith
  · rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
    linarith

/-- An exhaustion of an interval `I` by the intervals from `l n` to `u n`: the smooth map `r n`
takes `I` to the `n`-th one and is the identity on the `n`-th of some open sets that cover `I`. -/
structure IsExhaustion (I : Set ℝ) (l u : ℕ → ℝ) (V : ℕ → Set ℝ) (r : ℕ → ℝ → ℝ) : Prop where
  left_mem : ∀ n, l n ∈ I
  right_mem : ∀ n, u n ∈ I
  antitone : ∀ n, l (n + 1) ≤ l n
  monotone : ∀ n, u n ≤ u (n + 1)
  isOpen : ∀ n, IsOpen (V n)
  subset : ∀ n, V n ⊆ V (n + 1)
  exists_mem : ∀ s ∈ I, ∃ n, s ∈ V n
  contDiff : ∀ n, ContDiff ℝ ∞ (r n)
  mapsTo : ∀ n, MapsTo (r n) I (Icc (l n) (u n))
  eq_self : ∀ n, ∀ s ∈ V n, r n s = s

/-- The line has an exhaustion. -/
theorem exists_isExhaustion_univ : ∃ l u V r, IsExhaustion univ l u V r := by
  refine ⟨fun n => -(n + 1), fun n => n + 1, fun n => Ioo (-n) n,
    fun n s => -cap n (n + 1) (-cap n (n + 1) s), fun _ => trivial, fun _ => trivial,
    fun n => by push_cast; linarith, fun n => by push_cast; linarith, fun n => isOpen_Ioo,
    fun n => Ioo_subset_Ioo (by push_cast; linarith) (by push_cast; linarith), fun s _ => ?_,
    fun n => ((contDiff_cap _ _).comp (contDiff_cap _ _).neg).neg, fun n s _ => ?_,
    fun n s hs => ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt |s|
    exact ⟨n, abs_lt.1 hn⟩
  · have hn : (n : ℝ) < n + 1 := by linarith
    have h1 : cap n (n + 1) s ≤ n + 1 := by
      rcases le_total s n with h | h
      · rw [cap_of_le hn h]
        linarith
      · exact (cap_of_ge hn h).2.trans (min_le_right _ _)
    rcases le_total (-cap n (n + 1) s) n with h | h
    · simp only [cap_of_le hn h, neg_neg]
      exact ⟨by linarith, h1⟩
    · have h' := cap_of_ge hn h
      have h'' := h'.2.trans (min_le_right _ _)
      have h3 : (0 : ℝ) ≤ n := n.cast_nonneg
      exact ⟨by linarith, by linarith [h'.1]⟩
  · have hn : (n : ℝ) < n + 1 := by linarith
    simp only [cap_of_le hn hs.2.le, cap_of_le hn (by linarith [hs.1] : -s ≤ (n : ℝ)), neg_neg]

/-- The half-open interval has an exhaustion. -/
theorem exists_isExhaustion_Ioc : ∃ l u V r, IsExhaustion (Ioc 0 1) l u V r := by
  have hn : ∀ n : ℕ, -(1 / (n + 2) : ℝ) < -(1 / (n + 3)) := fun n => by
    rw [neg_lt_neg_iff]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  refine ⟨fun n => 1 / (n + 3), fun n => 1, fun n => Ioi (1 / (n + 2)),
    fun n s => -cap (-(1 / (n + 2))) (-(1 / (n + 3))) (-s), fun n => ⟨by positivity, ?_⟩,
    fun _ => ⟨one_pos, le_rfl⟩, fun n => ?_, fun n => le_rfl, fun n => isOpen_Ioi,
    fun n => Ioi_subset_Ioi ?_, fun s hs => ?_, fun n => ((contDiff_cap _ _).comp contDiff_neg).neg,
    fun n s hs => ?_, fun n s hs => ?_⟩
  · exact (div_le_one (by positivity)).2 (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  · exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  · exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  · obtain ⟨n, hn⟩ := exists_nat_gt (1 / s)
    refine ⟨n, (one_div_lt (by positivity) hs.1).2 (hn.trans (by linarith))⟩
  · have h1 : (1 / (n + 2) : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    rcases le_total (-s) (-(1 / (n + 2))) with h | h
    · simp only [cap_of_le (hn n) h, neg_neg]
      exact ⟨by linarith [hn n], hs.2⟩
    · have h' := cap_of_ge (hn n) h
      have h'' := h'.2.trans (min_le_right _ _)
      exact ⟨by linarith, by linarith [h'.1]⟩
  · simp only [cap_of_le (hn n) (neg_le_neg (le_of_lt hs)), neg_neg]

variable {ι : Type*} [Fintype ι] {E : (ι → ℝ) → Type*}

/-- A notion of smooth trivialisations, over the parts of open sets in `B`, of a bundle whose
trivialisations at a point `x` are the elements of `E x`.  The isomorphism `m a b c` of the fibre at
`x` with the model is `c`, followed by the inverse of `b` and by `a`, for two isomorphisms `a` and
`b` of the fibre at `y` with the model. -/
structure IsTrivialisation (m : ∀ {y x}, E y → E y → E x → E x) (B : Set (ι → ℝ))
    (T : Set (ι → ℝ) → (∀ x, E x) → Prop) : Prop where
  /-- An isomorphism and its inverse cancel. -/
  cancel : ∀ {x} (a b : E x), m a b b = a
  /-- Smoothness is a local property. -/
  of_local : ∀ {U : Set (ι → ℝ)} {a : ∀ x, E x}, IsOpen U → (∀ x ∈ U ∩ B, ∃ V, IsOpen V ∧ x ∈ V ∧
    ∃ b, T V b ∧ ∀ y ∈ V ∩ B, a y = b y) → T U a
  /-- Two trivialisations differ by a smooth family of automorphisms, which may be composed with a
  smooth map of the base. -/
  glue : ∀ {U V W : Set (ι → ℝ)} {a b : ∀ x, E x} {ρ : (ι → ℝ) → ι → ℝ}, IsOpen W → T U a →
    T V b → ContDiff ℝ ∞ ρ → MapsTo ρ B B → MapsTo ρ (W ∩ B) (U ∩ V) → W ∩ B ⊆ V →
      T W fun x => m (a (ρ x)) (b (ρ x)) (b x)

/-- There is a trivialisation near the set `Z`. -/
def Near (T : Set (ι → ℝ) → (∀ x, E x) → Prop) (Z : Set (ι → ℝ)) : Prop :=
  ∃ U a, IsOpen U ∧ Z ⊆ U ∧ T U a

variable {m : ∀ {y x}, E y → E y → E x → E x} {I : ι → Set ℝ} {T : Set (ι → ℝ) → (∀ x, E x) → Prop}

omit [Fintype ι] in
/-- A box lies in a product of intervals if its corners do. -/
theorem Icc_subset (hI : ∀ i, (I i).OrdConnected) {l u : ι → ℝ} (hl : l ∈ univ.pi I)
    (hu : u ∈ univ.pi I) : Icc l u ⊆ univ.pi I :=
  fun _ hx i _ => (hI i).out (hl i trivial) (hu i trivial) ⟨hx.1 i, hx.2 i⟩

namespace IsTrivialisation

variable (hT : IsTrivialisation m (univ.pi I) T)

include hT

/-- Where the smooth map of the base does nothing, gluing does nothing. -/
theorem cancel_of_eq (a b : ∀ x, E x) {y x : ι → ℝ} (h : y = x) : m (a y) (b y) (b x) = a x := by
  subst h
  exact hT.cancel _ _

/-- Trivialisations restrict to smaller sets. -/
theorem mono {U V : Set (ι → ℝ)} {a : ∀ x, E x} (hU : IsOpen U) (hV : IsOpen V) (h : T U a)
    (hVU : V ∩ univ.pi I ⊆ U) : T V a :=
  hT.of_local hV fun _ hx => ⟨U, hU, hVU hx, a, h, fun _ _ => rfl⟩

variable (hI : ∀ i, (I i).OrdConnected) [DecidableEq ι]

include hI

/-- Trivialisations near two halves of a box give one near the box. -/
theorem near_glue {l u : ι → ℝ} (hl : l ∈ univ.pi I) (hu : u ∈ univ.pi I) {k : ι} {c : ℝ}
    (hc : c ∈ Icc (l k) (u k)) (h₁ : Near T (Icc l (Function.update u k c)))
    (h₂ : Near T (Icc (Function.update l k c) u)) : Near T (Icc l u) := by
  obtain ⟨U, a, hU, hUl, ha⟩ := h₁
  obtain ⟨V, b, hV, hVu, hb⟩ := h₂
  have hcI : c ∈ I k := (hI k).out (hl k trivial) (hu k trivial) hc
  -- a neighbourhood of the common face
  obtain ⟨δ, hδ, hδUV⟩ : ∃ δ > 0, ∀ v ∈ Icc c (c + 2 * δ), ∀ x ∈ Icc l u,
      Function.update x k v ∈ U ∩ V := by
    have h := (isCompact_Icc (a := l) (b := u)).eventually_forall_of_forall_eventually (x₀ := c)
      (P := fun v x => Function.update x k v ∈ U ∩ V) fun x hx => by
        have hcont : Continuous fun z : ℝ × (ι → ℝ) => Function.update z.2 k z.1 :=
          continuous_snd.update k continuous_fst
        refine hcont.continuousAt.eventually ((hU.inter hV).mem_nhds ⟨hUl ?_, hVu ?_⟩)
        · refine ⟨fun i => ?_, fun i => ?_⟩ <;> rcases eq_or_ne i k with rfl | hi <;>
            simp_all [hx.1 i, hx.2 i]
        · refine ⟨fun i => ?_, fun i => ?_⟩ <;> rcases eq_or_ne i k with rfl | hi <;>
            simp_all [hx.1 i, hx.2 i]
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨ε / 3, by positivity, fun v hv => h ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hv.1])]
    linarith [hv.2]
  have hδ' : c + δ < c + 2 * δ := by linarith
  let ρ : (ι → ℝ) → ι → ℝ := fun x => Function.update x k (cap (c + δ) (c + 2 * δ) (x k))
  have hρs : ContDiff ℝ ∞ ρ := by
    refine contDiff_pi.2 fun i => ?_
    rcases eq_or_ne i k with rfl | hi
    · simp only [ρ, Function.update_self]
      exact (contDiff_cap _ _).comp (contDiff_apply ℝ ℝ i)
    · simpa only [ρ, Function.update_of_ne hi] using contDiff_apply ℝ ℝ i
  have hρ1 : ∀ x : ι → ℝ, x k ≤ c + δ → ρ x = x := fun x hx => by
    simp only [ρ, cap_of_le hδ' hx, Function.update_eq_self]
  have hρB : MapsTo ρ (univ.pi I) (univ.pi I) := fun x hx i _ => by
    rcases eq_or_ne i k with rfl | hi
    · rcases le_total (x i) (c + δ) with h | h
      · rw [hρ1 x h]
        exact hx i trivial
      · have h' := cap_of_ge hδ' h
        simp only [ρ, Function.update_self]
        exact (hI i).out hcI (hx i trivial) ⟨by linarith [h'.1], h'.2.trans (min_le_left _ _)⟩
    · simpa only [ρ, Function.update_of_ne hi] using hx i trivial
  let W₁ := U ∩ {x | x k < c + δ}
  let W₂ := V ∩ {x | c < x k} ∩ ρ ⁻¹' (U ∩ V)
  have hW₁ : IsOpen W₁ := hU.inter (isOpen_lt (continuous_apply k) continuous_const)
  have hW₂ : IsOpen W₂ := (hV.inter (isOpen_lt continuous_const (continuous_apply k))).inter
    ((hU.inter hV).preimage hρs.continuous)
  refine ⟨W₁ ∪ W₂, fun x => if x k ≤ c then a x else m (a (ρ x)) (b (ρ x)) (b x), hW₁.union hW₂,
    fun x hx => ?_, hT.of_local (hW₁.union hW₂) fun x hx => ?_⟩
  · rcases le_or_gt (x k) c with h | h
    · refine .inl ⟨hUl ⟨hx.1, fun i => ?_⟩, h.trans_lt (by linarith)⟩
      rcases eq_or_ne i k with rfl | hi
      · simpa using h
      · simpa [hi] using hx.2 i
    · refine .inr ⟨⟨hVu ⟨fun i => ?_, hx.2⟩, h⟩, ?_⟩
      · rcases eq_or_ne i k with rfl | hi
        · simpa using h.le
        · simpa [hi] using hx.1 i
      · refine hδUV _ ?_ x hx
        rcases le_total (x k) (c + δ) with h' | h'
        · rw [cap_of_le hδ' h']
          exact ⟨h.le, by linarith⟩
        · have h'' := cap_of_ge hδ' h'
          exact ⟨by linarith [h''.1], h''.2.trans (min_le_right _ _)⟩
  · rcases hx.1 with h | h
    · refine ⟨W₁, hW₁, h, a, hT.mono hU hW₁ ha fun y hy => hy.1.1, fun y hy => ?_⟩
      split_ifs
      · rfl
      · exact hT.cancel_of_eq a b (hρ1 y hy.1.2.le)
    · refine ⟨W₂, hW₂, h, _, hT.glue hW₂ ha hb hρs hρB (fun y hy => hy.1.2) fun y hy => hy.1.1.1,
        fun y hy => ?_⟩
      exact if_neg (not_le.2 hy.1.1.2)

/-- There is a trivialisation near every box. -/
theorem near_Icc (hex : ∀ x ∈ univ.pi I, Near T {x}) {l u : ι → ℝ} (hl : l ∈ univ.pi I)
    (hu : u ∈ univ.pi I) (hlu : l ≤ u) : Near T (Icc l u) := by
  suffices H : ∀ (s : Finset ι) (l u : ι → ℝ), l ∈ univ.pi I → u ∈ univ.pi I → l ≤ u →
      (∀ i ∉ s, l i = u i) → Near T (Icc l u) from
    H Finset.univ l u hl hu hlu fun i hi => absurd (Finset.mem_univ i) hi
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro l u hl _ _ h
    obtain rfl : l = u := funext fun i => h i (Finset.notMem_empty i)
    rw [Icc_self]
    exact hex l hl
  | insert k s hk ih =>
    intro l u hl hu hlu h
    have hI' : ∀ v ∈ Icc (l k) (u k), v ∈ I k := fun v hv =>
      (hI k).out (hl k trivial) (hu k trivial) hv
    have hupd : ∀ {x : ι → ℝ} {v : ℝ}, x ∈ univ.pi I → v ∈ Icc (l k) (u k) →
        Function.update x k v ∈ univ.pi I := fun {x v} hx hv i _ => by
      rcases eq_or_ne i k with rfl | hi
      · simpa using hI' v hv
      · simpa [hi] using hx i trivial
    choose U a hU hUs ha using fun v : Icc (l k) (u k) =>
      ih (Function.update l k v) (Function.update u k v) (hupd hl v.2) (hupd hu v.2)
        (update_le_update_iff.2 ⟨le_rfl, fun i _ => hlu i⟩) fun i hi => by
          rcases eq_or_ne i k with rfl | hik
          · simp
          · simpa [hik] using h i (by simp [hi, hik])
    let c : Icc (l k) (u k) → Set (Icc (l k) (u k)) := fun v =>
      {w | ∀ x ∈ Icc l u, Function.update x k (w : ℝ) ∈ U v}
    have hc : ∀ v, IsOpen (c v) := fun v => isOpen_iff_eventually.2 fun w hw => by
      refine isCompact_Icc.eventually_forall_of_forall_eventually
        (P := fun (w : Icc (l k) (u k)) x => Function.update x k (w : ℝ) ∈ U v) fun x hx => ?_
      have hcont : Continuous fun z : Icc (l k) (u k) × (ι → ℝ) =>
          Function.update z.2 k (z.1 : ℝ) :=
        continuous_snd.update k (continuous_subtype_val.comp continuous_fst)
      exact hcont.continuousAt.eventually ((hU v).mem_nhds (hw x hx))
    have hmem : ∀ v, v ∈ c v := fun v x hx => hUs v ⟨fun i => ?_, fun i => ?_⟩
    rotate_left
    · rcases eq_or_ne i k with rfl | hi
      · simp
      · simpa [hi] using hx.1 i
    · rcases eq_or_ne i k with rfl | hi
      · simp
      · simpa [hi] using hx.2 i
    obtain ⟨t, h0, hmono, ⟨m, hm⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_Icc (hlu k) hc
      fun v _ => mem_iUnion.2 ⟨v, hmem v⟩
    have step : ∀ n, Near T (Icc l (Function.update u k (t n))) := by
      intro n
      induction n with
      | zero =>
        refine ⟨U (t 0), a (t 0), hU _, ?_, ha _⟩
        have e : Function.update l k (t 0 : ℝ) = l := by rw [h0, Function.update_eq_self]
        simpa only [e] using hUs (t 0)
      | succ n ihn =>
        refine hT.near_glue hI hl (hupd hu (t (n + 1)).2) (k := k) (c := t n)
          ⟨(t n).2.1, by simpa using hmono n.le_succ⟩ (by simpa using ihn) ?_
        obtain ⟨v, hv⟩ := ht n
        refine ⟨U v, a v, hU v, fun x hx => ?_, ha v⟩
        have h1 : (t n : ℝ) ≤ x k := by simpa using hx.1 k
        have h2 : x k ≤ t (n + 1) := by simpa using hx.2 k
        have h3 : x k ∈ Icc (l k) (u k) := ⟨(t n).2.1.trans h1, h2.trans (t (n + 1)).2.2⟩
        have := hv (show (⟨x k, h3⟩ : Icc (l k) (u k)) ∈ Icc (t n) (t (n + 1)) from ⟨h1, h2⟩) x
          ⟨fun i => ?_, fun i => ?_⟩
        · simpa using this
        · rcases eq_or_ne i k with rfl | hi
          · exact h3.1
          · simpa [hi] using hx.1 i
        · rcases eq_or_ne i k with rfl | hi
          · exact h3.2
          · simpa [hi] using hx.2 i
    have := step m
    rwa [hm m le_rfl, Function.update_eq_self] at this

omit [DecidableEq ι] in
/-- **A smooth bundle over a product of intervals is trivial.** -/
theorem exists_univ [∀ x, Nonempty (E x)] (hE : ∀ i, ∃ l u V r, IsExhaustion (I i) l u V r)
    (hex : ∀ x ∈ univ.pi I, Near T {x}) : ∃ a, T univ a := by
  classical
  choose l u V r h using hE
  let l' : ℕ → ι → ℝ := fun n i => l i n
  let u' : ℕ → ι → ℝ := fun n i => u i n
  let V' : ℕ → Set (ι → ℝ) := fun n => univ.pi fun i => V i n
  let ρ : ℕ → (ι → ℝ) → ι → ℝ := fun n x i => r i n (x i)
  have hl : ∀ n, l' n ∈ univ.pi I := fun n i _ => (h i).left_mem n
  have hu : ∀ n, u' n ∈ univ.pi I := fun n i _ => (h i).right_mem n
  have hlu : ∀ n, l' n ≤ u' n := fun n i =>
    ((h i).mapsTo n ((h i).left_mem 0)).1.trans ((h i).mapsTo n ((h i).left_mem 0)).2
  have hρ : ∀ n, MapsTo (ρ n) (univ.pi I) (Icc (l' n) (u' n)) := fun n x hx =>
    ⟨fun i => ((h i).mapsTo n (hx i trivial)).1, fun i => ((h i).mapsTo n (hx i trivial)).2⟩
  have hρ1 : ∀ n, ∀ x ∈ V' n, ρ n x = x := fun n x hx =>
    funext fun i => (h i).eq_self n _ (hx i trivial)
  have hρs : ∀ n, ContDiff ℝ ∞ (ρ n) := fun n => contDiff_pi.2 fun i =>
    ((h i).contDiff n).comp (contDiff_apply ℝ ℝ i)
  have hV : ∀ n, IsOpen (V' n) := fun n => isOpen_set_pi finite_univ fun i _ => (h i).isOpen n
  have hVm : Monotone V' := monotone_nat_of_le_succ fun n => pi_mono fun i _ => (h i).subset n
  have hsucc : ∀ n, Icc (l' n) (u' n) ⊆ Icc (l' (n + 1)) (u' (n + 1)) := fun n =>
    Icc_subset_Icc (fun i => (h i).antitone n) fun i => (h i).monotone n
  choose U a hU hUs ha using fun n => hT.near_Icc hI hex (hl n) (hu n) (hlu n)
  let c : ℕ → ∀ x, E x := fun n => n.rec (a 0) fun n c x =>
    m (c (ρ n x)) (a (n + 1) (ρ n x)) (a (n + 1) x)
  have hc : ∀ n, T (U n) (c n) := fun n => by
    induction n with
    | zero => exact ha 0
    | succ n ih =>
      exact hT.glue (hU (n + 1)) ih (ha (n + 1)) (hρs n)
        (fun x hx => Icc_subset hI (hl n) (hu n) (hρ n hx))
        (fun x hx => ⟨hUs n (hρ n hx.2), hUs (n + 1) (hsucc n (hρ n hx.2))⟩) fun x hx => hx.1
  have hcs : ∀ n, ∀ x ∈ V' n, c (n + 1) x = c n x := fun n x hx =>
    hT.cancel_of_eq (c n) (a (n + 1)) (hρ1 n x hx)
  have hcm : ∀ n m, n ≤ m → ∀ x ∈ V' n, c m x = c n x := fun n m hnm => by
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hnm ih => exact fun x hx => (hcs m x (hVm hnm hx)).trans (ih x hx)
  have hcov : ∀ x ∈ univ.pi I, ∃ n, x ∈ V' n := fun x hx => by
    choose N hN using fun i => (h i).exists_mem (x i) (hx i trivial)
    obtain ⟨n, hn⟩ := Finite.exists_le N
    refine ⟨n, fun i _ => ?_⟩
    exact monotone_nat_of_le_succ (fun n => (h i).subset n) (hn i) (hN i)
  refine ⟨fun x => if hx : ∃ n, x ∈ V' n then c (Nat.find hx) x else Classical.arbitrary _,
    hT.of_local isOpen_univ fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := hcov x hx.2
  refine ⟨V' n, hV n, hn, c n, hT.mono (hU n) (hV n) (hc n) fun y hy => hUs n ?_, fun y hy => ?_⟩
  · exact hρ1 n y hy.1 ▸ hρ n hy.2
  · have hy' : ∃ n, y ∈ V' n := ⟨n, hy.1⟩
    simp only [hy', dif_pos]
    exact (hcm _ n (Nat.find_min' hy' hy.1) y (Nat.find_spec hy')).symm

end IsTrivialisation

end BoxBundle
