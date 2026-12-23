import Canon.Topology.Category.CompactlyGenerated
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Sequences

/-!
# A monoid whose multiplication is continuous on compact sets only

The product of two compactly generated spaces need not be compactly generated.  There is a
compactly generated Hausdorff monoid whose multiplication is continuous on compact sets of pairs,
but not on the product space.

## Main definitions

* `FurtherTheory.FanMonoid`: the monoid.

## Main results

* `FurtherTheory.FanMonoid.continuous_mul`: its multiplication is continuous on compact sets.
* `FurtherTheory.FanMonoid.not_continuous_mul`: it is not continuous.
* `FurtherTheory.exists_not_continuous_mul`: there is such a monoid.
-/

open Filter Topology Set

universe u

namespace FurtherTheory

/-- Countably many sequences with a common limit.  A neighbourhood of the limit contains almost all
terms of each sequence. -/
inductive SequentialFan
  /-- The limit. -/
  | limit
  /-- The terms of the `n`th sequence. -/
  | term (n m : ℕ)
  deriving DecidableEq

/-- Countably many sequences of isolated points, and one further point.  A neighbourhood of this
point contains almost all of the sequences. -/
inductive MetricFan
  /-- The further point. -/
  | limit
  /-- The terms of the `n`th sequence. -/
  | term (n m : ℕ)
  deriving DecidableEq

namespace SequentialFan

instance : TopologicalSpace SequentialFan := nhdsAdjoint limit (⨆ n, map (term n) atTop)

theorem isOpen_singleton_term (n m : ℕ) : IsOpen {term n m} :=
  isOpen_singleton_nhdsAdjoint _ nofun

theorem mem_nhds_limit {s : Set SequentialFan} :
    s ∈ 𝓝 limit ↔ limit ∈ s ∧ ∀ n, ∀ᶠ m in atTop, term n m ∈ s := by
  rw [show 𝓝 limit = _ from nhds_nhdsAdjoint_same _ _, mem_sup, mem_pure, mem_iSup]
  rfl

theorem isClosed_singleton_term (n m : ℕ) : IsClosed {term n m} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  cases x with
  | limit =>
    refine mem_nhds_limit.2 ⟨nofun, fun i => ?_⟩
    filter_upwards [eventually_gt_atTop m] with j hj h
    cases h
    exact lt_irrefl _ hj
  | term i j =>
    exact mem_of_superset ((isOpen_singleton_term i j).mem_nhds rfl) (singleton_subset_iff.2 hx)

instance : T2Space SequentialFan := by
  refine ⟨fun x y h => ?_⟩
  cases y with
  | term n m => exact ⟨{term n m}ᶜ, {term n m}, (isClosed_singleton_term n m).isOpen_compl,
      isOpen_singleton_term n m, h, rfl, disjoint_compl_left⟩
  | limit =>
    cases x with
    | limit => exact (h rfl).elim
    | term n m => exact ⟨{term n m}, {term n m}ᶜ, isOpen_singleton_term n m,
      (isClosed_singleton_term n m).isOpen_compl, rfl, nofun, disjoint_compl_right⟩

instance : SequentialSpace SequentialFan := by
  have : FrechetUrysohnSpace SequentialFan := .of_seq_tendsto_imp_tendsto fun f x h => by
    cases x with
    | term n m =>
      rw [ContinuousAt, (isOpen_singleton_iff_nhds_eq_pure _).1 (isOpen_singleton_term n m)]
      exact tendsto_pure_left.2 fun s hs => mem_of_mem_nhds hs
    | limit =>
      rw [ContinuousAt, show 𝓝 limit = _ from nhds_nhdsAdjoint_same _ _, tendsto_sup, tendsto_iSup]
      refine ⟨tendsto_pure_left.2 fun s hs => mem_of_mem_nhds hs, fun n => tendsto_map'_iff.2
        (h (term n) fun s hs => (mem_nhds_limit.1 hs).2 n)⟩
  infer_instance

/-- A compact set meets only finitely many of the sequences. -/
theorem exists_forall_lt {s : Set SequentialFan} (hs : IsCompact s) :
    ∃ N, ∀ n m, term n m ∈ s → n < N := by
  have h (n : ℕ) : ∃ m, ∀ i, term n i ∈ s → term n m ∈ s := by
    by_cases h : ∃ m, term n m ∈ s
    exacts [h.imp fun m hm _ _ => hm, ⟨0, fun i hi => (h ⟨i, hi⟩).elim⟩]
  choose m hm using h
  let f : SequentialFan → ℕ
    | limit => 0
    | term n i => if i ≤ m n then n else 0
  have hf : Continuous f := continuous_nhdsAdjoint_dom.2 (tendsto_iSup.2 fun n =>
    tendsto_map'_iff.2 (tendsto_nhds_of_eventually_eq (by
      filter_upwards [eventually_gt_atTop (m n)] with i hi using if_neg hi.not_ge)))
  obtain ⟨N, hN⟩ := (hs.image hf).bddAbove
  refine ⟨N + 1, fun n i hi => Nat.lt_succ_of_le ?_⟩
  exact (if_pos le_rfl : f (term n (m n)) = n) ▸ hN (mem_image_of_mem f (hm n i hi))

end SequentialFan

namespace MetricFan

instance : TopologicalSpace MetricFan :=
  nhdsAdjoint limit (map (fun p : ℕ × ℕ => term p.1 p.2) (comap Prod.fst atTop))

theorem isOpen_singleton_term (n m : ℕ) : IsOpen {term n m} :=
  isOpen_singleton_nhdsAdjoint _ nofun

theorem mem_nhds_limit {s : Set MetricFan} :
    s ∈ 𝓝 limit ↔ limit ∈ s ∧ ∃ N, ∀ n m, N ≤ n → term n m ∈ s := by
  rw [show 𝓝 limit = _ from nhds_nhdsAdjoint_same _ _, mem_sup, mem_pure, mem_map,
    (atTop_basis.comap Prod.fst).mem_iff]
  simp only [true_and]
  exact and_congr_right fun _ => exists_congr fun N => ⟨fun h n m hn => h (a := (n, m)) hn,
    fun h p hp => h p.1 p.2 hp⟩

theorem isClosed_singleton_term (n m : ℕ) : IsClosed {term n m} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  cases x with
  | limit =>
    refine mem_nhds_limit.2 ⟨nofun, n + 1, fun i j hi h => ?_⟩
    cases h
    exact Nat.not_succ_le_self _ hi
  | term i j =>
    exact mem_of_superset ((isOpen_singleton_term i j).mem_nhds rfl) (singleton_subset_iff.2 hx)

instance : T2Space MetricFan := by
  refine ⟨fun x y h => ?_⟩
  cases y with
  | term n m => exact ⟨{term n m}ᶜ, {term n m}, (isClosed_singleton_term n m).isOpen_compl,
      isOpen_singleton_term n m, h, rfl, disjoint_compl_left⟩
  | limit =>
    cases x with
    | limit => exact (h rfl).elim
    | term n m => exact ⟨{term n m}, {term n m}ᶜ, isOpen_singleton_term n m,
      (isClosed_singleton_term n m).isOpen_compl, rfl, nofun, disjoint_compl_right⟩

instance : FirstCountableTopology MetricFan := ⟨fun x => by
  cases x with
  | term n m =>
    rw [(isOpen_singleton_iff_nhds_eq_pure _).1 (isOpen_singleton_term n m)]
    infer_instance
  | limit =>
    rw [show 𝓝 limit = _ from nhds_nhdsAdjoint_same _ _]
    infer_instance⟩

end MetricFan

/-- Terms of the two spaces with the same numbers. -/
def pairing (x : SequentialFan) : MetricFan → Bool
  | .limit => false
  | .term n m => x = .term n m

theorem pairing_limit (y : MetricFan) : pairing .limit y = false := by
  cases y <;> rfl

/-- The pairing is continuous on compact sets. -/
theorem continuous_pairing {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {f : K → SequentialFan} {g : K → MetricFan} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => pairing (f t) (g t) := by
  refine continuous_iff_continuousAt.2 fun t => tendsto_nhds_of_eventually_eq ?_
  cases ht : g t with
  | limit =>
    obtain ⟨N, hN⟩ := SequentialFan.exists_forall_lt (isCompact_range hf)
    have h : {x | ∀ n m, x = .term n m → N ≤ n} ∈ 𝓝 (g t) :=
      ht ▸ MetricFan.mem_nhds_limit.2 ⟨nofun, N, fun n m hn _ _ h => by cases h; exact hn⟩
    filter_upwards [hg.continuousAt h] with a ha
    rw [ht]
    cases hb : g a with
    | limit => rfl
    | term n m => exact decide_eq_false fun h => (hN n m ⟨a, h⟩).not_ge (ha n m hb)
  | term n m =>
    have hs (x : SequentialFan) : {y | y = .term n m ↔ x = .term n m} ∈ 𝓝 x := by
      by_cases hx : x = .term n m
      · simp only [hx, iff_true]
        exact (SequentialFan.isOpen_singleton_term n m).mem_nhds rfl
      · simp only [hx, iff_false]
        exact (SequentialFan.isClosed_singleton_term n m).isOpen_compl.mem_nhds hx
    have h := (MetricFan.isOpen_singleton_term n m).mem_nhds ht
    filter_upwards [hg.continuousAt h, hf.continuousAt (hs (f t))] with a ha ha'
    rw [ht, show g a = .term n m from ha]
    exact decide_eq_decide.2 ha'

/-- The elements of the monoid: the unit, the zero `false`, one more element `true`, and the points
of two spaces. -/
abbrev FanMonoid : Type := Unit ⊕ Bool ⊕ SequentialFan ⊕ MetricFan

namespace FanMonoid

/-- The point of the first space, or its limit for other elements. -/
def fst : FanMonoid → SequentialFan :=
  Sum.elim (fun _ => .limit) (Sum.elim (fun _ => .limit) (Sum.elim id fun _ => .limit))

/-- The point of the second space, or its limit for other elements. -/
def snd : FanMonoid → MetricFan :=
  Sum.elim (fun _ => .limit) (Sum.elim (fun _ => .limit) (Sum.elim (fun _ => .limit) id))

/-- The product of two elements other than the unit: `true` for terms of the two spaces with the
same numbers, and `false` otherwise. -/
def product (x y : FanMonoid) : Bool :=
  pairing x.fst y.snd || pairing y.fst x.snd

/-- The multiplication. -/
def mul (x y : FanMonoid) : FanMonoid :=
  if x = .inl () then y else if y = .inl () then x else .inr (.inl (product x y))

theorem mul_comm (x y : FanMonoid) : mul x y = mul y x := by
  unfold mul
  split_ifs with h h' h'
  exacts [h'.trans h.symm, rfl, rfl, congrArg (Sum.inr <| Sum.inl ·) (Bool.or_comm _ _)]

theorem one_mul (x : FanMonoid) : mul (.inl ()) x = x :=
  if_pos rfl

theorem product_bool (b : Bool) (x : FanMonoid) : product (.inr (.inl b)) x = false :=
  (Bool.or_false _).trans (pairing_limit _)

theorem zero_mul (x : FanMonoid) : mul (.inr (.inl false)) x = .inr (.inl false) := by
  rw [mul, if_neg nofun, product_bool, ite_self]

theorem mul_assoc (x y z : FanMonoid) : mul (mul x y) z = mul x (mul y z) := by
  by_cases hx : x = .inl ()
  · rw [hx, one_mul, one_mul]
  by_cases hy : y = .inl ()
  · rw [hy, one_mul, mul_comm x, one_mul]
  by_cases hz : z = .inl ()
  · rw [hz, mul_comm _ (.inl ()), one_mul, mul_comm _ (.inl ()), one_mul]
  have h (b : Bool) (x : FanMonoid) (hx : x ≠ .inl ()) :
      mul (.inr (.inl b)) x = .inr (.inl false) := by
    rw [mul, if_neg nofun, if_neg hx, product_bool]
  have h' (x y : FanMonoid) (hx : x ≠ .inl ()) (hy : y ≠ .inl ()) :
      mul x y = .inr (.inl (product x y)) := by
    rw [mul, if_neg hx, if_neg hy]
  rw [h' x y hx hy, h' y z hy hz, h _ z hz, mul_comm, h _ x hx]

/-- The multiplication is continuous on compact sets. -/
theorem continuous_mul {K : Type*} [TopologicalSpace K] [CompactSpace K] {f g : K → FanMonoid}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun t => mul (f t) (g t) := by
  have h₁ : Continuous fst := by unfold fst; fun_prop
  have h₂ : Continuous snd := by unfold snd; fun_prop
  have hp : Continuous fun t => product (f t) (g t) :=
    (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 || p.2)).comp
      ((continuous_pairing (h₁.comp hf) (h₂.comp hg)).prodMk
        (continuous_pairing (h₁.comp hg) (h₂.comp hf)))
  have h : IsClopen {(.inl () : FanMonoid)} :=
    ⟨isClosed_singleton, by simpa using isOpenMap_inl _ (isOpen_discrete {()})⟩
  have h' {u : K → FanMonoid} (hu : Continuous u) : frontier {t | u t = .inl ()} = ∅ :=
    (h.preimage hu).frontier_eq
  exact Continuous.if (by simp [h' hf]) hg (Continuous.if (by simp [h' hg]) hf (by fun_prop))

/-- The multiplication is not continuous. -/
theorem not_continuous_mul :
    ¬ Continuous fun p : FanMonoid × FanMonoid => mul p.1 p.2 := fun h => by
  have h' : Continuous fun p : SequentialFan × MetricFan =>
      mul (.inr (.inr (.inl p.1))) (.inr (.inr (.inr p.2))) :=
    h.comp (by fun_prop : Continuous fun p : SequentialFan × MetricFan =>
      ((.inr (.inr (.inl p.1)), .inr (.inr (.inr p.2))) : FanMonoid × FanMonoid))
  have hs := (isClosed_singleton (x := (.inr (.inl true) : FanMonoid))).isOpen_compl.preimage h'
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (hs.mem_nhds
    (show (SequentialFan.limit, MetricFan.limit) ∈ _ from nofun))
  obtain ⟨N, hN⟩ := (MetricFan.mem_nhds_limit.1 hV).2
  obtain ⟨m, hm⟩ := ((SequentialFan.mem_nhds_limit.1 hU).2 N).exists
  refine hUV (mk_mem_prod hm (hN N m le_rfl)) ?_
  simp [mul, product, pairing, fst, snd]

/-- The monoid with zero. -/
abbrev commMonoidWithZero : CommMonoidWithZero FanMonoid where
  mul := mul
  one := .inl ()
  zero := .inr (.inl false)
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  mul_one x := (mul_comm _ _).trans (one_mul x)
  zero_mul := zero_mul
  mul_zero x := (mul_comm _ _).trans (zero_mul x)

end FanMonoid

/-- **A compactly generated Hausdorff monoid whose multiplication is not continuous**, but
continuous on compact sets. -/
theorem exists_not_continuous_mul : ∃ (M : Type) (_ : CommMonoidWithZero M)
    (_ : TopologicalSpace M), CompactlyGeneratedSpace M ∧ T2Space M ∧
      KContinuous.{u} (fun p : M × M => p.1 * p.2) ∧ ¬ Continuous fun p : M × M => p.1 * p.2 :=
  ⟨FanMonoid, FanMonoid.commMonoidWithZero, inferInstance, inferInstance, inferInstance,
    fun _ f => FanMonoid.continuous_mul (continuous_fst.comp f.continuous)
      (continuous_snd.comp f.continuous), FanMonoid.not_continuous_mul⟩

end FurtherTheory
