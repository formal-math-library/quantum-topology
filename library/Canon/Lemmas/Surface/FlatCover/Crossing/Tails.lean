/-
The two ends of a deck transformation beside a set which meets few of its translates.
-/
import Canon.Lemmas.Surface.FlatCover.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Order.Interval.Set.Image

/-!
# Tails of a deck transformation

If only finitely many translates `γ ^ k • K` of a connected set containing `y` and `γ • y` meet
a set `A`, the translates with large `k` form connected tails off `A`.  If `γ` separates `A`,
the two tails lie in different components of the complement, for every choice of `y`.

* `Surface.FlatCover.Separates.conj`, `EndsBeside.conj`, `Separates.pow_ne_one`.
* `Surface.FlatCover.Separates.exists_tails`: the two tails.
-/

open Filter Topology Set

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {γ : G} {A K : Set X}

/-- A deck transformation separating a set is not of finite order. -/
theorem Separates.pow_ne_one (h : Separates γ A) {n : ℕ} (hn : n ≠ 0) : γ ^ n ≠ 1 := by
  obtain ⟨y, hy⟩ := h
  intro e
  obtain ⟨N, hN⟩ := eventually_atTop.1 hy
  obtain ⟨h1, -, h2⟩ := hN (n * N) (Nat.le_mul_of_pos_left N (Nat.pos_of_ne_zero hn))
  rw [inv_pow, pow_mul, e, one_pow, inv_one, one_smul] at h2
  rw [pow_mul, e, one_pow, one_smul] at h1
  exact h2 (mem_connectedComponentIn h1)

/-- The union of the translates `γ ^ k • K` with `k ≥ N` is connected. -/
theorem isPreconnected_tail [ContinuousConstSMul G X] (hK : IsPreconnected K) {y : X}
    (hy : y ∈ K) (hy' : γ • y ∈ K) (N : ℕ) :
    IsPreconnected (⋃ j : ℕ, (γ ^ (N + j) • ·) '' K) := by
  refine IsPreconnected.iUnion_of_chain (fun j => hK.image _ (continuous_const_smul _).continuousOn)
    fun j => ⟨γ ^ (N + j + 1) • y, ⟨γ • y, hy', ?_⟩, ⟨y, hy, ?_⟩⟩
  · simp only [pow_succ, mul_smul]
  · simp [Order.succ_eq_add_one, add_assoc]

omit [TopologicalSpace X] in
/-- A set meeting only finitely many translates is missed by the translates of large index. -/
theorem exists_forall_disjoint
    (hfin : {k : ℤ | ((γ ^ k • ·) '' K ∩ A).Nonempty}.Finite) :
    ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → Disjoint ((γ ^ k • ·) '' K) A := by
  refine ⟨hfin.toFinset.sup Int.natAbs + 1, fun k hk => ?_⟩
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  intro hne
  have := Finset.le_sup (f := Int.natAbs) (hfin.mem_toFinset.2 hne)
  omega

/-- **A tail.** If the forward orbit of some point ends in a component of the complement of
`A`, so do the translates of large index of a connected set joining `y` to `γ • y`. -/
theorem exists_tail_subset [ContinuousConstSMul G X] [PathConnectedSpace X]
    (hfin : ∀ C : Set X, IsCompact C → {k : ℤ | ((γ ^ k • ·) '' C ∩ A).Nonempty}.Finite)
    (hKc : IsCompact K) (hK : IsPreconnected K) {y : X} (hy : y ∈ K) (hy' : γ • y ∈ K) {x y₀ : X}
    (h : ∀ᶠ k : ℕ in atTop, γ ^ k • y₀ ∈ connectedComponentIn Aᶜ x) :
    ∃ N : ℕ, ∀ k : ℤ, (N : ℤ) ≤ k → (γ ^ k • ·) '' K ⊆ connectedComponentIn Aᶜ x := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  let P := PathConnectedSpace.somePath y₀ y
  obtain ⟨N₁, hN₁⟩ := exists_forall_disjoint (hfin _ (isCompact_range P.continuous))
  obtain ⟨N₂, hN₂⟩ := exists_forall_disjoint (hfin _ hKc)
  set N := N₀ + N₁ + N₂
  refine ⟨N, fun k hk => ?_⟩
  have hmem : γ ^ N • y₀ ∈ connectedComponentIn Aᶜ x := hN₀ N (by omega)
  rw [connectedComponentIn_eq hmem]
  have hU : IsPreconnected ((γ ^ N • ·) '' range P ∪ ⋃ j : ℕ, (γ ^ (N + j) • ·) '' K) :=
    IsPreconnected.union (γ ^ N • y) ⟨y, ⟨1, P.target⟩, rfl⟩
      (mem_iUnion_of_mem 0 ⟨y, hy, rfl⟩)
      ((isPreconnected_range P.continuous).image _ (continuous_const_smul _).continuousOn)
      (isPreconnected_tail hK hy hy' N)
  refine Subset.trans ?_ (hU.subset_connectedComponentIn (x := γ ^ N • y₀)
    (.inl ⟨y₀, ⟨0, P.source⟩, rfl⟩) ?_)
  · refine subset_union_of_subset_right (fun z hz => mem_iUnion.2 ⟨(k - N).toNat, ?_⟩) _
    rwa [← zpow_natCast, Nat.cast_add, Int.toNat_of_nonneg (by omega), add_sub_cancel]
  · rintro z (hz | hz) hzA
    · exact (hN₁ N (by omega)).le_bot ⟨by rwa [zpow_natCast], hzA⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      exact (hN₂ ((N + i : ℕ) : ℤ) (by omega)).le_bot ⟨by rwa [zpow_natCast], hzA⟩

omit [TopologicalSpace X] in
/-- The finiteness of the translates meeting `A` holds for the inverse too. -/
theorem finite_inv (hfin : {k : ℤ | ((γ ^ k • ·) '' K ∩ A).Nonempty}.Finite) :
    {k : ℤ | ((γ⁻¹ ^ k • ·) '' K ∩ A).Nonempty}.Finite := by
  refine (hfin.image Neg.neg).subset fun k hk => ⟨-k, ?_, neg_neg k⟩
  simpa [zpow_neg] using hk

/-- **The tails.** If `γ` separates `A`, the translates of a connected set joining `y` to `γ • y`
of large positive and of large negative index lie in two disjoint components of the
complement. -/
theorem Separates.exists_tails [ContinuousConstSMul G X] [PathConnectedSpace X]
    (h : Separates γ A)
    (hfin : ∀ C : Set X, IsCompact C → {k : ℤ | ((γ ^ k • ·) '' C ∩ A).Nonempty}.Finite)
    (hKc : IsCompact K) (hK : IsPreconnected K) {y : X} (hy : y ∈ K) (hy' : γ • y ∈ K) :
    ∃ (N : ℕ) (p q : X), connectedComponentIn Aᶜ p ∩ connectedComponentIn Aᶜ q = ∅ ∧
      (∀ k : ℤ, (N : ℤ) ≤ k → (γ ^ k • ·) '' K ⊆ connectedComponentIn Aᶜ p) ∧
      ∀ k : ℤ, k ≤ -(N : ℤ) → (γ ^ k • ·) '' K ⊆ connectedComponentIn Aᶜ q := by
  obtain ⟨y₀, hy₀⟩ := h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hy₀
  let P := PathConnectedSpace.somePath y₀ (γ • y₀)
  have hP : IsPreconnected (range P) := isPreconnected_range P.continuous
  obtain ⟨N₁, hN₁⟩ := exists_forall_disjoint (hfin _ (isCompact_range P.continuous))
  set M := N₀ + N₁ + 1
  obtain ⟨-, hq, hqp⟩ := hN₀ M (by omega)
  -- the orbit of `y₀` stays in one component in either direction
  have orbit : ∀ δ : G, (∀ k : ℕ, M ≤ k → Disjoint ((δ ^ k • ·) '' range P) A) →
      ∀ {z w z' : X}, z ∈ range P → w ∈ range P → δ • z = w → z' ∈ range P →
        ∀ᶠ k : ℕ in atTop, δ ^ k • z ∈ connectedComponentIn Aᶜ (δ ^ M • z') := by
    intro δ hδ z w z' hz hw e hz'
    refine eventually_atTop.2 ⟨M, fun k hk => ?_⟩
    refine (isPreconnected_tail hP hz (e ▸ hw) M).subset_connectedComponentIn (F := Aᶜ)
      (mem_iUnion_of_mem 0 ⟨z', hz', rfl⟩) ?_
      (mem_iUnion_of_mem (k - M) ⟨z, hz, by simp only; rw [Nat.add_sub_cancel' hk]⟩)
    intro u hu hu'
    obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    exact (hδ _ (Nat.le_add_right M i)).le_bot ⟨hi, hu'⟩
  obtain ⟨N, hN⟩ := exists_tail_subset hfin hKc hK hy hy'
    (orbit γ (fun k hk => by simpa using hN₁ (k : ℤ) (by omega)) ⟨0, P.source⟩ ⟨1, P.target⟩ rfl
      ⟨0, P.source⟩)
  obtain ⟨N', hN'⟩ := exists_tail_subset (γ := γ⁻¹) (fun C hC => finite_inv (hfin C hC)) hKc hK hy'
    (by simpa using hy) (orbit γ⁻¹ (fun k hk => by simpa using hN₁ (-(k : ℤ)) (by omega))
      ⟨1, P.target⟩ ⟨0, P.source⟩ (inv_smul_smul γ y₀) ⟨0, P.source⟩)
  refine ⟨N + N', γ ^ M • y₀, γ⁻¹ ^ M • y₀, ?_, fun k hk => hN k (by omega),
    fun k hk => by simpa using hN' (-k) (by omega)⟩
  refine eq_empty_of_forall_notMem fun x ⟨hxp, hxq⟩ => hqp ?_
  rw [connectedComponentIn_eq hxp, ← connectedComponentIn_eq hxq]
  exact mem_connectedComponentIn hq

/-- Separation is carried by a translation to the conjugate. -/
theorem Separates.conj [ContinuousConstSMul G X] (h : Separates γ A) (a : G) :
    Separates (a * γ * a⁻¹) ((a • ·) '' A) := by
  obtain ⟨y, hy⟩ := h
  refine ⟨a • y, hy.mono fun k hk => ?_⟩
  have e : ∀ δ : G, (a * δ * a⁻¹) ^ k • a • y = a • δ ^ k • y := fun δ => by
    simp [conj_pow, mul_smul]
  have hinv : (a * γ * a⁻¹)⁻¹ = a * γ⁻¹ * a⁻¹ := by simp [mul_assoc]
  set f := Homeomorph.smul a (α := X)
  have ec : ((a • ·) '' A)ᶜ = f '' Aᶜ := (image_compl_eq f.bijective).symm
  rw [hinv, e, e]
  obtain ⟨h1, h2, h3⟩ := hk
  refine ⟨fun hm => h1 (f.injective.mem_set_image.1 hm),
    fun hm => h2 (f.injective.mem_set_image.1 hm), fun hm => h3 ?_⟩
  rw [ec, show a • γ ^ k • y = f (γ ^ k • y) from rfl,
    ← Homeomorph.image_connectedComponentIn f (by exact h1)] at hm
  exact f.injective.mem_set_image.1 hm

/-- A point whose side holds both ends is off the set. -/
theorem EndsBeside.notMem {x : X} (h : EndsBeside γ A x) : x ∉ A := fun hx => by
  obtain ⟨y, hy⟩ := h
  obtain ⟨k, hk, -⟩ := hy.exists
  rw [connectedComponentIn_eq_empty (not_not_intro hx)] at hk
  exact hk

/-- Ends beside a set are carried by a translation to those of the conjugate. -/
theorem EndsBeside.conj [ContinuousConstSMul G X] {x : X} (h : EndsBeside γ A x) (a : G) :
    EndsBeside (a * γ * a⁻¹) ((a • ·) '' A) (a • x) := by
  have hx : x ∈ Aᶜ := h.notMem
  obtain ⟨y, hy⟩ := h
  refine ⟨a • y, hy.mono fun k hk => ?_⟩
  have e : ∀ δ : G, (a * δ * a⁻¹) ^ k • a • y = a • δ ^ k • y := fun δ => by
    simp [conj_pow, mul_smul]
  set f := Homeomorph.smul a (α := X)
  rw [show (a * γ * a⁻¹)⁻¹ = a * γ⁻¹ * a⁻¹ by simp [mul_assoc], e, e, show a • x = f x from rfl,
    show ((a • ·) '' A)ᶜ = f '' Aᶜ from (image_compl_eq f.bijective).symm,
    ← Homeomorph.image_connectedComponentIn f hx]
  exact ⟨mem_image_of_mem _ hk.1, mem_image_of_mem _ hk.2⟩

end Surface.FlatCover
