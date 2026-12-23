/-
Tests of Seifert symbols and Seifert invariants.
-/
import Canon.Lemmas.FurtherTheory.FlatSeifertSymbols
import Canon.Lemmas.FurtherTheory.SeifertInvariants.Homology
import Canon.Lemmas.FurtherTheory.SeifertInvariants.SlicePos
import Canon.Lemmas.FurtherTheory.SeifertInvariants.WeightedSphere
import Canon.Lemmas.Manifold3.SeifertFibred.Invariants
import Canon.Lemmas.Manifold3.SeifertInvariants.OuterInvariants
import Canon.Lemmas.Manifold3.SeifertInvariants.SphereTubes
import Canon.Lemmas.Surface.ClosedTypesUnique
import Canon.Manifold3.SeifertInvariants

/-!
# Tests of Seifert invariants

* The 3-sphere fibred by the orbits of `θ • (u, v) = (θ u, θ⁻² v)`: for the standard orientation
  its only normalised invariants are `(-1; o, 0; (2, 1))`, and not those of the reversed
  orientation, `(0; o, 0; (2, 1))`.
* The invariants of a fibration: one tuple is normalised, and the others have the same Euler number;
  the reversed orientation, which amounts to tori that bound the remainder; the pair of an
  exceptional fibre from its local model; fibrations with a common tuple are equivalent.
* The 3-sphere with any weights `a` and `b`: the tuples with Euler number `-1 / (a b)`, hence
  `b = 1` for the Hopf fibration.
* Bases: the tuples that occur over the sphere, with the order of the first homology, and examples
  over the Klein bottle and the projective plane.
-/

namespace Manifold3.SeifertTests

open scoped Manifold Topology
open Set Metric

noncomputable section

open SphereOneTwo (S3 D2 tubes tubes_isTubeSystem isPositive_regular isPositive_singular
  boundaryPair_values)

/-! ### Symbols -/

/-- The order of the pairs does not matter, and each entry does. -/
theorem symbol_pairs_unordered (b : ℤ) (g : ℕ) (x y : ℕ × ℤ) :
    (⟨b, true, g, {x, y}⟩ : SeifertSymbol) = ⟨b, true, g, {y, x}⟩ := by
  rw [Multiset.pair_comm]

theorem symbol_entries :
    (⟨-1, true, 0, {(2, 1)}⟩ : SeifertSymbol) ≠ ⟨0, true, 0, {(2, 1)}⟩ ∧
      (⟨0, true, 1, 0⟩ : SeifertSymbol) ≠ ⟨0, false, 1, 0⟩ ∧
      (⟨0, true, 0, {(2, 1)}⟩ : SeifertSymbol) ≠ ⟨0, true, 0, {(2, 1), (2, 1)}⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [SeifertSymbol.ext_iff]

/-- Two exceptional fibres of the same type are counted twice. -/
theorem symbol_multiplicity :
    (⟨0, true, 0, {(2, 1)}⟩ : SeifertSymbol) ≠ ⟨0, true, 0, {(2, 1), (2, 1)}⟩ := by
  simp [SeifertSymbol.ext_iff]

/-- `b` is unrestricted, each pair satisfies `0 < β < α` and is coprime. -/
theorem isNormalised_examples :
    SeifertSymbol.IsNormalised ⟨-7, true, 0, {(2, 1), (5, 3)}⟩ ∧
      SeifertSymbol.IsNormalised ⟨4, false, 3, 0⟩ := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨by norm_num, by norm_num, Int.isCoprime_iff_gcd_eq_one.2 (by decide)⟩
    · exact ⟨by norm_num, by norm_num, Int.isCoprime_iff_gcd_eq_one.2 (by decide)⟩
  · simp [SeifertSymbol.IsNormalised]

theorem isNormalised_two_one : SeifertSymbol.IsNormalised ⟨0, true, 0, {(2, 1)}⟩ := fun x hx => by
  rw [Multiset.mem_singleton] at hx
  subst hx
  exact ⟨by norm_num, by norm_num, Int.isCoprime_iff_gcd_eq_one.2 (by decide)⟩

theorem not_isNormalised_equal : ¬SeifertSymbol.IsNormalised ⟨0, true, 0, {(1, 1)}⟩ :=
  fun h => absurd (h (1, 1) (Multiset.mem_singleton_self _)).2.1 (by norm_num)

theorem not_isNormalised_not_coprime : ¬SeifertSymbol.IsNormalised ⟨0, true, 0, {(4, 2)}⟩ :=
  fun h => absurd (Int.isCoprime_iff_gcd_eq_one.1 (h (4, 2) (Multiset.mem_singleton_self _)).2.2)
    (by decide)

theorem not_isNormalised_zero : ¬SeifertSymbol.IsNormalised ⟨0, true, 0, {(1, 0)}⟩ :=
  fun h => absurd (h (1, 0) (Multiset.mem_singleton_self _)).1 (by norm_num)

theorem not_isNormalised_negative :
    ¬SeifertSymbol.IsNormalised ⟨0, true, 0, {(2, 1), (3, -1)}⟩ :=
  fun h => absurd (h (3, -1) (by simp)).1 (by norm_num)

theorem not_isNormalised_too_large : ¬SeifertSymbol.IsNormalised ⟨0, true, 0, {(2, 3)}⟩ :=
  fun h => absurd (h (2, 3) (Multiset.mem_singleton_self _)).2.1 (by norm_num)

/-- Each class `β'` modulo `α ≥ 2` that is prime to `α` has exactly one normalised
representative. -/
theorem existsUnique_isNormalised (b : ℤ) (g : ℕ) (ε : Bool) {α : ℕ} (hα : 2 ≤ α) {β' : ℤ}
    (h : IsCoprime (α : ℤ) β') :
    ∃! β : ℤ, β ≡ β' [ZMOD α] ∧ SeifertSymbol.IsNormalised ⟨b, ε, g, {(α, β)}⟩ := by
  have hα0 : (0 : ℤ) < α := by omega
  have hnorm : ∀ β : ℤ, SeifertSymbol.IsNormalised ⟨b, ε, g, {(α, β)}⟩ ↔
      0 < β ∧ β < α ∧ IsCoprime (α : ℤ) β := fun β =>
    ⟨fun H => H (α, β) (Multiset.mem_singleton_self _), fun H x hx => by
      rw [Multiset.mem_singleton] at hx
      subst hx
      exact H⟩
  refine ⟨β' % α, ⟨Int.mod_modEq _ _, (hnorm _).2 ?_⟩, fun β hβ => ?_⟩
  · have hc : IsCoprime (α : ℤ) (β' % α) := by
      rw [Int.emod_def, sub_eq_add_neg, ← mul_neg]
      exact IsCoprime.add_mul_left_right h _
    refine ⟨lt_of_le_of_ne (Int.emod_nonneg _ hα0.ne') fun h0 => ?_, Int.emod_lt_of_pos _ hα0, hc⟩
    rw [← h0, isCoprime_zero_right, Int.isUnit_iff] at hc
    omega
  · obtain ⟨h0, h1, -⟩ := (hnorm β).1 hβ.2
    rw [← hβ.1, Int.emod_eq_of_lt h0.le h1]

/-- Reversing the orientation of the manifold turns `(b; (αᵢ, βᵢ))`, with `r` pairs, into
`(-b - r; (αᵢ, αᵢ - βᵢ))`, which is normalised again. -/
theorem isNormalised_reverse {I : SeifertSymbol} (hI : I.IsNormalised) :
    SeifertSymbol.IsNormalised ⟨-I.b - I.pairs.card, I.orientableBase, I.genus,
      I.pairs.map fun x => (x.1, x.1 - x.2)⟩ := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨h0, h1, h2⟩ := hI x hx
  refine ⟨sub_pos.2 h1, sub_lt_self _ h0, ?_⟩
  have := (IsCoprime.neg_right h2).add_mul_left_right 1
  simpa [sub_eq_add_neg, add_comm] using this

/-! ### Invariants -/

/-- The invariants `(-1; o, 0; (2, 1))`, which are normalised. -/
theorem hasInvariants_example :
    SphereOneTwo.fibration.HasInvariants (Manifold.sphereOrientation 3)
        ⟨-1, true, 0, {(2, 1)}⟩ ∧
      SeifertSymbol.IsNormalised ⟨-1, true, 0, {(2, 1)}⟩ := by
  refine ⟨⟨by simpa using SphereOneTwo.isOfType_base, 1, tubes, SphereOneTwo.slice, ![-1, 1],
    tubes_isTubeSystem.1, Fin.forall_fin_two.2 ⟨isPositive_regular, isPositive_singular.1⟩,
    tubes_isTubeSystem.2, Fin.forall_fin_two.2 boundaryPair_values, rfl, rfl⟩, fun x hx => ?_⟩
  rw [Multiset.mem_singleton] at hx
  subst hx
  exact ⟨by norm_num, by norm_num, Int.isCoprime_iff_gcd_eq_one.2 (by decide)⟩

/-- For the standard orientation `(-1; o, 0; (2, 1))` is the only normalised invariant. -/
theorem hasInvariants_normalised_eq (I : SeifertSymbol) (hI : I.IsNormalised)
    (h : SphereOneTwo.fibration.HasInvariants (Manifold.sphereOrientation 3) I) :
    I = ⟨-1, true, 0, {(2, 1)}⟩ := by
  obtain ⟨hB, r, V, σ, β, hV, hpos, hσ, hβ, hb, hp⟩ := h
  obtain ⟨⟨hB', -⟩, -⟩ := hasInvariants_example
  obtain ⟨he, hg⟩ := Surface.closedType_unique hB hB'
  have hn : ∀ i : Fin r, 0 < β i.succ ∧ β i.succ < ((V i.succ).α : ℤ) := fun i =>
    have hi := hI _ (hp ▸ Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩)
    ⟨hi.1, hi.2.1⟩
  have hn' : ∀ i : Fin 1, 0 < (![-1, 1] : Fin 2 → ℤ) i.succ ∧
      (![-1, 1] : Fin 2 → ℤ) i.succ < ((tubes i.succ).α : ℤ) := fun i => by
    fin_cases i
    exact ⟨one_pos, show (1 : ℤ) < 2 by norm_num⟩
  obtain ⟨h0, hp'⟩ := hV.invariants_unique (β' := ![-1, 1]) hpos hσ hβ hn tubes_isTubeSystem.1
    (Fin.forall_fin_two.2 ⟨isPositive_regular, isPositive_singular.1⟩) tubes_isTubeSystem.2
    (Fin.forall_fin_two.2 boundaryPair_values) hn'
  exact SeifertSymbol.ext (hb.trans h0) he hg ((hp.trans hp').trans rfl)

/-- Another section gives the tuple `(0; o, 0; (2, -1))`, which is not normalised. -/
theorem hasInvariants_other_section : SphereOneTwo.fibration.HasInvariants
    (Manifold.sphereOrientation 3) ⟨0, true, 0, {(2, -1)}⟩ :=
  ⟨by simpa using SphereOneTwo.isOfType_base, 1, tubes, SphereOneTwo.slicePos, ![0, -1],
    tubes_isTubeSystem.1, Fin.forall_fin_two.2 ⟨isPositive_regular, isPositive_singular.1⟩,
    SphereOneTwo.tubes_slicePos.1, Fin.forall_fin_two.2 SphereOneTwo.tubes_slicePos.2, rfl, rfl⟩

/-- The value `b = 0` of the reversed orientation is not taken. -/
theorem not_hasInvariants_wrong_b :
    ¬SphereOneTwo.fibration.HasInvariants (Manifold.sphereOrientation 3)
      ⟨0, true, 0, {(2, 1)}⟩ := fun h => by
  have := congrArg SeifertSymbol.b (hasInvariants_normalised_eq _ isNormalised_two_one h)
  simp at this

/-- The exceptional fibre is recorded whatever the choices. -/
theorem not_hasInvariants_no_pairs (b : ℤ) (g : ℕ) (ε : Bool) :
    ¬SphereOneTwo.fibration.HasInvariants (Manifold.sphereOrientation 3) ⟨b, ε, g, 0⟩ := fun h => by
  have := congrArg SeifertSymbol.pairs (hasInvariants_normalised_eq ⟨b, ε, g, 0⟩
    (fun _ hx => absurd hx (Multiset.notMem_zero _)) h)
  simp at this

/-- A non-orientable base has at least one crosscap. -/
theorem not_hasInvariants_nonorientable_zero (o : Manifold.Orientation (𝓡 3) S3) (b : ℤ)
    (m : Multiset (ℕ × ℤ)) : ¬SphereOneTwo.fibration.HasInvariants o ⟨b, false, 0, m⟩ :=
  fun h => lt_irrefl 0 (show Surface.IsNonorientableOfGenus _ 0 from h.1).1

/-- The space of fibres is a sphere, hence no non-orientable surface of any genus. -/
theorem not_hasInvariants_nonorientable (o : Manifold.Orientation (𝓡 3) S3) (b : ℤ) (g : ℕ)
    (m : Multiset (ℕ × ℤ)) : ¬SphereOneTwo.fibration.HasInvariants o ⟨b, false, g, m⟩ := fun h => by
  obtain ⟨⟨hB', -⟩, -⟩ := hasInvariants_example
  exact Bool.false_ne_true (Surface.closedType_unique h.1 hB').1

/-! ### The tuples of one fibration -/

/-- The Euler number `e = -(b + ∑ β / α)` of a tuple. -/
def eulerNumber (I : SeifertSymbol) : ℚ :=
  -(I.b + (I.pairs.map fun x => (x.2 / x.1 : ℚ)).sum)

/-- The tuples read on tori that are oriented as the boundary of the remainder, not of the tubes,
are those of the reversed orientation. -/
theorem hasOuterInvariants_neg_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {I : SeifertSymbol} :
    S.HasOuterInvariants (-o) I ↔ S.HasInvariants o I :=
  SeifertFibration.hasOuterInvariants_neg_iff

section Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {I I' : SeifertSymbol}

/-- Exactly one of the tuples of a fibration is normalised. -/
theorem existsUnique_normalised (o : Manifold.Orientation (𝓡 3) M) (S : SeifertFibration M) :
    ∃! I : SeifertSymbol, I.IsNormalised ∧ S.HasInvariants o I :=
  S.existsUnique_normalised o

/-- The tuples of a fibration have one base, one Euler number and, up to multiples of the `α`, the
same `β`; every such tuple occurs. -/
theorem hasInvariants_iff_eulerNumber_eq (h : S.HasInvariants o I) :
    S.HasInvariants o I' ↔ I'.orientableBase = I.orientableBase ∧ I'.genus = I.genus ∧
      I'.pairs.map (fun x => (x.1, x.2 % (x.1 : ℤ))) =
        I.pairs.map (fun x => (x.1, x.2 % (x.1 : ℤ))) ∧
      eulerNumber I' = eulerNumber I := by
  rw [h.iff, eulerNumber, eulerNumber, neg_inj]

/-- Fibrations with a common tuple are equivalent. -/
theorem exists_homeomorph_of_hasInvariants {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) 1 N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] {o' : Manifold.Orientation (𝓡 3) N} {S' : SeifertFibration N}
    (h : S.HasInvariants o I) (h' : S'.HasInvariants o' I) :
    ∃ k : M ≃ₜ N, o.HomeomorphPreserves o' k ∧ ∀ x y, S.fibres x y ↔ S'.fibres (k x) (k y) :=
  h.exists_homeomorph h'

/-- Reversing the orientation replaces `b` by `-b - r`, for `r` exceptional fibres, and each `β` by
`α - β`. -/
theorem hasInvariants_neg (h : S.HasInvariants o I) : S.HasInvariants (-o)
    ⟨-I.b - I.pairs.card, I.orientableBase, I.genus, I.pairs.map fun x => (x.1, x.1 - x.2)⟩ :=
  h.neg_sub

/-- The Euler number changes its sign with the orientation. -/
theorem eulerNumber_neg (h : S.HasInvariants o I) (h' : S.HasInvariants (-o) I') :
    eulerNumber I' = -eulerNumber I := by
  rw [((hasInvariants_iff_eulerNumber_eq h.neg).1 h').2.2.2, eulerNumber, eulerNumber]
  simp only [Multiset.map_map, Function.comp_def]
  push_cast
  simp only [neg_div, Multiset.sum_map_neg]
  ring

/-- Let an exceptional fibre lie in a positive fibred solid torus `D² × S¹` in which the fibres go
`α` times round the circle and turn the disc `p` times.  Its pair is `(α, β)` with `β p ≡ 1` modulo
`α`. -/
theorem exists_mem_pairs_of_tube (h : S.HasInvariants o I) {V : S.FibredTube}
    (hV : V.IsPositive o) (hα : 2 ≤ V.α) :
    ∃ β : ℤ, (V.α, β) ∈ I.pairs ∧ β * V.p ≡ 1 [ZMOD V.α] :=
  h.exists_mem_pairs hV hα

omit [ConnectedSpace M] in
/-- The normalised tuple of a fibration with a section has `b = 0` and no pairs. -/
theorem eq_zero_of_section (hI : I.IsNormalised) (h : S.HasInvariants o I)
    {s : Quotient S.fibres → M} (hs : Continuous s) (hsec : ∀ q, Quotient.mk S.fibres (s q) = q) :
    I.b = 0 ∧ I.pairs = 0 := by
  have hs' : S.IsSectionOn univ ∅ s := ⟨finite_empty, hs.continuousOn, fun q _ => hsec q⟩
  have hreg : ∀ q, q ∈ S.regularPart := fun q =>
    hs'.mem_regularPart Filter.univ_mem (notMem_empty q)
  obtain ⟨hb, hp⟩ := h.eq_of_section hI hs' fun q hq => absurd (hreg q) hq
  refine ⟨hb.trans (finsum_mem_eq_zero_of_forall_eq_zero fun q _ =>
    S.sectionIndex_eq_zero hs' (notMem_empty q)), hp.trans ?_⟩
  simp [eq_univ_iff_forall.2 hreg]

/-- Over the sphere the first homology has the order `|e| ∏ α`, as has the abelian group with the
generators `a_i`, `h` and the relations `α_i a_i + β_i h = 0` and `∑ a_i = b h`. -/
theorem card_abelianization {b : ℤ} {m : Multiset (ℕ × ℤ)} (h : S.HasInvariants o ⟨b, true, 0, m⟩)
    (x : M) : (Nat.card (Abelianization (FundamentalGroup M x)) : ℚ) =
      |eulerNumber ⟨b, true, 0, m⟩| * (m.map fun x => (x.1 : ℚ)).prod := by
  rw [eulerNumber, abs_neg]
  exact h.card_abelianization x

end Closed

/-! ### The 3-sphere -/

/-- The fibres of `S` are the orbits of `θ • (u, v) = (θ ^ a u, θ ^ b v)` on the unit sphere of
`ℂ² = ℝ⁴`. -/
def HasWeights (S : SeifertFibration S3) (a b : ℤ) : Prop :=
  ∀ x y, S.fibres x y ↔ ∃ θ : Circle, (⟨y.1 0, y.1 1⟩ : ℂ) = (θ ^ a : Circle) * ⟨x.1 0, x.1 1⟩ ∧
    (⟨y.1 2, y.1 3⟩ : ℂ) = (θ ^ b : Circle) * ⟨x.1 2, x.1 3⟩

/-- There is such a fibration for coprime weights. -/
theorem exists_hasWeights {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ S, HasWeights S a b :=
  exists_seifertFibration_sphere hab ha hb

/-- The weights of the fibration with one exceptional fibre are `1` and `-2`. -/
theorem hasWeights_fibration : HasWeights SphereOneTwo.fibration 1 (-2) :=
  (exists_seifertFibration_sphere (a := 1) (b := -2) isCoprime_one_left one_ne_zero
    (by norm_num)).choose_spec

/-- **All fibrations of the 3-sphere with weights**: for the standard orientation the tuples are
those over the sphere with the multiplicities `|a|` and `|b|`, as far as these are not `1`, and the
Euler number `-1 / (a b)`. -/
theorem hasInvariants_iff_of_hasWeights {S : SeifertFibration S3} {a b : ℤ} (hab : IsCoprime a b)
    (ha : a ≠ 0) (hb : b ≠ 0) (hS : HasWeights S a b) (I : SeifertSymbol) :
    S.HasInvariants (Manifold.sphereOrientation 3) I ↔ I.orientableBase = true ∧ I.genus = 0 ∧
      I.pairs.map Prod.fst = ({a.natAbs, b.natAbs} : Multiset ℕ).filter (· ≠ 1) ∧
      eulerNumber I = -1 / (a * b) := by
  rw [WeightedAction.hasInvariants_iff hS hab ha hb, eulerNumber, neg_div, neg_inj]

/-- **The Hopf fibration** of the standard sphere has `b = 1`, its Euler number being `-1`. -/
theorem hasInvariants_hopf {S : SeifertFibration S3} (hS : HasWeights S 1 1) (b : ℤ) :
    S.HasInvariants (Manifold.sphereOrientation 3) ⟨b, true, 0, 0⟩ ↔ b = 1 := by
  rw [hasInvariants_iff_of_hasWeights isCoprime_one_left one_ne_zero one_ne_zero hS, eulerNumber]
  simp [Multiset.filter_singleton]

/-- The tuple `(-1; o, 0; (2, 1), (7, 4))` is normalised. -/
theorem isNormalised_two_seven : SeifertSymbol.IsNormalised ⟨-1, true, 0, {(2, 1), (7, 4)}⟩ := by
  intro x hx
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨by norm_num, by norm_num, Int.isCoprime_iff_gcd_eq_one.2 (by decide)⟩
  · exact ⟨by norm_num, by norm_num, Int.isCoprime_iff_gcd_eq_one.2 (by decide)⟩

/-- With the weights `2` and `7` the fibre of multiplicity seven has `β = 4`, the inverse modulo
seven of the number `2` of turns of the disc, and `β = 3` for the reversed orientation. -/
theorem hasInvariants_two_seven {S : SeifertFibration S3} (hS : HasWeights S 2 7)
    {I : SeifertSymbol} (hI : I.IsNormalised) :
    (S.HasInvariants (Manifold.sphereOrientation 3) I ↔ I = ⟨-1, true, 0, {(2, 1), (7, 4)}⟩) ∧
      (S.HasInvariants (-Manifold.sphereOrientation 3) I ↔
        I = ⟨-1, true, 0, {(2, 1), (7, 3)}⟩) := by
  have : ConnectedSpace S3 := Manifold.connectedSpace_sphere 3
  have h : S.HasInvariants (Manifold.sphereOrientation 3) ⟨-1, true, 0, {(2, 1), (7, 4)}⟩ := by
    rw [hasInvariants_iff_of_hasWeights (by norm_num) two_ne_zero (by norm_num) hS]
    refine ⟨rfl, rfl, by decide, ?_⟩
    norm_num [eulerNumber]
  have h' : S.HasInvariants (-Manifold.sphereOrientation 3) ⟨-1, true, 0, {(2, 1), (7, 3)}⟩ := by
    simpa using hasInvariants_neg h
  have hn : SeifertSymbol.IsNormalised ⟨-1, true, 0, {(2, 1), (7, 3)}⟩ := by
    simpa using isNormalised_reverse isNormalised_two_seven
  exact ⟨⟨fun hI' => (S.existsUnique_normalised _).unique ⟨hI, hI'⟩ ⟨isNormalised_two_seven, h⟩,
    fun e => e ▸ h⟩, fun hI' => (S.existsUnique_normalised _).unique ⟨hI, hI'⟩ ⟨hn, h'⟩,
    fun e => e ▸ h'⟩

/-! ### Bases -/

/-- The tuples that occur over the sphere are those with coprime pairs and `α ≥ 2`. -/
theorem exists_hasInvariants_iff (b : ℤ) (m : Multiset (ℕ × ℤ)) :
    (∃ (M : BordismB.ClosedOrientedManifold 3) (S : SeifertFibration M.carrier),
      ConnectedSpace M.carrier ∧ S.HasInvariants M.orientation ⟨b, true, 0, m⟩) ↔
      ∀ x ∈ m, 2 ≤ x.1 ∧ IsCoprime (x.1 : ℤ) x.2 := by
  constructor
  · rintro ⟨M, S, _, h⟩ x hx
    exact h.two_le_and_isCoprime hx
  · intro h
    have hm : ∀ i, m.toList.get i ∈ m := fun i => Multiset.mem_toList.1 (List.get_mem _ i)
    obtain ⟨M, S, hM, hS, -⟩ := SeifertFibration.exists_hasInvariants b
      (fun i => (h _ (hm i)).1) fun i => (h _ (hm i)).2
    refine ⟨M, S, inferInstance, ?_⟩
    rwa [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList] at hS

/-- The half-turn manifold, a flat 3-manifold, is fibred over the Klein bottle, with a section, and
over the sphere with four exceptional fibres. -/
theorem hasInvariants_halfTurn (o : Manifold.Orientation (𝓡 3) Manifold.HalfTurn) :
    (∃ S : SeifertFibration Manifold.HalfTurn, S.HasInvariants o ⟨0, false, 2, 0⟩) ∧
      ∃ S : SeifertFibration Manifold.HalfTurn,
        S.HasInvariants o ⟨-2, true, 0, {(2, 1), (2, 1), (2, 1), (2, 1)}⟩ := by
  obtain ⟨S, -, h⟩ := FurtherTheory.halfTurn_kleinSymbol o
  obtain ⟨S', -, h'⟩ := FurtherTheory.halfTurn_sphereSymbol o
  exact ⟨⟨S, h⟩, S', h'⟩

/-- The Hantzsche–Wendt manifold is fibred over the projective plane with two exceptional fibres. -/
theorem hasInvariants_hantzscheWendt (o : Manifold.Orientation (𝓡 3) Manifold.HantzscheWendt) :
    ∃ S : SeifertFibration Manifold.HantzscheWendt,
      S.HasInvariants o ⟨-1, false, 1, {(2, 1), (2, 1)}⟩ := by
  obtain ⟨S, -, h⟩ := FurtherTheory.hantzscheWendt_symbol o
  exact ⟨S, h⟩

end

end Manifold3.SeifertTests
