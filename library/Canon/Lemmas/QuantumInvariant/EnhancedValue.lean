/-
The quantum `(g, V)` invariant of a link through the enhanced Yang–Baxter operator: values,
uniqueness, existence and invariance.
-/
import Canon.Lemmas.QuantumInvariant.EnhancedOperator
import Canon.Lemmas.QuantumInvariant.EnhancedSl2
import Canon.Lemmas.QuantumInvariant.HighestWeightSumExists
import Canon.Lemmas.QuantumInvariant.KnotValueExists
import Canon.QuantumInvariant.EnhancedValue

/-!
# The quantum `(g, V)` invariant of a link: values

The relation `QuantumInvariant.IsEnhancedValue C s wt L x` says that `x` is the value on the
link `L` of the invariant of the enhanced Yang–Baxter operator of the irreducible module of
highest weight `wt`. Here the relation is turned into a function of the link.

## Main results

* `QuantumInvariant.IsEnhancedValue.eq_deframe_wordTrace`: a value is the state sum of any
  irreducible module of the highest weight on any braid word whose closure is the link: the
  normalised trace of the tensor power of `K_{-2ρ}` times the operator of the word read backwards.
* `QuantumInvariant.IsEnhancedValue.unique`: a link has at most one value.
* `QuantumInvariant.IsEnhancedValue.exists_of_isDominant`: every link has a value, when the
  Cartan datum is of finite type, the weight is dominant and `s` is not a root of unity.
* `QuantumInvariant.IsEnhancedValue.of_equivalent`: equivalent links have the same values.
* `QuantumInvariant.IsEnhancedValue.isDominant`: a weight with a value is dominant.
* `QuantumInvariant.IsEnhancedValue.iff_isKnotValue`: for a knot that closes a braid word, the
  values are those of the quantum invariant `QuantumInvariant.IsKnotValue` of the knot that
  closes the word read backwards.
* `QuantumInvariant.IsEnhancedValue.of_isClosure_one_typeA_one`,
  `QuantumInvariant.IsEnhancedValue.of_isClosure_sq_typeA_one`: for quantum `sl₂` and its module
  of dimension two, the values of the unlinks and of the Hopf link.
-/

open scoped Manifold

namespace QuantumInvariant

open QuantumGroup QuantumGroup.CartanDatum YangBaxter IsLinkValue

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {s : ℂˣ} {wt : I → ℤ}

/-- An endomorphism of `ℂ^N ⊗ ℂ^N` with a given matrix in the basis `e_i ⊗ e_j`. -/
theorem eq_ofPairMatrix_of_toMatrix {N : ℕ}
    {f : Module.End ℂ (TensorProduct ℂ (Fin N → ℂ) (Fin N → ℂ))}
    {c : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
    (h : LinearMap.toMatrix ((Pi.basisFun ℂ (Fin N)).tensorProduct (Pi.basisFun ℂ (Fin N)))
      ((Pi.basisFun ℂ (Fin N)).tensorProduct (Pi.basisFun ℂ (Fin N))) f = c) :
    f = ofPairMatrix c := by
  rw [← h]
  exact (Matrix.toLin_toMatrix _ _ f).symm

/-- An endomorphism of `ℂ^N` with a given matrix. -/
theorem eq_toLin'_of_toMatrix' {N : ℕ} {f : Module.End ℂ (Fin N → ℂ)}
    {G : Matrix (Fin N) (Fin N) ℂ} (h : LinearMap.toMatrix' f = G) : f = Matrix.toLin' G := by
  rw [← h, Matrix.toLin'_toMatrix']

namespace IsEnhancedValue

variable {m : ℕ} {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {x y : ℂ}

/-- A value of the quantum `(g, V)` invariant exists only for a Cartan datum of finite type. -/
theorem isFiniteType (h : IsEnhancedValue C s wt L x) : C.IsFiniteType :=
  h.1

/-- A value of the quantum `(g, V)` invariant exists only when `s` is not a root of unity. -/
theorem not_isOfFinOrder (h : IsEnhancedValue C s wt L x) : ¬ IsOfFinOrder s :=
  h.2.1

/-- A value of the quantum `(g, V)` invariant exists only for a dominant weight: the weight is
the highest weight of a module of finite dimension. -/
theorem isDominant (h : IsEnhancedValue C s wt L x) : C.IsDominant wt := by
  obtain ⟨hC, hs, N, ρ, w₀, E, n, β, hN, hρ, -⟩ := h
  intro i
  exact hρ.nonneg (pow_index_pow_ne_one C s hC hs) (⟨0, Nat.pos_of_ne_zero hN⟩ : Fin N) i

/-- **The value on a closed braid.** A value of the quantum `(g, V)` invariant of a link is the
state sum of any irreducible module `ρ` of the highest weight on any braid word `u` whose
closure is a link equivalent to the given one: the trace of the tensor power of `K_{-2ρ}` times
the operator of the word read backwards, times `s ^ (-D c w(u))`. -/
theorem eq_deframe_wordTrace (h : IsEnhancedValue C s wt L x) {N : ℕ} (hN : 0 < N)
    (ρ : Uq ℂ (s ^ C.index) (RootDatum.rootLattice C) →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (hρ : IsHighestWeightSum C s ρ fun _ => wt) (w₀ : List I) (hw₀ : C.IsLongestWord w₀) {n : ℕ}
    (u : List (Fin (n - 1) × Bool))
    (hu : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk u)) L') (hL : L.Equivalent L') :
    x = IsKnotValue.deframe C s wt (wordWrithe u) (wordTrace C s ρ w₀ u.reverse) := by
  obtain ⟨hC, hs, N₁, ρ₁, w₁, E, n₁, β, hN₁, hρ₁, hw₁, hR, hμ, hb, hβ, rfl⟩ := h
  have hq := pow_index_pow_ne_one C s hC hs
  obtain ⟨E', hR', hμ', -, hb'⟩ := exists_enhancedOperator C s hq wt ρ hρ w₀ hw₀
  rw [enhancedOperator_invariant_eq C s hq wt (Nat.pos_of_ne_zero hN₁) hN ρ₁ ρ hρ₁ hρ w₁ w₀ hw₁
    hw₀ E E' (eq_ofPairMatrix_of_toMatrix hR) (eq_toLin'_of_toMatrix' hμ) hb hR' hμ' hb' hβ hu hL,
    enhancedOperator_invariant_mk C s hq wt hN ρ hρ w₀ hw₀ E' hR' hμ' hb' u]

/-- **Invariance.** Equivalent oriented links have the same values of the quantum `(g, V)`
invariant. -/
theorem of_equivalent (h : IsEnhancedValue C s wt L x) (hL : L.Equivalent L') :
    IsEnhancedValue C s wt L' x := by
  obtain ⟨hC, hs, N, ρ, w₀, E, n, β, hN, hρ, hw₀, hR, hμ, hb, hβ, hx⟩ := h
  exact ⟨hC, hs, N, ρ, w₀, E, n, β, hN, hρ, hw₀, hR, hμ, hb, hβ.of_equivalent hL, hx⟩

/-- Isotopic links have the same values of the quantum `(g, V)` invariant. -/
theorem of_isotopic (h : IsEnhancedValue C s wt L x) (hL : L.IsotopicB L') :
    IsEnhancedValue C s wt L' x := by
  obtain ⟨hC, hs, N, ρ, w₀, E, n, β, hN, hρ, hw₀, hR, hμ, hb, hβ, hx⟩ := h
  exact ⟨hC, hs, N, ρ, w₀, E, n, β, hN, hρ, hw₀, hR, hμ, hb, hβ.of_isotopic hL, hx⟩

/-- **Uniqueness.** Equivalent links have at most one value of the quantum `(g, V)` invariant
between them: the value does not depend on the module, on the reduced word of the longest
element or on the braid. -/
theorem eq_of_equivalent (h : IsEnhancedValue C s wt L x) (h' : IsEnhancedValue C s wt L' y)
    (hL : L.Equivalent L') : x = y := by
  obtain ⟨hC, hs, N, ρ, w₀, E, n, β, hN, hρ, hw₀, hR, hμ, hb, hβ, rfl⟩ := h
  obtain ⟨-, -, N', ρ', w₀', E', n', β', hN', hρ', hw₀', hR', hμ', hb', hβ', rfl⟩ := h'
  exact enhancedOperator_invariant_eq C s (pow_index_pow_ne_one C s hC hs) wt
    (Nat.pos_of_ne_zero hN) (Nat.pos_of_ne_zero hN') ρ ρ' hρ hρ' w₀ w₀' hw₀ hw₀' E E'
    (eq_ofPairMatrix_of_toMatrix hR) (eq_toLin'_of_toMatrix' hμ) hb
    (eq_ofPairMatrix_of_toMatrix hR') (eq_toLin'_of_toMatrix' hμ') hb' hβ hβ' hL

/-- A link has at most one value of the quantum `(g, V)` invariant. -/
theorem unique (h : IsEnhancedValue C s wt L x) (h' : IsEnhancedValue C s wt L y) : x = y :=
  h.eq_of_equivalent h' (Knot.Link.Equivalent.refl L)

/-- **The value of a closed braid word.** For a Cartan datum of finite type, a unit `s` that is
not a root of unity, and an irreducible module `ρ` of highest weight `wt`, the state sum of the
module on a braid word is a value of the quantum `(g, V)` invariant of every closure of the
word. -/
theorem of_isClosure_mk (hC : C.IsFiniteType) (hs : ¬ IsOfFinOrder s) {N : ℕ} (hN : 0 < N)
    (ρ : Uq ℂ (s ^ C.index) (RootDatum.rootLattice C) →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (hρ : IsHighestWeightSum C s ρ fun _ => wt) (w₀ : List I) (hw₀ : C.IsLongestWord w₀) {n : ℕ}
    (u : List (Fin (n - 1) × Bool))
    (hu : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk u)) L) :
    IsEnhancedValue C s wt L
      (IsKnotValue.deframe C s wt (wordWrithe u) (wordTrace C s ρ w₀ u.reverse)) := by
  have hq := pow_index_pow_ne_one C s hC hs
  obtain ⟨E, hR, hμ, -, hb⟩ := exists_enhancedOperator C s hq wt ρ hρ w₀ hw₀
  refine ⟨hC, hs, N, ρ, w₀, E, n, _, hN.ne', hρ, hw₀, ?_, ?_, hb, hu,
    (enhancedOperator_invariant_mk C s hq wt hN ρ hρ w₀ hw₀ E hR hμ hb u).symm⟩
  · rw [hR]
    exact LinearMap.toMatrix_toLin _ _ _
  · rw [hμ, LinearMap.toMatrix'_toLin']

/-- **Existence.** For a Cartan datum of finite type, a dominant weight and a unit `s` that is
not a root of unity, every link has a value of the quantum `(g, V)` invariant. -/
theorem exists_of_isDominant (hC : C.IsFiniteType) (hs : ¬ IsOfFinOrder s)
    (hwt : C.IsDominant wt) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    ∃ x : ℂ, IsEnhancedValue C s wt L x := by
  obtain ⟨N, ρ, hN, hρ⟩ :=
    exists_isHighestWeightSum_const C s hC (pow_index_pow_ne_one C s hC hs) hwt
  obtain ⟨w₀, hw₀⟩ := hC.exists_isLongestWord
  obtain ⟨n, u, hu⟩ := Braid.exists_isClosure_mk L
  exact ⟨_, of_isClosure_mk hC hs hN ρ hρ w₀ hw₀ u hu⟩

/-- **The quantum `(g, V)` invariant is a function of the link**: a link has exactly one value
when the Cartan datum is of finite type, the weight is dominant and `s` is not a root of unity,
and no value otherwise. -/
theorem existsUnique_iff (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    (∃! x : ℂ, IsEnhancedValue C s wt L x) ↔
      C.IsFiniteType ∧ ¬ IsOfFinOrder s ∧ C.IsDominant wt := by
  constructor
  · rintro ⟨x, hx, -⟩
    exact ⟨hx.isFiniteType, hx.not_isOfFinOrder, hx.isDominant⟩
  · rintro ⟨hC, hs, hwt⟩
    obtain ⟨x, hx⟩ := exists_of_isDominant hC hs hwt L
    exact ⟨x, hx, fun y hy => hy.unique hx⟩

end IsEnhancedValue

/-- The writhe of a braid word read backwards is the writhe of the word. -/
theorem wordWrithe_reverse {n : ℕ} (u : List (Fin (n - 1) × Bool)) :
    wordWrithe u.reverse = wordWrithe u := by
  unfold wordWrithe
  rw [Braid.BraidGroup.toAdd_exponentSum_mk, Braid.BraidGroup.toAdd_exponentSum_mk,
    List.countP_reverse, List.countP_reverse]

/-- A knot with a value of the quantum invariant `θ` has one only for a Cartan datum of finite
type, a unit that is not a root of unity and a dominant weight. -/
theorem IsKnotValue.isFiniteType_and_isDominant {κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {x : ℂ} (h : IsKnotValue C s wt κ x) :
    C.IsFiniteType ∧ ¬ IsOfFinOrder s ∧ C.IsDominant wt := by
  obtain ⟨L, y, -, ⟨hs, n, w, e, -, N, ρ, col, hρ, hcol, w₀, hw₀, -⟩, -⟩ := h
  refine ⟨hw₀.isFiniteType, hs, fun i => ?_⟩
  obtain ⟨a, ha⟩ := hcol 0
  have h0 := hρ.nonneg (pow_index_pow_ne_one C s hw₀.isFiniteType hs) a i
  rwa [ha] at h0

/-- **Comparison with the quantum invariant of a knot.** For a knot `κ` that closes a braid
word `u`, the values of the quantum `(g, V)` invariant of `κ` are the values of the quantum
invariant `θ` of `QuantumInvariant.IsKnotValue` on a knot `κ'` that closes the word `u` read
backwards: the representation of the braid group of an enhanced Yang–Baxter operator composes
the operators of the letters in the order opposite to that of the state sum of `θ`. -/
theorem IsEnhancedValue.iff_isKnotValue {κ κ' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {n : ℕ} (u : List (Fin (n - 1) × Bool))
    (hu : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk u)) κ)
    (hu' : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk u.reverse)) κ') {x : ℂ} :
    IsEnhancedValue C s wt κ x ↔ IsKnotValue C s wt κ' x := by
  have key : ∀ {x y : ℂ}, IsEnhancedValue C s wt κ x → IsKnotValue C s wt κ' y → x = y := by
    intro x y hx hy
    have hq := pow_index_pow_ne_one C s hx.isFiniteType hx.not_isOfFinOrder
    obtain ⟨N, ρ, hN, hρ⟩ := exists_isHighestWeightSum_const C s hx.isFiniteType hq hx.isDominant
    obtain ⟨w₀, hw₀⟩ := hx.isFiniteType.exists_isLongestWord
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    rw [hx.eq_deframe_wordTrace hN ρ hρ w₀ hw₀ u hu (Knot.Link.Equivalent.refl κ),
      hy.eq_deframe_wordTrace C s wt ρ hρ w₀ hw₀ u.reverse hu', wordWrithe_reverse]
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := IsKnotValue.exists_of_isDominant C s hx.isFiniteType hx.not_isOfFinOrder
      hx.isDominant κ'
    rwa [key hx hy]
  · intro hy
    obtain ⟨hC, hs, hwt⟩ := hy.isFiniteType_and_isDominant
    obtain ⟨x', hx'⟩ := IsEnhancedValue.exists_of_isDominant hC hs hwt κ
    rwa [← key hx' hy]

/-- **The value of an unlink for quantum `sl₂`.** A link that closes the trivial braid on `n`
strands has the value `(v + v⁻¹) ^ n` of the quantum `(sl₂, V₂)` invariant, with `v = s ^ 2`. -/
theorem IsEnhancedValue.of_isClosure_one_typeA_one (s : ℂˣ) (hs : ¬ IsOfFinOrder s) {n m : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : Braid.IsClosure (1 : Braid.BraidGroup n) L) :
    IsEnhancedValue (typeA 1) s (fun _ => 1) L
      ((((s ^ (2 : ℤ) : ℂˣ) : ℂ) + ((s ^ (-2 : ℤ) : ℂˣ) : ℂ)) ^ n) := by
  obtain ⟨ρ, E, hρ, hR, hμ, -, hb, h1⟩ := exists_enhancedOperator_typeA_one s hs
  refine ⟨isLongestWord_typeA_one.isFiniteType, hs, 2, ρ, [0], E, n, 1, two_ne_zero, hρ,
    isLongestWord_typeA_one, ?_, ?_, hb, hL, ?_⟩
  · rw [hR]
    exact LinearMap.toMatrix_toLin _ _ _
  · rw [hμ, LinearMap.toMatrix'_toLin']
  · rw [E.invariant_one, ← h1, E.invariant_one, pow_one]

/-- **The value of the Hopf link for quantum `sl₂`.** A link that closes the braid `σ₀²` on two
strands has the value `1 + q⁻¹ + q⁻² + q⁻³` of the quantum `(sl₂, V₂)` invariant, with
`q = s ^ 4`. -/
theorem IsEnhancedValue.of_isClosure_sq_typeA_one (s : ℂˣ) (hs : ¬ IsOfFinOrder s) {m : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : Braid.IsClosure (Braid.BraidGroup.mk 2
      (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true)])) L) :
    IsEnhancedValue (typeA 1) s (fun _ => 1) L
      (1 + ((s ^ (-4 : ℤ) : ℂˣ) : ℂ) + ((s ^ (-8 : ℤ) : ℂˣ) : ℂ) +
        ((s ^ (-12 : ℤ) : ℂˣ) : ℂ)) := by
  obtain ⟨ρ, E, hρ, hR, hμ, hb, h1⟩ := exists_enhancedOperator_typeA_one_sq s hs
  refine ⟨isLongestWord_typeA_one.isFiniteType, hs, 2, ρ, [0], E, 2, _, two_ne_zero, hρ,
    isLongestWord_typeA_one, ?_, ?_, hb, hL, h1.symm⟩
  · rw [hR]
    exact LinearMap.toMatrix_toLin _ _ _
  · rw [hμ, LinearMap.toMatrix'_toLin']

end QuantumInvariant
