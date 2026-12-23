import Canon.Other.Proofs.Lemmas.FiniteType.BraidClosure.CycleBraid
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.GammaEquivalence
import Canon.Other.Proofs.Lemmas.GroupTheory.LowerCentralLie
import Canon.Other.Proofs.Lemmas.Knot.Tie.ConnectedSum

/-!
# The group of knots up to pure braid commutators

Knot types, up to the passage from a closure of `β` to one of `β c` with `c` deep in the lower
central series of the pure braids, form an abelian group under connected sum: a braid times its
inverse on a further block closes to a knot of a braid one step deeper.

## Main definitions

* `Canon.IsCommutatorMove`: one passage from `β` to `β c`.
* `Canon.CommutatorClass`: the classes of knot types.

## Main results

* `Canon.CommutatorClass.mk_sum`
* `Canon.CommutatorClass.instAddCommGroup`
-/

namespace Canon

namespace BraidGroup

open scoped commutatorElement

variable {m n : ℕ} {j : ℕ}

theorem lowerCentralSeries_le_pure (j n : ℕ) :
    (pureBraidGroup n).lowerCentralSeries j ≤ pureBraidGroup n :=
  Subgroup.lowerCentralSeries_le_self _ j

instance normal_lowerCentralSeries_pure (j n : ℕ) :
    ((pureBraidGroup n).lowerCentralSeries j).Normal := by
  have : (pureBraidGroup n).Normal := MonoidHom.normal_ker _
  induction j with
  | zero => simpa
  | succ j ih => rw [Subgroup.lowerCentralSeries_succ]; infer_instance

/-- Conjugates of deep pure braids are as deep. -/
theorem conj_mem_lowerCentralSeries {c : BraidGroup n}
    (hc : c ∈ (pureBraidGroup n).lowerCentralSeries j) (a : BraidGroup n) :
    a * c * a⁻¹ ∈ (pureBraidGroup n).lowerCentralSeries j :=
  (normal_lowerCentralSeries_pure j n).conj_mem c hc a

/-- The commutator of pure braids of depths `i` and `j` has depth `i + j + 1`. -/
theorem commutator_mem_lowerCentralSeries_pure {i : ℕ} {a b : BraidGroup n}
    (ha : a ∈ (pureBraidGroup n).lowerCentralSeries i)
    (hb : b ∈ (pureBraidGroup n).lowerCentralSeries j) :
    ⁅a, b⁆ ∈ (pureBraidGroup n).lowerCentralSeries (i + j + 1) := by
  rw [← Subgroup.top_subtype_lowerCentralSeries] at ha hb ⊢
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  exact ⟨⁅x, y⁆, commutator_mem_lowerCentralSeries hx hy le_rfl, map_commutatorElement _ _ _⟩

/-- Homomorphisms that keep pure braids pure keep their depth. -/
theorem map_mem_lowerCentralSeries {f : BraidGroup m →* BraidGroup n}
    (hf : ∀ x ∈ pureBraidGroup m, f x ∈ pureBraidGroup n) {c : BraidGroup m}
    (hc : c ∈ (pureBraidGroup m).lowerCentralSeries j) :
    f c ∈ (pureBraidGroup n).lowerCentralSeries j := by
  refine Subgroup.lowerCentralSeries_mono j (show (pureBraidGroup m).map f ≤ pureBraidGroup n by
    rintro _ ⟨x, hx, rfl⟩; exact hf x hx) ?_
  show f c ∈ ((pureBraidGroup m).map f).lowerCentralSeries j
  rw [← Subgroup.map_lowerCentralSeries]
  exact Subgroup.mem_map_of_mem f hc

theorem inclusion_mem_lowerCentralSeries (h : m ≤ n) {c : BraidGroup m}
    (hc : c ∈ (pureBraidGroup m).lowerCentralSeries j) :
    inclusion h c ∈ (pureBraidGroup n).lowerCentralSeries j :=
  map_mem_lowerCentralSeries (fun _ hx => inclusion_mem_pure h hx) hc

theorem shift_mem_lowerCentralSeries {i : ℕ} (h : i + m ≤ n) {c : BraidGroup m}
    (hc : c ∈ (pureBraidGroup m).lowerCentralSeries j) :
    shift i h c ∈ (pureBraidGroup n).lowerCentralSeries j :=
  map_mem_lowerCentralSeries (fun _ hx => shift_mem_pureBraidGroup h hx) hc

end BraidGroup

open BraidGroup
open scoped commutatorElement

/-- Some knots of the two types close braids `β` and `β c`, where `c` is in the term `k` of the
lower central series of the pure braids, counted from zero. -/
def IsCommutatorMove (k : ℕ) (k₁ k₂ : KnotType) : Prop :=
  ∃ (K₁ K₂ : Knot) (n : ℕ) (β c : BraidGroup n), K₁.type = k₁ ∧ K₂.type = k₂ ∧
    c ∈ (pureBraidGroup n).lowerCentralSeries k ∧ IsClosure β K₁.1 ∧ IsClosure (β * c) K₂.1

/-- Knot types up to commutator moves. -/
def CommutatorClass (k : ℕ) : Type := Quot (IsCommutatorMove k)

namespace CommutatorClass

variable {k : ℕ}

/-- The class of a knot type. -/
def ofType (k : ℕ) (t : KnotType) : CommutatorClass k := Quot.mk _ t

/-- The class of a knot. -/
def mk (k : ℕ) (K : Knot) : CommutatorClass k := ofType k K.type

theorem mk_eq_of_isClosure {n : ℕ} {β : BraidGroup n} {K K' : Knot} (h : IsClosure β K.1)
    (h' : IsClosure β K'.1) : mk k K = mk k K' :=
  congrArg (Quot.mk _) (Knot.type_eq_iff.2
    (MarkovEquivalent.isIsotopic (Relation.EqvGen.refl _) h h'))

theorem mk_eq_of_commutator {n : ℕ} {β c : BraidGroup n} {K K' : Knot}
    (hc : c ∈ (pureBraidGroup n).lowerCentralSeries k) (h : IsClosure β K.1)
    (h' : IsClosure (β * c) K'.1) : mk k K = mk k K' :=
  Quot.sound ⟨K, K', n, β, c, rfl, rfl, hc, h, h'⟩

theorem ind {p : CommutatorClass k → Prop} (h : ∀ K, p (mk k K)) (a : CommutatorClass k) :
    p a := by
  induction a using Quot.ind with
  | mk t => exact Quotient.inductionOn t h

/-- A commutator move of a summand is one of the sum. -/
theorem isCommutatorMove_sum {K₁ K₁' K₂ L L' : Knot}
    (h : IsCommutatorMove k K₁.type K₁'.type) (hL : K₁.IsConnectedSum K₂ L)
    (hL' : K₁'.IsConnectedSum K₂ L') : IsCommutatorMove k L.type L'.type := by
  obtain ⟨J₁, J₂, n, β, c, e₁, e₂, hc, h₁, h₂⟩ := h
  have h₁' : IsClosure β K₁.1 := by
    obtain ⟨w, hw, hr⟩ := h₁; exact ⟨w, hw, hr.of_isIsotopic (Knot.type_eq_iff.1 e₁)⟩
  have h₂' : IsClosure (β * c) K₁'.1 := by
    obtain ⟨w, hw, hr⟩ := h₂; exact ⟨w, hw, hr.of_isIsotopic (Knot.type_eq_iff.1 e₂)⟩
  obtain ⟨n, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by have := h₁'.sameCycle.1; omega⟩
  obtain ⟨m, p, -, hp⟩ := exists_isClosure_cycleBraid K₂
  exact ⟨L, L', _, _, shift m (show m + (n + 1) ≤ n + 1 + m by omega) c, rfl, rfl,
    shift_mem_lowerCentralSeries _ hc, isClosure_splice h₁' hp hL,
    by simpa [mul_assoc] using isClosure_splice h₂' hp hL'⟩

/-- The type of a connected sum depends on the types of the summands alone. -/
theorem type_sum_eq {K₁ K₂ K K₁' K₂' K' : Knot} (h : K₁.IsConnectedSum K₂ K)
    (h' : K₁'.IsConnectedSum K₂' K') (e₁ : K₁.type = K₁'.type) (e₂ : K₂.type = K₂'.type) :
    K.type = K'.type := by
  obtain ⟨n, p, -, h₁⟩ := exists_isClosure_cycleBraid K₁
  obtain ⟨m, q, -, h₂⟩ := exists_isClosure_cycleBraid K₂
  obtain ⟨u, hu, hr⟩ := id h₁
  obtain ⟨v, hv, hs⟩ := id h₂
  exact Knot.type_eq_iff.2 (MarkovEquivalent.isIsotopic (Relation.EqvGen.refl _)
    (isClosure_splice h₁ h₂ h)
    (isClosure_splice ⟨u, hu, hr.of_isIsotopic (Knot.type_eq_iff.1 e₁)⟩
      ⟨v, hv, hs.of_isIsotopic (Knot.type_eq_iff.1 e₂)⟩ h'))

/-- The type of a connected sum of two knot types. -/
noncomputable def sumType (s t : KnotType) : KnotType :=
  (Knot.exists_isConnectedSum s.out t.out).choose.type

theorem sumType_type {K₁ K₂ K : Knot} (h : K₁.IsConnectedSum K₂ K) :
    sumType K₁.type K₂.type = K.type :=
  type_sum_eq (Knot.exists_isConnectedSum K₁.type.out K₂.type.out).choose_spec h
    (Quotient.out_eq _) (Quotient.out_eq _)

theorem sumType_comm (s t : KnotType) : sumType s t = sumType t s := by
  induction s using Quotient.inductionOn with
  | h K₁ =>
    induction t using Quotient.inductionOn with
    | h K₂ =>
      obtain ⟨K, h⟩ := Knot.exists_isConnectedSum K₁ K₂
      exact (sumType_type h).trans (sumType_type (Link.IsConnectedSum.comm h)).symm

theorem isCommutatorMove_sumType {s s' : KnotType} (h : IsCommutatorMove k s s') (t : KnotType) :
    IsCommutatorMove k (sumType s t) (sumType s' t) := by
  rw [← Quotient.out_eq s, ← Quotient.out_eq s'] at h
  exact isCommutatorMove_sum h (Knot.exists_isConnectedSum s.out t.out).choose_spec
    (Knot.exists_isConnectedSum s'.out t.out).choose_spec

noncomputable instance : Add (CommutatorClass k) where
  add := Quot.lift₂ (fun s t => Quot.mk _ (sumType s t))
    (fun s t t' h => Quot.sound (by
      rw [sumType_comm s t, sumType_comm s t']
      exact isCommutatorMove_sumType h s))
    fun s s' t h => Quot.sound (isCommutatorMove_sumType h t)

/-- The class of a connected sum is the sum of the classes. -/
theorem mk_sum {K₁ K₂ K : Knot} (h : K₁.IsConnectedSum K₂ K) :
    mk k K₁ + mk k K₂ = mk k K :=
  congrArg (Quot.mk _) (sumType_type h)

noncomputable instance : Zero (CommutatorClass k) :=
  ⟨mk k exists_isClosure_one_cycleBraid.choose⟩

theorem mk_eq_zero_of_isClosure {n : ℕ} {K : Knot} (h : IsClosure (cycleBraid (n + 1)) K.1) :
    mk k K = 0 :=
  mk_eq_of_isClosure h (exists_isClosure_one_cycleBraid.choose_spec n)

noncomputable instance instAddCommMonoid : AddCommMonoid (CommutatorClass k) where
  add := (· + ·)
  zero := 0
  nsmul := nsmulRec
  add_comm a b := by
    induction a using ind with
    | h K₁ =>
      induction b using ind with
      | h K₂ =>
        obtain ⟨K, h⟩ := Knot.exists_isConnectedSum K₁ K₂
        exact (mk_sum h).trans (mk_sum (Link.IsConnectedSum.comm h)).symm
  add_assoc a b c := by
    induction a using ind with
    | h K₁ =>
      induction b using ind with
      | h K₂ =>
        induction c using ind with
        | h K₃ =>
          obtain ⟨A, hA⟩ := Knot.exists_isConnectedSum K₁ K₂
          obtain ⟨B, hB⟩ := Knot.exists_isConnectedSum K₂ K₃
          obtain ⟨C, hC⟩ := Knot.exists_isConnectedSum A K₃
          obtain ⟨D, hD⟩ := Knot.exists_isConnectedSum K₁ B
          rw [mk_sum hA, mk_sum hB, mk_sum hC, mk_sum hD]
          exact congrArg (Quot.mk _) (Knot.type_eq_iff.2 (Knot.IsConnectedSum.assoc hA hB hC hD))
  zero_add a := by
    induction a using ind with
    | h K₁ =>
      obtain ⟨K, h⟩ := Knot.exists_isConnectedSum exists_isClosure_one_cycleBraid.choose K₁
      refine (mk_sum h).trans ?_
      obtain ⟨n, p, -, hp⟩ := exists_isClosure_cycleBraid K₁
      have hs := isClosure_cycleBraid_sum hp (y := 1)
        (by simpa using exists_isClosure_one_cycleBraid.choose_spec 0)
        (Link.IsConnectedSum.comm h)
      exact (mk_eq_of_isClosure (by simpa using hs)
        (hp.of_markovEquivalent (markovEquivalent_cycleBraid_succ p)))
  add_zero a := by
    induction a using ind with
    | h K₁ =>
      obtain ⟨K, h⟩ := Knot.exists_isConnectedSum K₁ exists_isClosure_one_cycleBraid.choose
      refine (mk_sum h).trans ?_
      obtain ⟨n, p, -, hp⟩ := exists_isClosure_cycleBraid K₁
      have hs := isClosure_cycleBraid_sum hp (y := 1)
        (by simpa using exists_isClosure_one_cycleBraid.choose_spec 0) h
      exact (mk_eq_of_isClosure (by simpa using hs)
        (hp.of_markovEquivalent (markovEquivalent_cycleBraid_succ p)))

/-- A knot of `x δ` plus one of the inverse on a further block is a knot one step deeper. -/
theorem exists_deeper {n j : ℕ} {x : BraidGroup (n + 1)}
    (hx : x ∈ (pureBraidGroup (n + 1)).lowerCentralSeries j) {K : Knot}
    (hK : IsClosure (x * cycleBraid (n + 1)) K.1) :
    ∃ (K' L : Knot) (z : BraidGroup (n + n + 2)), K.IsConnectedSum K' L ∧
      z ∈ (pureBraidGroup (n + n + 2)).lowerCentralSeries (j + 1) ∧
        IsClosure (z * cycleBraid (n + n + 2)) L.1 := by
  obtain ⟨K', hK'⟩ := exists_knot_cycleBraid (inv_mem (lowerCentralSeries_le_pure _ _ hx))
  obtain ⟨L, hL⟩ := Knot.exists_isConnectedSum K K'
  have hs := isClosure_cycleBraid_sum hK hK' hL
  rw [map_inv, (commute_inclusion_shift le_rfl _ _ x x).inv_right.eq] at hs
  refine ⟨K', L, ?_⟩
  suffices key : ∀ (i : ℕ) (hi : i + (n + 1) ≤ n + n + 2) (z : BraidGroup (n + n + 2)),
      z ∈ (pureBraidGroup _).lowerCentralSeries (j + 1) →
      IsClosure (z * ((shift i hi x)⁻¹ * inclusion (by omega) x) * cycleBraid (n + n + 2)) L.1 →
      ∃ z' ∈ (pureBraidGroup (n + n + 2)).lowerCentralSeries (j + 1),
        IsClosure (z' * cycleBraid (n + n + 2)) L.1 by
    obtain ⟨z, hz, hcl⟩ := key (n + 1) (by omega) 1 (one_mem _) (by simpa [mul_assoc] using hs)
    exact ⟨z, hL, hz, hcl⟩
  intro i
  induction i with
  | zero =>
    intro hi z hz h
    refine ⟨z, hz, ?_⟩
    rwa [shift_zero, inv_mul_cancel, mul_one] at h
  | succ i ih =>
    intro hi z hz h
    set X := inclusion (show n + 1 ≤ n + n + 2 by omega) x with hX
    set T := shift i (show i + (n + 1) ≤ n + n + 2 by omega) x with hT
    set T' := shift (i + 1) hi x with hT'
    have hmove : T * cycleBraid (n + n + 2) = cycleBraid (n + n + 2) * T' :=
      shift_mul_cycleBraid hi x
    have hinv : cycleBraid (n + n + 2) * T'⁻¹ = T⁻¹ * cycleBraid (n + n + 2) := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, hmove, mul_inv_cancel_right]
    set z₁ := (T'⁻¹ * X)⁻¹ * z * (T'⁻¹ * X) with hz₁
    have e : z * (T'⁻¹ * X) * cycleBraid (n + n + 2) =
        T'⁻¹ * (X * z₁ * cycleBraid (n + n + 2)) := by rw [hz₁]; group
    have h' := (e ▸ h).conj T'⁻¹
    refine ih (by omega) (X * z₁ * X⁻¹ * ⁅X, T⁻¹⁆)
      (mul_mem (conj_mem_lowerCentralSeries ?_ X) ?_) ?_
    · simpa [z₁] using conj_mem_lowerCentralSeries hz (T'⁻¹ * X)⁻¹
    · exact Subgroup.lowerCentralSeries_antitone _ (show j + 1 ≤ j + j + 1 by omega)
        (commutator_mem_lowerCentralSeries_pure (inclusion_mem_lowerCentralSeries _ hx)
          (inv_mem (shift_mem_lowerCentralSeries _ hx)))
    · convert h' using 1
      rw [inv_inv, mul_inv_cancel_left]
      conv_rhs => rw [mul_assoc, hinv]
      rw [← hT, commutatorElement_def]
      group

theorem exists_neg (a : CommutatorClass k) : ∃ b, a + b = 0 := by
  suffices h : ∀ (d n j : ℕ) (x : BraidGroup (n + 1)), k ≤ j + d →
      x ∈ (pureBraidGroup (n + 1)).lowerCentralSeries j → ∀ K : Knot,
        IsClosure (x * cycleBraid (n + 1)) K.1 → ∃ b, mk k K + b = 0 by
    induction a using ind with
    | h K =>
      obtain ⟨n, p, hp, hK⟩ := exists_isClosure_cycleBraid K
      exact h k n 0 p (by omega) (by simpa using hp) K hK
  intro d
  induction d with
  | zero =>
    intro n j x hj hx K hK
    obtain ⟨O, hO⟩ := exists_isClosure_one_cycleBraid
    refine ⟨0, ?_⟩
    rw [add_zero]
    refine Eq.trans (Eq.symm (mk_eq_of_commutator
      (Subgroup.lowerCentralSeries_antitone _ (by omega) hx) (hO n) ?_))
      (mk_eq_zero_of_isClosure (hO n))
    simpa [mul_assoc] using hK.conj x
  | succ d ih =>
    intro n j x hj hx K hK
    obtain ⟨K', L, z, hL, hz, hcl⟩ := exists_deeper hx hK
    obtain ⟨b, hb⟩ := ih (n + n + 1) (j + 1) z (by omega) hz L hcl
    exact ⟨mk k K' + b, by rw [← add_assoc, mk_sum hL, hb]⟩

noncomputable instance : Neg (CommutatorClass k) := ⟨fun a => (exists_neg a).choose⟩

noncomputable instance instAddCommGroup : AddCommGroup (CommutatorClass k) :=
  { instAddCommMonoid with
    zsmul := zsmulRec
    neg_add_cancel := fun a => (add_comm _ _).trans (exists_neg a).choose_spec }

/-- Equal classes are joined by commutator moves in either direction. -/
theorem eqvGen_of_mk_eq {K K' : Knot} (h : mk k K = mk k K') :
    Relation.EqvGen (IsCommutatorMove k) K.type K'.type :=
  Quot.eqvGen_exact h

end CommutatorClass

end Canon
