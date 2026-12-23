import Canon.Lie.Root
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Tests for roots with respect to a subalgebra and for bases of roots

The roots of the Lie algebra of square matrices of size `n` over the rationals with respect to
the diagonal matrices are the forms `h ↦ h i i - h j j`, `i ≠ j`; there are `n * n - n` of them,
and they are already the roots of the ideal of matrices of trace zero, while the centre and the
zero ideal have none. In size two a root alone is a base; a root with its negative, twice a root
and the empty family are not. In size three the two forms `h ↦ h 0 0 - h 1 1` and
`h ↦ h 1 1 - h 2 2` are a base, and two independent roots whose difference is a root are not.
In general any two bases have the same number of members, the coefficients of a root in a base
are unique, and the difference of two members of a base is not a root; the root vectors are the
nonzero elements of the weight spaces of Mathlib. A base is taken with respect to a Cartan
subalgebra: the diagonal matrices are one, the zero subalgebra is not and has no base. With
respect to any nilpotent subalgebra generalised eigenvectors give the same roots. For a Lie
algebra with nondegenerate Killing form and a splitting Cartan subalgebra `H` the roots are those
of the root system of Mathlib, the bases are the bases of that root system, and each of them is a
basis of the dual space of `H`; a simple complex Lie algebra has a base with respect to each
Cartan subalgebra. The upper triangular matrices of size two have a single root, which fixes the
order of the bracket in the condition on a root vector.
-/

namespace LieSubalgebra

attribute [local instance] LieRing.ofAssociativeRing

/-! ### General properties -/

section General

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L] (H : LieSubalgebra K L)

/-- A root of an ideal is a root of every larger ideal. -/
theorem IsRootOf.mono {I J : LieIdeal K L} (hIJ : I ≤ J) {β : Module.Dual K H}
    (h : H.IsRootOf I β) : H.IsRootOf J β := by
  obtain ⟨h0, x, hx, hx0, hr⟩ := h
  exact ⟨h0, x, hIJ hx, hx0, hr⟩

/-- A root of an ideal is a root of the whole Lie algebra. -/
theorem IsRootOf.top {I : LieIdeal K L} {β : Module.Dual K H} (h : H.IsRootOf I β) :
    H.IsRootOf ⊤ β :=
  h.mono H le_top

/-- The linear form zero is never a root. -/
theorem not_isRootOf_of_eq_zero (I : LieIdeal K L) (β : Module.Dual K H) (hβ : β = 0) :
    ¬ H.IsRootOf I β := fun h => h.1 hβ

/-- The zero ideal has no roots. -/
theorem not_isRootOf_bot (β : Module.Dual K H) : ¬ H.IsRootOf (⊥ : LieIdeal K L) β := by
  rintro ⟨-, x, hx, hx0, -⟩
  exact hx0 ((LieSubmodule.mem_bot x).1 hx)

/-- The centre of a Lie algebra has no roots: a root vector in the centre would be killed by
the whole subalgebra. -/
theorem not_isRootOf_center (β : Module.Dual K H) : ¬ H.IsRootOf (LieAlgebra.center K L) β := by
  rintro ⟨hβ, x, hx, hx0, hr⟩
  apply hβ
  refine LinearMap.ext fun h => ?_
  have e : ⁅(h : L), x⁆ = 0 := (LieModule.mem_maxTrivSubmodule K L L x).1 hx h
  rw [hr h, smul_eq_zero] at e
  exact e.resolve_right hx0

/-- Link with Mathlib: the root vectors of a form are the nonzero elements of its weight space,
the simultaneous eigenspace of Mathlib for the action of the subalgebra on the Lie algebra. -/
theorem isRootOf_iff_mem_weightSpace (I : LieIdeal K L) (β : Module.Dual K H) :
    H.IsRootOf I β ↔
      β ≠ 0 ∧ ∃ x ∈ I, x ≠ 0 ∧ x ∈ LieModule.weightSpace L (β : H → K) := by
  simp only [IsRootOf, LieModule.mem_weightSpace, LieSubalgebra.coe_bracket_of_module]

/-- Link with Mathlib: the roots of the whole Lie algebra are the nonzero forms whose weight
space is not zero. -/
theorem isRootOf_top_iff_weightSpace_ne_bot (β : Module.Dual K H) :
    H.IsRootOf ⊤ β ↔ β ≠ 0 ∧ LieModule.weightSpace L (β : H → K) ≠ ⊥ := by
  rw [isRootOf_iff_mem_weightSpace]
  refine and_congr_right fun _ => ?_
  rw [Ne, LieSubmodule.eq_bot_iff]
  simp only [LieSubmodule.mem_top, true_and, not_forall]
  constructor
  · rintro ⟨x, hx0, hx⟩
    exact ⟨x, hx, hx0⟩
  · rintro ⟨x, hx, hx0⟩
    exact ⟨x, hx0, hx⟩

/-- Link with Mathlib: a root with respect to a nilpotent subalgebra is a nonzero weight, in
the sense of Mathlib, of the action of the subalgebra on the Lie algebra. -/
theorem IsRootOf.exists_weight [LieRing.IsNilpotent H] {β : Module.Dual K H}
    (h : H.IsRootOf ⊤ β) :
    ∃ χ : LieModule.Weight K H L, χ.IsNonZero ∧ (χ : H → K) = β := by
  obtain ⟨h0, hne⟩ := (isRootOf_top_iff_weightSpace_ne_bot H β).1 h
  have hg : LieModule.genWeightSpace L (β : H → K) ≠ ⊥ := fun e =>
    hne (le_bot_iff.1 (e ▸ LieModule.weightSpace_le_genWeightSpace L (β : H → K)))
  exact ⟨⟨β, hg⟩, fun e => h0 (LinearMap.ext fun x => congrFun e x), rfl⟩

/-- Generalised eigenvectors give the same roots: for a nilpotent subalgebra `H`, such as any
Cartan subalgebra, the roots of an ideal of finite dimension are its nonzero weights in the sense
of Mathlib, which are defined with generalised eigenspaces, even if `H` does not act
diagonalisably.  The weights have to be linear forms; in characteristic zero, and over any field
for an abelian `H`, they are. -/
theorem isRootOf_iff_exists_weight [LieRing.IsNilpotent H] (I : LieIdeal K L)
    [FiniteDimensional K I] [LieModule.LinearWeights K H I] (β : Module.Dual K H) :
    H.IsRootOf I β ↔ ∃ χ : LieModule.Weight K H I, χ.IsNonZero ∧ (χ : H → K) = β := by
  constructor
  · rintro ⟨h0, x, hxI, hx0, hx⟩
    have hw : (⟨x, hxI⟩ : I) ∈ LieModule.weightSpace I (β : H → K) := by
      rw [LieModule.mem_weightSpace]
      exact fun h => Subtype.ext (hx h)
    refine ⟨⟨β, fun e => hx0 ?_⟩, fun e => h0 (LinearMap.ext fun x => congrFun e x), rfl⟩
    have h1 : (⟨x, hxI⟩ : I) = 0 := (LieSubmodule.mem_bot (R := K) (L := H) _).1
      (e ▸ LieModule.weightSpace_le_genWeightSpace I (β : H → K) hw)
    exact congrArg (Subtype.val : I → L) h1
  · rintro ⟨χ, hχ, e⟩
    obtain ⟨x, hx0, hx⟩ := LieModule.exists_forall_lie_eq_smul K H I χ
    refine ⟨fun h0 => hχ ?_, x, x.2, fun h => hx0 (Subtype.ext h), fun h => ?_⟩
    · rw [LieModule.Weight.IsZero, e, h0]
      rfl
    · rw [← e]
      exact congrArg (Subtype.val : I → L) (hx h)

variable [CharZero K] {ι : Type*} [Fintype ι] {α : ι → Module.Dual K H}

/-- A base is taken with respect to a Cartan subalgebra: nilpotent and equal to its own
normaliser. -/
theorem IsRootBase.isCartanSubalgebra (h : H.IsRootBase α) : H.IsCartanSubalgebra :=
  h.1

/-- The subalgebra of a base is its own normaliser: an element `x` with `⁅x, h⁆` in `H` for
every `h` in `H` lies in `H`. -/
theorem IsRootBase.mem_of_forall_lie_mem (h : H.IsRootBase α) {x : L}
    (hx : ∀ y ∈ H, ⁅x, y⁆ ∈ H) : x ∈ H := by
  have e := h.1.self_normalizing
  rw [← e, LieSubalgebra.mem_normalizer_iff]
  exact hx

/-- With respect to the zero subalgebra of a Lie algebra that is not zero there is no base,
not even the empty family: the zero subalgebra is not its own normaliser, so it is not a Cartan
subalgebra, although it has no roots at all. -/
theorem not_isRootBase_bot [Nontrivial L] (α : ι → Module.Dual K (⊥ : LieSubalgebra K L)) :
    ¬ (⊥ : LieSubalgebra K L).IsRootBase α := by
  intro h
  have := h.1
  exact LieSubalgebra.ne_bot_of_isCartanSubalgebra (⊥ : LieSubalgebra K L) rfl

/-- The members of a base are pairwise distinct. -/
theorem IsRootBase.injective (h : H.IsRootBase α) : Function.Injective α :=
  h.2.2.1.injective

/-- Every root lies in the linear span of a base. -/
theorem IsRootBase.mem_span (h : H.IsRootBase α) {β : Module.Dual K H} (hβ : H.IsRootOf ⊤ β) :
    β ∈ Submodule.span K (Set.range α) := by
  obtain ⟨c, -, rfl⟩ := h.2.2.2 β hβ
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul K]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The number of members of a base is the dimension of the span of the roots. -/
theorem IsRootBase.card_eq_finrank_span (h : H.IsRootBase α) :
    Fintype.card ι = Module.finrank K (Submodule.span K {β | H.IsRootOf ⊤ β}) := by
  have e : Submodule.span K {β | H.IsRootOf ⊤ β} = Submodule.span K (Set.range α) := by
    apply le_antisymm
    · exact Submodule.span_le.2 fun β hβ => h.mem_span H hβ
    · refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact h.2.1 i
  rw [e, finrank_span_eq_card h.2.2.1]

/-- Any two bases have the same number of members. -/
theorem IsRootBase.card_eq {κ : Type*} [Fintype κ] {α' : κ → Module.Dual K H}
    (h : H.IsRootBase α) (h' : H.IsRootBase α') : Fintype.card ι = Fintype.card κ := by
  rw [h.card_eq_finrank_span H, h'.card_eq_finrank_span H]

set_option maxSynthPendingDepth 3 in
/-- The integer coefficients of a combination of a base are unique. -/
theorem IsRootBase.coeff_unique (h : H.IsRootBase α) {c c' : ι → ℤ}
    (hc : ∑ i, c i • α i = ∑ i, c' i • α i) : c = c' := by
  have hli := h.2.2.1
  rw [Fintype.linearIndependent_iff] at hli
  have e : ∑ i, ((c i : K) - (c' i : K)) • α i = 0 := by
    have e' : ∀ i, ((c i : K) - (c' i : K)) • α i = c i • α i - c' i • α i := fun i => by
      rw [sub_smul]
      exact congrArg₂ _ (Int.cast_smul_eq_zsmul K (c i) (α i))
        (Int.cast_smul_eq_zsmul K (c' i) (α i))
    rw [Finset.sum_congr rfl fun i _ => e' i, Finset.sum_sub_distrib, hc, sub_self]
  funext i
  exact Int.cast_injective (sub_eq_zero.1 (hli _ e i))

/-- If a combination of a base with integer coefficients is a root, then the coefficients are
all nonnegative or all nonpositive. -/
theorem IsRootBase.nonneg_or_nonpos (h : H.IsRootBase α) (c : ι → ℤ)
    (hr : H.IsRootOf ⊤ (∑ i, c i • α i)) : (∀ i, 0 ≤ c i) ∨ (∀ i, c i ≤ 0) := by
  obtain ⟨c', hsign, hc'⟩ := h.2.2.2 _ hr
  rwa [h.coeff_unique H hc']

/-- The difference of two distinct members of a base is not a root. -/
theorem IsRootBase.not_isRootOf_sub [DecidableEq ι] (h : H.IsRootBase α) {i j : ι}
    (hij : i ≠ j) : ¬ H.IsRootOf ⊤ (α i - α j) := by
  intro hr
  have e : α i - α j = ∑ l, (Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ) : ι → ℤ) l • α l := by
    simp [Pi.single_apply, sub_smul, Finset.sum_sub_distrib, ite_smul]
  rw [e] at hr
  rcases h.nonneg_or_nonpos H _ hr with hs | hs
  · have := hs j
    simp [hij] at this
  · have := hs i
    simp [hij] at this

/-- Being a base does not depend on the way in which the family is indexed. -/
theorem isRootBase_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) :
    H.IsRootBase (α ∘ e) ↔ H.IsRootBase α := by
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨h0, fun i => ?_, (linearIndependent_equiv e).1 h2, fun β hβ => ?_⟩
    · simpa using h1 (e.symm i)
    · obtain ⟨c, hsign, hc⟩ := h3 β hβ
      refine ⟨c ∘ e.symm, ?_, ?_⟩
      · rcases hsign with hs | hs
        · exact Or.inl fun i => hs _
        · exact Or.inr fun i => hs _
      · rw [hc, ← Equiv.sum_comp e]
        simp
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨h0, fun i => h1 (e i), (linearIndependent_equiv e).2 h2, fun β hβ => ?_⟩
    obtain ⟨c, hsign, hc⟩ := h3 β hβ
    refine ⟨c ∘ e, ?_, ?_⟩
    · rcases hsign with hs | hs
      · exact Or.inl fun i => hs _
      · exact Or.inr fun i => hs _
    · rw [hc, ← Equiv.sum_comp e]
      rfl

end General

/-! ### Link with the root systems of Mathlib -/

section Killing

open LieAlgebra LieModule

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

/-- Link with Mathlib: for a Lie algebra of finite dimension with nondegenerate Killing form
and a splitting Cartan subalgebra, the roots are the roots of the root system of Mathlib. -/
theorem isRootOf_top_iff_mem_range_root (β : Module.Dual K H) :
    H.IsRootOf ⊤ β ↔ β ∈ Set.range (LieAlgebra.IsKilling.rootSystem H).root := by
  constructor
  · rintro ⟨h0, x, -, hx0, hx⟩
    have hw : x ∈ LieModule.weightSpace L (β : H → K) := by
      rw [LieModule.mem_weightSpace]
      exact hx
    have hg : LieModule.genWeightSpace L (β : H → K) ≠ ⊥ := fun e =>
      hx0 ((LieSubmodule.mem_bot x).1
        (e ▸ LieModule.weightSpace_le_genWeightSpace L (β : H → K) hw))
    have hnz : (⟨β, hg⟩ : LieModule.Weight K H L).IsNonZero :=
      fun e => h0 (LinearMap.ext fun y => congrFun e y)
    refine ⟨⟨⟨β, hg⟩, by simpa [LieSubalgebra.root] using hnz⟩, ?_⟩
    rw [LieAlgebra.IsKilling.rootSystem_root_apply]
    rfl
  · rintro ⟨χ, rfl⟩
    rw [LieAlgebra.IsKilling.rootSystem_root_apply]
    have hnz := H.isNonZero_coe_root χ
    obtain ⟨x, hx, hx0⟩ := (χ : Weight K H L).exists_ne_zero
    refine ⟨fun e => hnz ?_, x, LieSubmodule.mem_top _, hx0, fun h => ?_⟩
    · funext y
      exact LinearMap.congr_fun e y
    · exact LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hx h

/-- An element of the additive submonoid generated by a finite family is a combination of the
family with natural coefficients. -/
theorem exists_nat_sum_of_mem_closure {M : Type*} [AddCommMonoid M] {ι : Type*} [Fintype ι]
    (α : ι → M) {x : M} (hx : x ∈ AddSubmonoid.closure (Set.range α)) :
    ∃ c : ι → ℕ, x = ∑ i, c i • α i := by
  classical
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨Pi.single i 1, by simp [Pi.single_apply, ite_smul]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, by simp [add_smul, Finset.sum_add_distrib]⟩

/-- Link with Mathlib: for a Lie algebra of finite dimension with nondegenerate Killing form
and a splitting Cartan subalgebra `H`, a family `α` is a base if and only if it lists, without
repetition, the simple roots of a base of the root system of Mathlib. -/
theorem isRootBase_iff_exists_base {ι : Type*} [Fintype ι] (α : ι → Module.Dual K H) :
    H.IsRootBase α ↔ Function.Injective α ∧
      ∃ b : (LieAlgebra.IsKilling.rootSystem H).Base,
        Set.range α = (LieAlgebra.IsKilling.rootSystem H).root '' b.support := by
  constructor
  · rintro ⟨-, hroot, hli, hsum⟩
    refine ⟨hli.injective, ?_⟩
    have himg : (LieAlgebra.IsKilling.rootSystem H).root ''
        {r | (LieAlgebra.IsKilling.rootSystem H).root r ∈ Set.range α} = Set.range α := by
      ext β
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact hr
      · rintro ⟨i, rfl⟩
        obtain ⟨r, hr⟩ := (isRootOf_top_iff_mem_range_root H (α i)).1 (hroot i)
        exact ⟨r, ⟨i, hr.symm⟩, hr⟩
    have hli' : LinearIndepOn K (LieAlgebra.IsKilling.rootSystem H).root
        {r | (LieAlgebra.IsKilling.rootSystem H).root r ∈ Set.range α} := by
      rw [linearIndepOn_iff_image
        ((LieAlgebra.IsKilling.rootSystem H).root.injective.injOn), himg]
      exact hli.linearIndepOn_id
    have hsp : ∀ r, (LieAlgebra.IsKilling.rootSystem H).root r ∈
        AddSubmonoid.closure ((LieAlgebra.IsKilling.rootSystem H).root ''
          {r | (LieAlgebra.IsKilling.rootSystem H).root r ∈ Set.range α}) ∨
        -(LieAlgebra.IsKilling.rootSystem H).root r ∈
        AddSubmonoid.closure ((LieAlgebra.IsKilling.rootSystem H).root ''
          {r | (LieAlgebra.IsKilling.rootSystem H).root r ∈ Set.range α}) := by
      intro r
      rw [himg]
      obtain ⟨c, hsign, hc⟩ := hsum _ ((isRootOf_top_iff_mem_range_root H _).2 ⟨r, rfl⟩)
      rcases hsign with hs | hs
      · left
        rw [hc]
        refine AddSubmonoid.sum_mem _ fun i _ => ?_
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (hs i)
        rw [hm, natCast_zsmul]
        exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) m
      · right
        rw [hc, ← Finset.sum_neg_distrib]
        refine AddSubmonoid.sum_mem _ fun i _ => ?_
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 (hs i))
        rw [← neg_smul, hm, natCast_zsmul]
        exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) m
    obtain ⟨b, hb⟩ : ∃ b : (LieAlgebra.IsKilling.rootSystem H).Base, (b.support : Set H.root) =
        {r | (LieAlgebra.IsKilling.rootSystem H).root r ∈ Set.range α} :=
      ⟨RootPairing.Base.mk' _ _ hli' hsp, by simp [RootPairing.Base.mk']⟩
    exact ⟨b, by rw [hb, himg]⟩
  · rintro ⟨hinj, b, hb⟩
    refine ⟨inferInstance, fun i => ?_, ?_, fun β hβ => ?_⟩
    · have hi : α i ∈ (LieAlgebra.IsKilling.rootSystem H).root '' b.support := hb ▸ ⟨i, rfl⟩
      obtain ⟨r, -, hr⟩ := hi
      exact (isRootOf_top_iff_mem_range_root H (α i)).2 ⟨r, hr⟩
    · rw [← linearIndepOn_id_range_iff hinj, hb]
      exact b.linearIndepOn_root.id_image
    · obtain ⟨r, rfl⟩ := (isRootOf_top_iff_mem_range_root H β).1 hβ
      rcases b.root_mem_or_neg_mem r with hr | hr
      · rw [← hb] at hr
        obtain ⟨c, hc⟩ := exists_nat_sum_of_mem_closure α hr
        exact ⟨fun i => (c i : ℤ), Or.inl fun i => Int.natCast_nonneg _, by
          rw [hc]
          exact Finset.sum_congr rfl fun i _ => (natCast_zsmul _ _).symm⟩
      · rw [← hb] at hr
        obtain ⟨c, hc⟩ := exists_nat_sum_of_mem_closure α hr
        refine ⟨fun i => -(c i : ℤ), Or.inr fun i => neg_nonpos.2 (Int.natCast_nonneg _), ?_⟩
        rw [← neg_neg ((LieAlgebra.IsKilling.rootSystem H).root r), hc,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [neg_smul, natCast_zsmul]

/-- For a Lie algebra of finite dimension with nondegenerate Killing form and a splitting Cartan
subalgebra `H`, the roots span the dual space of `H`. -/
theorem span_isRootOf_top_eq_top :
    Submodule.span K {β : Module.Dual K H | H.IsRootOf ⊤ β} = ⊤ := by
  have e : {β : Module.Dual K H | H.IsRootOf ⊤ β} =
      Set.range (LieAlgebra.IsKilling.rootSystem H).root :=
    Set.ext fun β => isRootOf_top_iff_mem_range_root H β
  rw [e]
  exact RootPairing.IsRootSystem.span_root_eq_top

/-- For a Lie algebra of finite dimension with nondegenerate Killing form and a splitting Cartan
subalgebra `H`, a base is a basis of the dual space of `H` that consists of roots, and in which
the coordinates of each root are natural numbers, or all negatives of natural numbers. -/
theorem isRootBase_iff_exists_basis {ι : Type*} [Fintype ι] (α : ι → Module.Dual K H) :
    H.IsRootBase α ↔ ∃ b : Module.Basis ι K (Module.Dual K H), ⇑b = α ∧
      (∀ i, H.IsRootOf ⊤ (b i)) ∧ ∀ β, H.IsRootOf ⊤ β →
        (∀ i, ∃ n : ℕ, b.repr β i = n) ∨ ∀ i, ∃ n : ℕ, b.repr β i = -n := by
  constructor
  · intro h
    have hsp : ⊤ ≤ Submodule.span K (Set.range α) := by
      rw [← span_isRootOf_top_eq_top H]
      exact Submodule.span_le.2 fun β hβ => h.mem_span H hβ
    refine ⟨Module.Basis.mk h.2.2.1 hsp, Module.Basis.coe_mk _ _, fun i => ?_, fun β hβ => ?_⟩
    · rw [Module.Basis.mk_apply]
      exact h.2.1 i
    · obtain ⟨c, hc, rfl⟩ := h.2.2.2 β hβ
      have e : ∀ i, (Module.Basis.mk h.2.2.1 hsp).repr (∑ j, c j • α j) i = c i := by
        intro i
        have e1 : ∑ j, c j • α j = ∑ j, (c j : K) • Module.Basis.mk h.2.2.1 hsp j :=
          Finset.sum_congr rfl fun j _ => by
            rw [Module.Basis.mk_apply]
            exact (Int.cast_smul_eq_zsmul K (c j) (α j)).symm
        rw [e1, Module.Basis.repr_sum_self]
      refine hc.imp (fun hc i => ?_) fun hc i => ?_
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hc i)
        exact ⟨n, by rw [e, hn, Int.cast_natCast]⟩
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 (hc i))
        exact ⟨n, by rw [e, ← neg_neg (c i), hn, Int.cast_neg, Int.cast_natCast]⟩
  · rintro ⟨b, rfl, hb, hr⟩
    refine ⟨inferInstance, hb, b.linearIndependent, fun β hβ => ?_⟩
    rcases hr β hβ with h | h
    · choose n hn using h
      exact ⟨fun i => n i, Or.inl fun i => Int.natCast_nonneg _, (b.sum_repr β).symm.trans
        (Finset.sum_congr rfl fun i _ => by
          rw [hn i, natCast_zsmul, Nat.cast_smul_eq_nsmul])⟩
    · choose n hn using h
      exact ⟨fun i => -n i, Or.inr fun i => neg_nonpos.2 (Int.natCast_nonneg _),
        (b.sum_repr β).symm.trans (Finset.sum_congr rfl fun i _ => by
          rw [hn i, neg_smul, neg_smul, natCast_zsmul, Nat.cast_smul_eq_nsmul])⟩

end Killing

/-! ### Simple complex Lie algebras -/

section Simple

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [LieAlgebra.IsSimple ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]

/-- A simple complex Lie algebra of finite dimension has a base with respect to each Cartan
subalgebra `H`, with as many members as the dimension of `H`. -/
theorem exists_isRootBase_of_isSimple :
    ∃ α : Fin (Module.finrank ℂ H) → Module.Dual ℂ H, H.IsRootBase α := by
  obtain ⟨b⟩ := (LieAlgebra.IsKilling.rootSystem H).nonempty_base
  have h : H.IsRootBase fun i : b.support => (LieAlgebra.IsKilling.rootSystem H).root i := by
    refine (isRootBase_iff_exists_base H _).2 ⟨fun i j hij =>
      Subtype.ext ((LieAlgebra.IsKilling.rootSystem H).root.injective hij), b, ?_⟩
    rw [Set.image_eq_range]
    rfl
  obtain ⟨B, -⟩ := (isRootBase_iff_exists_basis H _).1 h
  have hc : Fintype.card b.support = Module.finrank ℂ H := by
    rw [← Subspace.dual_finrank_eq, Module.finrank_eq_card_basis B]
  exact ⟨_, (isRootBase_comp_equiv H (Fintype.equivFinOfCardEq hc).symm).2 h⟩

end Simple

/-! ### The roots of the matrix algebra with respect to the diagonal matrices -/

/-- The diagonal matrices of size `n` over the rationals, a subalgebra of the Lie algebra of all
square matrices of size `n` with the commutator bracket `⁅a, b⁆ = a * b - b * a`.  The roots
`(matDiag n).IsRootOf ⊤ β` of this Lie algebra are computed with respect to it. -/
def matDiag (n : ℕ) : LieSubalgebra ℚ (Matrix (Fin n) (Fin n) ℚ) where
  carrier := {h | ∀ i j, i ≠ j → h i j = 0}
  add_mem' := by
    intro a b ha hb i j hij
    rw [Matrix.add_apply, ha i j hij, hb i j hij, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := by
    intro c a ha i j hij
    rw [Matrix.smul_apply, ha i j hij, smul_zero]
  lie_mem' := by
    intro a b ha hb i j hij
    rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single i, Finset.sum_eq_single i]
    · rw [hb i j hij, ha i j hij]
      ring
    · intro l _ hl
      rw [hb i l (Ne.symm hl), zero_mul]
    · simp
    · intro l _ hl
      rw [ha i l (Ne.symm hl), zero_mul]
    · simp

/-- The linear form `h ↦ h i i - h j j` on the diagonal matrices of size `n`; for `i ≠ j`
these are the roots `(matDiag n).IsRootOf ⊤ (matEps n i j)` of the matrix algebra. -/
def matEps (n : ℕ) (i j : Fin n) : Module.Dual ℚ (matDiag n) where
  toFun h := (h : Matrix (Fin n) (Fin n) ℚ) i i - (h : Matrix (Fin n) (Fin n) ℚ) j j
  map_add' := by
    intro h k
    change ((h : Matrix (Fin n) (Fin n) ℚ) + k) i i - ((h : Matrix (Fin n) (Fin n) ℚ) + k) j j = _
    rw [Matrix.add_apply, Matrix.add_apply]
    ring
  map_smul' := by
    intro c h
    change (c • (h : Matrix (Fin n) (Fin n) ℚ)) i i - (c • (h : Matrix (Fin n) (Fin n) ℚ)) j j = _
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, RingHom.id_apply,
      smul_eq_mul]
    ring

/-- The value of the form `matEps n i j` on a diagonal matrix. -/
theorem matEps_apply (n : ℕ) (i j : Fin n) (h : matDiag n) :
    matEps n i j h = (h : Matrix (Fin n) (Fin n) ℚ) i i - (h : Matrix (Fin n) (Fin n) ℚ) j j :=
  rfl

/-- The bracket of a diagonal matrix with any matrix, entry by entry. -/
theorem lie_matDiag_apply (n : ℕ) (h : matDiag n) (x : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    ⁅(h : Matrix (Fin n) (Fin n) ℚ), x⁆ i j =
      ((h : Matrix (Fin n) (Fin n) ℚ) i i - (h : Matrix (Fin n) (Fin n) ℚ) j j) * x i j := by
  have hd := h.2
  rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single i, Finset.sum_eq_single j]
  · ring
  · intro l _ hl
    rw [hd l j hl, mul_zero]
  · simp
  · intro l _ hl
    rw [hd i l (Ne.symm hl), zero_mul]
  · simp

/-- The matrix unit `E_ii`, as a diagonal matrix. -/
def matDiagUnit (n : ℕ) (i : Fin n) : matDiag n :=
  ⟨Matrix.single i i 1, by
    intro a b hab
    rw [Matrix.single_apply]
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact hab rfl⟩

/-- The value of the form `matEps n i j` on the matrix unit `E_ll`. -/
theorem matEps_matDiagUnit (n : ℕ) (i j l : Fin n) :
    matEps n i j (matDiagUnit n l) = (if l = i then 1 else 0) - (if l = j then 1 else 0) := by
  rw [matEps_apply]
  simp [matDiagUnit, Matrix.single_apply]

/-- Two diagonal matrices commute. -/
theorem lie_matDiag_eq_zero (n : ℕ) (h k : matDiag n) : ⁅h, k⁆ = 0 := by
  apply Subtype.ext
  ext i j
  change ⁅(h : Matrix (Fin n) (Fin n) ℚ), (k : Matrix (Fin n) (Fin n) ℚ)⁆ i j = 0
  rw [lie_matDiag_apply]
  by_cases hij : i = j
  · rw [hij, sub_self, zero_mul]
  · rw [k.2 i j hij, mul_zero]

/-- The diagonal matrices are a Cartan subalgebra of the Lie algebra of all square matrices of
size `n`: they commute with each other, and a matrix `x` whose brackets with the matrix units
`E_jj` are diagonal is diagonal, since the entry `(i, j)` of `⁅x, E_jj⁆` is `x i j` for
`i ≠ j`. -/
theorem isCartanSubalgebra_matDiag (n : ℕ) : (matDiag n).IsCartanSubalgebra := by
  have hab : IsLieAbelian (matDiag n) := ⟨fun h k => lie_matDiag_eq_zero n h k⟩
  refine ⟨inferInstance, le_antisymm (fun x hx i j hij => ?_) (matDiag n).le_normalizer⟩
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  have h1 := hx (matDiagUnit n j) (matDiagUnit n j).2 i j hij
  rw [← lie_skew, Matrix.neg_apply, lie_matDiag_apply] at h1
  have h2 : ((matDiagUnit n j : matDiag n) : Matrix (Fin n) (Fin n) ℚ) i i = 0 := by
    simp [matDiagUnit, Ne.symm hij]
  have h3 : ((matDiagUnit n j : matDiag n) : Matrix (Fin n) (Fin n) ℚ) j j = 1 := by
    simp [matDiagUnit]
  rw [h2, h3] at h1
  linarith

/-- For `i ≠ j` the form `h ↦ h i i - h j j` is a root of every ideal that contains the matrix
unit `E_ij`, which is a root vector. -/
theorem isRootOf_matEps (n : ℕ) {i j : Fin n} (hij : i ≠ j)
    (I : LieIdeal ℚ (Matrix (Fin n) (Fin n) ℚ)) (hI : Matrix.single i j (1 : ℚ) ∈ I) :
    (matDiag n).IsRootOf I (matEps n i j) := by
  refine ⟨?_, Matrix.single i j 1, hI, ?_, fun h => ?_⟩
  · intro h0
    have e := congrArg (fun f : Module.Dual ℚ (matDiag n) => f (matDiagUnit n i)) h0
    simp only [matEps_matDiagUnit, LinearMap.zero_apply, if_true, if_neg hij] at e
    norm_num at e
  · intro h0
    have e := congrFun (congrFun h0 i) j
    simp at e
  · ext a b
    rw [lie_matDiag_apply, Matrix.smul_apply, smul_eq_mul, matEps_apply, Matrix.single_apply]
    by_cases hab : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := hab
      simp
    · rw [if_neg hab, mul_zero, mul_zero]

/-- A root of the matrices of size `n` with respect to the diagonal matrices, with root vector
`x`, is the form `h ↦ h i i - h j j` for every nonzero entry `x i j` of `x`, and `i ≠ j`. -/
theorem eq_matEps_of_lie_eq (n : ℕ) {β : Module.Dual ℚ (matDiag n)} (hβ : β ≠ 0)
    {x : Matrix (Fin n) (Fin n) ℚ}
    (hr : ∀ h : matDiag n, ⁅(h : Matrix (Fin n) (Fin n) ℚ), x⁆ = β h • x) {i j : Fin n}
    (hij : x i j ≠ 0) : i ≠ j ∧ β = matEps n i j := by
  have key : β = matEps n i j := by
    refine LinearMap.ext fun h => ?_
    have e := congrFun (congrFun (hr h) i) j
    rw [lie_matDiag_apply, Matrix.smul_apply, smul_eq_mul] at e
    rw [matEps_apply]
    exact (mul_right_cancel₀ hij e).symm
  refine ⟨?_, key⟩
  rintro rfl
  apply hβ
  rw [key]
  exact LinearMap.ext fun h => by rw [matEps_apply, sub_self, LinearMap.zero_apply]

/-- The roots of the Lie algebra of square matrices of size `n` with respect to the diagonal
matrices are exactly the forms `h ↦ h i i - h j j` with `i ≠ j`. -/
theorem isRootOf_top_diag_iff (n : ℕ) (β : Module.Dual ℚ (matDiag n)) :
    (matDiag n).IsRootOf ⊤ β ↔ ∃ i j : Fin n, i ≠ j ∧ β = matEps n i j := by
  constructor
  · rintro ⟨hβ, x, -, hx, hr⟩
    obtain ⟨i, j, hij⟩ : ∃ i j, x i j ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      exact hx (Matrix.ext hcon)
    exact ⟨i, j, eq_matEps_of_lie_eq n hβ hr hij⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact isRootOf_matEps n hij ⊤ (LieSubmodule.mem_top _)

/-- For matrices the bracket is the commutator: the condition on a root, spelled out with
products of matrices. -/
theorem isRootOf_diag_iff_mul_sub (n : ℕ) (I : LieIdeal ℚ (Matrix (Fin n) (Fin n) ℚ))
    (β : Module.Dual ℚ (matDiag n)) :
    (matDiag n).IsRootOf I β ↔ β ≠ 0 ∧ ∃ x ∈ I, x ≠ 0 ∧ ∀ h : matDiag n,
      (h : Matrix (Fin n) (Fin n) ℚ) * x - x * (h : Matrix (Fin n) (Fin n) ℚ) = β h • x :=
  Iff.rfl

/-- The matrices of trace zero, an ideal of the Lie algebra of all square matrices of size `n`;
its roots `(matDiag n).IsRootOf (matTraceZero n) β` are those of all matrices. -/
def matTraceZero (n : ℕ) : LieIdeal ℚ (Matrix (Fin n) (Fin n) ℚ) where
  carrier := {x | Matrix.trace x = 0}
  add_mem' := by
    intro a b ha hb
    change Matrix.trace (a + b) = 0
    rw [Matrix.trace_add, ha, hb, add_zero]
  zero_mem' := Matrix.trace_zero (Fin n) ℚ
  smul_mem' := by
    intro c a ha
    change Matrix.trace (c • a) = 0
    rw [Matrix.trace_smul, ha, smul_zero]
  lie_mem := by
    intro x m hm
    change Matrix.trace ⁅x, m⁆ = 0
    rw [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- The roots of the ideal of matrices of trace zero are the roots of all matrices: the root
vectors `E_ij`, `i ≠ j`, have trace zero. -/
theorem isRootOf_slIdeal_iff (n : ℕ) (β : Module.Dual ℚ (matDiag n)) :
    (matDiag n).IsRootOf (matTraceZero n) β ↔ (matDiag n).IsRootOf ⊤ β := by
  constructor
  · exact fun h => h.top
  · intro h
    obtain ⟨i, j, hij, rfl⟩ := (isRootOf_top_diag_iff n β).1 h
    refine isRootOf_matEps n hij _ ?_
    change Matrix.trace (Matrix.single i j (1 : ℚ)) = 0
    exact Matrix.trace_single_eq_of_ne i j 1 hij

/-- Two of the forms `h ↦ h i i - h j j`, `i ≠ j`, agree only for the same `i` and `j`. -/
theorem matEps_injective (n : ℕ) {i j i' j' : Fin n} (hij : i ≠ j) (hij' : i' ≠ j')
    (h : matEps n i j = matEps n i' j') : i = i' ∧ j = j' := by
  have e1 := congrArg (fun f : Module.Dual ℚ (matDiag n) => f (matDiagUnit n i)) h
  have e2 := congrArg (fun f : Module.Dual ℚ (matDiag n) => f (matDiagUnit n j)) h
  simp only [matEps_matDiagUnit, if_true, if_neg hij, if_neg hij.symm] at e1 e2
  have hi : i = i' := by
    by_contra hne
    rw [if_neg hne] at e1
    split_ifs at e1 <;> norm_num at e1
  subst hi
  refine ⟨rfl, ?_⟩
  by_contra hne
  rw [if_neg hij.symm, if_neg hne] at e2
  norm_num at e2

/-- The Lie algebra of square matrices of size `n` has `n * n - n` roots. -/
theorem ncard_isRootOf_top_diag (n : ℕ) :
    Set.ncard {β : Module.Dual ℚ (matDiag n) | (matDiag n).IsRootOf ⊤ β} = n * n - n := by
  have e : {β : Module.Dual ℚ (matDiag n) | (matDiag n).IsRootOf ⊤ β} =
      (fun p : Fin n × Fin n => matEps n p.1 p.2) ''
        ((Finset.univ : Finset (Fin n)).offDiag : Set (Fin n × Fin n)) := by
    ext β
    simp only [Set.mem_ofPred_eq, isRootOf_top_diag_iff, Set.mem_image, Finset.mem_coe,
      Finset.mem_offDiag, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨i, j, hij, rfl⟩
      exact ⟨i, j, hij, rfl⟩
    · rintro ⟨i, j, hij, rfl⟩
      exact ⟨i, j, hij, rfl⟩
  have hinj : Set.InjOn (fun p : Fin n × Fin n => matEps n p.1 p.2)
      ((Finset.univ : Finset (Fin n)).offDiag : Set (Fin n × Fin n)) := by
    rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' h
    simp only [Finset.mem_coe, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp hp'
    obtain ⟨rfl, rfl⟩ := matEps_injective n hp hp' h
    rfl
  rw [e, hinj.ncard_image, Set.ncard_coe_finset, Finset.offDiag_card, Finset.card_univ,
    Fintype.card_fin]

/-- Exchanging the two indices changes the sign of the form. -/
theorem matEps_swap (n : ℕ) (i j : Fin n) : matEps n j i = -matEps n i j :=
  LinearMap.ext fun h => by rw [LinearMap.neg_apply, matEps_apply, matEps_apply, neg_sub]

/-! ### Matrices of size two -/

/-- The Lie algebra of square matrices of size two has exactly two roots with respect to the
diagonal matrices: the form `h ↦ h 0 0 - h 1 1` and its negative. -/
theorem isRootOf_top_diag_two_iff (β : Module.Dual ℚ (matDiag 2)) :
    (matDiag 2).IsRootOf ⊤ β ↔ β = matEps 2 0 1 ∨ β = -matEps 2 0 1 := by
  rw [isRootOf_top_diag_iff]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Or.inl rfl
    · exact Or.inr (matEps_swap 2 0 1)
    · exact absurd rfl hij
  · rintro (rfl | rfl)
    · exact ⟨0, 1, by decide, rfl⟩
    · exact ⟨1, 0, by decide, (matEps_swap 2 0 1).symm⟩

/-- The zero ideal of the matrices of size two has no root, although the whole Lie algebra has two:
the root vectors of an ideal lie in the ideal. -/
theorem not_isRootOf_bot_two (β : Module.Dual ℚ (matDiag 2)) :
    ¬ (matDiag 2).IsRootOf (⊥ : LieIdeal ℚ (Matrix (Fin 2) (Fin 2) ℚ)) β :=
  not_isRootOf_bot (matDiag 2) β

/-- Twice a root of the matrices of size two is not a root. -/
theorem not_isRootOf_two_smul_eps : ¬ (matDiag 2).IsRootOf ⊤ ((2 : ℚ) • matEps 2 0 1) := by
  rw [isRootOf_top_diag_two_iff]
  rintro (h | h)
  · have e := congrArg (fun f : Module.Dual ℚ (matDiag 2) => f (matDiagUnit 2 0)) h
    simp [matEps_matDiagUnit] at e
  · have e := congrArg (fun f : Module.Dual ℚ (matDiag 2) => f (matDiagUnit 2 0)) h
    simp [matEps_matDiagUnit] at e
    norm_num at e

/-- The form `h ↦ h 0 0 - h 1 1` alone is a base of the roots of the matrices of size two. -/
theorem isRootBase_diag_two : (matDiag 2).IsRootBase ![matEps 2 0 1] := by
  refine ⟨isCartanSubalgebra_matDiag 2, fun i => ?_, ?_, fun β hβ => ?_⟩
  · fin_cases i
    exact (isRootOf_top_diag_two_iff _).2 (Or.inl rfl)
  · rw [linearIndependent_unique_iff]
    exact ((isRootOf_top_diag_two_iff (matEps 2 0 1)).2 (Or.inl rfl)).1
  · rcases (isRootOf_top_diag_two_iff β).1 hβ with rfl | rfl
    · exact ⟨fun _ => 1, Or.inl fun _ => zero_le_one, by simp⟩
    · exact ⟨fun _ => -1, Or.inr fun _ => by norm_num, by simp⟩

/-- The negative of that form alone is a base as well. -/
theorem isRootBase_diag_two_neg : (matDiag 2).IsRootBase ![-matEps 2 0 1] := by
  refine ⟨isCartanSubalgebra_matDiag 2, fun i => ?_, ?_, fun β hβ => ?_⟩
  · fin_cases i
    exact (isRootOf_top_diag_two_iff _).2 (Or.inr rfl)
  · rw [linearIndependent_unique_iff]
    exact ((isRootOf_top_diag_two_iff (-matEps 2 0 1)).2 (Or.inr rfl)).1
  · rcases (isRootOf_top_diag_two_iff β).1 hβ with rfl | rfl
    · exact ⟨fun _ => -1, Or.inr fun _ => by norm_num, by simp⟩
    · exact ⟨fun _ => 1, Or.inl fun _ => zero_le_one, by simp⟩

/-- A root together with its negative is not a base: the two forms are linearly dependent. -/
theorem not_isRootBase_pair_neg : ¬ (matDiag 2).IsRootBase ![matEps 2 0 1, -matEps 2 0 1] := by
  rintro ⟨-, -, hli, -⟩
  have h := (LinearIndependent.pair_iff.1 hli) 1 1 (by simp)
  exact one_ne_zero h.1

/-- The empty family is not a base of the roots of the matrices of size two: there is a root,
and the empty sum is zero. -/
theorem not_isRootBase_empty (α : Fin 0 → Module.Dual ℚ (matDiag 2)) :
    ¬ (matDiag 2).IsRootBase α := by
  rintro ⟨-, -, -, h⟩
  have hr : (matDiag 2).IsRootOf ⊤ (matEps 2 0 1) := (isRootOf_top_diag_two_iff _).2 (Or.inl rfl)
  obtain ⟨c, -, hc⟩ := h _ hr
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hc
  exact hr.1 hc

/-- Twice a root is not a base, since it is not a root. -/
theorem not_isRootBase_two_smul : ¬ (matDiag 2).IsRootBase ![(2 : ℚ) • matEps 2 0 1] := by
  rintro ⟨-, h, -, -⟩
  exact not_isRootOf_two_smul_eps (h 0)

/-- Half a root is not a base, although every root is an integer multiple of it: the members
of a base have to be roots. -/
theorem not_isRootBase_half_smul : ¬ (matDiag 2).IsRootBase ![(1 / 2 : ℚ) • matEps 2 0 1] := by
  rintro ⟨-, h, -, -⟩
  rcases (isRootOf_top_diag_two_iff _).1 (h 0) with e | e
  · have e' := congrArg (fun f : Module.Dual ℚ (matDiag 2) => f (matDiagUnit 2 0)) e
    simp [matEps_matDiagUnit] at e'
  · have e' := congrArg (fun f : Module.Dual ℚ (matDiag 2) => f (matDiagUnit 2 0)) e
    simp [matEps_matDiagUnit] at e'
    norm_num at e'

/-- With respect to the zero subalgebra of the matrices of size two the empty family is not a
base: the zero subalgebra has no roots, but it is not a Cartan subalgebra. -/
theorem not_isRootBase_bot_empty
    (α : Fin 0 → Module.Dual ℚ (⊥ : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ))) :
    ¬ (⊥ : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)).IsRootBase α :=
  not_isRootBase_bot α

/-! ### Matrices of size three -/

/-- A combination with integer coefficients of two of the forms `matEps 3 i j`, checked on every
diagonal matrix. -/
theorem matEps_three_eq_sum {i j : Fin 3} {a b : Module.Dual ℚ (matDiag 3)} (c : Fin 2 → ℤ)
    (hc : ∀ h : matDiag 3, matEps 3 i j h = c 0 * a h + c 1 * b h) :
    matEps 3 i j = ∑ l, c l • ![a, b] l := by
  refine LinearMap.ext fun h => ?_
  rw [Fin.sum_univ_two, hc h]
  simp

/-- The two forms `h ↦ h 0 0 - h 1 1` and `h ↦ h 1 1 - h 2 2` are a base of the roots of the
matrices of size three: the six roots are these two, their sum, and the three negatives. -/
theorem isRootBase_diag_three : (matDiag 3).IsRootBase ![matEps 3 0 1, matEps 3 1 2] := by
  refine ⟨isCartanSubalgebra_matDiag 3, fun i => ?_, ?_, fun β hβ => ?_⟩
  · fin_cases i
    · exact (isRootOf_top_diag_iff 3 _).2 ⟨0, 1, by decide, rfl⟩
    · exact (isRootOf_top_diag_iff 3 _).2 ⟨1, 2, by decide, rfl⟩
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have e0 := congrArg (fun f : Module.Dual ℚ (matDiag 3) => f (matDiagUnit 3 0)) hst
    have e2 := congrArg (fun f : Module.Dual ℚ (matDiag 3) => f (matDiagUnit 3 2)) hst
    simp [matEps_matDiagUnit] at e0 e2
    exact ⟨e0, e2⟩
  · obtain ⟨i, j, hij, rfl⟩ := (isRootOf_top_diag_iff 3 β).1 hβ
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨![1, 0], Or.inl (by decide), matEps_three_eq_sum _ fun h => by simp [matEps_apply]⟩
    · exact ⟨![1, 1], Or.inl (by decide), matEps_three_eq_sum _ fun h => by simp [matEps_apply]⟩
    · exact ⟨![-1, 0], Or.inr (by decide), matEps_three_eq_sum _ fun h => by simp [matEps_apply]⟩
    · exact absurd rfl hij
    · exact ⟨![0, 1], Or.inl (by decide), matEps_three_eq_sum _ fun h => by simp [matEps_apply]⟩
    · exact ⟨![-1, -1], Or.inr (by decide), matEps_three_eq_sum _ fun h => by
        simp [matEps_apply]⟩
    · exact ⟨![0, -1], Or.inr (by decide), matEps_three_eq_sum _ fun h => by simp [matEps_apply]⟩
    · exact absurd rfl hij

/-- The two roots `h ↦ h 0 0 - h 1 1` and `h ↦ h 0 0 - h 2 2` of the matrices of size three
are linearly independent but not a base: the root `h ↦ h 1 1 - h 2 2` is their difference, a
combination with coefficients of both signs. -/
theorem not_isRootBase_diag_three : ¬ (matDiag 3).IsRootBase ![matEps 3 0 1, matEps 3 0 2] := by
  rintro ⟨-, -, -, h⟩
  have hr : (matDiag 3).IsRootOf ⊤ (matEps 3 1 2) :=
    (isRootOf_top_diag_iff 3 _).2 ⟨1, 2, by decide, rfl⟩
  obtain ⟨c, hsign, hc⟩ := h _ hr
  rw [Fin.sum_univ_two] at hc
  have e1 := congrArg (fun f : Module.Dual ℚ (matDiag 3) => f (matDiagUnit 3 1)) hc
  have e2 := congrArg (fun f : Module.Dual ℚ (matDiag 3) => f (matDiagUnit 3 2)) hc
  simp [matEps_matDiagUnit] at e1 e2
  have h0 : c 0 = -1 := by
    have : (c 0 : ℚ) = -1 := by linarith
    exact_mod_cast this
  have h1 : c 1 = 1 := by
    have : (c 1 : ℚ) = 1 := by linarith
    exact_mod_cast this
  rcases hsign with hs | hs
  · have := hs 0
    omega
  · have := hs 1
    omega

/-! ### Upper triangular matrices: the order of the bracket -/

/-- The upper triangular matrices of size two over the rationals, a Lie algebra with the
commutator bracket.  Its roots `upperDiag.IsRootOf ⊤ β` with respect to its diagonal matrices
are not symmetric under `β ↦ -β`. -/
def upperTri : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {x | x 1 0 = 0}
  add_mem' := by
    intro a b ha hb
    change (a + b) 1 0 = 0
    rw [Matrix.add_apply, ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' := by
    intro c a ha
    change (c • a) 1 0 = 0
    rw [Matrix.smul_apply, ha, smul_zero]
  lie_mem' := by
    intro a b ha hb
    change ⁅a, b⁆ 1 0 = 0
    have ha' : a 1 0 = 0 := ha
    have hb' : b 1 0 = 0 := hb
    rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, ha', hb']
    ring

/-- The diagonal matrices among the upper triangular matrices of size two, the subalgebra with
respect to which the roots `upperDiag.IsRootOf ⊤ β` of the upper triangular matrices are
taken. -/
def upperDiag : LieSubalgebra ℚ upperTri where
  carrier := {x | (x : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0}
  add_mem' := by
    intro a b ha hb
    change ((a : Matrix (Fin 2) (Fin 2) ℚ) + b) 0 1 = 0
    rw [Matrix.add_apply, ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' := by
    intro c a ha
    change (c • (a : Matrix (Fin 2) (Fin 2) ℚ)) 0 1 = 0
    rw [Matrix.smul_apply, ha, smul_zero]
  lie_mem' := by
    intro a b ha hb
    change ⁅(a : Matrix (Fin 2) (Fin 2) ℚ), (b : Matrix (Fin 2) (Fin 2) ℚ)⁆ 0 1 = 0
    have ha' : (a : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0 := ha
    have hb' : (b : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0 := hb
    rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, ha', hb']
    ring

/-- The linear form `h ↦ h 0 0 - h 1 1` on the diagonal matrices among the upper triangular
matrices of size two: the only root `upperDiag.IsRootOf ⊤ upperEps` of that Lie algebra. -/
def upperEps : Module.Dual ℚ upperDiag where
  toFun h := ((h : upperTri) : Matrix (Fin 2) (Fin 2) ℚ) 0 0 -
    ((h : upperTri) : Matrix (Fin 2) (Fin 2) ℚ) 1 1
  map_add' := by
    intro h k
    change (((h : upperTri) : Matrix (Fin 2) (Fin 2) ℚ) +
      ((k : upperTri) : Matrix (Fin 2) (Fin 2) ℚ)) 0 0 -
        (((h : upperTri) : Matrix (Fin 2) (Fin 2) ℚ) +
          ((k : upperTri) : Matrix (Fin 2) (Fin 2) ℚ)) 1 1 = _
    rw [Matrix.add_apply, Matrix.add_apply]
    ring
  map_smul' := by
    intro c h
    change (c • ((h : upperTri) : Matrix (Fin 2) (Fin 2) ℚ)) 0 0 -
      (c • ((h : upperTri) : Matrix (Fin 2) (Fin 2) ℚ)) 1 1 = _
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, RingHom.id_apply,
      smul_eq_mul]
    ring

/-- The matrix unit `E_00` as a diagonal upper triangular matrix. -/
def upperUnit : upperDiag :=
  ⟨⟨Matrix.single 0 0 1, by
    change Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) 1 0 = 0
    simp⟩, by
    change Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) 0 1 = 0
    simp⟩

/-- The matrix unit `E_01` as an upper triangular matrix. -/
def upperVec : upperTri :=
  ⟨Matrix.single 0 1 1, by
    change Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) 1 0 = 0
    simp⟩

/-- The form `upperEps` takes the value one on `E_00`. -/
theorem upperEps_upperUnit : upperEps upperUnit = 1 := by
  change Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) 0 0 -
    Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) 1 1 = 1
  simp

/-- The bracket of a diagonal matrix with an upper triangular matrix, entry by entry. -/
theorem lie_upperDiag_apply (h : upperDiag) (x : upperTri) (i j : Fin 2) :
    ((⁅(h : upperTri), x⁆ : upperTri) : Matrix (Fin 2) (Fin 2) ℚ) i j =
      (((h : upperTri) : Matrix (Fin 2) (Fin 2) ℚ) i i -
        ((h : upperTri) : Matrix (Fin 2) (Fin 2) ℚ) j j) * (x : Matrix (Fin 2) (Fin 2) ℚ) i j := by
  have h10 : ((h : upperTri) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := (h : upperTri).2
  have h01 : ((h : upperTri) : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0 := h.2
  change ⁅((h : upperTri) : Matrix (Fin 2) (Fin 2) ℚ), (x : Matrix (Fin 2) (Fin 2) ℚ)⁆ i j = _
  rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [h10, h01] <;> ring

/-- The Lie algebra of upper triangular matrices of size two has exactly one root with respect
to its diagonal matrices: the form `h ↦ h 0 0 - h 1 1`, with the root vector `E_01`. -/
theorem isRootOf_top_upperDiag_iff (β : Module.Dual ℚ upperDiag) :
    upperDiag.IsRootOf ⊤ β ↔ β = upperEps := by
  constructor
  · rintro ⟨hβ, x, -, hx, hr⟩
    have key : ∀ i j : Fin 2, ∀ h : upperDiag,
        (((h : upperTri) : Matrix (Fin 2) (Fin 2) ℚ) i i -
          ((h : upperTri) : Matrix (Fin 2) (Fin 2) ℚ) j j) * (x : Matrix (Fin 2) (Fin 2) ℚ) i j =
            β h * (x : Matrix (Fin 2) (Fin 2) ℚ) i j := by
      intro i j h
      rw [← lie_upperDiag_apply, hr h]
      rfl
    by_cases h01 : (x : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0
    · exfalso
      apply hβ
      have hx' : ∃ i : Fin 2, (x : Matrix (Fin 2) (Fin 2) ℚ) i i ≠ 0 := by
        by_contra hcon
        simp only [not_exists, not_not] at hcon
        apply hx
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j
        · exact hcon 0
        · exact h01
        · exact x.2
        · exact hcon 1
      obtain ⟨i, hi⟩ := hx'
      refine LinearMap.ext fun h => ?_
      have e := key i i h
      rw [sub_self, zero_mul] at e
      rw [LinearMap.zero_apply]
      exact ((mul_eq_zero.1 e.symm).resolve_right hi)
    · refine LinearMap.ext fun h => ?_
      exact (mul_right_cancel₀ h01 (key 0 1 h)).symm
  · rintro rfl
    refine ⟨?_, upperVec, LieSubmodule.mem_top _, ?_, fun h => ?_⟩
    · intro e
      have e' := congrArg (fun f : Module.Dual ℚ upperDiag => f upperUnit) e
      simp only [upperEps_upperUnit, LinearMap.zero_apply] at e'
      exact one_ne_zero e'
    · intro e
      have e' := congrArg (fun y : upperTri => (y : Matrix (Fin 2) (Fin 2) ℚ) 0 1) e
      change Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) 0 1 = 0 at e'
      simp at e'
    · apply Subtype.ext
      ext i j
      rw [lie_upperDiag_apply]
      change _ = (upperEps h • (upperVec : Matrix (Fin 2) (Fin 2) ℚ)) i j
      rw [Matrix.smul_apply, smul_eq_mul]
      change _ * Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) i j =
        (((h : upperTri) : Matrix (Fin 2) (Fin 2) ℚ) 0 0 -
          ((h : upperTri) : Matrix (Fin 2) (Fin 2) ℚ) 1 1) *
            Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) i j
      fin_cases i <;> fin_cases j <;> simp

/-- The negative of the root of the upper triangular matrices is not a root: in the condition
`⁅h, x⁆ = α h • x` the element of the subalgebra stands first. -/
theorem not_isRootOf_neg_upperEps : ¬ upperDiag.IsRootOf ⊤ (-upperEps) := by
  rw [isRootOf_top_upperDiag_iff]
  intro e
  have e' := congrArg (fun f : Module.Dual ℚ upperDiag => f upperUnit) e
  simp only [LinearMap.neg_apply, upperEps_upperUnit] at e'
  norm_num at e'

end LieSubalgebra
