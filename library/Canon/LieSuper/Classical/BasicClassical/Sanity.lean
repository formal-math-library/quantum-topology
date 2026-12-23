import Canon.LieSuper.Classical.BasicClassical
import Canon.LieSuper.Classical.Sanity
import Canon.Lemmas.ComparisonTheorems.BasicClassical.CompleteReducibility
import Canon.Lemmas.ComparisonTheorems.BasicClassical.Converse
import Canon.Lemmas.LieSuper.CrossProduct
import Canon.Lemmas.LieSuper.Hamiltonian
import Canon.Lemmas.LieSuper.Ladder.DTwoOneKilling
import Canon.Lie.Reductive.Sanity
import Canon.Models.FurtherNotions.LieSuper.Queer
import Canon.Models.FurtherNotions.LieSuper.SlTwoOneCentre
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Tests for basic classical Lie superalgebras

* Being basic classical is invariant under isomorphism; the even part is a reductive Lie algebra,
  and this can be replaced by the condition that every ideal of the even part has a complementary
  ideal; the odd part has even dimension.
* A Lie algebra is basic classical exactly when it is simple of finite dimension.
* Examples: `sl(m|n)` for `m ≠ n` and `m + n ≥ 2`, `psl(n|n)` for `n ≥ 2`, `osp(1|2)`, `F(4)`,
  `G(3)` and `D(2,1;α)` for `α ≠ 0, -1`.  The even part of `sl(2|1)` is reductive and not
  semisimple, and the Killing form of `D(2,1;α)` is zero.
* What fails, for each condition: the general linear Lie superalgebra `gl(V)` and the product of two
  copies of a Lie superalgebra, which are not simple; the Hamiltonian Lie superalgebra `H(6)`, which
  is simple and has an invariant form, but whose even part is not reductive; the queer Lie
  superalgebra `psq(3)`, which is simple with even part `sl(3)`, but has no even invariant form; the
  cross product on `K(t)³`, a simple Lie algebra over `K` with an invariant form, of infinite
  dimension.
-/

namespace ComparisonTheorems.BasicClassical.Sanity

open LieSuperalgebraB LieSuperalgebraB.Sanity LieSuperalgebraB.ClassicalSanity
  LieSuperalgebraB.DirectSumSanity

universe u v w

/-! ### Invariance, and the parts of a basic classical Lie superalgebra -/

section General

variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {L : Type v} [AddCommGroup L]
  [Module K L] {L' : Type w} [AddCommGroup L'] [Module K L']

/-- Being basic classical is invariant under isomorphism. -/
theorem isBasicClassical_of_isIsomorphic {g : LieSuperalgebraB K L} {g' : LieSuperalgebraB K L'}
    (hiso : g.IsIsomorphic g') (h : IsBasicClassical g) : IsBasicClassical g' := by
  have := h.finite
  obtain ⟨B, hB⟩ := h.exists_isMetrized
  obtain ⟨hB', hr⟩ := exists_isMetrized_of_isIsomorphic hiso hB h.hasCentralRadical
  exact ⟨Module.Finite.equiv hiso.choose, IsIsomorphic.isSimple (IsIsomorphic.symm hiso) h.isSimple,
    hr, hB'⟩

/-- The even part of a basic classical Lie superalgebra is a reductive Lie algebra. -/
theorem isReductive_part_zero {g : LieSuperalgebraB K L} (h : IsBasicClassical g) :
    LieAlgebra.IsReductive K (g.part 0) :=
  have := h.finite
  LieAlgebra.isReductive_iff_hasCentralRadical.2 ⟨inferInstance, h.hasCentralRadical⟩

/-- Among the simple Lie superalgebras of finite dimension with a non-degenerate even supersymmetric
invariant form, the basic classical ones are those whose even part acts completely reducibly on
itself: every ideal of the even part has a complementary ideal. -/
theorem isBasicClassical_iff_complementedLattice [Module.Finite K L] {g : LieSuperalgebraB K L}
    {B : LinearMap.BilinForm K L} (hs : g.IsSimple) (hB : g.IsMetrized B) :
    IsBasicClassical g ↔ ComplementedLattice (LieIdeal K (g.part 0)) :=
  ⟨fun h => hasCentralRadical_iff_complementedLattice.1 h.hasCentralRadical,
    fun h => ⟨inferInstance, hs, hasCentralRadical_iff_complementedLattice.2 h, B, hB⟩⟩

omit [IsAlgClosed K] in
/-- A space of finite dimension with a non-degenerate antisymmetric form has even dimension. -/
theorem even_finrank_of_antisymm [Module.Finite K L] (b : LinearMap.BilinForm K L)
    (hb : b.Nondegenerate) (hanti : ∀ x y, b x y = -b y x) : Even (Module.finrank K L) := by
  let e := Module.finBasis K L
  have h1 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero e).1 hb
  have h2 : (LinearMap.BilinForm.toMatrix e b).transpose = -LinearMap.BilinForm.toMatrix e b := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, hanti (e j) (e i)]
  have h3 := congrArg Matrix.det h2
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin] at h3
  by_contra hodd
  rw [(Nat.not_even_iff_odd.1 hodd).neg_one_pow, neg_one_mul] at h3
  exact h1 (self_eq_neg.1 h3)

/-- The odd part of a basic classical Lie superalgebra has even dimension: the invariant form is
antisymmetric on it. -/
theorem even_finrank_part_one {g : LieSuperalgebraB K L} (h : IsBasicClassical g) :
    Even (Module.finrank K (g.part 1)) := by
  have := h.finite
  obtain ⟨B, hB⟩ := h.exists_isMetrized
  have hanti : ∀ x y : g.part 1, B.restrict (g.part 1) x y = -B.restrict (g.part 1) y x := by
    intro x y
    have h1 := hB.supersymmetric 1 1 x y x.2 y.2
    rwa [ZMod.val_one, mul_one, pow_one, neg_one_mul] at h1
  have hnd : ∀ x : g.part 1, (∀ y, B.restrict (g.part 1) x y = 0) → x = 0 := by
    refine fun x hx => Subtype.ext (hB.nondegenerate.1 x.1 fun z => ?_)
    obtain ⟨z0, hz0, z1, hz1, rfl⟩ := exists_even_add_odd g z
    rw [map_add, (hB.even z0 hz0 x x.2).2, zero_add]
    exact hx ⟨z1, hz1⟩
  refine even_finrank_of_antisymm (B.restrict (g.part 1)) ⟨hnd, fun y hy => hnd y fun x => ?_⟩ hanti
  rw [hanti, hy x, neg_zero]

end General

/-! ### Lie algebras -/

/-- A Lie algebra is basic classical, as a Lie superalgebra with zero odd part, exactly when it is
a simple Lie algebra of finite dimension. -/
theorem ofLie_isBasicClassical_iff (K : Type u) (L : Type v) [Field K] [IsAlgClosed K] [CharZero K]
    [LieRing L] [LieAlgebra K L] :
    IsBasicClassical (ofLie K L) ↔ Module.Finite K L ∧ LieAlgebra.IsSimple K L := by
  refine ⟨fun h => ⟨h.finite, (ofLie_isSimple_iff K L).1 h.isSimple⟩, fun ⟨hfin, hs⟩ => ?_⟩
  have hs' := (ofLie_isSimple_iff K L).2 hs
  obtain ⟨hB, hr⟩ := exists_isMetrized_of_part_one_eq_bot hs' (ofLie_part_one K L)
  exact ⟨hfin, hs', hr, hB⟩

/-! ### Examples -/

section Examples

variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

/-- `sl(m|n)` is basic classical for `m ≠ n` and `m + n ≥ 2`. -/
theorem sl_isBasicClassical (m n : ℕ) (hmn : m ≠ n) (h2 : 2 ≤ m + n) :
    IsBasicClassical (sl K m n) := by
  have h := (sl_isBasicSimple K m n hmn h2).1
  obtain ⟨hB, hr⟩ := exists_isMetrized_of_isBasicSimple h
  exact ⟨h.1, h.2.1, hr, hB⟩

/-- `sl(2|1)` is basic classical, and its even part, the Lie algebra `gl(2)`, is not semisimple:
its radical is not zero. -/
theorem exists_isSl_two_one :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (g : LieSuperalgebraB K L),
      g.IsSl 2 1 ∧ IsBasicClassical g ∧ ¬LieAlgebra.HasTrivialRadical K (g.part 0) :=
  ⟨_, _, _, sl K 2 1, sl_isSl K 2 1, sl_isBasicClassical K 2 1 (by decide) (by decide),
    not_hasTrivialRadical_sl_two_one K⟩

/-- `psl(n|n)` is basic classical for `n ≥ 2`. -/
theorem psl_isBasicClassical (n : ℕ) (hn : 2 ≤ n) : IsBasicClassical (psl K n (by omega)) := by
  have h := (psl_isBasicSimple K n hn).1
  obtain ⟨hB, hr⟩ := exists_isMetrized_of_isBasicSimple h
  exact ⟨h.1, h.2.1, hr, hB⟩

/-- `osp(1|2)` is basic classical, and some odd element of it has a nonzero bracket with itself. -/
theorem exists_isOsp_one_two :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (g : LieSuperalgebraB K L),
      g.IsOsp 1 2 ∧ IsBasicClassical g ∧ ∃ x ∈ g.part 1, g.bracket x x ≠ 0 := by
  obtain ⟨hB, hr⟩ := exists_isMetrized_of_isOsp (osp12Over_isOsp K)
  refine ⟨_, _, _, osp12Over K, osp12Over_isOsp K, ⟨inferInstance, osp12Over_isSimple K, hr, hB⟩,
    ![0, 0, 0, 1, 0], (mem_osp12Over_part _).2.2 (by simp), fun h => ?_⟩
  have h1 := congrFun h 1
  simp [osp12Over_bracket_apply] at h1

/-- `F(4)` and `G(3)` are basic classical. -/
theorem fFour_isBasicClassical_gThree_isBasicClassical :
    IsBasicClassical (fFour K) ∧ IsBasicClassical (gThree K) := by
  have h := (fFour_isBasicSimple K).1
  have h' := (gThree_isBasicSimple K).1
  obtain ⟨hB, hr⟩ := exists_isMetrized_of_isBasicSimple h
  obtain ⟨hB', hr'⟩ := exists_isMetrized_of_isBasicSimple h'
  exact ⟨⟨h.1, h.2.1, hr, hB⟩, ⟨h'.1, h'.2.1, hr', hB'⟩⟩

variable {K} in
/-- For `α ≠ 0` and `α ≠ -1` the Lie superalgebra `D(2,1;α)` is basic classical, although its
Killing form `str (ad x ∘ ad y)` is zero. -/
theorem exists_isDTwoOneAlpha (α : K) (h0 : α ≠ 0) (h1 : α ≠ -1) :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (g : LieSuperalgebraB K L),
      g.IsDTwoOneAlpha α ∧ IsBasicClassical g ∧
        ∀ x y, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 0 := by
  have h := (dTwoOneAlpha_isBasicSimple α h0 h1).1
  obtain ⟨hB, hr⟩ := exists_isMetrized_of_isBasicSimple h
  exact ⟨_, _, _, dTwoOneAlpha α, dTwoOneAlpha_isDTwoOneAlpha α, ⟨h.1, h.2.1, hr, hB⟩,
    (dTwoOneAlpha_isDTwoOneAlpha α).supertrace_bracket_comp_bracket⟩

end Examples

/-! ### What fails -/

section NonExamples

variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

variable {K} in
/-- A Lie superalgebra whose bracket is zero, for instance a line, is not basic classical. -/
theorem not_isBasicClassical_of_bracket_eq_zero {L : Type v} [AddCommGroup L] [Module K L]
    {g : LieSuperalgebraB K L} (hg : ∀ x y, g.bracket x y = 0) : ¬IsBasicClassical g := by
  intro h
  obtain ⟨x, y, hxy⟩ := h.isSimple.1
  exact hxy (hg x y)

variable {K} in
/-- The general linear Lie superalgebra of a nonzero super vector space, for instance `gl(1|1)`, is
not basic classical: the multiples of the identity are an ideal. -/
theorem gl_not_isBasicClassical {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ε : ι → ZMod 2) : ¬IsBasicClassical (gl (R := K) ε) := by
  intro h
  exact one_ne_zero (IsDirectSumOfSimple.eq_zero_of_bracket_eq_zero _
    (IsSimple.isDirectSumOfSimple _ h.isSimple) (1 : Matrix ι ι K)
    (fun x => LieSuper.superCommutator_one_right _ x) (Or.inl (Matrix.one_mem_parityPart ε)))

variable {K} in
/-- The product of two copies of a Lie superalgebra is not basic classical: it is not simple. -/
theorem pi_two_not_isBasicClassical {L : Type v} [AddCommGroup L] [Module K L]
    (g : LieSuperalgebraB K L) : ¬IsBasicClassical (pi fun _ : Fin 2 => g) := by
  intro h
  obtain ⟨x, y, hxy⟩ := h.isSimple.1
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := Function.ne_iff.1 fun h0 : x = 0 => hxy (by simp [h0])
  exact pi_two_not_isSimple g hk h.isSimple

/-- The Hamiltonian Lie superalgebra `H(6)` has finite dimension, is simple and carries a
non-degenerate even supersymmetric invariant form, but it is not basic classical: its even part is
not reductive. -/
theorem hamiltonian_six_not_isBasicClassical :
    (Hamiltonian.algebra K 6).IsSimple ∧ (∃ B, (Hamiltonian.algebra K 6).IsMetrized B) ∧
      ¬IsBasicClassical (Hamiltonian.algebra K 6) :=
  ⟨Hamiltonian.isSimple (by decide), ⟨_, Hamiltonian.isMetrized (by decide)⟩,
    fun h => Hamiltonian.not_hasCentralRadical (by decide) le_rfl h.hasCentralRadical⟩

/-- The queer Lie superalgebra `psq(3)` has finite dimension, is simple and has a reductive even
part, but it is not basic classical: it carries no non-degenerate even supersymmetric invariant
form. -/
theorem psq_not_isBasicClassical :
    (psq K).IsSimple ∧ LieAlgebra.HasCentralRadical K ((psq K).part 0) ∧
      ¬IsBasicClassical (psq K) :=
  ⟨psq_isSimple K, hasCentralRadical_psq,
    fun h => psq_not_isMetrized _ h.exists_isMetrized.choose_spec⟩

/-- The space `K(t)³` with the cross product is a simple Lie algebra over `K` with an invariant
form, but it is not basic classical: its dimension over `K` is infinite. -/
theorem crossProduct_not_isBasicClassical :
    (CrossProduct.algebra K (RatFunc K)).IsSimple ∧
      (∃ B, (CrossProduct.algebra K (RatFunc K)).IsMetrized B) ∧
        ¬IsBasicClassical (CrossProduct.algebra K (RatFunc K)) := by
  obtain ⟨φ, hφ⟩ := exists_ne (0 : RatFunc K →ₗ[K] K)
  exact ⟨CrossProduct.isSimple K _, ⟨_, CrossProduct.isMetrized hφ⟩,
    fun h => CrossProduct.not_finite (fun _ => RatFunc.transcendental_X
      (Algebra.IsAlgebraic.isAlgebraic (R := K) RatFunc.X)) h.finite⟩

end NonExamples

end ComparisonTheorems.BasicClassical.Sanity
