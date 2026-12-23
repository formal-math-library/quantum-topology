/-
Tests for the form induced on the dual of a subalgebra and for the normalisation of an invariant
form by the square length of the long roots.
-/
import Canon.Lie.RootLength
import Canon.Lemmas.Lie.RootModels
import Canon.Lemmas.Lie.RootModelsTwoFactors
import Canon.Lemmas.Lie.SplitModels
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Tests for `LieSubalgebra.dualForm` and `LieSubalgebra.IsLongRootNormalized`

* `dualForm`: the link `(B x, B y) ↦ B x y` with the form on the subalgebra, which determines
  it; symmetry; the rule `dualForm (c • B) = c⁻¹ • dualForm B`; the value `0` when the
  restriction of the form does not identify the subalgebra with its dual;
* values for `gl₂` with the diagonal subalgebra: the root `h ↦ h 0 0 - h 1 1` has square length
  `2` in the trace form and `1 / 2` in four times the trace form; for a form that is not
  symmetric the order of the two arguments matters;
* `IsLongRootNormalized`: the form is symmetric and invariant and the subalgebra is a splitting
  Cartan subalgebra, which over an algebraically closed field is every Cartan subalgebra; with
  respect to the Cartan subalgebra of the matrices `a • 1 + b • J` of `gl₂`, which is not
  splitting over the rationals and has no roots, no form is normalised;
  for a simple Lie algebra the condition is on the long roots of the algebra itself;
  the trace form of `gl₂` is normalised, and no other multiple of it is; the form `tr (x yᵀ)`,
  which is symmetric and measures the same square lengths but is not invariant, is not; with
  respect to the zero subalgebra no form is; on an abelian Lie algebra every symmetric form is,
  and a form that is not symmetric is not; a form that is degenerate on the subalgebra is not
  normalised when a simple ideal has a root;
* `sp₄` with the diagonal subalgebra, where roots have two lengths: in the trace form the long
  roots have square length `2` and the short ones `1`; the trace form is normalised, and no
  other multiple of it is, in particular not the one in which the short roots have square
  length `2`;
* `gl₂ × gl₂`, which has two simple ideals: each is normalised by its own long roots, so the
  sum of the trace form of one factor and four times that of the other is not normalised,
  although the roots that are longest among all roots have square length `2` in it.
-/

namespace LieSubalgebra

section General

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L] (H : LieSubalgebra K L)

theorem dualForm_of_not_bijective (B : LinearMap.BilinForm K L)
    (hB : ¬ Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L))) :
    H.dualForm B = 0 :=
  dif_neg hB

theorem dualForm_apply_apply (B : LinearMap.BilinForm K L)
    (hB : Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L))) (x y : H) :
    H.dualForm B (B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L) x)
      (B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L) y) = B x y := by
  unfold dualForm LinearMap.BilinForm.dualForm
  rw [dif_pos hB]
  have h : ∀ z : H, (LinearEquiv.ofBijective _ hB).symm
      (B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L) z) = z :=
    fun z => (LinearEquiv.ofBijective _ hB).symm_apply_apply z
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, h]
  rfl

theorem dualForm_eq_of_apply_eq (B : LinearMap.BilinForm K L)
    (hB : Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L)))
    {l m : Module.Dual K H} {x y : H} (hx : ∀ h : H, B x h = l h) (hy : ∀ h : H, B y h = m h) :
    H.dualForm B l m = B x y := by
  have e1 : B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L) x = l :=
    LinearMap.ext fun h => hx h
  have e2 : B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L) y = m :=
    LinearMap.ext fun h => hy h
  rw [← e1, ← e2]
  exact dualForm_apply_apply H B hB x y

theorem dualForm_isSymm (B : LinearMap.BilinForm K L) (hs : B.IsSymm) :
    (H.dualForm B).IsSymm := by
  by_cases hB : Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L))
  · refine ⟨fun l m => ?_⟩
    obtain ⟨x, rfl⟩ := hB.2 l
    obtain ⟨y, rfl⟩ := hB.2 m
    rw [dualForm_apply_apply H B hB, dualForm_apply_apply H B hB, hs.eq]
  · rw [dualForm_of_not_bijective H B hB]
    exact ⟨fun _ _ => rfl⟩

theorem bijective_smul_iff {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (f : V →ₗ[K] W) {c : K} (hc : c ≠ 0) :
    Function.Bijective (c • f) ↔ Function.Bijective f := by
  have h1 : Function.Bijective fun w : W => c • w := MulAction.bijective₀ hc
  have e : ((c • f : V →ₗ[K] W) : V → W) = (fun w : W => c • w) ∘ f := rfl
  rw [e]
  exact ⟨fun h => (Function.Bijective.of_comp_iff' h1 f).1 h, fun h => h1.comp h⟩

theorem dualForm_smul (B : LinearMap.BilinForm K L) (c : K) (hc : c ≠ 0) :
    H.dualForm (c • B) = c⁻¹ • H.dualForm B := by
  have hr : (c • B).compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L) =
      c • B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L) := rfl
  by_cases hB : Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L))
  · have hB' : Function.Bijective ((c • B).compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L)) := by
      rw [hr]
      exact (bijective_smul_iff _ hc).2 hB
    ext l m
    obtain ⟨x, rfl⟩ := hB.2 l
    obtain ⟨y, rfl⟩ := hB.2 m
    have key : ∀ z : H, B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L) z =
        (c • B).compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L) (c⁻¹ • z) := by
      intro z
      rw [hr, map_smul, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [LinearMap.smul_apply, LinearMap.smul_apply, dualForm_apply_apply H B hB, key x, key y,
      dualForm_apply_apply H (c • B) hB']
    have hs : ∀ z : H, (((c⁻¹ • z : H) : H) : L) = c⁻¹ • (z : L) := fun _ => rfl
    simp only [LinearMap.smul_apply, hs, map_smul, smul_eq_mul]
    field_simp
  · have hB' : ¬ Function.Bijective
        ((c • B).compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L)) := by
      rw [hr]
      exact fun h => hB ((bijective_smul_iff _ hc).1 h)
    rw [dualForm_of_not_bijective H B hB, dualForm_of_not_bijective H _ hB', smul_zero]

theorem dualForm_zero : H.dualForm (0 : LinearMap.BilinForm K L) = 0 := by
  unfold dualForm LinearMap.BilinForm.dualForm
  split_ifs with h
  · rfl
  · rfl

/-- A normalised form is taken with respect to a Cartan subalgebra. -/
theorem IsLongRootNormalized.isCartanSubalgebra [CharZero K] {B : LinearMap.BilinForm K L}
    (h : H.IsLongRootNormalized B) : H.IsCartanSubalgebra :=
  h.1

/-- A normalised form is taken with respect to a splitting Cartan subalgebra: the subalgebra
acts by triangularisable endomorphisms, so that the Lie algebra is the sum of its weight spaces
for the subalgebra when it has finite dimension. -/
theorem IsLongRootNormalized.isTriangularizable [CharZero K] {B : LinearMap.BilinForm K L}
    (h : H.IsLongRootNormalized B) : LieModule.IsTriangularizable K H L :=
  h.2.1

/-- With respect to a splitting Cartan subalgebra the Lie algebra, when it has finite dimension,
is the sum of the weight spaces of the subalgebra: this is what a normalised form assumes of
the subalgebra.  The nilpotency of the subalgebra, which holds for a Cartan subalgebra, is an
instance argument because the weight spaces are defined by means of it. -/
theorem IsLongRootNormalized.iSup_genWeightSpace_eq_top [CharZero K] [FiniteDimensional K L]
    [LieRing.IsNilpotent H] {B : LinearMap.BilinForm K L} (h : H.IsLongRootNormalized B) :
    ⨆ χ : H → K, LieModule.genWeightSpace L χ = ⊤ := by
  have := h.isTriangularizable
  exact LieModule.iSup_genWeightSpace_eq_top K H L

/-- A normalised form is symmetric. -/
theorem IsLongRootNormalized.apply_comm [CharZero K] {B : LinearMap.BilinForm K L}
    (h : H.IsLongRootNormalized B) (x y : L) : B x y = B y x :=
  h.2.2.1.eq x y

/-- A normalised form is invariant, in the usual form `B ⁅x, y⁆ z = B x ⁅y, z⁆`. -/
theorem IsLongRootNormalized.apply_lie_eq [CharZero K] {B : LinearMap.BilinForm K L}
    (h : H.IsLongRootNormalized B) (x y z : L) : B ⁅x, y⁆ z = B x ⁅y, z⁆ := by
  have e := h.2.2.2.1 y x z
  rw [← lie_skew, map_neg, LinearMap.neg_apply] at e
  exact neg_injective e

/-- Over an algebraically closed field, as in the source, every Cartan subalgebra of a
finite-dimensional Lie algebra is splitting, and the condition is the one of the source: a
symmetric invariant form for which the long roots of every simple ideal have square length
`2`. -/
theorem isLongRootNormalized_iff_of_isAlgClosed [CharZero K] [IsAlgClosed K]
    [FiniteDimensional K L] (B : LinearMap.BilinForm K L) :
    H.IsLongRootNormalized B ↔ H.IsCartanSubalgebra ∧ B.IsSymm ∧ B.lieInvariant L ∧
      ∀ I : LieIdeal K L, LieAlgebra.IsSimple K I → ∀ β, H.IsRootOf I β →
        (∀ γ, H.IsRootOf I γ → ∃ r : ℚ, r ≤ 1 ∧ H.dualForm B γ γ = r * H.dualForm B β β) →
          H.dualForm B β β = 2 :=
  ⟨fun ⟨h1, _, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1, inferInstance, h2, h3, h4⟩⟩

/-- For a simple Lie algebra `L` the only simple ideal is `L` itself: a symmetric invariant
form is normalised with respect to a splitting Cartan subalgebra when the long roots of `L`
have square length `2`. -/
theorem isLongRootNormalized_iff_of_isSimple [CharZero K] [LieAlgebra.IsSimple K L]
    (B : LinearMap.BilinForm K L) :
    H.IsLongRootNormalized B ↔ H.IsCartanSubalgebra ∧ LieModule.IsTriangularizable K H L ∧
      B.IsSymm ∧ B.lieInvariant L ∧
      ∀ β, H.IsRootOf ⊤ β →
        (∀ γ, H.IsRootOf ⊤ γ → ∃ r : ℚ, r ≤ 1 ∧ H.dualForm B γ γ = r * H.dualForm B β β) →
          H.dualForm B β β = 2 := by
  constructor
  · rintro ⟨h1, ht, h2, h3, h4⟩
    exact ⟨h1, ht, h2, h3, fun β hβ hl =>
      h4 ⊤ (LieAlgebra.IsSemisimple.isSimple_of_isAtom ⊤ isAtom_top) β hβ hl⟩
  · rintro ⟨h1, ht, h2, h3, h4⟩
    refine ⟨h1, ht, h2, h3, fun I _ β hβ hl => ?_⟩
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with rfl | rfl
    · obtain ⟨-, x, hx, hx0, -⟩ := hβ
      exact absurd ((LieSubmodule.mem_bot x).1 hx) hx0
    · exact h4 β hβ hl

/-- In an abelian Lie algebra the whole algebra is its Cartan subalgebra, which is splitting
because all brackets vanish, and there are no roots: every symmetric form is normalised. -/
theorem isLongRootNormalized_top_of_isLieAbelian [CharZero K] [IsLieAbelian L]
    (B : LinearMap.BilinForm K L) (hB : B.IsSymm) :
    (⊤ : LieSubalgebra K L).IsLongRootNormalized B := by
  have hab : IsLieAbelian (⊤ : LieSubalgebra K L) :=
    ⟨fun x y => Subtype.ext (trivial_lie_zero L L x.1 y.1)⟩
  refine ⟨⟨inferInstance, top_le_iff.1 (LieSubalgebra.le_normalizer _)⟩,
    isTriangularizable_top_of_isLieAbelian, hB, fun x y z => ?_, ?_⟩
  · rw [trivial_lie_zero, trivial_lie_zero, map_zero, LinearMap.zero_apply, map_zero, neg_zero]
  · intro I _ β hβ _
    obtain ⟨hβ0, x, -, hx0, hr⟩ := hβ
    exfalso
    apply hβ0
    refine LinearMap.ext fun h => ?_
    have e := hr h
    rw [trivial_lie_zero, eq_comm, smul_eq_zero] at e
    exact e.resolve_right hx0

/-- With respect to the zero subalgebra of a Lie algebra that is not zero no form is
normalised: the zero subalgebra is not a Cartan subalgebra. -/
theorem not_isLongRootNormalized_bot [CharZero K] [Nontrivial L]
    (B : LinearMap.BilinForm K L) : ¬ (⊥ : LieSubalgebra K L).IsLongRootNormalized B := by
  intro h
  have := h.1
  exact LieSubalgebra.ne_bot_of_isCartanSubalgebra (⊥ : LieSubalgebra K L) rfl

/-- A form whose restriction to the subalgebra does not identify it with its dual is not
normalised as soon as a simple ideal has a root: all square lengths are then zero. -/
theorem not_isLongRootNormalized_of_not_bijective [CharZero K] (B : LinearMap.BilinForm K L)
    (hB : ¬ Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L)))
    {I : LieIdeal K L} (hI : LieAlgebra.IsSimple K I) {β : Module.Dual K H}
    (hβ : H.IsRootOf I β) : ¬ H.IsLongRootNormalized B := by
  rintro ⟨-, -, -, -, h⟩
  have e := h I hI β hβ fun γ _ => ⟨1, le_refl 1, by
    rw [dualForm_of_not_bijective H B hB]
    simp⟩
  rw [dualForm_of_not_bijective H B hB] at e
  simp at e

end General

section Abelian

attribute [local instance] LieRing.ofAssociativeRing

/-- The form `(x, y) ↦ x.1 * y.2` on `ℚ × ℚ`, a commutative ring and so an abelian Lie algebra
with the commutator as bracket: the form is invariant, since all brackets vanish, and it is not
symmetric. -/
def pairForm : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)

theorem pairForm_apply (x y : ℚ × ℚ) : pairForm x y = x.1 * y.2 :=
  rfl

/-- The Lie algebra `ℚ × ℚ` is abelian. -/
theorem isLieAbelian_prod : IsLieAbelian (ℚ × ℚ) :=
  ⟨fun x y => by rw [Ring.lie_def, mul_comm, sub_self]⟩

/-- The symmetric form `(x, y) ↦ x.1 * y.2 + x.2 * y.1` on the abelian Lie algebra `ℚ × ℚ` is
normalised with respect to the whole algebra. -/
theorem isLongRootNormalized_pairForm_add_flip :
    (⊤ : LieSubalgebra ℚ (ℚ × ℚ)).IsLongRootNormalized (pairForm + pairForm.flip) := by
  have := isLieAbelian_prod
  refine isLongRootNormalized_top_of_isLieAbelian _ ⟨fun x y => ?_⟩
  change pairForm x y + pairForm y x = pairForm y x + pairForm x y
  ring

/-- The form `(x, y) ↦ x.1 * y.2` on the abelian Lie algebra `ℚ × ℚ` is not normalised, although
it is invariant and there are no roots: it is not symmetric. -/
theorem not_isLongRootNormalized_pairForm :
    ¬ (⊤ : LieSubalgebra ℚ (ℚ × ℚ)).IsLongRootNormalized pairForm := by
  rintro ⟨-, -, hs, -, -⟩
  have e := hs.eq (1, 0) (0, 1)
  rw [pairForm_apply, pairForm_apply] at e
  norm_num at e

end Abelian

section GlTwo

attribute [local instance] LieRing.ofAssociativeRing

/-- The diagonal matrices in the Lie algebra of all `2 × 2` rational matrices, with the
commutator as bracket. -/
def diagGl2 : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {x | x 0 1 = 0 ∧ x 1 0 = 0}
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by simp [h1, h3], by simp [h2, h4]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := by
    rintro c x ⟨h1, h2⟩
    exact ⟨by simp [h1], by simp [h2]⟩
  lie_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    constructor <;>
      simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4]

/-- The trace form `(x, y) ↦ tr (x y)` on `2 × 2` rational matrices. -/
def traceFormGl2 : LinearMap.BilinForm ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  (LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ)).compr₂ (Matrix.traceLinearMap (Fin 2) ℚ ℚ)

/-- The form `(x, y) ↦ tr (x y) + x 0 0 * y 1 1` on `2 × 2` rational matrices, which is not
symmetric. -/
def skewFormGl2 : LinearMap.BilinForm ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  traceFormGl2 + (LinearMap.mul ℚ ℚ).compl₁₂ (Matrix.entryLinearMap ℚ ℚ 0 0)
    (Matrix.entryLinearMap ℚ ℚ 1 1)

/-- The linear form `h ↦ p * h 0 0 + q * h 1 1` on the diagonal matrices. -/
def diagGl2Form (p q : ℚ) : Module.Dual ℚ diagGl2 where
  toFun h := p * (h : Matrix (Fin 2) (Fin 2) ℚ) 0 0 + q * (h : Matrix (Fin 2) (Fin 2) ℚ) 1 1
  map_add' x y := by
    change p * (x.1 + y.1) 0 0 + q * (x.1 + y.1) 1 1 = _
    simp only [Matrix.add_apply]
    ring
  map_smul' c x := by
    change p * (c • x.1) 0 0 + q * (c • x.1) 1 1 = _
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The linear form `h ↦ h 0 0 - h 1 1` on the diagonal matrices, the positive root of `gl₂`. -/
def alphaGl2 : Module.Dual ℚ diagGl2 :=
  diagGl2Form 1 (-1)

/-- The diagonal matrix with entries `a`, `b`, as an element of the diagonal subalgebra. -/
def diagGl2Elem (a b : ℚ) : diagGl2 :=
  ⟨!![a, 0; 0, b], by constructor <;> simp⟩

theorem diagGl2Form_apply (p q : ℚ) (h : diagGl2) :
    diagGl2Form p q h = p * h.1 0 0 + q * h.1 1 1 :=
  rfl

theorem traceFormGl2_apply (x y : Matrix (Fin 2) (Fin 2) ℚ) :
    traceFormGl2 x y = x 0 0 * y 0 0 + x 0 1 * y 1 0 + (x 1 0 * y 0 1 + x 1 1 * y 1 1) := by
  simp [traceFormGl2, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

theorem skewFormGl2_apply (x y : Matrix (Fin 2) (Fin 2) ℚ) :
    skewFormGl2 x y = traceFormGl2 x y + x 0 0 * y 1 1 :=
  rfl

theorem bijective_traceFormGl2 : Function.Bijective
    (traceFormGl2.compl₁₂ (diagGl2.incl : diagGl2 →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)
      (diagGl2.incl : diagGl2 →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)) := by
  refine bijective_compl₁₂_of_diag_two (fun _ => Iff.rfl) traceFormGl2 (s := 1) (t := 0) (u := 0)
    (v := 1) ?_ ?_ ?_ ?_ (by norm_num) <;> simp [traceFormGl2_apply]

theorem bijective_skewFormGl2 : Function.Bijective
    (skewFormGl2.compl₁₂ (diagGl2.incl : diagGl2 →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)
      (diagGl2.incl : diagGl2 →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)) := by
  refine bijective_compl₁₂_of_diag_two (fun _ => Iff.rfl) skewFormGl2 (s := 1) (t := 1) (u := 0)
    (v := 1) ?_ ?_ ?_ ?_ (by norm_num) <;> simp [skewFormGl2_apply, traceFormGl2_apply]

/-- In the trace form of `gl₂` the form induced on the dual of the diagonal subalgebra is the
standard scalar product in the coordinates `h ↦ h 0 0`, `h ↦ h 1 1`. -/
theorem dualForm_traceFormGl2 (p q p' q' : ℚ) :
    diagGl2.dualForm traceFormGl2 (diagGl2Form p q) (diagGl2Form p' q') = p * p' + q * q' := by
  have key := dualForm_eq_of_apply_eq diagGl2 traceFormGl2 bijective_traceFormGl2
    (l := diagGl2Form p q) (m := diagGl2Form p' q') (x := diagGl2Elem p q)
    (y := diagGl2Elem p' q')
    (fun h => by rw [traceFormGl2_apply, diagGl2Form_apply]; simp [diagGl2Elem])
    (fun h => by rw [traceFormGl2_apply, diagGl2Form_apply]; simp [diagGl2Elem])
  rw [key, traceFormGl2_apply]
  simp [diagGl2Elem]

/-- In the trace form the root `h ↦ h 0 0 - h 1 1` of `gl₂` has square length `2`. -/
theorem dualForm_traceFormGl2_alphaGl2 :
    diagGl2.dualForm traceFormGl2 alphaGl2 alphaGl2 = 2 := by
  rw [alphaGl2, dualForm_traceFormGl2]
  norm_num

/-- In four times the trace form, which is the Killing form of `sl₂`, the same root has
square length `1 / 2`. -/
theorem dualForm_four_smul_traceFormGl2_alphaGl2 :
    diagGl2.dualForm ((4 : ℚ) • traceFormGl2) alphaGl2 alphaGl2 = 1 / 2 := by
  rw [dualForm_smul diagGl2 traceFormGl2 4 (by norm_num), LinearMap.smul_apply,
    LinearMap.smul_apply, dualForm_traceFormGl2_alphaGl2]
  norm_num

/-- For the form `tr (x y) + x 0 0 * y 1 1`, which is not symmetric, the induced form is not
symmetric either, and the order of its arguments is that of the form. -/
theorem dualForm_skewFormGl2 (p q p' q' : ℚ) :
    diagGl2.dualForm skewFormGl2 (diagGl2Form p q) (diagGl2Form p' q') =
      p * p' + q * q' - q * p' := by
  have key := dualForm_eq_of_apply_eq diagGl2 skewFormGl2 bijective_skewFormGl2
    (l := diagGl2Form p q) (m := diagGl2Form p' q') (x := diagGl2Elem p (q - p))
    (y := diagGl2Elem p' (q' - p'))
    (fun h => by
      rw [skewFormGl2_apply, traceFormGl2_apply, diagGl2Form_apply]
      simp [diagGl2Elem]
      ring)
    (fun h => by
      rw [skewFormGl2_apply, traceFormGl2_apply, diagGl2Form_apply]
      simp [diagGl2Elem]
      ring)
  rw [key, skewFormGl2_apply, traceFormGl2_apply]
  simp [diagGl2Elem]
  ring

theorem dualForm_skewFormGl2_ne :
    diagGl2.dualForm skewFormGl2 (diagGl2Form 0 1) (diagGl2Form 1 0) = -1 ∧
      diagGl2.dualForm skewFormGl2 (diagGl2Form 1 0) (diagGl2Form 0 1) = 0 := by
  rw [dualForm_skewFormGl2, dualForm_skewFormGl2]
  norm_num

/-- A degenerate form: the form `(x, y) ↦ x 0 0 * y 0 0` does not identify the diagonal
subalgebra with its dual, and the induced form is `0`. -/
theorem dualForm_degenerate :
    diagGl2.dualForm ((LinearMap.mul ℚ ℚ).compl₁₂ (Matrix.entryLinearMap ℚ ℚ 0 0)
      (Matrix.entryLinearMap ℚ ℚ 0 0)) = 0 := by
  refine dualForm_of_not_bijective diagGl2 _ fun h => ?_
  have h1 := h.1 (a₁ := diagGl2Elem 0 1) (a₂ := 0) (by
    ext y
    simp [diagGl2Elem])
  have h2 := congrArg (fun z : diagGl2 => z.1 1 1) h1
  simp [diagGl2Elem] at h2

/-- The square length of a root of an ideal of `gl₂` in a nonzero multiple `c` of the trace
form is `2 / c`. -/
theorem dualForm_smul_traceFormGl2_of_isRootOf {c : ℚ} (hc : c ≠ 0)
    (I : LieIdeal ℚ (Matrix (Fin 2) (Fin 2) ℚ)) {β : Module.Dual ℚ diagGl2}
    (hβ : diagGl2.IsRootOf I β) : diagGl2.dualForm (c • traceFormGl2) β β = 2 / c := by
  rw [dualForm_smul diagGl2 traceFormGl2 c hc, LinearMap.smul_apply, LinearMap.smul_apply]
  rcases eq_or_eq_of_isRootOf_gl2 (fun _ => Iff.rfl) I hβ with h | h
  · have e : β = diagGl2Form 1 (-1) :=
      LinearMap.ext fun x => by rw [h x, diagGl2Form_apply]; ring
    rw [e, dualForm_traceFormGl2, smul_eq_mul]
    field_simp
    norm_num
  · have e : β = diagGl2Form (-1) 1 :=
      LinearMap.ext fun x => by rw [h x, diagGl2Form_apply]; ring
    rw [e, dualForm_traceFormGl2, smul_eq_mul]
    field_simp
    norm_num

/-- The diagonal matrices are a Cartan subalgebra of `gl₂`: they commute, and a matrix whose
bracket with the matrix unit `E₀₀` is diagonal is diagonal. -/
theorem isCartanSubalgebra_diagGl2 : diagGl2.IsCartanSubalgebra := by
  have hab : IsLieAbelian diagGl2 := ⟨fun h k => by
    apply Subtype.ext
    change ⁅h.1, k.1⁆ = 0
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, h.2.1, h.2.2, k.2.1, k.2.2] <;>
      ring⟩
  refine ⟨inferInstance, le_antisymm (fun x hx => ?_) diagGl2.le_normalizer⟩
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  have h1 := hx !![1, 0; 0, 0] (by constructor <;> simp)
  have e1 : (⁅x, !![1, 0; 0, 0]⁆ : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0 := h1.1
  have e2 : (⁅x, !![1, 0; 0, 0]⁆ : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := h1.2
  rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two] at e1 e2
  simp at e1 e2
  exact ⟨e1, e2⟩

/-- The diagonal matrices are a splitting Cartan subalgebra of `gl₂`: the bracket with a
diagonal matrix is diagonalisable, the matrix units being eigenvectors. -/
theorem isTriangularizable_diagGl2 :
    LieModule.IsTriangularizable ℚ diagGl2 (Matrix (Fin 2) (Fin 2) ℚ) :=
  isTriangularizable_of_diag diagGl2 fun _ hh => apply_eq_zero_of_ne_two hh

/-- The trace form of `gl₂` is symmetric. -/
theorem isSymm_traceFormGl2 : traceFormGl2.IsSymm :=
  ⟨fun x y => by
    rw [traceFormGl2_apply, traceFormGl2_apply]
    ring⟩

/-- The trace form of `gl₂` is invariant. -/
theorem lieInvariant_traceFormGl2 : traceFormGl2.lieInvariant (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro x y z
  rw [traceFormGl2_apply, traceFormGl2_apply]
  simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The trace form of `gl₂` is normalised: the roots of its simple ideal `sl₂` have square
length `2`. -/
theorem isLongRootNormalized_traceFormGl2 : diagGl2.IsLongRootNormalized traceFormGl2 := by
  refine ⟨isCartanSubalgebra_diagGl2, isTriangularizable_diagGl2, isSymm_traceFormGl2,
    lieInvariant_traceFormGl2, ?_⟩
  intro I _ β hβ _
  have e := dualForm_smul_traceFormGl2_of_isRootOf one_ne_zero I hβ
  rwa [one_smul, div_one] at e

/-- A multiple `c` of the trace form of `gl₂` is normalised only for `c = 1`: the simple ideal
`sl₂` has the root `h ↦ h 0 0 - h 1 1`, which is long, of square length `2 / c`. -/
theorem isLongRootNormalized_smul_traceFormGl2_iff (c : ℚ) :
    diagGl2.IsLongRootNormalized (c • traceFormGl2) ↔ c = 1 := by
  constructor
  · rintro ⟨-, -, -, -, h⟩
    obtain ⟨I, hI, hsimple⟩ := exists_isSimple_ideal_gl2
    have hroot : diagGl2.IsRootOf I alphaGl2 :=
      isRootOf_gl2_of_apply (fun _ => Iff.rfl) I
        ((hI _).2 (Matrix.trace_single_eq_of_ne 0 1 1 (by decide)))
        fun x => by rw [alphaGl2, diagGl2Form_apply]; ring
    by_cases hc : c = 0
    · have e := h I hsimple alphaGl2 hroot fun γ _ => ⟨1, le_refl 1, by
        rw [hc, zero_smul, dualForm_zero]
        simp⟩
      rw [hc, zero_smul, dualForm_zero] at e
      norm_num at e
    · have e := h I hsimple alphaGl2 hroot fun γ hγ => ⟨1, le_refl 1, by
        rw [dualForm_smul_traceFormGl2_of_isRootOf hc I hγ,
          dualForm_smul_traceFormGl2_of_isRootOf hc I hroot]
        norm_num⟩
      rw [dualForm_smul_traceFormGl2_of_isRootOf hc I hroot, div_eq_iff hc] at e
      linarith
  · rintro rfl
    rw [one_smul]
    exact isLongRootNormalized_traceFormGl2

/-- Four times the trace form, the Killing form of `sl₂`, is not normalised. -/
theorem not_isLongRootNormalized_four_smul_traceFormGl2 :
    ¬ diagGl2.IsLongRootNormalized ((4 : ℚ) • traceFormGl2) := by
  rw [isLongRootNormalized_smul_traceFormGl2_iff]
  norm_num

/-- The form `(x, y) ↦ tr (x yᵀ)`, the sum of the products `x i j * y i j`, on `2 × 2`
rational matrices: it is symmetric and agrees with the trace form on the diagonal matrices, but
it is not invariant. -/
def entryFormGl2 : LinearMap.BilinForm ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  traceFormGl2.compl₂ (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℚ ℚ).toLinearMap

theorem entryFormGl2_apply (x y : Matrix (Fin 2) (Fin 2) ℚ) :
    entryFormGl2 x y = x 0 0 * y 0 0 + x 0 1 * y 0 1 + (x 1 0 * y 1 0 + x 1 1 * y 1 1) := by
  change traceFormGl2 x y.transpose = _
  rw [traceFormGl2_apply]
  simp

/-- The form `tr (x yᵀ)` is symmetric. -/
theorem isSymm_entryFormGl2 : entryFormGl2.IsSymm :=
  ⟨fun x y => by
    rw [entryFormGl2_apply, entryFormGl2_apply]
    ring⟩

/-- The form `tr (x yᵀ)` measures the same square lengths as the trace form: the two forms
agree on the diagonal matrices. -/
theorem dualForm_entryFormGl2 : diagGl2.dualForm entryFormGl2 = diagGl2.dualForm traceFormGl2 := by
  have e : entryFormGl2.compl₁₂ (diagGl2.incl : diagGl2 →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)
      (diagGl2.incl : diagGl2 →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) =
      traceFormGl2.compl₁₂ (diagGl2.incl : diagGl2 →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)
        (diagGl2.incl : diagGl2 →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) := by
    ext h k
    change entryFormGl2 h.1 k.1 = traceFormGl2 h.1 k.1
    rw [entryFormGl2_apply, traceFormGl2_apply, h.2.1, h.2.2, k.2.1, k.2.2]
  unfold dualForm
  rw [e]

/-- The form `tr (x yᵀ)` is not normalised, although it is symmetric and the roots of `gl₂`
have square length `2` in it: it is not invariant, since `⁅E₀₁, E₁₀⁆ = E₀₀ - E₁₁` pairs to `1`
with `E₀₀`, while `E₁₀` and `⁅E₀₁, E₀₀⁆ = -E₀₁` pair to `0`. -/
theorem not_isLongRootNormalized_entryFormGl2 : ¬ diagGl2.IsLongRootNormalized entryFormGl2 := by
  rintro ⟨-, -, -, hinv, -⟩
  have e := hinv !![0, 1; 0, 0] !![0, 0; 1, 0] !![1, 0; 0, 0]
  rw [entryFormGl2_apply, entryFormGl2_apply] at e
  simp [Ring.lie_def] at e

/-- With respect to the zero subalgebra of `gl₂` the trace form is not normalised, although it
is symmetric and invariant and the zero subalgebra has no roots: the zero subalgebra is not a
Cartan subalgebra. -/
theorem not_isLongRootNormalized_bot_traceFormGl2 :
    ¬ (⊥ : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)).IsLongRootNormalized traceFormGl2 :=
  not_isLongRootNormalized_bot traceFormGl2

/-- The matrices `a • 1 + b • J` in the Lie algebra of all `2 × 2` rational matrices, where
`J = !![0, -1; 1, 0]` is the rotation through a right angle: a copy of the field `ℚ(i)`. -/
def rotGl2 : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {x | x 0 0 = x 1 1 ∧ x 0 1 = -x 1 0}
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by simp [h1, h3], by simp [h2, h4]; ring⟩
  zero_mem' := ⟨rfl, by simp⟩
  smul_mem' := by
    rintro c x ⟨h1, h2⟩
    exact ⟨by simp [h1], by simp [h2]⟩
  lie_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    constructor <;>
      simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4] <;> ring

/-- The matrices `a • 1 + b • J` are a Cartan subalgebra of `gl₂` over the rationals: they
commute, and a matrix whose bracket with `J` is among them is among them. -/
theorem isCartanSubalgebra_rotGl2 : rotGl2.IsCartanSubalgebra :=
  isCartanSubalgebra_of_rot fun _ => Iff.rfl

/-- The Cartan subalgebra of the matrices `a • 1 + b • J` is not splitting over the rationals:
the bracket with `J` has the eigenvalues `0` and `± 2 i`. -/
theorem not_isTriangularizable_rotGl2 :
    ¬ LieModule.IsTriangularizable ℚ rotGl2 (Matrix (Fin 2) (Fin 2) ℚ) :=
  not_isTriangularizable_of_rot fun _ => Iff.rfl

/-- The Cartan subalgebra of the matrices `a • 1 + b • J` has no root over the rationals, in
any ideal of `gl₂`, although `gl₂` is not abelian. -/
theorem not_isRootOf_rotGl2 (I : LieIdeal ℚ (Matrix (Fin 2) (Fin 2) ℚ))
    (β : Module.Dual ℚ rotGl2) : ¬ rotGl2.IsRootOf I β :=
  not_isRootOf_of_rot (fun _ => Iff.rfl) I β

/-- With respect to the Cartan subalgebra of the matrices `a • 1 + b • J`, which is not
splitting, the trace form of `gl₂` is not normalised, although it is symmetric and invariant
and this subalgebra has no roots over the rationals: lengths of roots are measured only with
respect to a splitting Cartan subalgebra. -/
theorem not_isLongRootNormalized_rotGl2_traceFormGl2 :
    ¬ rotGl2.IsLongRootNormalized traceFormGl2 :=
  fun h => not_isTriangularizable_rotGl2 h.isTriangularizable

/-- With respect to a Cartan subalgebra that is not splitting no form is normalised, the zero
form included. -/
theorem not_isLongRootNormalized_rotGl2 (B : LinearMap.BilinForm ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :
    ¬ rotGl2.IsLongRootNormalized B :=
  fun h => not_isTriangularizable_rotGl2 h.isTriangularizable

end GlTwo

section SpFour

attribute [local instance] LieRing.ofAssociativeRing

/-- The diagonal matrices in the symplectic Lie algebra `sp₄` of rational matrices: the
matrices `diag (h₁, h₂, -h₁, -h₂)`. -/
def diagSp4 : LieSubalgebra ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ) where
  carrier := {x | ∀ i j, i ≠ j → x.1 i j = 0}
  add_mem' := by
    intro x y hx hy i j hij
    change x.1 i j + y.1 i j = 0
    rw [hx i j hij, hy i j hij, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := by
    intro c x hx i j hij
    change c * x.1 i j = 0
    rw [hx i j hij, mul_zero]
  lie_mem' := by
    intro x y hx hy i j hij
    change ⁅x.1, y.1⁆ i j = 0
    rw [lie_apply_of_diag hx, hy i j hij, mul_zero]

/-- The trace form `(x, y) ↦ tr (x y)` on the symplectic Lie algebra `sp₄`. -/
def traceFormSp4 : LinearMap.BilinForm ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ) :=
  ((LinearMap.mul ℚ (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ)).compr₂
    (Matrix.traceLinearMap (Fin 2 ⊕ Fin 2) ℚ ℚ)).compl₁₂
    (LieAlgebra.Symplectic.sp (Fin 2) ℚ).toSubmodule.subtype
    (LieAlgebra.Symplectic.sp (Fin 2) ℚ).toSubmodule.subtype

/-- The linear form `h ↦ p * h₁ + q * h₂` on the diagonal matrices
`h = diag (h₁, h₂, -h₁, -h₂)` of `sp₄`. -/
def diagSp4Form (p q : ℚ) : Module.Dual ℚ diagSp4 where
  toFun h := p * h.1.1 (Sum.inl 0) (Sum.inl 0) + q * h.1.1 (Sum.inl 1) (Sum.inl 1)
  map_add' x y := by
    change p * (x.1.1 + y.1.1) (Sum.inl 0) (Sum.inl 0) +
      q * (x.1.1 + y.1.1) (Sum.inl 1) (Sum.inl 1) = _
    simp only [Matrix.add_apply]
    ring
  map_smul' c x := by
    change p * (c • x.1.1) (Sum.inl 0) (Sum.inl 0) + q * (c • x.1.1) (Sum.inl 1) (Sum.inl 1) = _
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem bijective_traceFormSp4 : Function.Bijective
    (traceFormSp4.compl₁₂ (diagSp4.incl : diagSp4 →ₗ[ℚ] LieAlgebra.Symplectic.sp (Fin 2) ℚ)
      (diagSp4.incl : diagSp4 →ₗ[ℚ] LieAlgebra.Symplectic.sp (Fin 2) ℚ)) :=
  bijective_compl₁₂_trace_of_diag _ diagSp4 (fun _ hx => hx) traceFormSp4 fun _ _ => rfl

/-- In the trace form of `sp₄` the form induced on the dual of the diagonal subalgebra is half
the standard scalar product in the coordinates `h ↦ h₁`, `h ↦ h₂`. -/
theorem dualForm_traceFormSp4 (p q p' q' : ℚ) :
    diagSp4.dualForm traceFormSp4 (diagSp4Form p q) (diagSp4Form p' q') =
      (p * p' + q * q') / 2 :=
  dual_trace_sp_four (fun _ => Iff.rfl) traceFormSp4 (fun _ _ => rfl) _
    (dualForm_apply_apply diagSp4 traceFormSp4 bijective_traceFormSp4) (fun _ => rfl)
    fun _ => rfl

/-- The form `h ↦ 2 * h₁` is a root of `sp₄`, of square length `2` in the trace form: a long
root. -/
theorem dualForm_traceFormSp4_long :
    diagSp4.IsRootOf ⊤ (diagSp4Form 2 0) ∧
      diagSp4.dualForm traceFormSp4 (diagSp4Form 2 0) (diagSp4Form 2 0) = 2 := by
  refine ⟨(isRootOf_top_sp_four_iff (fun _ => Iff.rfl) _).2 ⟨2, 0, by norm_num, fun _ => rfl⟩, ?_⟩
  rw [dualForm_traceFormSp4]
  norm_num

/-- The form `h ↦ h₁ - h₂` is a root of `sp₄`, of square length `1` in the trace form: a short
root. -/
theorem dualForm_traceFormSp4_short :
    diagSp4.IsRootOf ⊤ (diagSp4Form 1 (-1)) ∧
      diagSp4.dualForm traceFormSp4 (diagSp4Form 1 (-1)) (diagSp4Form 1 (-1)) = 1 := by
  refine ⟨(isRootOf_top_sp_four_iff (fun _ => Iff.rfl) _).2 ⟨1, -1, by norm_num, fun _ => rfl⟩, ?_⟩
  rw [dualForm_traceFormSp4]
  norm_num

/-- Every root of `sp₄` has square length `1` or `2` in the trace form. -/
theorem dualForm_traceFormSp4_of_isRootOf (I : LieIdeal ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ))
    {γ : Module.Dual ℚ diagSp4} (hγ : diagSp4.IsRootOf I γ) :
    diagSp4.dualForm traceFormSp4 γ γ = 1 ∨ diagSp4.dualForm traceFormSp4 γ γ = 2 :=
  dual_trace_sp_four_of_isRootOf (fun _ => Iff.rfl) traceFormSp4 (fun _ _ => rfl) _
    (dualForm_apply_apply diagSp4 traceFormSp4 bijective_traceFormSp4) I hγ

/-- The diagonal matrices are a Cartan subalgebra of `sp₄`: they commute, and a matrix whose
bracket with `diag (1, 2, -1, -2)`, which has four different diagonal entries, is diagonal is
diagonal. -/
theorem isCartanSubalgebra_diagSp4 : diagSp4.IsCartanSubalgebra := by
  have hab : IsLieAbelian diagSp4 := ⟨fun h k => by
    apply Subtype.ext
    apply Subtype.ext
    change ⁅h.1.1, k.1.1⁆ = 0
    ext i j
    rw [lie_apply_of_diag h.2, Matrix.zero_apply]
    by_cases hij : i = j
    · rw [hij, sub_self, zero_mul]
    · rw [k.2 i j hij, mul_zero]⟩
  refine ⟨inferInstance, le_antisymm (fun x hx i j hij => ?_) diagSp4.le_normalizer⟩
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  have h1 := hx (spFour 1 2 0 0 0 0 0 0 0 0) (spFour_apply_of_ne 1 2) i j hij
  have h2 : ⁅(spFour 1 2 0 0 0 0 0 0 0 0).1, x.1⁆ i j = 0 := by
    have e : ⁅(spFour 1 2 0 0 0 0 0 0 0 0).1, x.1⁆ = -⁅x, spFour 1 2 0 0 0 0 0 0 0 0⁆.1 := by
      rw [← lie_skew]
      rfl
    rw [e, Matrix.neg_apply, h1, neg_zero]
  rw [lie_apply_of_diag (spFour_apply_of_ne 1 2)] at h2
  refine (mul_eq_zero.1 h2).resolve_left ?_
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [coe_spFour] at hij ⊢ <;> norm_num

/-- The diagonal matrices are a splitting Cartan subalgebra of `sp₄`: the bracket with a
diagonal matrix is diagonalisable on all matrices, and so on the symplectic ones. -/
theorem isTriangularizable_diagSp4 :
    LieModule.IsTriangularizable ℚ diagSp4 (LieAlgebra.Symplectic.sp (Fin 2) ℚ) :=
  isTriangularizable_of_diag_of_le _ diagSp4 fun _ hh => hh

/-- The trace form of `sp₄` is symmetric. -/
theorem isSymm_traceFormSp4 : traceFormSp4.IsSymm :=
  ⟨fun x y => Matrix.trace_mul_comm x.1 y.1⟩

/-- The trace form of `sp₄` is invariant. -/
theorem lieInvariant_traceFormSp4 :
    traceFormSp4.lieInvariant (LieAlgebra.Symplectic.sp (Fin 2) ℚ) := by
  intro x y z
  change Matrix.trace ((x.1 * y.1 - y.1 * x.1) * z.1) =
    -Matrix.trace (y.1 * (x.1 * z.1 - z.1 * x.1))
  rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, neg_sub, Matrix.mul_assoc x.1,
    Matrix.trace_mul_comm x.1, Matrix.mul_assoc y.1 z.1, Matrix.mul_assoc y.1 x.1]

/-- The trace form of the simple Lie algebra `sp₄` is normalised: its long roots have square
length `2`, while its short roots have square length `1`. -/
theorem isLongRootNormalized_traceFormSp4 : diagSp4.IsLongRootNormalized traceFormSp4 := by
  refine ⟨isCartanSubalgebra_diagSp4, isTriangularizable_diagSp4, isSymm_traceFormSp4,
    lieInvariant_traceFormSp4, ?_⟩
  intro I _ β hβ hlong
  rcases dualForm_traceFormSp4_of_isRootOf I hβ with e | e
  · exfalso
    have hI := eq_top_of_isRootOf_sp_four hβ
    subst hI
    obtain ⟨r, hr, er⟩ := hlong _ dualForm_traceFormSp4_long.1
    rw [dualForm_traceFormSp4_long.2, e, mul_one] at er
    have e2 : r = 2 := by exact_mod_cast er.symm
    linarith
  · exact e

/-- A multiple `c` of the trace form of `sp₄` is normalised only for `c = 1`.  In particular
half the trace form, in which the short roots have square length `2` and the long roots have
square length `4`, is not. -/
theorem isLongRootNormalized_smul_traceFormSp4_iff (c : ℚ) :
    diagSp4.IsLongRootNormalized (c • traceFormSp4) ↔ c = 1 := by
  constructor
  · rintro ⟨-, -, -, -, h⟩
    by_cases hc : c = 0
    · have e := h ⊤ isSimple_top_sp_four _ dualForm_traceFormSp4_long.1 fun γ _ =>
        ⟨1, le_refl 1, by
          rw [hc, zero_smul, dualForm_zero]
          simp⟩
      rw [hc, zero_smul, dualForm_zero] at e
      norm_num at e
    · have e := h ⊤ isSimple_top_sp_four _ dualForm_traceFormSp4_long.1 fun γ hγ => by
        rw [dualForm_smul diagSp4 traceFormSp4 c hc]
        simp only [LinearMap.smul_apply, dualForm_traceFormSp4_long.2]
        rcases dualForm_traceFormSp4_of_isRootOf ⊤ hγ with e | e
        · refine ⟨1 / 2, by norm_num, ?_⟩
          rw [e]
          norm_num
          ring
        · exact ⟨1, le_refl 1, by rw [e]; norm_num⟩
      rw [dualForm_smul diagSp4 traceFormSp4 c hc] at e
      simp only [LinearMap.smul_apply, dualForm_traceFormSp4_long.2, smul_eq_mul] at e
      field_simp at e
      linarith
  · rintro rfl
    rw [one_smul]
    exact isLongRootNormalized_traceFormSp4

/-- Half the trace form of `sp₄`, in which the short roots have square length `2`, is not
normalised. -/
theorem not_isLongRootNormalized_half_smul_traceFormSp4 :
    ¬ diagSp4.IsLongRootNormalized ((1 / 2 : ℚ) • traceFormSp4) := by
  rw [isLongRootNormalized_smul_traceFormSp4_iff]
  norm_num

end SpFour

section TwoFactors

attribute [local instance] LieRing.ofAssociativeRing

/-- The square lengths of the roots of `gl₂ × gl₂` in the form `tr (x₁ y₁) + c tr (x₂ y₂)` are
`2` for those of the first factor and `2 / c` for those of the second. -/
theorem dualForm_weightedTraceGl2Sq {c : ℚ} (hc : c ≠ 0) :
    diagGl2Sq.dualForm (weightedTraceGl2Sq c) rootFstGl2Sq rootFstGl2Sq = 2 ∧
      diagGl2Sq.dualForm (weightedTraceGl2Sq c) rootSndGl2Sq rootSndGl2Sq = 2 / c := by
  constructor
  · rw [dualForm_eq_of_apply_eq diagGl2Sq _ (bijective_weightedTraceGl2Sq hc)
      (weightedTraceGl2Sq_corootFst_apply c) (weightedTraceGl2Sq_corootFst_apply c),
      weightedTraceGl2Sq_corootFst_self]
  · rw [dualForm_eq_of_apply_eq diagGl2Sq _ (bijective_weightedTraceGl2Sq hc)
      (weightedTraceGl2Sq_corootSnd_apply hc) (weightedTraceGl2Sq_corootSnd_apply hc),
      weightedTraceGl2Sq_corootSnd_self hc]

/-- With two simple ideals each is normalised by its own long roots: the form
`tr (x₁ y₁) + c tr (x₂ y₂)` on `gl₂ × gl₂` is normalised exactly for `c = 1`. -/
theorem isLongRootNormalized_weightedTraceGl2Sq_iff {c : ℚ} (hc : c ≠ 0) :
    diagGl2Sq.IsLongRootNormalized (weightedTraceGl2Sq c) ↔ c = 1 := by
  obtain ⟨e1, e2⟩ := dualForm_weightedTraceGl2Sq hc
  constructor
  · rintro ⟨-, -, -, -, h⟩
    obtain ⟨I, hI, hroot, hfst⟩ := exists_isSimple_ideal_gl2Sq
    have e := h I hI rootSndGl2Sq hroot fun γ hγ => ⟨1, le_refl 1, by
      rcases eq_or_eq_of_isRootOf_gl2Sq I hγ with ⟨-, x, hx, hx1⟩ | hγ' | hγ'
      · exact absurd (hfst x hx) hx1
      · rw [hγ']
        norm_num
      · rw [hγ']
        simp⟩
    rw [e2, div_eq_iff hc] at e
    linarith
  · intro h1
    refine ⟨isCartanSubalgebra_diagGl2Sq, isTriangularizable_diagGl2Sq,
      isSymm_weightedTraceGl2Sq c, lieInvariant_weightedTraceGl2Sq c, fun I _ β hβ _ => ?_⟩
    subst h1
    rw [div_one] at e2
    rcases eq_or_eq_of_isRootOf_gl2Sq I hβ with ⟨h | h, -⟩ | h | h <;> rw [h]
    · exact e1
    · simpa using e1
    · exact e2
    · simpa using e2

/-- The trace form of one factor plus four times that of the other is not normalised: the roots
of the second simple ideal have square length `1 / 2`, though the longest roots of `gl₂ × gl₂`
have square length `2`. -/
theorem not_isLongRootNormalized_weightedTraceGl2Sq_four :
    ¬ diagGl2Sq.IsLongRootNormalized (weightedTraceGl2Sq 4) := by
  rw [isLongRootNormalized_weightedTraceGl2Sq_iff (by norm_num)]
  norm_num

end TwoFactors

end LieSubalgebra
