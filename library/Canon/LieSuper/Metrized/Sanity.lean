/-
Tests for metrized Lie superalgebras.
-/
import Canon.LieSuper.Metrized
import Canon.LieSuper.Form.Sanity
import Canon.Lemmas.LieSuper.SmallExamples

/-!
# Tests for metrized Lie superalgebras

* Examples: `gl(1|1)` with the supertrace form; the rotation algebra `ℚ³` with the dot product;
  `gl_N` with the trace form.
* Non-examples, one for each of the four conditions: the zero form (degenerate), a form on the
  super line that pairs the even with the odd axis (not even), a non-symmetric form on the abelian
  plane (not supersymmetric), and a weighted dot product on the rotation algebra (not invariant).
* Non-examples on super spaces: forms of rank one, the ordinary trace form, and a supertrace
  form rescaled on the odd part; the dual tensor of the supertrace form of `gl(1|1)`.
* The orthogonal direct sum of metrized Lie algebras is metrized.
* For a purely even Lie superalgebra the notion is that of a Lie algebra with a non-degenerate
  invariant symmetric bilinear form.
* In a metrized Lie superalgebra the form is symmetric on even elements, antisymmetric on odd
  elements, and the adjoint action is skew in the graded sense; for a Lie algebra the tensor of
  the bracket is totally antisymmetric.
-/

namespace LieSuperalgebraB.MetrizedSanity

open LieSuperalgebraB.Witness

/-- Example. The Lie superalgebra `gl(1|1)` with its supertrace form `(x, y) ↦ sTr (x y)` is
metrized. -/
theorem gl11_isMetrized_strForm :
    LieSuperalgebraB.Sanity.gl11.IsMetrized LieSuperalgebraB.FormSanity.strForm :=
  ⟨LieSuperalgebraB.FormSanity.strForm_nondegenerate,
    LieSuperalgebraB.FormSanity.gl11_isEvenForm_strForm,
    LieSuperalgebraB.FormSanity.gl11_isSupersymmetricForm_strForm,
    LieSuperalgebraB.FormSanity.gl11_isInvariantForm_strForm⟩

/-- Property. For a purely even Lie superalgebra, given by a Lie bracket `b`, a form is metrized
exactly when it is non-degenerate, symmetric and invariant: the notion of a metrized Lie
algebra. -/
theorem isMetrized_ofBracket_iff {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (b : L →ₗ[R] L →ₗ[R] L) (hskew : ∀ x y, b x y = -b y x)
    (hjac : ∀ x y z, b x (b y z) + b z (b x y) + b y (b z x) = 0) (B : LinearMap.BilinForm R L) :
    (ofBracket b hskew hjac).IsMetrized B ↔
      B.Nondegenerate ∧ (∀ x y, B x y = B y x) ∧ ∀ x y z, B (b x y) z = B x (b y z) := by
  constructor
  · intro h
    refine ⟨h.nondegenerate, fun x y => ?_, h.invariant⟩
    have hs := h.supersymmetric 0 0 x y (mem_evenPart_zero x) (mem_evenPart_zero y)
    rwa [ZMod.val_zero, mul_zero, pow_zero, one_mul] at hs
  · rintro ⟨hn, hs, hi⟩
    refine ⟨hn, ?_, ?_, hi⟩
    · intro x _ y hy
      rw [eq_zero_of_mem_evenPart_one hy]
      simp
    · intro i j x y hx hy
      rcases zmod_two_cases i with rfl | rfl
      · rw [ZMod.val_zero, zero_mul, pow_zero, one_mul]
        exact hs x y
      · rw [eq_zero_of_mem_evenPart_one hx]
        simp

/-- Example. The rotation algebra, `ℚ³` with the cross product, is metrized by the dot
product. -/
theorem rotation_isMetrized_dotForm : rotation.IsMetrized dotForm := by
  refine (isMetrized_ofBracket_iff _ _ _ _).2 ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    exact dotProduct_eq_zero_iff.1 fun y => hx y
  · intro y hy
    exact dotProduct_eq_zero_iff.1 fun x => (dotProduct_comm y x).trans (hy x)
  · intro x y
    exact dotProduct_comm x y
  · intro x y z
    change crossProduct x y ⬝ᵥ z = x ⬝ᵥ crossProduct y z
    rw [dotProduct_comm, triple_product_permutation, triple_product_permutation]

/-- Example. For every size the Lie algebra `gl_N`, with the commutator, is metrized by the
trace form `(x, y) ↦ Tr (x y)`. -/
theorem gl_isMetrized_traceForm (R : Type*) [CommRing R] (N : Type*) [Fintype N] [DecidableEq N] :
    ∃ (b : Matrix N N R →ₗ[R] Matrix N N R →ₗ[R] Matrix N N R) (hskew : ∀ x y, b x y = -b y x)
      (hjac : ∀ x y z, b x (b y z) + b z (b x y) + b y (b z x) = 0)
      (B : LinearMap.BilinForm R (Matrix N N R)),
      (∀ x y, b x y = x * y - y * x) ∧ (∀ x y, B x y = Matrix.trace (x * y)) ∧
        (ofBracket b hskew hjac).IsMetrized B := by
  refine ⟨LinearMap.mul R (Matrix N N R) - (LinearMap.mul R (Matrix N N R)).flip,
    fun x y => by simp, fun x y z => by simp [mul_sub, mul_assoc]; abel,
    (LinearMap.mul R (Matrix N N R)).compr₂ (Matrix.traceLinearMap N R R),
    fun x y => by simp, fun x y => by simp,
    (isMetrized_ofBracket_iff _ _ _ _).2 ⟨⟨fun x hx => ?_, fun y hy => ?_⟩,
      fun x y => by simpa using Matrix.trace_mul_comm x y, fun x y z => ?_⟩⟩
  · ext i j
    simpa [Matrix.trace_mul_single] using hx (Matrix.single j i 1)
  · ext i j
    simpa [Matrix.trace_single_mul] using hy (Matrix.single j i 1)
  · simp [mul_sub, mul_assoc, Matrix.trace_sub, Matrix.trace_mul_cycle' y x z]
    rw [Matrix.trace_mul_comm x (z * y), mul_assoc]

/-- Property. In a metrized Lie algebra the tensor `(x, y, z) ↦ B [x, y] z` of the bracket is
totally antisymmetric. -/
theorem structureTensor_antisymm {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (b : L →ₗ[R] L →ₗ[R] L) (hskew : ∀ x y, b x y = -b y x)
    (hjac : ∀ x y z, b x (b y z) + b z (b x y) + b y (b z x) = 0) (B : LinearMap.BilinForm R L)
    (h : (ofBracket b hskew hjac).IsMetrized B) (x y z : L) :
    B (b x y) z = -B (b y x) z ∧ B (b x y) z = B (b y z) x := by
  obtain ⟨-, hs, hi⟩ := (isMetrized_ofBracket_iff b hskew hjac B).1 h
  exact ⟨by rw [hskew x y]; simp, by rw [hi x y z, hs]⟩

/-- Non-example. The zero form does not make the one-dimensional abelian Lie algebra metrized: it
is degenerate. -/
theorem not_isMetrized_evenLine_zero : ¬ evenLine.IsMetrized 0 := by
  intro h
  have h1 : (1 : ℚ) = 0 := h.nondegenerate.1 1 fun y => rfl
  exact one_ne_zero h1

/-- Non-example. On the super line the form with matrix `(0 1; 1 0)`, which pairs the even axis
with the odd axis, is non-degenerate, supersymmetric and invariant, but it is not even: it is no
metrized structure. -/
theorem not_isMetrized_superLine_pairForm : ¬ superLine.IsMetrized (pairForm 0 1 1 0) := by
  intro h
  have h1 := (h.even (1, 0) (mem_superLine_part_zero.2 rfl) (0, 1)
    (mem_superLine_part_one.2 rfl)).1
  norm_num [pairForm_apply] at h1

/-- Non-example. On the abelian plane, a purely even Lie superalgebra, the form with matrix
`(1 1; 0 1)` is non-degenerate, even and invariant, but it is not symmetric: it is no metrized
structure. -/
theorem not_isMetrized_evenPlane_pairForm : ¬ evenPlane.IsMetrized (pairForm 1 1 0 1) := by
  intro h
  have h1 := h.supersymmetric 0 0 (1, 0) (0, 1) (mem_evenPart_zero _) (mem_evenPart_zero _)
  norm_num [pairForm_apply] at h1

/-- Non-example. On the rotation algebra the weighted dot product `x₀ y₀ + x₁ y₁ + 2 x₂ y₂` is
non-degenerate and symmetric, but it is not invariant: `B [e₀, e₁] e₂ = 2` and
`B e₀ [e₁, e₂] = 1`. -/
theorem not_isMetrized_rotation_diagForm : ¬ rotation.IsMetrized (diagForm ![1, 1, 2]) := by
  intro h
  have h1 := h.invariant ![1, 0, 0] ![0, 1, 0] ![0, 0, 1]
  rw [rotation_bracket, rotation_bracket, diagForm_apply, diagForm_apply] at h1
  simp [cross_apply] at h1

/-- Non-example. On the abelian plane the form with matrix `(1 0; 0 0)` is not zero, even,
supersymmetric and invariant, but degenerate: it is no metrized structure. -/
theorem not_isMetrized_evenPlane_rankOne : ¬ evenPlane.IsMetrized (pairForm 1 0 0 0) := by
  intro h
  have h1 := h.nondegenerate.1 (0, 1) fun y => by simp [pairForm_apply]
  simp at h1

/-- Non-example. On the super line the form with matrix `(1 0; 0 0)` is non-degenerate on the even
part and zero on the odd part: it is no metrized structure, as the odd part must be paired
non-degenerately too. -/
theorem not_isMetrized_superLine_evenOnly : ¬ superLine.IsMetrized (pairForm 1 0 0 0) := by
  intro h
  have h1 := h.nondegenerate.1 (0, 1) fun y => by simp [pairForm_apply]
  simp at h1

/-- Non-example. The ordinary trace form on `gl(1|1)` is symmetric on the odd part in the
ungraded sense: it is no metrized structure. -/
theorem not_isMetrized_gl11_trForm :
    ¬ LieSuperalgebraB.Sanity.gl11.IsMetrized LieSuperalgebraB.FormSanity.trForm :=
  fun h => LieSuperalgebraB.FormSanity.gl11_not_isSupersymmetricForm_trForm h.supersymmetric

/-- Non-example. Rescaling the supertrace form on the odd part of `gl(1|1)` alone keeps it
non-degenerate, even, supersymmetric and invariant on the even subalgebra, but
`B [Q₊, Q₋] G` and `B Q₊ [Q₋, G]` differ: invariance must mix the two parities. -/
theorem not_isMetrized_gl11_rescaledForm :
    ¬ LieSuperalgebraB.Sanity.gl11.IsMetrized oddRescaledForm := by
  intro h
  have h1 := h.invariant LieSuperalgebraB.Sanity.Qp LieSuperalgebraB.Sanity.Qm
    LieSuperalgebraB.Sanity.G
  rw [LieSuperalgebraB.Sanity.gl11_bracket_apply, LieSuperalgebraB.Sanity.gl11_bracket_apply] at h1
  simp [oddRescaledForm, LieSuperalgebraB.Sanity.Qp, LieSuperalgebraB.Sanity.Qm,
    LieSuperalgebraB.Sanity.G] at h1

/-- Value. The tensor of the supertrace form of `gl(1|1)` is
`E₁₁ ⊗ E₁₁ - E₂₂ ⊗ E₂₂ + Q₊ ⊗ Q₋ - Q₋ ⊗ Q₊`: pairing a matrix with the first factors gives
the matrix back. -/
theorem gl11_strForm_dual_expansion (x : Matrix (Fin 2) (Fin 2) ℚ) :
    LieSuperalgebraB.FormSanity.strForm x !![1, 0; 0, 0] • (!![1, 0; 0, 0] : Matrix _ _ ℚ) -
      LieSuperalgebraB.FormSanity.strForm x LieSuperalgebraB.Sanity.G •
        LieSuperalgebraB.Sanity.G +
      LieSuperalgebraB.FormSanity.strForm x LieSuperalgebraB.Sanity.Qp •
        LieSuperalgebraB.Sanity.Qm -
      LieSuperalgebraB.FormSanity.strForm x LieSuperalgebraB.Sanity.Qm •
        LieSuperalgebraB.Sanity.Qp = x := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [LieSuperalgebraB.FormSanity.strForm_apply, LieSuperalgebraB.Sanity.G,
      LieSuperalgebraB.Sanity.Qp, LieSuperalgebraB.Sanity.Qm]

/-- Value. In the basis `H, G, Q₊, Q₋` the tensor of the supertrace form of `gl(1|1)` is
`H ⊗ H - H ⊗ G - G ⊗ H + Q₊ ⊗ Q₋ - Q₋ ⊗ Q₊`, that is `H ⊗ H` minus the quadratic Casimir
tensor `H ⊗ G + G ⊗ H - Q₊ ⊗ Q₋ + Q₋ ⊗ Q₊`; the two differ by a sign and a central term. -/
theorem gl11_strForm_casimir_basis (x : Matrix (Fin 2) (Fin 2) ℚ) :
    LieSuperalgebraB.FormSanity.strForm x LieSuperalgebraB.Sanity.H •
          LieSuperalgebraB.Sanity.H -
        LieSuperalgebraB.FormSanity.strForm x LieSuperalgebraB.Sanity.H •
          LieSuperalgebraB.Sanity.G -
        LieSuperalgebraB.FormSanity.strForm x LieSuperalgebraB.Sanity.G •
          LieSuperalgebraB.Sanity.H +
      LieSuperalgebraB.FormSanity.strForm x LieSuperalgebraB.Sanity.Qp •
        LieSuperalgebraB.Sanity.Qm -
      LieSuperalgebraB.FormSanity.strForm x LieSuperalgebraB.Sanity.Qm •
        LieSuperalgebraB.Sanity.Qp = x := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [LieSuperalgebraB.FormSanity.strForm_apply, LieSuperalgebraB.Sanity.H,
      LieSuperalgebraB.Sanity.G, LieSuperalgebraB.Sanity.Qp, LieSuperalgebraB.Sanity.Qm]

/-- Property. The orthogonal direct sum of two metrized Lie algebras is metrized: brackets and
forms are taken factor by factor. -/
theorem isMetrized_ofBracket_prod {R L L' : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup L'] [Module R L'] (b : L →ₗ[R] L →ₗ[R] L) (b' : L' →ₗ[R] L' →ₗ[R] L')
    (hs : ∀ x y, b x y = -b y x) (hs' : ∀ x y, b' x y = -b' y x)
    (hj : ∀ x y z, b x (b y z) + b z (b x y) + b y (b z x) = 0)
    (hj' : ∀ x y z, b' x (b' y z) + b' z (b' x y) + b' y (b' z x) = 0)
    (B : LinearMap.BilinForm R L) (B' : LinearMap.BilinForm R L')
    (hB : (ofBracket b hs hj).IsMetrized B) (hB' : (ofBracket b' hs' hj').IsMetrized B') :
    ∃ (c : L × L' →ₗ[R] L × L' →ₗ[R] L × L') (hc : ∀ x y, c x y = -c y x)
      (hcj : ∀ x y z, c x (c y z) + c z (c x y) + c y (c z x) = 0)
      (C : LinearMap.BilinForm R (L × L')),
      (∀ x y, c x y = (b x.1 y.1, b' x.2 y.2)) ∧ (∀ x y, C x y = B x.1 y.1 + B' x.2 y.2) ∧
        (ofBracket c hc hcj).IsMetrized C := by
  obtain ⟨hn, hsy, hi⟩ := (isMetrized_ofBracket_iff b hs hj B).1 hB
  obtain ⟨hn', hsy', hi'⟩ := (isMetrized_ofBracket_iff b' hs' hj' B').1 hB'
  refine ⟨LinearMap.mk₂ R (fun x y => (b x.1 y.1, b' x.2 y.2)) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp),
    fun x y => by simp [hs x.1 y.1, hs' x.2 y.2],
    fun x y z => by simp [hj x.1 y.1 z.1, hj' x.2 y.2 z.2],
    LinearMap.mk₂ R (fun x y => B x.1 y.1 + B' x.2 y.2)
      (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
      (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
      (fun _ _ _ => by simp [mul_add]),
    fun _ _ => rfl, fun _ _ => rfl, (isMetrized_ofBracket_iff _ _ _ _).2 ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · exact fun x hx => Prod.ext (hn.1 x.1 fun y => by simpa using hx (y, 0))
      (hn'.1 x.2 fun y => by simpa using hx (0, y))
  · exact fun y hy => Prod.ext (hn.2 y.1 fun x => by simpa using hy (x, 0))
      (hn'.2 y.2 fun x => by simpa using hy (0, x))
  · exact fun x y => by simp [hsy x.1 y.1, hsy' x.2 y.2]
  · exact fun x y z => by simp [hi, hi']

section Consequences

variable {k : Type*} {L : Type*} [Field k] [AddCommGroup L] [Module k L]
  {g : LieSuperalgebraB k L} {B : LinearMap.BilinForm k L}

/-- Property. The form of a metrized Lie superalgebra is symmetric on even elements. -/
theorem apply_comm_of_even (h : g.IsMetrized B) {x y : L} (hx : x ∈ g.part 0)
    (hy : y ∈ g.part 0) : B x y = B y x := by
  have hs := h.supersymmetric 0 0 x y hx hy
  rwa [ZMod.val_zero, mul_zero, pow_zero, one_mul] at hs

/-- Property. The form of a metrized Lie superalgebra is antisymmetric on odd elements. -/
theorem apply_anticomm_of_odd (h : g.IsMetrized B) {x y : L} (hx : x ∈ g.part 1)
    (hy : y ∈ g.part 1) : B x y = -B y x := by
  have hs := h.supersymmetric 1 1 x y hx hy
  rwa [ZMod.val_one, mul_one, pow_one, neg_one_mul] at hs

/-- Property. In characteristic different from two, the form of a metrized Lie superalgebra
vanishes on the diagonal of the odd part. -/
theorem apply_self_of_odd [NeZero (2 : k)] (h : g.IsMetrized B) {x : L} (hx : x ∈ g.part 1) :
    B x x = 0 := by
  have hs := apply_anticomm_of_odd h hx hx
  have h2 : (2 : k) * B x x = 0 := by linear_combination hs
  exact (mul_eq_zero.1 h2).resolve_left (NeZero.ne 2)

/-- Property. In a metrized Lie superalgebra the adjoint action of a homogeneous element is skew
for the form in the graded sense: `B [x, y] z = -(-1)^(|x| |y|) B y [x, z]`. -/
theorem apply_bracket_left (h : g.IsMetrized B) {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i)
    (hy : y ∈ g.part j) (z : L) :
    B (g.bracket x y) z = -((-1 : k) ^ (i.val * j.val) * B y (g.bracket x z)) := by
  rw [g.bracket_skew i j x y hx hy, map_neg, map_smul, LinearMap.neg_apply,
    LinearMap.smul_apply, h.invariant y x z, smul_eq_mul]

/-- Property. A metrized form pairs only elements of the same parity: an element orthogonal to
the whole even part and to the whole odd part is zero. -/
theorem eq_zero_of_orthogonal (h : g.IsMetrized B) {x : L}
    (h0 : ∀ y ∈ g.part 0, B x y = 0) (h1 : ∀ y ∈ g.part 1, B x y = 0) : x = 0 := by
  apply h.nondegenerate.1 x
  intro y
  have hy : y ∈ g.part 0 ⊔ g.part 1 := by
    rw [g.isCompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
  rw [map_add, h0 a ha, h1 b hb, add_zero]

end Consequences

end LieSuperalgebraB.MetrizedSanity
