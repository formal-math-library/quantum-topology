/-
Tests for the tensor of Jacobi diagrams and the character of Vogel's algebra.
-/
import Canon.LieSuper.DiagramTensor
import Canon.LieSuper.TensorCoeff.Sanity
import Canon.Lemmas.LieSuper.StateSum
import Canon.Lemmas.LieSuper.BasisChange
import Canon.Lemmas.Jacobi.VogelRing
import Canon.Lemmas.Jacobi.StateSumInsert
import Canon.Jacobi.VogelRing
import Canon.LieSuper.ClosedWeightSystem.Sanity
import Canon.Lemmas.LieSuper.SimpleTensor
import Canon.Lemmas.Jacobi.TreeGraph
import Canon.Lemmas.LieSuper.KillingTensor
import Canon.Lemmas.LieSuper.SuperInsert
import Canon.Lemmas.LieSuper.TensorParity
import Canon.Lemmas.LieSuper.TreeInsert
import Canon.Lemmas.LieSuper.SuperTriangle

/-!
# Tests for the tensor of diagrams and the character of a metrized Lie superalgebra

* For a metrized Lie superalgebra over a field and a homogeneous basis, the tensor of the class
  of a diagram has the signed state sums of the diagram as its coefficients, for every numbering
  of the trivalent vertices; it changes sign with the cyclic order of a vertex. For a form that
  does not metrize the Lie superalgebra the tensor is the zero map, and the character is `0`.
* The tensor does not depend on the basis: the coordinates of the tensor of a class of diagrams
  in two homogeneous bases are related by the change of coordinates of tensors, which is
  invertible. A scalar by which an element of `Λ` multiplies the tensors in the coordinates of
  one homogeneous basis does so in every homogeneous basis, so the character is read off in any
  one of them.
* Values for the rotation algebra `ℚ³` with the dot product: the tripod gives minus the
  alternating tensor, the theta graph gives `-6`.
* Values for the odd plane with a symplectic form: two crossing chords with odd labels carry the
  sign `-1`, two parallel ones do not. For `gl(1|1)` with the supertrace form the tensor of the
  tripod does not change when two odd factors are exchanged.
* The character is multiplicative and linear, sends the unit of `Λ` to `1` for the rotation
  algebra, and takes its default value for a Lie superalgebra with zero bracket and for one
  whose space is not of finite dimension.
* For the rotation algebra a triangle in place of a trivalent vertex multiplies the tensor of
  every diagram by `-1`, so the character of the class of the triangle, the element `t` of `Λ`,
  is `-1`.
* For the rotation algebra every element of `Λ` multiplies the tensors of all connected diagrams
  with a trivalent vertex by a scalar, minus the coefficient of its tensor at `e₀ ⊗ e₁ ⊗ e₂`, so
  the character is a homomorphism of rings from `Λ` to the rational numbers.
* The character multiplies the weight systems of the representations: when the character is
  defined at `u`, the weight system of every representation takes on `u · t₁` the value of the
  character at `u` times its value on the Mercedes-Benz diagram `t₁`. For the rotation algebra in
  its adjoint representation this is the value of the character at `u` times `6`.
* For a metrized Lie superalgebra over a field the tensor of two crossing chords is the product
  of the Casimir coefficients of the chords, with the sign `-1` when the two factors that change
  places are odd; two chords side by side carry no sign.
* The relation STU in a representation: applying the matrices of a representation to the
  factors and taking the supertrace of the product, the tensor of the tripod gives the tensor of
  two chords side by side minus the tensor of two crossing chords.
* The bubble: for the rotation algebra with the dot product, the tensor of the wheel with two
  spokes has the values of the Killing form `Tr(ad x ∘ ad y)` as its coefficients. With the
  Killing form, minus twice the dot product, as the form, the tensor of the bubble is the tensor
  of the strut. With `c` times the dot product as the form the tensor of the strut is `c⁻¹` times
  the identity, the inverse of the form.
* The bubble and the triangle for the Killing form: for a metrized Lie superalgebra with an
  orthonormal basis of even vectors, the tensor of the wheel with two spokes has the values of
  the Killing form as its coefficients; when the Killing form is `c` times the form, a triangle
  in place of a trivalent vertex multiplies the tensors by `c / 2`, and the character sends the
  element `t` of `Λ` to `c / 2`, for every simple Lie algebra over an algebraically closed field.
* Gluing: for a metrized Lie superalgebra with an orthonormal basis of even vectors, the tensor
  of a diagram with an element of the connected part inserted at a vertex is the contraction of
  the tensor of the element with the tensor of the rest.
* Gluing for the Lie superalgebras: for every metrized Lie superalgebra over a field, in every
  homogeneous basis, the coefficients of the tensor of a diagram with an element of the connected
  part inserted at a vertex are linear forms of the tensor of the element. So an element of `Λ`
  whose tensor is `c` times the tensor of the tripod multiplies the tensors of all connected
  diagrams with a trivalent vertex by `c`, the tensor of the tripod is not zero when the bracket
  is not zero, and then the value of the character at the element is `c`; the character sends
  the unit of `Λ` to `1`.
* The tensors are even, and the symmetric group acts on them as on the tensor powers of a super
  vector space: the tensor of an element of the space of diagrams has no coefficient at basis
  vectors whose degrees do not add up to zero, and exchanging two neighbouring legs exchanges
  the two factors, with the sign `-1` when both are odd.
* The triangle and the Killing form of a Lie superalgebra: for every metrized Lie superalgebra
  over a field whose Killing form, the supertrace of `ad x ∘ ad y`, is `c` times the form, the
  tensor of the triangle is `c / 2` times the tensor of the tripod, and the character sends the
  element `t` of `Λ` to `c / 2`; for `osp(1|2)` with its invariant form this value is `3 / 2`.
* The character is defined on all of `Λ` for the simple Lie superalgebras: for a simple metrized
  Lie superalgebra of finite dimension over an algebraically closed field, the tensor of every
  element of `Λ` is a multiple of the tensor of the tripod, so the element multiplies the tensors
  of all connected diagrams with a trivalent vertex by the value of the character, in every
  homogeneous basis; the character is a homomorphism of rings, and it multiplies the weight
  systems of all representations.
-/

namespace LieSuperalgebraB.DiagramTensorSanity

open Jacobi Jacobi.Diagram LieSuperalgebraB.Witness LieSuperalgebraB.TensorCoeffSanity
  LieSuperalgebraB.HomogeneousBasisSanity

section General

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Property. For a metrized Lie superalgebra over a field and a homogeneous basis, the tensor
is defined on the space of diagrams modulo AS and IHX: the tensor of the class of a diagram has
the state sums of the diagram as its coefficients. -/
theorem diagramTensor_of_isMetrized (k : Type*) [CommRing k] [Algebra k K]
    {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) {n m : ℕ} (D : Diagram (Fin n) (Fin m)) :
    g.diagramTensor k B b m (Space.of k n D) = g.tensorCoeff B b D := by
  unfold diagramTensor
  rw [dif_pos h]
  exact Space.lift_of _ _ _ _ n D

/-- Default value. If the form does not metrize the Lie superalgebra, the tensor is the zero
map. -/
theorem diagramTensor_eq_zero_of_not_isMetrized (k : Type*) [CommRing k] [Algebra k K]
    {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} (hB : ¬ g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (m : ℕ) : g.diagramTensor k B b m = 0 := by
  unfold diagramTensor
  rw [dif_neg hB]

/-- Value. For a metrized Lie superalgebra over a field, the tensor of two crossing chords,
whose ends are met in the order `0, 1, 2, 3` with the chords `0 — 2` and `1 — 3`: the coefficient
at `b (a 0) ⊗ b (a 1) ⊗ b (a 2) ⊗ b (a 3)` is the product of the Casimir coefficients of the two
chords, with the sign `-1` when the vectors at the places `1` and `2`, which change places, are
both odd. For two chords side by side, `0 — 1` and `2 — 3`, there is no sign. -/
theorem diagramTensor_chords (k : Type*) [CommRing k] [Algebra k K]
    {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (a : Fin 4 → ι) :
    g.diagramTensor k B b 4 (Space.of k 0
        (chordGraph (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide))) a =
      (if b.degree (a 1) = 1 ∧ b.degree (a 2) = 1 then -1 else 1) *
        (casimirMatrix B b.basis (a 0) (a 2) * casimirMatrix B b.basis (a 1) (a 3)) ∧
    g.diagramTensor k B b 4 (Space.of k 0
        (chordGraph (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide) (by decide))) a =
      casimirMatrix B b.basis (a 0) (a 1) * casimirMatrix B b.basis (a 2) (a 3) := by
  rw [diagramTensor_of_isMetrized k h, diagramTensor_of_isMetrized k h, tensorCoeff_crossed,
    tensorCoeff_parallel]
  exact ⟨rfl, rfl⟩

end General

section BasisChange

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {g : LieSuperalgebraB R L} {B : LinearMap.BilinForm R L}
  {b : g.HomogeneousBasis ι} {b' : g.HomogeneousBasis ι'}

/-- The change of the coordinates of a tensor with `m` factors from a basis `b'` to a basis `b`:
the coordinate at `a` is the sum of the coordinates at `a'`, each multiplied at every factor by
the coordinate in `b` of the vector of `b'`. -/
noncomputable def coordChange (b : Module.Basis ι R L) (b' : Module.Basis ι' R L) (m : ℕ) :
    ((Fin m → ι') → R) →ₗ[R] ((Fin m → ι) → R) where
  toFun f a := ∑ a' : Fin m → ι', f a' * ∏ l : Fin m, b.repr (b' (a' l)) (a l)
  map_add' f f' := by
    funext a
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    funext a
    simp [Finset.mul_sum, mul_assoc]

omit [DecidableEq ι'] in
/-- Changing the coordinates of a tensor to another basis and back gives the coordinates one
started from. -/
theorem coordChange_coordChange (b : Module.Basis ι R L) (b' : Module.Basis ι' R L) (m : ℕ)
    (f : (Fin m → ι) → R) : coordChange b b' m (coordChange b' b m f) = f := by
  funext a
  have h1 : ∀ a'' : Fin m → ι, (∑ a' : Fin m → ι',
      (∏ l : Fin m, b'.repr (b (a'' l)) (a' l)) * ∏ l : Fin m, b.repr (b' (a' l)) (a l)) =
      if a'' = a then 1 else 0 := by
    intro a''
    have h2 : ∀ l : Fin m, (∑ j' : ι', b'.repr (b (a'' l)) j' * b.repr (b' j') (a l)) =
        if a'' l = a l then 1 else 0 := by
      intro l
      have h3 : ∀ c : ι' → R, b.repr (∑ j' : ι', c j' • b' j') (a l) =
          ∑ j' : ι', c j' * b.repr (b' j') (a l) := by
        intro c
        simp [map_sum, Finsupp.finsetSum_apply]
      rw [← h3, b'.sum_repr, Module.Basis.repr_self_apply]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun (l : Fin m) (j' : ι') =>
      b'.repr (b (a'' l)) j' * b.repr (b' j') (a l), Finset.prod_congr rfl fun l _ => h2 l]
    by_cases haa : a'' = a
    · simp [haa]
    · rw [if_neg haa]
      obtain ⟨l, hl⟩ := Function.ne_iff.mp haa
      exact Finset.prod_eq_zero (Finset.mem_univ l) (if_neg hl)
  change ∑ a' : Fin m → ι', (∑ a'' : Fin m → ι, f a'' * ∏ l : Fin m, b'.repr (b (a'' l)) (a' l)) *
    ∏ l : Fin m, b.repr (b' (a' l)) (a l) = f a
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, h1]
  simp

/-- The coordinates of the tensor of a numbered diagram in two homogeneous bases are
related by the change of coordinates. -/
theorem coordChange_tensorCoeff {n m : ℕ} (D : Diagram (Fin n) (Fin m)) :
    coordChange b.basis b'.basis m (g.tensorCoeff B b' D) = g.tensorCoeff B b D :=
  funext fun a => sum_tensorCoeff_mul_prod_repr b b' D a

end BasisChange

section BasisChangeTensor

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}
  {b : g.HomogeneousBasis ι} {b' : g.HomogeneousBasis ι'}

/-- Property. The tensor does not depend on the basis: the coordinates of the tensor of a class
of diagrams in two homogeneous bases are related by the change of coordinates of
tensors; nothing is asked of the form. -/
theorem coordChange_diagramTensor (k : Type*) [CommRing k] [Algebra k K]
    (m : ℕ) (x : Space k (Fin m)) :
    coordChange b.basis b'.basis m (g.diagramTensor k B b' m x) = g.diagramTensor k B b m x := by
  by_cases h : g.IsMetrized B
  · have e : (coordChange b.basis b'.basis m).restrictScalars k ∘ₗ g.diagramTensor k B b' m =
        g.diagramTensor k B b m := by
      refine Space.hom_ext fun n D => ?_
      rw [LinearMap.comp_apply, diagramTensor_of_isMetrized k h,
        LinearMap.restrictScalars_apply, coordChange_tensorCoeff,
        diagramTensor_of_isMetrized k h]
    exact LinearMap.congr_fun e x
  · rw [diagramTensor_eq_zero_of_not_isMetrized k h, diagramTensor_eq_zero_of_not_isMetrized k h,
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- A scalar by which the vertex action of `u` multiplies the tensors in the coordinates of a
homogeneous basis `b'` does so in the coordinates of a homogeneous basis `b`. -/
theorem diagramTensor_act_eq_smul_of_basis [Algebra ℚ K]
    (u : Lambda) (c : K)
    (h : ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b' m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c • g.diagramTensor ℚ B b' m (Space.of ℚ n D))
    (m n : ℕ) (D : Diagram (Fin n) (Fin m)) (hD : D.Connected) (hn : 0 < n) :
    g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
      c • g.diagramTensor ℚ B b m (Space.of ℚ n D) := by
  rw [← coordChange_diagramTensor ℚ (b := b) (b' := b'),
    ← coordChange_diagramTensor ℚ (b := b) (b' := b') m (Space.of ℚ n D), h m n D hD hn, map_smul]

end BasisChangeTensor

section Values

/-- Value. For the rotation algebra with the dot product, the tensor of the tripod is minus the
alternating tensor: the structure tensor `-B([x, y], z)`. -/
theorem diagramTensor_rotation_tripod (a : Fin 3 → Fin 3) :
    rotation.diagramTensor ℚ dotForm rotationBasis 3 (Space.of ℚ 1 tripod) a =
      -(epsilonInt (a 0) (a 1) (a 2) : ℚ) := by
  rw [diagramTensor_of_isMetrized ℚ MetrizedSanity.rotation_isMetrized_dotForm,
    tensorCoeff_rotation_tripod]

/-- Value. The coefficient of the tensor of the tripod of the rotation algebra at
`e₀ ⊗ e₁ ⊗ e₂` is `-1`. -/
theorem diagramTensor_rotation_tripod_zero_one_two :
    rotation.diagramTensor ℚ dotForm rotationBasis 3 (Space.of ℚ 1 tripod) ![0, 1, 2] =
      -1 := by
  rw [diagramTensor_rotation_tripod]
  simp [epsilonInt]

/-- Value. For the rotation algebra with the dot product, the theta graph gives `-6`: minus the
dimension times the value `2` of the Casimir element in the adjoint representation. -/
theorem diagramTensor_rotation_theta (a : Fin 0 → Fin 3) :
    rotation.diagramTensor ℚ dotForm rotationBasis 0
      (Space.of ℚ 2 (theta.relabelLegs (Equiv.equivOfIsEmpty Empty (Fin 0)))) a = -6 := by
  rw [diagramTensor_of_isMetrized ℚ MetrizedSanity.rotation_isMetrized_dotForm,
    tensorCoeff_rotation_theta]

/-- Value. For the odd plane with its symplectic form, the tensor of the strut, the one diagram
without trivalent vertices on two legs, has the coefficient `-1` at `e₀ ⊗ e₁`: the Casimir tensor
of the form, which is antisymmetric, with its first factor at the first leg. -/
theorem diagramTensor_oddPlane_strut (D : Diagram (Fin 0) (Fin 2)) :
    oddPlane.diagramTensor ℚ (pairForm 0 1 (-1) 0) oddPlaneBasis 2
      (Space.of ℚ 0 D) ![0, 1] = -1 := by
  rw [diagramTensor_of_isMetrized ℚ oddPlane_isMetrized, eq_strutGraph D]
  exact tensorCoeff_oddPlane_strutGraph.1

/-- Value. For the odd plane with its symplectic form, two crossing chords whose ends carry the
odd basis vectors `e₀, e₀, e₁, e₁` have the tensor coefficient `-1`, and two parallel chords
whose ends carry `e₀, e₁, e₀, e₁` have the coefficient `1`. -/
theorem diagramTensor_oddPlane_chords :
    oddPlane.diagramTensor ℚ (pairForm 0 1 (-1) 0) oddPlaneBasis 4
        (Space.of ℚ 0 (chordGraph (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide)))
        ![0, 0, 1, 1] = -1 ∧
      oddPlane.diagramTensor ℚ (pairForm 0 1 (-1) 0) oddPlaneBasis 4
        (Space.of ℚ 0 (chordGraph (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide) (by decide)))
        ![0, 1, 0, 1] = 1 := by
  rw [diagramTensor_of_isMetrized ℚ oddPlane_isMetrized,
    diagramTensor_of_isMetrized ℚ oddPlane_isMetrized, tensorCoeff_oddPlane_crossed,
    tensorCoeff_oddPlane_parallel]
  exact ⟨rfl, rfl⟩

/-- Value. For the odd plane with its symplectic form, the diagram without trivalent vertices
whose legs `0 — 2` and `1 — 3` are joined, two crossing chords, has the tensor coefficient `-1`
at `e₀ ⊗ e₀ ⊗ e₁ ⊗ e₁`: the product `(-1) * (-1)` of the Casimir coefficients of the two chords
times the sign `-1` of the two odd factors at the places `1` and `2`, which change places. -/
theorem diagramTensor_oddPlane_crossed (D : Diagram (Fin 0) (Fin 4))
    (hD : D.pair = Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 2 * Equiv.swap 1 3)) :
    oddPlane.diagramTensor ℚ (pairForm 0 1 (-1) 0) oddPlaneBasis 4 (Space.of ℚ 0 D)
      ![0, 0, 1, 1] = -1 := by
  have h : D = chordGraph (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide) :=
    Diagram.ext fun x => by rw [hD]; rfl
  rw [h]
  exact diagramTensor_oddPlane_chords.1

/-- Value. For `gl(1|1)` with the supertrace form, in the basis of the matrix units, the tensor of
the tripod has the coefficient `-1` at `E₁₂ ⊗ E₂₁ ⊗ E₁₁` and at `E₂₁ ⊗ E₁₂ ⊗ E₁₁`: the tensor of
the bracket does not change when two odd factors are exchanged. -/
theorem diagramTensor_gl11_tripod :
    LieSuperalgebraB.Sanity.gl11.diagramTensor ℚ LieSuperalgebraB.FormSanity.strForm
        gl11Basis 3 (Space.of ℚ 1 tripod)
        ![(0, 1), (1, 0), (0, 0)] = -1 ∧
      LieSuperalgebraB.Sanity.gl11.diagramTensor ℚ LieSuperalgebraB.FormSanity.strForm
        gl11Basis 3 (Space.of ℚ 1 tripod)
        ![(1, 0), (0, 1), (0, 0)] = -1 := by
  rw [diagramTensor_of_isMetrized ℚ MetrizedSanity.gl11_isMetrized_strForm]
  exact ⟨tensorCoeff_gl11_tripod.1, tensorCoeff_gl11_tripod.2.1⟩

/-- Value. Closed internal loops carry the supertrace: for `gl(1|1)` with the supertrace form the
tensor of the wheel with two spokes has the coefficient `-2` at `E₁₁ ⊗ E₁₁`, the Killing form of
`gl(1|1)` there, since both rim edges carry odd matrix units; the trace would give `2`. Exchanging
the two rim half-edges at one vertex changes the sign, as AS asks. -/
theorem diagramTensor_gl11_wheel :
    LieSuperalgebraB.Sanity.gl11.diagramTensor ℚ LieSuperalgebraB.FormSanity.strForm
        gl11Basis 2 (Space.of ℚ 2 (wheelGraph 2)) ![(0, 0), (0, 0)] = -2 ∧
      LieSuperalgebraB.Sanity.gl11.diagramTensor ℚ LieSuperalgebraB.FormSanity.strForm
        gl11Basis 2 (Space.of ℚ 2 ((wheelGraph 2).conj
          (Equiv.swap (Sum.inl (1, 1)) (Sum.inl (1, 2))))) ![(0, 0), (0, 0)] = 2 := by
  rw [diagramTensor_of_isMetrized ℚ MetrizedSanity.gl11_isMetrized_strForm,
    diagramTensor_of_isMetrized ℚ MetrizedSanity.gl11_isMetrized_strForm]
  exact ⟨tensorCoeff_gl11_wheelGraph_two, tensorCoeff_gl11_wheelGraph_two_swap⟩

end Values

section Character

variable {K : Type*} [Field K] [Algebra ℚ K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {b : g.HomogeneousBasis ι}

/-- An element of `Λ` sends the class of a connected diagram with a trivalent vertex to a
combination of classes of connected diagrams with a trivalent vertex. -/
theorem act_of_mem_span (u : Lambda) {m n : ℕ} (D : Diagram (Fin n) (Fin m))
    (hD : D.Connected) (hn : 0 < n) :
    Lambda.act (Fin m) u (Space.of ℚ n D) ∈ Submodule.span ℚ
      {x | ∃ (n' : ℕ) (D' : Diagram (Fin n') (Fin m)),
        D'.Connected ∧ 0 < n' ∧ x = Space.of ℚ n' D'} := by
  rw [← Diagram.cls_fin (R := ℚ), Lambda.act_cls u D hD ⟨0, hn⟩]
  refine Submodule.span_induction (p := fun x _ => D.insertAt ℚ ⟨0, hn⟩ x ∈ Submodule.span ℚ
      {x | ∃ (n' : ℕ) (D' : Diagram (Fin n') (Fin m)),
        D'.Connected ∧ 0 < n' ∧ x = Space.of ℚ n' D'}) ?_ ?_ ?_ ?_
    (Lambda.val_mem_conn u)
  · rintro x ⟨nE, E, hE, rfl⟩
    rw [Diagram.insertAt_of, Diagram.insertCls_of_legsOnVertices D _ hE.legsOnVertices]
    have := Lambda.nonempty_of_connected_three hE
    exact Submodule.subset_span ⟨_, _, (hD.replaceVertex _ hE).relabel _, Fintype.card_pos, rfl⟩
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ r hx

/-- If the vertex action of `u` multiplies the tensors of the connected diagrams with a trivalent
vertex by `c`, it multiplies by `c` the tensor of every combination of such diagrams. -/
theorem diagramTensor_act_of_mem_span {u : Lambda} {c : K}
    (hc : ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c • g.diagramTensor ℚ B b m (Space.of ℚ n D))
    {m : ℕ} {y : Space ℚ (Fin m)}
    (hy : y ∈ Submodule.span ℚ {x | ∃ (n' : ℕ) (D' : Diagram (Fin n') (Fin m)),
        D'.Connected ∧ 0 < n' ∧ x = Space.of ℚ n' D'}) :
    g.diagramTensor ℚ B b m (Lambda.act (Fin m) u y) = c • g.diagramTensor ℚ B b m y := by
  refine Submodule.span_induction (p := fun y _ =>
    g.diagramTensor ℚ B b m (Lambda.act (Fin m) u y) = c • g.diagramTensor ℚ B b m y)
    ?_ ?_ ?_ ?_ hy
  · rintro x ⟨n', D', hD', hn', rfl⟩
    exact hc m n' D' hD' hn'
  · simp
  · intro x y _ _ hx hy
    rw [map_add, map_add, map_add, hx, hy, smul_add]
  · intro r x _ hx
    rw [map_smul, map_smul, map_smul, hx, smul_comm]

/-- Property. The character is read off in one homogeneous basis: if, in its coordinates, the
vertex action of `u` multiplies the tensors of all connected diagrams with a trivalent vertex by
`c` and by no other scalar, then the value of the character at `u` is `c`. The scalar `c` works
in every homogeneous basis, and no other scalar does. -/
theorem vogelCharacter_eq_of_unique {u : Lambda} {c : K}
    (hc : ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c • g.diagramTensor ℚ B b m (Space.of ℚ n D))
    (hc' : ∀ c' : K, (∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c' • g.diagramTensor ℚ B b m (Space.of ℚ n D)) → c' = c) :
    g.vogelCharacter B u = c := by
  have huniq : ∀ c' : K, (∀ (d : ℕ) (b' : g.HomogeneousBasis (Fin d)) (m n : ℕ)
      (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b' m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c' • g.diagramTensor ℚ B b' m (Space.of ℚ n D)) → c' = c := fun c' h =>
    hc' c' (diagramTensor_act_eq_smul_of_basis (b := b) u c'
      (h _ (b.reindex (Fintype.equivFin ι))))
  have hex : ∃! c : K, ∀ (d : ℕ) (b' : g.HomogeneousBasis (Fin d)) (m n : ℕ)
      (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b' m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c • g.diagramTensor ℚ B b' m (Space.of ℚ n D) :=
    ⟨c, fun _ b' => diagramTensor_act_eq_smul_of_basis (b := b') u c hc, huniq⟩
  have hB : g.IsMetrized B := by
    by_contra hB
    have h0 : ∀ c' : K, ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
        g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
          c' • g.diagramTensor ℚ B b m (Space.of ℚ n D) := by
      intro c' m n D _ _
      rw [diagramTensor_eq_zero_of_not_isMetrized ℚ hB, LinearMap.zero_apply,
        LinearMap.zero_apply, smul_zero]
    exact zero_ne_one ((hc' 0 (h0 0)).trans (hc' 1 (h0 1)).symm)
  unfold vogelCharacter
  rw [dif_pos ⟨hB, hex⟩]
  exact huniq _ hex.choose_spec.1

/-- Property. If, in the coordinates of one homogeneous basis, the vertex action of `u`
multiplies the tensors of all connected diagrams with a trivalent vertex by `c`, and one of these
tensors is not zero, then the value of the character at `u` is `c`. -/
theorem vogelCharacter_eq_of_forall {u : Lambda} {c : K}
    (hc : ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c • g.diagramTensor ℚ B b m (Space.of ℚ n D))
    {m₀ n₀ : ℕ} {D₀ : Diagram (Fin n₀) (Fin m₀)} (hD₀ : D₀.Connected) (hn₀ : 0 < n₀)
    (hne : g.diagramTensor ℚ B b m₀ (Space.of ℚ n₀ D₀) ≠ 0) :
    g.vogelCharacter B u = c := by
  refine vogelCharacter_eq_of_unique hc fun c' hc' => ?_
  have h1 := hc' m₀ n₀ D₀ hD₀ hn₀
  rw [hc m₀ n₀ D₀ hD₀ hn₀] at h1
  have h2 : (c - c') • g.diagramTensor ℚ B b m₀ (Space.of ℚ n₀ D₀) = 0 := by
    rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact (sub_eq_zero.mp h3).symm
  · exact absurd h3 hne

/-- Property. The character sends the unit of `Λ` to `1`, as soon as the tensor of some
connected diagram with a trivalent vertex is not zero. -/
theorem vogelCharacter_one {m₀ n₀ : ℕ} {D₀ : Diagram (Fin n₀) (Fin m₀)} (hD₀ : D₀.Connected)
    (hn₀ : 0 < n₀) (hne : g.diagramTensor ℚ B b m₀ (Space.of ℚ n₀ D₀) ≠ 0) :
    g.vogelCharacter B 1 = 1 := by
  refine vogelCharacter_eq_of_forall (fun m n D hD hn => ?_) hD₀ hn₀ hne
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← Diagram.cls_fin (R := ℚ), Lambda.act_one_cls D hD, one_smul]

/-- Property. The character is multiplicative: if the vertex actions of `u` and `u'` multiply
the tensors of connected diagrams by `c` and `c'`, the value of the character at the product
`u * u'` in `Λ` is `c * c'`, the product of the values at `u` and `u'`. -/
theorem vogelCharacter_mul {u u' : Lambda} {c c' : K}
    (hc : ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c • g.diagramTensor ℚ B b m (Space.of ℚ n D))
    (hc' : ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u' (Space.of ℚ n D)) =
        c' • g.diagramTensor ℚ B b m (Space.of ℚ n D))
    {m₀ n₀ : ℕ} {D₀ : Diagram (Fin n₀) (Fin m₀)} (hD₀ : D₀.Connected) (hn₀ : 0 < n₀)
    (hne : g.diagramTensor ℚ B b m₀ (Space.of ℚ n₀ D₀) ≠ 0) :
    g.vogelCharacter B (u * u') = g.vogelCharacter B u * g.vogelCharacter B u' := by
  rw [vogelCharacter_eq_of_forall hc hD₀ hn₀ hne, vogelCharacter_eq_of_forall hc' hD₀ hn₀ hne]
  refine vogelCharacter_eq_of_forall (fun m n D hD hn => ?_) hD₀ hn₀ hne
  rw [Lambda.act_mul, diagramTensor_act_of_mem_span hc (act_of_mem_span u' D hD hn),
    hc' m n D hD hn, smul_smul]

/-- Property. The character is additive and compatible with rational scalars: if the vertex
actions of `u` and `u'` multiply the tensors of connected diagrams by `c` and `c'`, the value at
`q • u + u'` is `q * c + c'`. -/
theorem vogelCharacter_smul_add {u u' : Lambda} {c c' : K} (q : ℚ)
    (hc : ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c • g.diagramTensor ℚ B b m (Space.of ℚ n D))
    (hc' : ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u' (Space.of ℚ n D)) =
        c' • g.diagramTensor ℚ B b m (Space.of ℚ n D))
    {m₀ n₀ : ℕ} {D₀ : Diagram (Fin n₀) (Fin m₀)} (hD₀ : D₀.Connected) (hn₀ : 0 < n₀)
    (hne : g.diagramTensor ℚ B b m₀ (Space.of ℚ n₀ D₀) ≠ 0) :
    g.vogelCharacter B (q • u + u') = algebraMap ℚ K q * c + c' := by
  refine vogelCharacter_eq_of_forall (fun m n D hD hn => ?_) hD₀ hn₀ hne
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    hc m n D hD hn, hc' m n D hD hn, add_smul, mul_smul, algebraMap_smul]

/-- Default value. For a Lie superalgebra with zero bracket the tensors of all diagrams with a
trivalent vertex vanish, so every scalar multiplies them as the vertex action does, and the
character takes its default value `0`, also at the unit of `Λ`. -/
theorem vogelCharacter_eq_zero_of_bracket_eq_zero (hbr : g.bracket = 0) (u : Lambda) :
    g.vogelCharacter B u = 0 := by
  have h0 : ∀ (d : ℕ) (b : g.HomogeneousBasis (Fin d)) (m n : ℕ) (D : Diagram (Fin n) (Fin m)),
      0 < n → g.diagramTensor ℚ B b m (Space.of ℚ n D) = 0 := by
    intro d b m n D hn
    by_cases h : g.IsMetrized B
    · rw [diagramTensor_of_isMetrized ℚ h]
      funext a
      unfold tensorCoeff superStateSum
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) (by simp [hbr]), mul_zero]
    · rw [diagramTensor_eq_zero_of_not_isMetrized ℚ h, LinearMap.zero_apply]
  have hall : ∀ c : K, ∀ (d : ℕ) (b : g.HomogeneousBasis (Fin d)) (m n : ℕ)
      (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c • g.diagramTensor ℚ B b m (Space.of ℚ n D) := by
    intro c d b m n D hD hn
    rw [h0 d b m n D hn, smul_zero]
    refine Submodule.span_induction (p := fun y _ => g.diagramTensor ℚ B b m y = 0) ?_ ?_ ?_ ?_
      (act_of_mem_span u D hD hn)
    · rintro x ⟨n', D', _, hn', rfl⟩
      exact h0 d b m n' D' hn'
    · simp
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro r x _ hx
      rw [map_smul, hx]
      funext a
      rw [Pi.smul_apply, Pi.zero_apply, Algebra.smul_def, mul_zero]
  unfold vogelCharacter
  rw [dif_neg]
  rintro ⟨_, c, _, huniq⟩
  exact zero_ne_one ((huniq 0 (hall 0)).trans (huniq 1 (hall 1)).symm)

/-- Default value. If the form does not metrize the Lie superalgebra, the character takes its
default value `0`. -/
theorem vogelCharacter_eq_zero_of_not_isMetrized (hB : ¬ g.IsMetrized B) (u : Lambda) :
    g.vogelCharacter B u = 0 := by
  unfold vogelCharacter
  rw [dif_neg fun h => hB h.1]

/-- Default value. If the space of the Lie superalgebra is not of finite dimension, it has no
finite homogeneous basis, every scalar meets the condition, and the character takes its default
value `0`. -/
theorem vogelCharacter_eq_zero_of_not_finite (hL : ¬ Module.Finite K L) (u : Lambda) :
    g.vogelCharacter B u = 0 := by
  unfold vogelCharacter
  rw [dif_neg]
  rintro ⟨_, c, _, huniq⟩
  have hall : ∀ c' : K, ∀ (d : ℕ) (b : g.HomogeneousBasis (Fin d)) (m n : ℕ)
      (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c' • g.diagramTensor ℚ B b m (Space.of ℚ n D) :=
    fun c' d b => absurd (Module.Finite.of_basis b.basis) hL
  exact zero_ne_one ((huniq 0 (hall 0)).trans (huniq 1 (hall 1)).symm)

end Character

section CharacterValues

/-- Value. The character of the rotation algebra with the dot product sends the unit of `Λ`
to `1`. -/
theorem vogelCharacter_rotation_one :
    rotation.vogelCharacter dotForm 1 = 1 := by
  refine vogelCharacter_one (b := rotationBasis) tripod_connected (Nat.zero_lt_one) (fun h => ?_)
  have h1 := congrFun h ![0, 1, 2]
  rw [diagramTensor_rotation_tripod_zero_one_two] at h1
  norm_num at h1

/-- Value. The character of the rotation algebra sends a rational multiple `q • 1` of the unit
of `Λ` to `q`. -/
theorem vogelCharacter_rotation_smul_one (q : ℚ) :
    rotation.vogelCharacter dotForm (q • 1) = q := by
  have hone : ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      rotation.diagramTensor ℚ dotForm rotationBasis m
          (Lambda.act (Fin m) 1 (Space.of ℚ n D)) =
        (1 : ℚ) • rotation.diagramTensor ℚ dotForm rotationBasis m (Space.of ℚ n D) := by
    intro m n D hD hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [← Diagram.cls_fin (R := ℚ), Lambda.act_one_cls D hD, one_smul]
  have hzero : ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      rotation.diagramTensor ℚ dotForm rotationBasis m
          (Lambda.act (Fin m) 0 (Space.of ℚ n D)) =
        (0 : ℚ) • rotation.diagramTensor ℚ dotForm rotationBasis m (Space.of ℚ n D) := by
    intro m n D hD hn
    rw [map_zero, LinearMap.zero_apply, map_zero, zero_smul]
  have h := vogelCharacter_smul_add q hone hzero tripod_connected Nat.zero_lt_one (fun h => by
    have h1 := congrFun h ![0, 1, 2]
    rw [diagramTensor_rotation_tripod_zero_one_two] at h1
    norm_num at h1)
  rw [add_zero] at h
  rw [h]
  simp

/-- Default value. The character of the abelian Lie algebra of dimension one vanishes, for any
form. -/
theorem vogelCharacter_evenLine (B : LinearMap.BilinForm ℚ ℚ) (u : Lambda) :
    evenLine.vogelCharacter B u = 0 :=
  vogelCharacter_eq_zero_of_bracket_eq_zero evenLine_bracket u

/-- Value. An example with odd vectors: the character of `gl(1|1)` with the supertrace form sends
the unit of `Λ` to `1`; the tensor of the tripod is not zero, so the scalar is unique. -/
theorem vogelCharacter_gl11_one :
    LieSuperalgebraB.Sanity.gl11.vogelCharacter LieSuperalgebraB.FormSanity.strForm 1 = 1 := by
  refine vogelCharacter_one (b := gl11Basis) tripod_connected Nat.zero_lt_one (fun h => ?_)
  have h1 := congrFun h ![(0, 1), (1, 0), (0, 0)]
  rw [diagramTensor_gl11_tripod.1] at h1
  norm_num at h1

end CharacterValues

section Triangle

/-- Value. For the rotation algebra with the dot product, putting a triangle in place of a
trivalent vertex of a diagram multiplies its tensor by `-1`. Here `T` is the triangle: the vertex
`w` carries the leg `w` on its half-edge `0`, and its half-edge `1` is joined to the half-edge
`2` of the vertex `w + 1`. -/
theorem diagramTensor_rotation_replaceVertex_triangle (T : Diagram (Fin 3) (Fin 3))
    (hT : T.pair = Equiv.swap (Sum.inl (0, 0)) (Sum.inr 0) *
      Equiv.swap (Sum.inl (1, 0)) (Sum.inr 1) * Equiv.swap (Sum.inl (2, 0)) (Sum.inr 2) *
      Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 2)) * Equiv.swap (Sum.inl (1, 1)) (Sum.inl (2, 2)) *
      Equiv.swap (Sum.inl (2, 1)) (Sum.inl (0, 2)))
    (hE : T.LegsOnVertices) {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (v : Fin n) :
    rotation.diagramTensor ℚ dotForm rotationBasis m ((D.replaceVertex v T hE).cls ℚ) =
      -rotation.diagramTensor ℚ dotForm rotationBasis m (Space.of ℚ n D) := by
  have hT' : T = triangle := Diagram.ext fun x => by
    rw [hT]
    revert x
    decide
  subst hT'
  funext a
  rw [Diagram.cls, diagramTensor_of_isMetrized ℚ MetrizedSanity.rotation_isMetrized_dotForm,
    diagramTensor_of_isMetrized ℚ MetrizedSanity.rotation_isMetrized_dotForm,
    Pi.neg_apply, tensorCoeff_rotation, tensorCoeff_rotation, stateSum_relabel,
    stateSum_replaceVertex_of_forall _ D v triangle hE (-1) stateSum_neg_epsilonInt_triangle]
  push_cast
  ring

/-- Value. For the rotation algebra with the dot product, the vertex action of an element of `Λ`
whose underlying class is that of the triangle `T` multiplies the tensor of every connected
diagram with a trivalent vertex by `-1`. -/
theorem diagramTensor_rotation_act_triangle (T : Diagram (Fin 3) (Fin 3))
    (hT : T.pair = Equiv.swap (Sum.inl (0, 0)) (Sum.inr 0) *
      Equiv.swap (Sum.inl (1, 0)) (Sum.inr 1) * Equiv.swap (Sum.inl (2, 0)) (Sum.inr 2) *
      Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 2)) * Equiv.swap (Sum.inl (1, 1)) (Sum.inl (2, 2)) *
      Equiv.swap (Sum.inl (2, 1)) (Sum.inl (0, 2)))
    (u : Lambda) (hu : Lambda.val u = T.cls ℚ) (m n : ℕ)
    (D : Diagram (Fin n) (Fin m)) (hD : D.Connected) (hn : 0 < n) :
    rotation.diagramTensor ℚ dotForm rotationBasis m
        (Lambda.act (Fin m) u (Space.of ℚ n D)) =
      (-1 : ℚ) • rotation.diagramTensor ℚ dotForm rotationBasis m (Space.of ℚ n D) := by
  have hT' : T = triangle := Diagram.ext fun x => by
    rw [hT]
    revert x
    decide
  rw [← Diagram.cls_fin (R := ℚ), Lambda.act_cls u D hD ⟨0, hn⟩, hu, insertAt_cls,
    insertCls_of_legsOnVertices _ _ (hT' ▸ triangle_legsOnVertices),
    diagramTensor_rotation_replaceVertex_triangle T hT, Diagram.cls_fin, neg_one_smul]

/-- Value. The character of the rotation algebra with the dot product sends the class of the
triangle, the element `t` of `Λ`, to `-1`: half the value `-2` of the Casimir element
`∑ eᵢ eᵢ` in the adjoint representation; and it sends the square `t * t` to `1`. Such an element
exists. Here `T` is the triangle: the vertex `w` carries the leg `w` on its half-edge `0`, and
its half-edge `1` is joined to the half-edge `2` of the vertex `w + 1`. -/
theorem vogelCharacter_rotation_triangle (T : Diagram (Fin 3) (Fin 3))
    (hT : T.pair = Equiv.swap (Sum.inl (0, 0)) (Sum.inr 0) *
      Equiv.swap (Sum.inl (1, 0)) (Sum.inr 1) * Equiv.swap (Sum.inl (2, 0)) (Sum.inr 2) *
      Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 2)) * Equiv.swap (Sum.inl (1, 1)) (Sum.inl (2, 2)) *
      Equiv.swap (Sum.inl (2, 1)) (Sum.inl (0, 2))) :
    (∃ u : Lambda, Lambda.val u = T.cls ℚ) ∧
      ∀ u : Lambda, Lambda.val u = T.cls ℚ →
        rotation.vogelCharacter dotForm u = -1 ∧
          rotation.vogelCharacter dotForm (u * u) = 1 := by
  have hT' : T = triangle := Diagram.ext fun x => by
    rw [hT]
    revert x
    decide
  have hne : rotation.diagramTensor ℚ dotForm rotationBasis 3 (Space.of ℚ 1 tripod) ≠
      0 := fun h => by
    have h1 := congrFun h ![0, 1, 2]
    rw [diagramTensor_rotation_tripod_zero_one_two] at h1
    norm_num at h1
  refine ⟨⟨⟨triangle.cls ℚ, triangle_cls_mem_lambda⟩, by rw [hT']; rfl⟩, fun u hu => ?_⟩
  have h1 : rotation.vogelCharacter dotForm u = -1 :=
    vogelCharacter_eq_of_forall (diagramTensor_rotation_act_triangle T hT u hu) tripod_connected
      Nat.zero_lt_one hne
  refine ⟨h1, ?_⟩
  rw [vogelCharacter_mul (diagramTensor_rotation_act_triangle T hT u hu)
    (diagramTensor_rotation_act_triangle T hT u hu) tripod_connected Nat.zero_lt_one hne, h1]
  norm_num

end Triangle

section Orthonormal

variable {K : Type*} [Field K] [Algebra ℚ K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- The tensor of the class of a diagram on any finite set of trivalent vertices, for a metrized
Lie superalgebra with an orthonormal basis of even vectors: the state sum of the structure
constants `-B([b i, b j], b k)`. -/
theorem diagramTensor_cls_eq_stateSum (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hp : ∀ i, b.degree i = 0)
    (hB : ∀ i j, B (b.basis i) (b.basis j) = if i = j then 1 else 0)
    {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (D : Diagram V (Fin m)) (a : Fin m → ι) :
    g.diagramTensor ℚ B b m (D.cls ℚ) a =
      D.stateSum (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k)) a := by
  rw [Diagram.cls, diagramTensor_of_isMetrized ℚ h,
    tensorCoeff_eq_stateSum _ _ _ hp hB, stateSum_relabel]

/-- Gluing. For a metrized Lie superalgebra with an orthonormal basis of even vectors, the
tensor of a diagram `D` with an element `x` of the connected part of the space of diagrams with
three legs inserted at the vertex `v` is obtained from the tensor of `x` by contracting it with
the tensor of `D` without the vertex `v`. -/
theorem diagramTensor_insertAt_of_orthonormal (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hp : ∀ i, b.degree i = 0)
    (hB : ∀ i j, B (b.basis i) (b.basis j) = if i = j then 1 else 0)
    {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (v : Fin n)
    {x : Space ℚ (Fin 3)} (hx : x ∈ connSubmodule ℚ (Fin 3)) (a : Fin m → ι) :
    g.diagramTensor ℚ B b m (D.insertAt ℚ v x) a =
      contractAt (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k)) D v a
        (g.diagramTensor ℚ B b 3 x) := by
  have hle : connSubmodule ℚ (Fin 3) ≤ LinearMap.eqLocus
      ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin m → ι => K) a) ∘ₗ
        (g.diagramTensor ℚ B b m) ∘ₗ D.insertAt ℚ v)
      ((contractAt (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k))
        D v a).restrictScalars ℚ ∘ₗ g.diagramTensor ℚ B b 3) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨nE, E, hE, rfl⟩
    have := Lambda.nonempty_of_connected_three hE
    show g.diagramTensor ℚ B b m (D.insertAt ℚ v (Space.of ℚ nE E)) a =
      contractAt (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k)) D v a
        (g.diagramTensor ℚ B b 3 (Space.of ℚ nE E))
    rw [Diagram.insertAt_of, Diagram.insertCls_of_legsOnVertices D v hE.legsOnVertices,
      diagramTensor_cls_eq_stateSum h b hp hB, stateSum_replaceVertex_eq_contractAt]
    congr 1
    funext d
    rw [diagramTensor_of_isMetrized ℚ h, tensorCoeff_eq_stateSum _ _ _ hp hB]
  exact hle hx

/-- A permutation of the three legs permutes the factors of the tensor. -/
theorem diagramTensor_relabelLegs_of_orthonormal (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (hp : ∀ i, b.degree i = 0)
    (hB : ∀ i j, B (b.basis i) (b.basis j) = if i = j then 1 else 0)
    (σ : Equiv.Perm (Fin 3)) (x : Space ℚ (Fin 3)) (a : Fin 3 → ι) :
    g.diagramTensor ℚ B b 3 (Space.relabelLegs ℚ σ x) a =
      g.diagramTensor ℚ B b 3 x (a ∘ σ) := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n D =>
    rw [Space.relabelLegs_of, diagramTensor_of_isMetrized ℚ h,
      diagramTensor_of_isMetrized ℚ h,
      tensorCoeff_eq_stateSum _ _ _ hp hB,
      tensorCoeff_eq_stateSum _ _ _ hp hB, stateSum_relabelLegs]
  | hadd x y hx hy => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]
  | hsmul c x hx => rw [map_smul, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, hx]

/-- The tensor of the tripod of a metrized Lie superalgebra whose bracket is not zero, in an
orthonormal basis of even vectors, is not zero. -/
theorem diagramTensor_tripod_ne_zero (h : g.IsMetrized B) (hbr : ∃ x y : L, g.bracket x y ≠ 0)
    (b : g.HomogeneousBasis ι) (hp : ∀ i, b.degree i = 0)
    (hB : ∀ i j, B (b.basis i) (b.basis j) = if i = j then 1 else 0) :
    g.diagramTensor ℚ B b 3 (Space.of ℚ 1 tripod) ≠ 0 := by
  obtain ⟨i, j, k, hijk⟩ := h.exists_structure_ne_zero hbr b.basis
  intro h0
  have h1 := congrFun h0 ![i, j, k]
  rw [diagramTensor_of_isMetrized ℚ h, tensorCoeff_eq_stateSum _ _ _ hp hB, stateSum_tripod,
    Pi.zero_apply, neg_eq_zero] at h1
  exact hijk h1

end Orthonormal

section Killing

variable {K : Type*} [Field K] [Algebra ℚ K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- Value. The bubble. For a metrized Lie superalgebra with an orthonormal basis of even
vectors, the tensor of the wheel with two spokes, two trivalent vertices joined by two edges,
has at `b i ⊗ b l` the coefficient `Tr(ad (b i) ∘ ad (b l))`, the value of the Killing form. -/
theorem diagramTensor_bubble_of_orthonormal (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hp : ∀ i, b.degree i = 0)
    (hB : ∀ i j, B (b.basis i) (b.basis j) = if i = j then 1 else 0) (a : Fin 2 → ι) :
    g.diagramTensor ℚ B b 2 (Space.of ℚ 2 (wheelGraph 2)) a =
      LinearMap.trace K L (g.bracket (b.basis (a 0)) ∘ₗ g.bracket (b.basis (a 1))) := by
  rw [diagramTensor_of_isMetrized ℚ h, tensorCoeff_eq_stateSum _ _ _ hp hB,
    stateSum_wheelGraph_two, sum_structure_bubble b.basis hB]

/-- Value. The triangle. For a metrized Lie superalgebra with an orthonormal basis of even
vectors whose Killing form `Tr(ad x ∘ ad y)` is `c` times the form, a triangle in place of a
trivalent vertex multiplies the tensor of a diagram by `c / 2`, half the value of the Casimir
element in the adjoint representation. -/
theorem diagramTensor_replaceVertex_triangle_of_orthonormal (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (hp : ∀ i, b.degree i = 0)
    (hB : ∀ i j, B (b.basis i) (b.basis j) = if i = j then 1 else 0) {c : K}
    (hc : ∀ x y : L, LinearMap.trace K L (g.bracket x ∘ₗ g.bracket y) = c * B x y)
    {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (v : Fin n) :
    g.diagramTensor ℚ B b m ((D.replaceVertex v triangle triangle_legsOnVertices).cls ℚ) =
      (c / 2) • g.diagramTensor ℚ B b m (Space.of ℚ n D) := by
  have : CharZero K := algebraRat.charZero K
  funext a
  rw [diagramTensor_cls_eq_stateSum h b hp hB, Pi.smul_apply, diagramTensor_of_isMetrized ℚ h,
    tensorCoeff_eq_stateSum _ _ _ hp hB,
    stateSum_replaceVertex_of_forall _ D v triangle triangle_legsOnVertices (c / 2)
      (stateSum_structure_triangle h (b.part_one_eq_bot_of_forall_degree hp) b.basis hB
        two_ne_zero hc), smul_eq_mul]

/-- Value. The character at the triangle. For a metrized Lie superalgebra with an orthonormal
basis of even vectors and a bracket that is not zero, whose Killing form `Tr(ad x ∘ ad y)` is
`c` times the form, the character sends the class of the triangle, the element `t` of `Λ`, to
`c / 2`: to `1 / 2` when the form is the Killing form itself. -/
theorem vogelCharacter_triangle_of_orthonormal (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (hp : ∀ i, b.degree i = 0)
    (hB : ∀ i j, B (b.basis i) (b.basis j) = if i = j then 1 else 0)
    (hbr : ∃ x y : L, g.bracket x y ≠ 0) {c : K}
    (hc : ∀ x y : L, LinearMap.trace K L (g.bracket x ∘ₗ g.bracket y) = c * B x y)
    (u : Lambda) (hu : Lambda.val u = triangle.cls ℚ) :
    g.vogelCharacter B u = c / 2 := by
  refine vogelCharacter_eq_of_forall (b := b) (fun m n D hD hn => ?_) tripod_connected
    Nat.zero_lt_one (diagramTensor_tripod_ne_zero h hbr b hp hB)
  rw [← Diagram.cls_fin (R := ℚ), Lambda.act_cls u D hD ⟨0, hn⟩, hu, insertAt_cls,
    insertCls_of_legsOnVertices _ _ triangle_legsOnVertices,
    diagramTensor_replaceVertex_triangle_of_orthonormal h b hp hB hc, Diagram.cls_fin]

end Killing

section RotationCharacter

/-- A function of three indices in `Fin 3` that every permutation of the places multiplies by
its sign is a multiple of the alternating tensor. -/
theorem eq_mul_epsilonInt_of_antisymmetric (F : (Fin 3 → Fin 3) → ℚ)
    (hF : ∀ (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → Fin 3),
      F (a ∘ σ) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • F a) (a : Fin 3 → Fin 3) :
    F a = F ![0, 1, 2] * (epsilonInt (a 0) (a 1) (a 2) : ℚ) := by
  by_cases ha : Function.Injective a
  · have hb : Function.Bijective a := (Finite.injective_iff_bijective).mp ha
    have h1 := hF (Equiv.ofBijective a hb) ![0, 1, 2]
    have h2 : (![0, 1, 2] : Fin 3 → Fin 3) ∘ (Equiv.ofBijective a hb) = a := by
      funext i
      have : ∀ j : Fin 3, (![0, 1, 2] : Fin 3 → Fin 3) j = j := by decide
      simp [this]
    have h3 : ∀ σ : Equiv.Perm (Fin 3),
        epsilonInt (σ 0) (σ 1) (σ 2) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by decide
    rw [h2] at h1
    rw [h1, ← Equiv.ofBijective_apply a hb 0, ← Equiv.ofBijective_apply a hb 1,
      ← Equiv.ofBijective_apply a hb 2, h3, zsmul_eq_mul, mul_comm]
  · have h0 : ∃ i j : Fin 3, i ≠ j ∧ a i = a j := by
      by_contra hne
      exact ha fun i j hij => by_contra fun h => hne ⟨i, j, h, hij⟩
    obtain ⟨i, j, hij, haij⟩ := h0
    have h1 := hF (Equiv.swap i j) a
    have h2 : a ∘ (Equiv.swap i j) = a := by
      funext k
      rw [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with hk1 hk2
      · rw [hk1, haij]
      · rw [hk2, haij]
      · rfl
    rw [h2, Equiv.Perm.sign_swap hij] at h1
    have h3 : F a = 0 := by
      have : F a = -F a := by simpa using h1
      linarith
    have h4 : ∀ (a0 a1 a2 : Fin 3), (a0 = a1 ∨ a0 = a2 ∨ a1 = a2) →
        epsilonInt a0 a1 a2 = 0 := by
      decide
    have h5 : a 0 = a 1 ∨ a 0 = a 2 ∨ a 1 = a 2 := by
      fin_cases i <;> fin_cases j <;> simp_all
    rw [h3, h4 _ _ _ h5, Int.cast_zero, mul_zero]

/-- Property. For the rotation algebra with the dot product every element `u` of `Λ` multiplies
the tensors of all connected diagrams with a trivalent vertex by a scalar: minus the coefficient
of the tensor of `u` at `e₀ ⊗ e₁ ⊗ e₂`. The tensor of `u` is antisymmetric, so it is a multiple
of the tensor of the tripod, and inserting `u` at a vertex contracts its tensor with the rest. -/
theorem diagramTensor_rotation_act (u : Lambda) (m n : ℕ) (D : Diagram (Fin n) (Fin m))
    (hD : D.Connected) (hn : 0 < n) :
    rotation.diagramTensor ℚ dotForm rotationBasis m
        (Lambda.act (Fin m) u (Space.of ℚ n D)) =
      (-rotation.diagramTensor ℚ dotForm rotationBasis 3 (Lambda.val u) ![0, 1, 2]) •
        rotation.diagramTensor ℚ dotForm rotationBasis m (Space.of ℚ n D) := by
  have hanti : ∀ (σ : Equiv.Perm (Fin 3)) (d : Fin 3 → Fin 3),
      rotation.diagramTensor ℚ dotForm rotationBasis 3 (Lambda.val u) (d ∘ σ) =
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
          rotation.diagramTensor ℚ dotForm rotationBasis 3 (Lambda.val u) d := by
    intro σ d
    rw [← diagramTensor_relabelLegs_of_orthonormal MetrizedSanity.rotation_isMetrized_dotForm
      rotationBasis rotationBasis_degree dotForm_basisFun, Lambda.relabelLegs_val,
      Units.smul_def, map_zsmul, Pi.smul_apply]
  have htri : Diagram.tripod.cls ℚ ∈ connSubmodule ℚ (Fin 3) :=
    Lambda.val_one ▸ Lambda.val_mem_conn 1
  have hc : rotation.diagramTensor ℚ dotForm rotationBasis 3 (Lambda.val u) =
      (-rotation.diagramTensor ℚ dotForm rotationBasis 3 (Lambda.val u) ![0, 1, 2]) •
        rotation.diagramTensor ℚ dotForm rotationBasis 3 (Diagram.tripod.cls ℚ) := by
    funext d
    rw [eq_mul_epsilonInt_of_antisymmetric _ hanti d, Pi.smul_apply, Diagram.cls_fin,
      diagramTensor_rotation_tripod, smul_eq_mul]
    ring
  have key : ∀ c : ℚ, rotation.diagramTensor ℚ dotForm rotationBasis 3 (Lambda.val u) =
      c • rotation.diagramTensor ℚ dotForm rotationBasis 3 (Diagram.tripod.cls ℚ) →
      rotation.diagramTensor ℚ dotForm rotationBasis m
          (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c • rotation.diagramTensor ℚ dotForm rotationBasis m (Space.of ℚ n D) := by
    intro c hc'
    funext a
    rw [← Diagram.cls_fin (R := ℚ), Lambda.act_cls u D hD ⟨0, hn⟩,
      diagramTensor_insertAt_of_orthonormal MetrizedSanity.rotation_isMetrized_dotForm
        rotationBasis rotationBasis_degree dotForm_basisFun D _ (Lambda.val_mem_conn u) a, hc',
      map_smul, ← diagramTensor_insertAt_of_orthonormal
        MetrizedSanity.rotation_isMetrized_dotForm rotationBasis rotationBasis_degree
        dotForm_basisFun D _ htri a, Diagram.insertAt_tripod, Pi.smul_apply]
  exact key _ hc

/-- Value. The character of the rotation algebra with the dot product is defined on all of `Λ`:
its value at `u` is minus the coefficient of the tensor of `u` at `e₀ ⊗ e₁ ⊗ e₂`, and the vertex
action of `u` multiplies the tensors of all connected diagrams with a trivalent vertex by it. -/
theorem vogelCharacter_rotation (u : Lambda) :
    rotation.vogelCharacter dotForm u =
      -rotation.diagramTensor ℚ dotForm rotationBasis 3 (Lambda.val u) ![0, 1, 2] :=
  vogelCharacter_eq_of_forall (b := rotationBasis) (diagramTensor_rotation_act u)
    tripod_connected Nat.zero_lt_one fun h => by
      have h1 := congrFun h ![0, 1, 2]
      rw [diagramTensor_rotation_tripod_zero_one_two] at h1
      norm_num at h1

/-- Property. The character of the rotation algebra with the dot product is a homomorphism of
rings from `Λ` to the rational numbers: it is additive, multiplicative and sends the unit to
`1`. -/
theorem exists_ringHom_vogelCharacter_rotation :
    ∃ χ : Lambda →+* ℚ, ∀ u, χ u = rotation.vogelCharacter dotForm u := by
  have hne : rotation.diagramTensor ℚ dotForm rotationBasis 3 (Space.of ℚ 1 tripod) ≠ 0 :=
    fun h => by
      have h1 := congrFun h ![0, 1, 2]
      rw [diagramTensor_rotation_tripod_zero_one_two] at h1
      norm_num at h1
  refine ⟨{ toFun := fun u => rotation.vogelCharacter dotForm u
            map_one' := vogelCharacter_rotation_one
            map_mul' := fun u u' => vogelCharacter_mul (b := rotationBasis)
              (diagramTensor_rotation_act u) (diagramTensor_rotation_act u') tripod_connected
              Nat.zero_lt_one hne
            map_zero' := by
              rw [vogelCharacter_rotation, map_zero, map_zero, Pi.zero_apply, neg_zero]
            map_add' := fun u u' => by
              rw [vogelCharacter_rotation, vogelCharacter_rotation, vogelCharacter_rotation,
                map_add, map_add, Pi.add_apply, neg_add] }, fun _ => rfl⟩

end RotationCharacter

section Bubble

open ClosedWeightSystemSanity

/-- The edge of the wheel with two spokes to which a half-edge belongs: the two spokes, named by
their legs, and the two edges of the rim. -/
def bubbleEdge : HalfEdge (Fin 2) (Fin 2) → Fin 4
  | Sum.inl (v, i) => if i = 0 then Fin.castLE (by norm_num) v
      else if (v = 0 ∧ i = 1) ∨ (v = 1 ∧ i = 2) then 2 else 3
  | Sum.inr l => Fin.castLE (by norm_num) l

/-- The tensor of the wheel with two spokes for the rotation algebra with the dot product: minus
twice the identity matrix. -/
theorem tensorCoeff_rotation_wheelGraph_two (a : Fin 2 → Fin 3) :
    rotation.tensorCoeff dotForm rotationBasis (wheelGraph 2) a = if a 0 = a 1 then -2 else 0 := by
  rw [tensorCoeff_rotation]
  have h : (wheelGraph 2).stateSum (fun i j k => -epsilonInt i j k) a =
      if a 0 = a 1 then -2 else 0 := by
    rw [stateSum_eq_sum_comp _ (wheelGraph 2) a bubbleEdge (by decide) (by decide)]
    obtain ⟨a0, a1, rfl⟩ : ∃ a0 a1, a = ![a0, a1] := ⟨a 0, a 1, by
      funext i; fin_cases i <;> rfl⟩
    revert a0 a1
    decide +kernel
  rw [h]
  split_ifs <;> norm_num

section Scaling

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- The state sum with the coefficients of the edges multiplied by `c'` and those of the
trivalent vertices by `c`: a factor `c'` for every edge and a factor `c` for every vertex. -/
theorem superStateSum_mul (p : ι → ZMod 2) (Ω : ι → ι → R) (F : ι → ι → ι → R) (c' c : R)
    {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (a : Fin m → ι) :
    superStateSum p (fun i j => c' * Ω i j) (fun i j k => c * F i j k) D a =
      c' ^ (Finset.univ.filter fun x => rank x < rank (D.pair x)).card * c ^ n *
        superStateSum p Ω F D a := by
  unfold superStateSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : ∏ v : Fin n, c * F (s (v, 0)) (s (v, 1)) (s (v, 2)) =
      c ^ n * ∏ v : Fin n, F (s (v, 0)) (s (v, 1)) (s (v, 2)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : ∀ l : HalfEdge (Fin n) (Fin m) → ι,
      (∏ x : HalfEdge (Fin n) (Fin m), if rank x < rank (D.pair x) then
        c' * Ω (l x) (l (D.pair x)) else 1) =
      c' ^ (Finset.univ.filter fun x => rank x < rank (D.pair x)).card *
        ∏ x : HalfEdge (Fin n) (Fin m), if rank x < rank (D.pair x) then
          Ω (l x) (l (D.pair x)) else 1 := by
    intro l
    rw [← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    split_ifs
    · rfl
    · rw [one_mul]
  unfold edgeWeight
  rw [h1, h2]
  ring

variable [DecidableEq ι] {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]

/-- The tensor of a diagram for a nonzero multiple `c • B` of the form: a factor `c⁻¹` for every
edge and a factor `c` for every trivalent vertex. -/
theorem tensorCoeff_smul (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (b : g.HomogeneousBasis ι) {c : K} (hc : c ≠ 0) {n m : ℕ} (D : Diagram (Fin n) (Fin m))
    (a : Fin m → ι) :
    g.tensorCoeff (c • B) b D a =
      c⁻¹ ^ (Finset.univ.filter fun x => rank x < rank (D.pair x)).card * c ^ n *
        g.tensorCoeff B b D a := by
  have hΩ : (casimirMatrix (c • B) b.basis : ι → ι → K) =
      fun i j => c⁻¹ * casimirMatrix B b.basis i j := by
    rw [ClosedWeightSystemSanity.casimirMatrix_smul _ _ hc]
    rfl
  have hF : (fun i j k => -(c • B) (g.bracket (b.basis i) (b.basis j)) (b.basis k)) =
      fun i j k => c * -B (g.bracket (b.basis i) (b.basis j)) (b.basis k) := by
    funext i j k
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, mul_neg]
  unfold tensorCoeff
  rw [hΩ, hF]
  exact superStateSum_mul b.degree (casimirMatrix B b.basis)
    (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k)) c⁻¹ c D a

end Scaling

/-- The Killing form `Tr(ad x ∘ ad y)` of the rotation algebra is minus twice the dot
product. -/
theorem trace_bracket_rotation (x y : Fin 3 → ℚ) :
    LinearMap.trace ℚ (Fin 3 → ℚ) (rotation.bracket x ∘ₗ rotation.bracket y) =
      ((-2 : ℚ) • dotForm) x y := by
  rw [← trace_rotationAdMatrix_mul, rotationAdMatrix_apply, rotationAdMatrix_apply,
    ← LinearMap.toMatrix'_comp, LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (Fin 3)),
    LinearMap.toMatrix_eq_toMatrix']
  rfl

/-- Value. The bubble. For the rotation algebra with the dot product, the tensor of the wheel
with two spokes, two trivalent vertices joined by two edges, has at `e_i ⊗ e_l` the coefficient
`Tr(ad e_i ∘ ad e_l)`, the value of the Killing form: `-2` if `i = l` and `0` otherwise. -/
theorem diagramTensor_rotation_bubble (a : Fin 2 → Fin 3) :
    rotation.diagramTensor ℚ dotForm rotationBasis 2 (Space.of ℚ 2 (wheelGraph 2)) a =
        LinearMap.trace ℚ (Fin 3 → ℚ) (rotation.bracket (Pi.basisFun ℚ (Fin 3) (a 0)) ∘ₗ
          rotation.bracket (Pi.basisFun ℚ (Fin 3) (a 1))) ∧
      rotation.diagramTensor ℚ dotForm rotationBasis 2 (Space.of ℚ 2 (wheelGraph 2)) a =
        if a 0 = a 1 then -2 else 0 := by
  have h := diagramTensor_of_isMetrized ℚ MetrizedSanity.rotation_isMetrized_dotForm
    rotationBasis (wheelGraph 2)
  rw [h, tensorCoeff_rotation_wheelGraph_two]
  refine ⟨?_, rfl⟩
  rw [trace_bracket_rotation, LinearMap.smul_apply, LinearMap.smul_apply, dotForm_basisFun]
  split_ifs <;> norm_num

/-- Value. The bubble for the Killing form. The Killing form `Tr(ad x ∘ ad y)` of the rotation
algebra is minus twice the dot product, and with it as the form the tensor of the wheel with
two spokes, two trivalent vertices joined by two edges, is the tensor of the strut: a bubble
on an edge does not change the tensor. -/
theorem diagramTensor_rotation_killing_bubble :
    (∀ x y : Fin 3 → ℚ, ((-2 : ℚ) • dotForm) x y =
      LinearMap.trace ℚ (Fin 3 → ℚ) (rotation.bracket x ∘ₗ rotation.bracket y)) ∧
    rotation.diagramTensor ℚ ((-2 : ℚ) • dotForm) rotationBasis 2
        (Space.of ℚ 2 (wheelGraph 2)) =
      rotation.diagramTensor ℚ ((-2 : ℚ) • dotForm) rotationBasis 2
        (Space.of ℚ 0 strutGraph) := by
  have hm := isMetrized_smul MetrizedSanity.rotation_isMetrized_dotForm
    (by norm_num : (-2 : ℚ) ≠ 0)
  refine ⟨fun x y => (trace_bracket_rotation x y).symm, ?_⟩
  · funext a
    rw [diagramTensor_of_isMetrized ℚ hm, diagramTensor_of_isMetrized ℚ hm,
      tensorCoeff_smul _ _ _ (by norm_num), tensorCoeff_smul _ _ _ (by norm_num),
      tensorCoeff_rotation_wheelGraph_two, tensorCoeff_rotation_strutGraph]
    have h1 : (Finset.univ.filter fun x : HalfEdge (Fin 2) (Fin 2) =>
        rank x < rank ((wheelGraph 2).pair x)).card = 4 := by decide
    have h2 : (Finset.univ.filter fun x : HalfEdge (Fin 0) (Fin 2) =>
        rank x < rank (strutGraph.pair x)).card = 1 := by decide
    rw [h1, h2]
    split_ifs <;> norm_num

/-- Value. The strut for a multiple of the form. For the rotation algebra with `c` times the dot
product as the form, `c ≠ 0`, the tensor of the strut is the Casimir tensor
`c⁻¹ (e₀ ⊗ e₀ + e₁ ⊗ e₁ + e₂ ⊗ e₂)`, the inverse of the form: its coefficient at `e_i ⊗ e_l` is
`c⁻¹` if `i = l` and `0` otherwise, while the form takes the value `c` at `(e_i, e_i)`. -/
theorem diagramTensor_rotation_smul_strut (c : ℚ) (hc : c ≠ 0) (D : Diagram (Fin 0) (Fin 2))
    (a : Fin 2 → Fin 3) :
    rotation.diagramTensor ℚ (c • dotForm) rotationBasis 2 (Space.of ℚ 0 D) a =
      if a 0 = a 1 then c⁻¹ else 0 := by
  rw [diagramTensor_of_isMetrized ℚ
      (isMetrized_smul MetrizedSanity.rotation_isMetrized_dotForm hc),
    eq_strutGraph D, tensorCoeff_smul _ _ _ hc, tensorCoeff_rotation_strutGraph]
  have h2 : (Finset.univ.filter fun x : HalfEdge (Fin 0) (Fin 2) =>
      rank x < rank (strutGraph.pair x)).card = 1 := by decide
  rw [h2]
  split_ifs <;> simp

end Bubble

section WeightSystems

open ClosedWeightSystemSanity

variable {K : Type*} [Field K] [Algebra ℚ K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {ε : κ → ZMod 2}
  {ρ : L →ₗ[K] Matrix κ κ K}

/-- Property. The character multiplies the weight systems of the representations. When the
character of `Λ` is defined at `u`, that is, when the vertex action of `u` multiplies the tensors
of all connected diagrams with a trivalent vertex, in the coordinates of a homogeneous basis, by
one and only one scalar, the weight system of every representation takes on `u · t₁` the value
of the character at `u` times its value on the Mercedes-Benz diagram `t₁`; it vanishes there when
the character vanishes at `u`. -/
theorem weightSystem_mercedesAct_eq_vogelCharacter_mul (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (hρ : g.IsRepresentation ε ρ) (u : Lambda)
    (hu : ∃! c : K, ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c • g.diagramTensor ℚ B b m (Space.of ℚ n D)) :
    g.weightSystem ℚ B ε ρ (mercedesAct u) =
      g.vogelCharacter B u * g.weightSystem ℚ B ε ρ (mercedesAct 1) := by
  rw [vogelCharacter_eq_of_unique hu.choose_spec.1 hu.choose_spec.2]
  exact weightSystem_mercedesAct_of_forall h b hρ hu.choose_spec.1

/-- Value. For the rotation algebra in its adjoint representation, the weight system takes on
`u · t₁`, for every element `u` of `Λ`, the value of the character at `u` times `6`, its value on
the Mercedes-Benz diagram `t₁`; so it vanishes on `u · t₁` whenever the character vanishes at
`u`. -/
theorem weightSystem_rotation_mercedesAct (u : Lambda) :
    rotation.weightSystem ℚ dotForm (fun _ => 0) rotationAdMatrix (mercedesAct u) =
      rotation.vogelCharacter dotForm u * 6 := by
  rw [weightSystem_mercedesAct_of_forall MetrizedSanity.rotation_isMetrized_dotForm rotationBasis
    isRepresentation_rotationAdMatrix (diagramTensor_rotation_act u),
    weightSystem_rotation_mercedesAct_one, vogelCharacter_rotation]

/-- Property. The tensors respect the relation STU in every representation. For a metrized Lie
superalgebra over a field, apply the matrices of a representation to the factors of a tensor and
take the supertrace of the product: the tensor of the tripod gives the same as the tensor of two
chords side by side minus the tensor of two crossing chords. -/
theorem diagramTensor_tripod_stu (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hρ : g.IsRepresentation ε ρ) :
    ∑ a : Fin 3 → ι, g.diagramTensor ℚ B b 3 (Space.of ℚ 1 tripod) a *
        Matrix.supertrace ε (ρ (b.basis (a 0)) * ρ (b.basis (a 1)) * ρ (b.basis (a 2))) =
      ∑ i, ∑ j, ∑ s, ∑ t,
        (g.diagramTensor ℚ B b 4 (Space.of ℚ 0
            (chordGraph (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide) (by decide))) ![i, j, s, t] -
          g.diagramTensor ℚ B b 4 (Space.of ℚ 0
            (chordGraph (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide))) ![i, j, s, t]) *
          Matrix.supertrace ε (ρ (b.basis i) * ρ (b.basis j) * ρ (b.basis s) * ρ (b.basis t)) := by
  have h1 : g.weightSystem ℚ B ε ρ (mercedesAct 1) =
      ∑ a : Fin 3 → ι, g.diagramTensor ℚ B b 3 (Space.of ℚ 1 tripod) a *
        Matrix.supertrace ε (ρ (b.basis (a 0)) * ρ (b.basis (a 1)) * ρ (b.basis (a 2))) := by
    rw [mercedesAct_eq_closeOnLoop, weightSystem_closeOnLoop h b hρ (Lambda.val_mem_conn 1),
      closeThree_apply, Lambda.val_one, Diagram.cls_fin]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [List.ofFn_succ, mul_assoc]
  rw [← h1, TangleInsertionSanity.mercedesAct_one,
    TangleSpace.of_iso (TangleInsertionSanity.tripod_iso_mercedesDiagram _),
    TangleSpace.of_tripod_eq_sub, map_sub]
  unfold SmallDiagram.parallelChords SmallDiagram.crossedChords
  rw [weightSystem_chords ℚ h b hρ, weightSystem_chords ℚ h b hρ]
  simp only [diagramTensor_of_isMetrized ℚ h, sub_mul, Finset.sum_sub_distrib]

end WeightSystems

section SuperGluing

variable {K : Type*} [Field K] [Algebra ℚ K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- Gluing, for every metrized Lie superalgebra over a field in every homogeneous basis: each
coefficient of the tensor of a diagram `D` with an element `x` of the connected part of the space
of diagrams with three legs inserted at its first trivalent vertex, which no edge of `D` joins
to itself, is a linear form of the tensor of `x`. -/
theorem exists_linearMap_diagramTensor_insertAt (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) {n m : ℕ} (D : Diagram (Fin (n + 1)) (Fin m))
    (hloop : ∀ i j : Fin 3, D.pair (Sum.inl (0, i)) ≠ Sum.inl (0, j)) (a : Fin m → ι) :
    ∃ Φ : ((Fin 3 → ι) → K) →ₗ[K] K, ∀ x ∈ connSubmodule ℚ (Fin 3),
      g.diagramTensor ℚ B b m (D.insertAt ℚ 0 x) a = Φ (g.diagramTensor ℚ B b 3 x) := by
  refine ⟨g.tensorInsert B b D a, fun x hx => ?_⟩
  have hle : connSubmodule ℚ (Fin 3) ≤ LinearMap.eqLocus
      ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin m → ι => K) a) ∘ₗ
        (g.diagramTensor ℚ B b m) ∘ₗ D.insertAt ℚ 0)
      ((g.tensorInsert B b D a).restrictScalars ℚ ∘ₗ g.diagramTensor ℚ B b 3) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨nE, E, hE, rfl⟩
    have := Lambda.nonempty_of_connected_three hE
    show g.diagramTensor ℚ B b m (D.insertAt ℚ 0 (Space.of ℚ nE E)) a =
      g.tensorInsert B b D a (g.diagramTensor ℚ B b 3 (Space.of ℚ nE E))
    rw [Diagram.insertAt_of, Diagram.insertCls_of_legsOnVertices D 0 hE.legsOnVertices,
      Diagram.cls_eq_of _ (insertEquiv nE n), diagramTensor_of_isMetrized ℚ h,
      diagramTensor_of_isMetrized ℚ h,
      tensorCoeff_replaceVertex h b (h.isUnit_det_toMatrix b.basis) D hloop E hE.legsOnVertices a]
  exact hle hx

/-- Property. For every metrized Lie superalgebra over a field: if the tensor of an element `u`
of `Λ` is `c` times the tensor of the tripod, in the coordinates of a homogeneous basis, then
the vertex action of `u` multiplies the tensors of all connected diagrams with a trivalent
vertex by `c`. -/
theorem diagramTensor_act_eq_smul_of_tripod (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    {u : Lambda} {c : K}
    (hu : g.diagramTensor ℚ B b 3 (Lambda.val u) =
      c • g.diagramTensor ℚ B b 3 (Diagram.tripod.cls ℚ))
    (m n : ℕ) (D : Diagram (Fin n) (Fin m)) (hD : D.Connected) (hn : 0 < n) :
    g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
      c • g.diagramTensor ℚ B b m (Space.of ℚ n D) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  by_cases hloop : ∀ i j : Fin 3, D.pair (Sum.inl (0, i)) ≠ Sum.inl (0, j)
  · funext a
    obtain ⟨Φ, hΦ⟩ := exists_linearMap_diagramTensor_insertAt h b D hloop a
    have htri : Diagram.tripod.cls ℚ ∈ connSubmodule ℚ (Fin 3) :=
      Lambda.val_one ▸ Lambda.val_mem_conn 1
    rw [← Diagram.cls_fin (R := ℚ), Lambda.act_cls u D hD 0, hΦ _ (Lambda.val_mem_conn u), hu,
      map_smul, ← hΦ _ htri, Diagram.insertAt_tripod, Pi.smul_apply]
  · simp only [not_forall, not_not] at hloop
    obtain ⟨i, j, hij⟩ := hloop
    have h0 : Space.of ℚ (k + 1) D = 0 := by
      rw [← Diagram.cls_fin (R := ℚ)]
      exact Diagram.cls_eq_zero_of_loop D hij
    rw [h0, map_zero, map_zero, smul_zero]

/-- The tensor of the tripod of a metrized Lie superalgebra over a field whose bracket is not
zero is not zero, in every homogeneous basis. -/
theorem diagramTensor_tripod_ne_zero_of_isMetrized (h : g.IsMetrized B)
    (hbr : ∃ x y : L, g.bracket x y ≠ 0) (b : g.HomogeneousBasis ι) :
    g.diagramTensor ℚ B b 3 (Space.of ℚ 1 tripod) ≠ 0 := by
  obtain ⟨i, j, k, hijk⟩ := h.exists_structure_ne_zero hbr b.basis
  rw [diagramTensor_of_isMetrized ℚ h]
  exact tensorCoeff_tripod_ne_zero h b (h.isUnit_det_toMatrix b.basis) hijk

/-- Property. The character is read off from the tensor with three factors, for every metrized
Lie superalgebra over a field whose bracket is not zero: if the tensor of an element `u` of `Λ`
is `c` times the tensor of the tripod, in the coordinates of one homogeneous basis, then the
value of the character at `u` is `c`. -/
theorem vogelCharacter_eq_of_tripod (h : g.IsMetrized B) (hbr : ∃ x y : L, g.bracket x y ≠ 0)
    (b : g.HomogeneousBasis ι) {u : Lambda} {c : K}
    (hu : g.diagramTensor ℚ B b 3 (Lambda.val u) =
      c • g.diagramTensor ℚ B b 3 (Diagram.tripod.cls ℚ)) :
    g.vogelCharacter B u = c :=
  vogelCharacter_eq_of_forall (b := b) (diagramTensor_act_eq_smul_of_tripod h b hu)
    tripod_connected Nat.zero_lt_one (diagramTensor_tripod_ne_zero_of_isMetrized h hbr b)

/-- Value. The character of every metrized Lie superalgebra over a field with a finite
homogeneous basis, whose bracket is not zero, sends the unit of `Λ` to `1`. -/
theorem vogelCharacter_one_of_isMetrized (h : g.IsMetrized B)
    (hbr : ∃ x y : L, g.bracket x y ≠ 0) (b : g.HomogeneousBasis ι) :
    g.vogelCharacter B 1 = 1 :=
  vogelCharacter_one (b := b) tripod_connected Nat.zero_lt_one
    (diagramTensor_tripod_ne_zero_of_isMetrized h hbr b)

/-- Property. The tensor is even: for every metrized Lie superalgebra over a field, the tensor of
an element of the space of diagrams has no coefficient at basis vectors of a homogeneous basis
whose degrees do not add up to zero. -/
theorem diagramTensor_eq_zero_of_odd (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) {m : ℕ}
    (x : Space ℚ (Fin m)) (a : Fin m → ι) (ha : ∑ l, b.degree (a l) ≠ 0) :
    g.diagramTensor ℚ B b m x a = 0 := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n D =>
    rw [diagramTensor_of_isMetrized ℚ h]
    exact tensorCoeff_eq_zero_of_odd h b (h.isUnit_det_toMatrix b.basis) D a ha
  | hadd x y hx hy => rw [map_add, Pi.add_apply, hx, hy, add_zero]
  | hsmul c x hx => rw [map_smul, Pi.smul_apply, hx, Algebra.smul_def, mul_zero]

/-- Property. The symmetric group acts on the tensors as on the tensor powers of a super vector
space: for every metrized Lie superalgebra over a field, exchanging two neighbouring legs of an
element of the space of diagrams exchanges the two factors of its tensor, with the sign `-1`
when the two basis vectors are odd. -/
theorem diagramTensor_relabelLegs_swap (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) {m : ℕ}
    {i j : Fin m} (hij : (j : ℕ) = i + 1) (x : Space ℚ (Fin m)) (a : Fin m → ι) :
    g.diagramTensor ℚ B b m (Space.relabelLegs ℚ (Equiv.swap i j) x) a =
      (if b.degree (a i) = 1 ∧ b.degree (a j) = 1 then -1 else 1) *
        g.diagramTensor ℚ B b m x (a ∘ Equiv.swap i j) := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n D =>
    rw [Space.relabelLegs_of, diagramTensor_of_isMetrized ℚ h, diagramTensor_of_isMetrized ℚ h]
    exact tensorCoeff_relabelLegs_swap h b (h.isUnit_det_toMatrix b.basis) D hij a
  | hadd x y hx hy =>
    rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy, mul_add]
  | hsmul c x hx =>
    rw [map_smul, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, hx, mul_smul_comm]

end SuperGluing

section SuperTriangle

open ClosedWeightSystemSanity LieSuperalgebraB.Sanity

variable {K : Type*} [Field K] [Algebra ℚ K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- Value. The triangle and the Killing form of a Lie superalgebra. For every metrized Lie
superalgebra over a field whose Killing form, the supertrace of `ad x ∘ ad y`, is `c` times the
form, the tensor of the triangle is `c / 2` times the tensor of the tripod, in every homogeneous
basis. -/
theorem diagramTensor_triangle_of_isMetrized (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    {c : K} (hc : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = c * B x y) :
    g.diagramTensor ℚ B b 3 (triangle.cls ℚ) =
      (c / 2) • g.diagramTensor ℚ B b 3 (tripod.cls ℚ) := by
  have : CharZero K := algebraRat.charZero K
  have hG := h.isUnit_det_toMatrix b.basis
  have hanti : ∀ a : Fin 3 → ι, g.tensorCoeff B b triangle (a ∘ Equiv.swap 0 1) =
      -(ksgn K (b.degree (a 0)) (b.degree (a 1)) * g.tensorCoeff B b triangle a) := by
    intro a
    have h1 := diagramTensor_relabelLegs_swap h b (i := (0 : Fin 3)) (j := 1) rfl
      (triangle.cls ℚ) a
    rw [relabelLegs_swap_triangle_cls ℚ (by decide), map_neg, Pi.neg_apply, Diagram.cls_fin,
      diagramTensor_of_isMetrized ℚ h] at h1
    have hk := ksgn_mul_self (R := K) (b.degree (a 0)) (b.degree (a 1))
    unfold ksgn at hk ⊢
    linear_combination
      (-(if b.degree (a 0) = 1 ∧ b.degree (a 1) = 1 then (-1 : K) else 1)) * h1 -
        g.tensorCoeff B b triangle (a ∘ Equiv.swap 0 1) * hk
  funext a
  have h2 := two_mul_tensorCoeff_triangle h b hG hc hanti a
  rw [Diagram.cls_fin, Diagram.cls_fin, diagramTensor_of_isMetrized ℚ h, Pi.smul_apply,
    diagramTensor_of_isMetrized ℚ h, smul_eq_mul]
  field_simp
  linear_combination h2

/-- Value. The character at the triangle for the Lie superalgebras. For every metrized Lie
superalgebra over a field with a finite homogeneous basis and a bracket that is not zero, whose
Killing form, the supertrace of `ad x ∘ ad y`, is `c` times the form, the character sends the
class of the triangle, the element `t` of `Λ`, to `c / 2`: to `0` when the Killing form
vanishes. -/
theorem vogelCharacter_triangle_of_isMetrized (h : g.IsMetrized B)
    (hbr : ∃ x y : L, g.bracket x y ≠ 0) (b : g.HomogeneousBasis ι) {c : K}
    (hc : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = c * B x y)
    (u : Lambda) (hu : Lambda.val u = triangle.cls ℚ) :
    g.vogelCharacter B u = c / 2 :=
  vogelCharacter_eq_of_tripod h hbr b
    (by rw [hu]; exact diagramTensor_triangle_of_isMetrized h b hc)

/-- The Killing form of `osp(1|2)`, the supertrace of `ad x ∘ ad y`, is `3` times its invariant
form. -/
theorem osp12_supertrace_bracket (x y : Fin 5 → ℚ) :
    osp12.supertrace (osp12.bracket x ∘ₗ osp12.bracket y) = 3 * osp12Form x y := by
  rw [supertrace_eq_sum_repr osp12Basis, osp12Form_apply, Fin.sum_univ_five]
  simp only [osp12Basis_basis, osp12Basis_degree, Pi.basisFun_repr, Pi.basisFun_apply,
    LinearMap.comp_apply, osp12_bracket_apply]
  simp [ksgn]
  ring

/-- Value. The character of `osp(1|2)` with its invariant form, for which `(h, h) = 2`, sends
the class of the triangle, the element `t` of `Λ`, to `3 / 2`: half the ratio `3` of the Killing
form to the form. -/
theorem vogelCharacter_osp12_triangle (u : Lambda) (hu : Lambda.val u = triangle.cls ℚ) :
    osp12.vogelCharacter osp12Form u = 3 / 2 :=
  vogelCharacter_triangle_of_isMetrized osp12_isMetrized_osp12Form
    ⟨![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], by
      rw [osp12_bracket_apply]
      intro h0
      have h1 := congrFun h0 1
      simp at h1⟩ osp12Basis osp12_supertrace_bracket u hu

end SuperTriangle

section Simple

open ClosedWeightSystemSanity

variable {K : Type*} [Field K] [Algebra ℚ K] [IsAlgClosed K] {L : Type*} [AddCommGroup L]
  [Module K L] [FiniteDimensional K L] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

omit [FiniteDimensional K L] in
/-- For a simple metrized Lie superalgebra of finite dimension over an algebraically closed
field, the tensor of every element of `Λ` is a multiple of the tensor of the tripod, in the
coordinates of every homogeneous basis. The tensor of the element is even and antisymmetric in
the graded sense, and it can be moved across the bracket, because the element may be inserted at
either vertex of the tree with four legs; such tensors are the multiples of one tensor by Schur's
lemma. -/
theorem exists_diagramTensor_val_eq_smul_tripod_of_isSimple (h : g.IsMetrized B)
    (hs : g.IsSimple) (b : g.HomogeneousBasis ι) (u : Lambda) :
    ∃ c : K, g.diagramTensor ℚ B b 3 (Lambda.val u) =
      c • g.diagramTensor ℚ B b 3 (Diagram.tripod.cls ℚ) := by
  obtain ⟨S₀, hS⟩ := exists_forall_eq_smul_of_isSimple h hs b
  have hG := h.isUnit_det_toMatrix b.basis
  have hzero : ∀ (x : Space ℚ (Fin 3)), x ∈ connSubmodule ℚ (Fin 3) → ∀ a : Fin 4 → ι,
      g.diagramTensor ℚ B b 4 (treeGraph.insertAt ℚ 0 x) a =
        ksgn K (b.degree (a 2)) (b.degree (a 3)) *
          ∑ e, g.diagramTensor ℚ B b 3 x ![a 0, a 1, e] *
            -B (g.bracket (b.basis e) (dualVec B b.basis (a 2))) (dualVec B b.basis (a 3)) := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => ∀ a : Fin 4 → ι,
      g.diagramTensor ℚ B b 4 (treeGraph.insertAt ℚ 0 x) a =
        ksgn K (b.degree (a 2)) (b.degree (a 3)) *
          ∑ e, g.diagramTensor ℚ B b 3 x ![a 0, a 1, e] *
            -B (g.bracket (b.basis e) (dualVec B b.basis (a 2))) (dualVec B b.basis (a 3)))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨nE, E, hE, rfl⟩ a
      have := Lambda.nonempty_of_connected_three hE
      rw [Diagram.insertAt_of, Diagram.insertCls_of_legsOnVertices _ 0 hE.legsOnVertices,
        Diagram.cls_eq_of _ (insertEquiv nE 1), diagramTensor_of_isMetrized ℚ h,
        diagramTensor_of_isMetrized ℚ h,
        tensorCoeff_replaceVertex_treeGraph h b hG E hE.legsOnVertices a]
    · intro a
      simp
    · intro x y _ _ hx hy a
      simp only [map_add, Pi.add_apply, hx a, hy a, add_mul, Finset.sum_add_distrib, mul_add]
    · intro r x _ hx a
      simp only [map_smul, Pi.smul_apply, hx a, Algebra.smul_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring
  have hone : ∀ (x : Space ℚ (Fin 3)), x ∈ connSubmodule ℚ (Fin 3) → ∀ a : Fin 4 → ι,
      g.diagramTensor ℚ B b 4 (treeGraph.insertAt ℚ 1 x) a =
        -ksgn K (b.degree (a 0) + 1) (b.degree (a 1) + 1) *
          ∑ e, g.diagramTensor ℚ B b 3 x ![e, a 2, a 3] *
            -B (g.bracket (dualVec B b.basis (a 0)) (dualVec B b.basis (a 1))) (b.basis e) := by
    intro x hx
    have e1 : treeGraph.insertAt ℚ 1 =
        (treeGraph.relabel (Equiv.swap 0 1)).insertAt ℚ 0 :=
      (Diagram.insertAt_relabel (R := ℚ) treeGraph (Equiv.swap 0 1) 1).symm
    rw [e1]
    refine Submodule.span_induction (p := fun x _ => ∀ a : Fin 4 → ι,
      g.diagramTensor ℚ B b 4 ((treeGraph.relabel (Equiv.swap 0 1)).insertAt ℚ 0 x) a =
        -ksgn K (b.degree (a 0) + 1) (b.degree (a 1) + 1) *
          ∑ e, g.diagramTensor ℚ B b 3 x ![e, a 2, a 3] *
            -B (g.bracket (dualVec B b.basis (a 0)) (dualVec B b.basis (a 1))) (b.basis e))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨nE, E, hE, rfl⟩ a
      have := Lambda.nonempty_of_connected_three hE
      rw [Diagram.insertAt_of, Diagram.insertCls_of_legsOnVertices _ 0 hE.legsOnVertices,
        Diagram.cls_eq_of _ (insertEquiv nE 1), diagramTensor_of_isMetrized ℚ h,
        diagramTensor_of_isMetrized ℚ h,
        tensorCoeff_replaceVertex_treeGraph_swap h b hG E hE.legsOnVertices a]
    · intro a
      simp
    · intro x y _ _ hx hy a
      simp only [map_add, Pi.add_apply, hx a, hy a, add_mul, Finset.sum_add_distrib, mul_add]
    · intro r x _ hx a
      simp only [map_smul, Pi.smul_apply, hx a, Algebra.smul_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring
  have key : ∀ v : Lambda, ∃ c : K, g.diagramTensor ℚ B b 3 (Lambda.val v) = c • S₀ := by
    intro v
    refine hS _ (fun a ha => diagramTensor_eq_zero_of_odd h b _ a ha) ?_ ?_ ?_
    · intro a
      have h1 := diagramTensor_relabelLegs_swap h b (i := (0 : Fin 3)) (j := 1) rfl
        (Lambda.val v) a
      rw [Lambda.relabelLegs_val, Equiv.Perm.sign_swap (by decide), Units.smul_def, map_zsmul,
        Pi.smul_apply] at h1
      have hk := ksgn_mul_self (R := K) (b.degree (a 0)) (b.degree (a 1))
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at h1
      unfold ksgn at hk ⊢
      linear_combination
        (-(if b.degree (a 0) = 1 ∧ b.degree (a 1) = 1 then (-1 : K) else 1)) * h1 -
          g.diagramTensor ℚ B b 3 (Lambda.val v) (a ∘ Equiv.swap 0 1) * hk
    · intro a
      have h1 := diagramTensor_relabelLegs_swap h b (i := (1 : Fin 3)) (j := 2) rfl
        (Lambda.val v) a
      rw [Lambda.relabelLegs_val, Equiv.Perm.sign_swap (by decide), Units.smul_def, map_zsmul,
        Pi.smul_apply] at h1
      have hk := ksgn_mul_self (R := K) (b.degree (a 1)) (b.degree (a 2))
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at h1
      unfold ksgn at hk ⊢
      linear_combination
        (-(if b.degree (a 1) = 1 ∧ b.degree (a 2) = 1 then (-1 : K) else 1)) * h1 -
          g.diagramTensor ℚ B b 3 (Lambda.val v) (a ∘ Equiv.swap 1 2) * hk
    · intro a
      rw [← hzero _ (Lambda.val_mem_conn v) a, ← hone _ (Lambda.val_mem_conn v) a,
        ← Lambda.act_cls v treeGraph treeGraph_connected 0,
        ← Lambda.act_cls v treeGraph treeGraph_connected 1]
  obtain ⟨c, hc⟩ := key u
  obtain ⟨c₀, hc₀⟩ := key 1
  rw [Lambda.val_one] at hc₀
  have hne : c₀ ≠ 0 := by
    rintro rfl
    rw [zero_smul, Diagram.cls_fin] at hc₀
    exact diagramTensor_tripod_ne_zero_of_isMetrized h hs.1 b hc₀
  refine ⟨c / c₀, ?_⟩
  rw [hc, hc₀, smul_smul, div_mul_cancel₀ c hne]

omit [FiniteDimensional K L] in
/-- For a simple metrized Lie superalgebra of finite dimension over an algebraically closed
field, every element of `Λ` multiplies the tensors of all connected diagrams with a trivalent
vertex by a scalar, in the coordinates of every homogeneous basis: the tensor of the element is a
multiple of the tensor of the tripod, and inserting the element at a vertex contracts its tensor
with the rest. -/
theorem exists_diagramTensor_act_eq_smul_of_isSimple (h : g.IsMetrized B) (hs : g.IsSimple)
    (b : g.HomogeneousBasis ι) (u : Lambda) :
    ∃ c : K, ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c • g.diagramTensor ℚ B b m (Space.of ℚ n D) := by
  obtain ⟨c, hc⟩ := exists_diagramTensor_val_eq_smul_tripod_of_isSimple h hs b u
  exact ⟨c, diagramTensor_act_eq_smul_of_tripod h b hc⟩

omit [FiniteDimensional K L] in
/-- Property. The character is defined on all of `Λ` for the simple Lie superalgebras: for a
simple metrized Lie superalgebra of finite dimension over an algebraically closed field, the
vertex action of every element `u` of `Λ` multiplies the tensors of all connected diagrams with
a trivalent vertex, in the coordinates of every homogeneous basis, by the value of the character
at `u`. The default value does not occur. -/
theorem diagramTensor_act_eq_vogelCharacter_smul_of_isSimple (h : g.IsMetrized B)
    (hs : g.IsSimple) (b : g.HomogeneousBasis ι) (u : Lambda) (m n : ℕ)
    (D : Diagram (Fin n) (Fin m)) (hD : D.Connected) (hn : 0 < n) :
    g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
      g.vogelCharacter B u • g.diagramTensor ℚ B b m (Space.of ℚ n D) := by
  obtain ⟨c, hc⟩ := exists_diagramTensor_act_eq_smul_of_isSimple h hs b u
  rw [vogelCharacter_eq_of_forall (b := b) hc tripod_connected Nat.zero_lt_one
    (diagramTensor_tripod_ne_zero_of_isMetrized h hs.1 b)]
  exact hc m n D hD hn

/-- Property. For a simple metrized Lie superalgebra of finite dimension over an algebraically
closed field, the character is a homomorphism of rings from `Λ` to the field: it is additive,
multiplicative and sends the unit to `1`. -/
theorem exists_ringHom_vogelCharacter_of_isSimple (h : g.IsMetrized B) (hs : g.IsSimple) :
    ∃ χ : Lambda →+* K, ∀ u, χ u = g.vogelCharacter B u := by
  obtain ⟨d, ⟨w⟩⟩ := exists_homogeneousBasis g
  have hne := diagramTensor_tripod_ne_zero_of_isMetrized h hs.1 w
  have hc := diagramTensor_act_eq_vogelCharacter_smul_of_isSimple h hs w
  refine ⟨{ toFun := fun u => g.vogelCharacter B u
            map_one' := vogelCharacter_one (b := w) tripod_connected Nat.zero_lt_one hne
            map_mul' := fun u u' => vogelCharacter_mul (b := w) (hc u) (hc u') tripod_connected
              Nat.zero_lt_one hne
            map_zero' := vogelCharacter_eq_of_forall (b := w) (fun m n D _ _ => by
              rw [map_zero, LinearMap.zero_apply, map_zero, zero_smul]) tripod_connected
              Nat.zero_lt_one hne
            map_add' := fun u u' => by
              have h1 := vogelCharacter_smul_add (b := w) 1 (hc u) (hc u') tripod_connected
                Nat.zero_lt_one hne
              rwa [one_smul, map_one, one_mul] at h1 }, fun _ => rfl⟩

/-- Property. For a simple metrized Lie superalgebra of finite dimension over an algebraically
closed field, the character multiplies the weight systems: the weight system of every
representation takes on `u · t₁` the value of the character at `u` times its value on the
Mercedes-Benz diagram `t₁`. -/
theorem weightSystem_mercedesAct_of_isSimple {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ε : κ → ZMod 2} {ρ : L →ₗ[K] Matrix κ κ K} (h : g.IsMetrized B) (hs : g.IsSimple)
    (hρ : g.IsRepresentation ε ρ) (u : Lambda) :
    g.weightSystem ℚ B ε ρ (mercedesAct u) =
      g.vogelCharacter B u * g.weightSystem ℚ B ε ρ (mercedesAct 1) := by
  obtain ⟨d, ⟨w⟩⟩ := exists_homogeneousBasis g
  exact weightSystem_mercedesAct_of_forall h w hρ
    (diagramTensor_act_eq_vogelCharacter_smul_of_isSimple h hs w u)

/-- Value. The character at the triangle for the simple Lie algebras. For a simple metrized Lie
superalgebra with zero odd part, of finite dimension over an algebraically closed field, whose
Killing form `Tr(ad x ∘ ad y)` is `c` times the form, the character sends the class of the
triangle, the element `t` of `Λ`, to `c / 2`: to `1 / 2` when the form is the Killing form. -/
theorem vogelCharacter_triangle_of_isSimple (h : g.IsMetrized B) (hs : g.IsSimple)
    (hodd : g.part 1 = ⊥) {c : K}
    (hc : ∀ x y : L, LinearMap.trace K L (g.bracket x ∘ₗ g.bracket y) = c * B x y)
    (u : Lambda) (hu : Lambda.val u = triangle.cls ℚ) :
    g.vogelCharacter B u = c / 2 := by
  obtain ⟨d, w, hp, hB⟩ := h.exists_orthonormal_homogeneousBasis hodd
  exact vogelCharacter_triangle_of_orthonormal h w hp hB hs.1 hc u hu

end Simple

end LieSuperalgebraB.DiagramTensorSanity
