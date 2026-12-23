import Canon.LieSuper.ClosedWeightSystem
import Canon.LieSuper.DiagramTensor
import Canon.LieSuper.Basic.Sanity
import Canon.LieSuper.TensorCoeff.Sanity
import Canon.Jacobi.TangleInsertion.Sanity
import Canon.Lemmas.LieSuper.SuperMatrix
import Canon.Lemmas.LieSuper.ClosedDescent
import Canon.Lemmas.LieSuper.BasisChange
import Canon.Lemmas.LieSuper.RotationEnveloping
import Canon.Lemmas.LieSuper.RationalScalars
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic.NoncommRing
import Canon.Lemmas.Jacobi.TwoChords
import Canon.Jacobi.WheelDiagram.Sanity
import Canon.Jacobi.Product

/-!
# Tests of the representations of a Lie superalgebra by matrices

The identity of `gl(1|1)` is a representation on the super vector space of dimension `1 + 1`; it
is not one on the purely even space of dimension `2`, and the transposition is not one. A
representation sends the bracket of two even elements to the commutator and the bracket of two
odd elements to the anticommutator, and the supertrace vanishes on the image of a bracket. For a
Lie algebra, read as a Lie superalgebra with zero odd part, and a space all of whose basis vectors
are even, the representations are the linear maps that send the bracket to the commutator. On
the odd line with zero bracket, an odd matrix gives a representation when its square is zero, and
the odd matrix exchanging the two basis vectors does not.

# Tests of the weight system of a metrized Lie superalgebra with a representation

The homomorphism of algebras `U(ρ)` of a representation `ρ` restricts to `ρ` on `g`, and it is
the only homomorphism of algebras on `U(g)` that does. The weight system of `ρ` is the composition
of the universal weight system with values in `U(g)`, of `U(ρ)` and of the supertrace; on a space
all of whose basis vectors are even its value on a closed diagram is the trace of the image under
`U(ρ)` of the value of the universal weight system, as for a representation of a Lie algebra. In
coordinates, its value on a closed diagram is the sum over the labellings of the legs of the
coefficient of the tensor times the supertrace of the product of the matrices along the Wilson
loop, in every homogeneous basis and for every numbering of the trivalent vertices, and the
weight system is the only linear form on the closed diagrams with these values; the sums do not
depend on the basis. It is the zero map for a linear map that is not a representation, for a Lie
superalgebra of infinite dimension, and for a form that does not metrize the Lie superalgebra. On
the circle without chords the value is the superdimension of the representation, on the circle
with one chord the supertrace of the Casimir element. For the rotation algebra with the dot
product in its adjoint representation it is the weight system of the cross product, computed by
a state sum with the trace of a product of matrices along the loop: its values are `3` on the
circle, `-6` on the chord, `6` on the tripod, `12` on the wheel with two spokes, and `6` and `-6`
on the Mercedes-Benz diagram acted on by the unit and by the triangle of `Λ`. For the zero
representation on the odd line the value on the circle is `-1`. Changing the degrees of all the
basis vectors of the space of a representation changes the sign of the weight system. For
`osp(1|2)` with its invariant form, in the defining representation on two even and one odd basis
vectors, the values on the circle and on the chord are `1`: the Casimir element acts as the
identity and the superdimension is `1`. On two crossing chords the weight system is the sum of
the products of the Casimir coefficients of the chords and of the supertraces of the products of
four matrices, with the sign `-1` when the two vectors that are exchanged are odd; for `osp(1|2)`
the values are `1` on two chords side by side, `-1 / 2` on two crossing chords and `3 / 2` on the
tripod. For the rotation algebra with its trace form, the antisymmetric matrices of size `3` with
the form `Tr(xy)`, the values are `3` on the chord and `3 / 2` on two crossing chords. Twice the
adjoint representation of the rotation algebra is not a representation, and its weight system is
the zero map. For `gl(1|1)` with
the form `sTr(xy)` in its defining representation the weight system vanishes on the circle, on
the chord and on the two diagrams with two chords: the superdimension is zero and the Casimir
element acts as zero. For `gl_N` with the form `Tr(xy)` in its standard representation the value
on a chord diagram is `N` to the number of the curves obtained by doubling the chords: `N` on the
circle, `N ^ 2` on the chord, `N` on two crossing chords and `N ^ 3` on two chords side by side;
on the tripod it is `N ^ 3 - N`. The weight system is not multiplicative: for `gl_2` the value
`8` on two chords side by side is not the square of the value `4` on one chord. For `sl_2` with
the form `Tr(xy)` in its standard representation the Casimir element acts as `3 / 2`, and the
values are `2` on the circle, `3` on the chord, `9 / 2` on two chords side by side and `-3 / 2`
on two crossing chords. The vertex action of `Λ` multiplies the weight systems by the
same scalar as the tensors: when the vertex action of `u` multiplies the tensors of all connected
diagrams with a trivalent vertex by a scalar, the weight system of every representation takes on
`u · t₁` that scalar times its value on the Mercedes-Benz diagram `t₁`.
-/

namespace LieSuperalgebraB

namespace ClosedWeightSystemSanity

open Matrix LieSuperalgebraB.Sanity

section Representation

/-- The defining representation of `gl(1|1)`: the identity map is a representation on the super
vector space with one even and one odd basis vector. -/
theorem isRepresentation_id_gl11 :
    gl11.IsRepresentation ![0, 1] (LinearMap.id : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] _) :=
  ⟨fun _ _ hx => hx, fun _ _ _ _ hx hy => gl11_bracket_of_mem hx hy⟩

/-- The identity map of `gl(1|1)` is not a representation on the purely even space of dimension
`2`: the odd matrix `Q₊` would have to act by an odd matrix, and there only zero is odd. -/
theorem not_isRepresentation_id_gl11_even :
    ¬ gl11.IsRepresentation ![0, 0] (LinearMap.id : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] _) := by
  intro h
  have h1 := h.1 1 Qp Qp_mem_odd 1 0 (by decide)
  simp [Qp] at h1

/-- The transposition is not a representation of `gl(1|1)`: it sends `[G, Q₊] = Q₊` to `Q₋`,
while the bracket of the transposed matrices is `-Q₋`. -/
theorem not_isRepresentation_transpose_gl11 :
    ¬ gl11.IsRepresentation ![0, 1]
      (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℚ ℚ).toLinearMap := by
  intro h
  have h1 := h.2 0 1 G Qp G_mem_even Qp_mem_odd
  rw [gl11_bracket_G_Qp] at h1
  have h2 := congrFun (congrFun h1 0) 1
  simp [G, Qp, Matrix.mul_apply, Fin.sum_univ_two] at h2
  norm_num at h2

variable {R : Type} [CommRing R] {L : Type} [AddCommGroup L] [Module R L]
  {κ : Type} [Fintype κ]

/-- The zero map is a representation on every super vector space. -/
theorem isRepresentation_zero (g : LieSuperalgebraB R L) (ε : κ → ZMod 2) :
    g.IsRepresentation ε (0 : L →ₗ[R] Matrix κ κ R) :=
  ⟨fun _ _ _ => Submodule.zero_mem _, fun _ _ _ _ _ _ => by simp⟩

/-- A representation sends the bracket of two even elements to the commutator of their
images: on the even part it is a representation of a Lie algebra. -/
theorem map_bracket_even (g : LieSuperalgebraB R L) (ε : κ → ZMod 2) (ρ : L →ₗ[R] Matrix κ κ R)
    (h : g.IsRepresentation ε ρ) (x y : L) (hx : x ∈ g.part 0) (hy : y ∈ g.part 0) :
    ρ (g.bracket x y) = ρ x * ρ y - ρ y * ρ x := by
  rw [h.2 0 0 x y hx hy]
  simp

/-- A representation sends the bracket of two odd elements to the anticommutator of their
images. -/
theorem map_bracket_odd (g : LieSuperalgebraB R L) (ε : κ → ZMod 2) (ρ : L →ₗ[R] Matrix κ κ R)
    (h : g.IsRepresentation ε ρ) (x y : L) (hx : x ∈ g.part 1) (hy : y ∈ g.part 1) :
    ρ (g.bracket x y) = ρ x * ρ y + ρ y * ρ x := by
  rw [h.2 1 1 x y hx hy]
  simp [ZMod.val_one]

/-- The supertrace vanishes on the image of a bracket of homogeneous elements. -/
theorem supertrace_map_bracket (g : LieSuperalgebraB R L) (ε : κ → ZMod 2)
    (ρ : L →ₗ[R] Matrix κ κ R) (h : g.IsRepresentation ε ρ) (i j : ZMod 2) (x y : L)
    (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    supertrace ε (ρ (g.bracket x y)) = 0 := by
  rw [h.2 i j x y hx hy, map_sub, map_smul,
    supertrace_mul_comm ε (h.1 i x hx) (h.1 j y hy), smul_eq_mul, sub_self]

/-- Property. For a Lie algebra, read as a Lie superalgebra with zero odd part, and a space all
of whose basis vectors are even, the representations are those of the Lie algebra: a linear map
to the matrices is a representation exactly when it sends the bracket to the commutator. -/
theorem isRepresentation_ofBracket_iff (b : L →ₗ[R] L →ₗ[R] L) (hskew : ∀ x y, b x y = -b y x)
    (hjac : ∀ x y z, b x (b y z) + b z (b x y) + b y (b z x) = 0) (ρ : L →ₗ[R] Matrix κ κ R) :
    (Witness.ofBracket b hskew hjac).IsRepresentation (fun _ => 0) ρ ↔
      ∀ x y : L, ρ (b x y) = ρ x * ρ y - ρ y * ρ x := by
  refine ⟨fun h x y => map_bracket_even _ _ ρ h x y (Witness.mem_evenPart_zero x)
    (Witness.mem_evenPart_zero y), fun h => ⟨fun i x hx => ?_, fun i j x y hx hy => ?_⟩⟩
  · rcases Witness.zmod_two_cases i with rfl | rfl
    · exact fun a c hac => absurd (add_zero 0) hac
    · rw [Witness.eq_zero_of_mem_evenPart_one hx, map_zero]
      exact Submodule.zero_mem _
  · rcases Witness.zmod_two_cases i with rfl | rfl
    · rcases Witness.zmod_two_cases j with rfl | rfl
      · rw [ZMod.val_zero, zero_mul, pow_zero, one_smul]
        exact h x y
      · rw [Witness.eq_zero_of_mem_evenPart_one hy]
        simp
    · rw [Witness.eq_zero_of_mem_evenPart_one hx]
      simp

/-- There is a Lie superalgebra on the line that is purely odd and has zero bracket: the odd
line. -/
theorem exists_oddLine :
    ∃ g : LieSuperalgebraB ℚ ℚ, g.part 0 = ⊥ ∧ g.part 1 = ⊤ ∧ g.bracket = 0 := by
  refine ⟨{ part := fun i => if i = 0 then ⊥ else ⊤
            isCompl := ?_
            bracket := 0
            bracket_mem := fun _ _ _ _ _ _ => Submodule.zero_mem _
            bracket_skew := fun _ _ _ _ _ _ => by simp
            jacobi := fun _ _ _ _ _ _ _ _ _ => by simp }, ?_, ?_, rfl⟩
  · rw [if_pos rfl, if_neg (by decide : (1 : ZMod 2) ≠ 0)]
    exact isCompl_bot_top
  · show (if (0 : ZMod 2) = 0 then (⊥ : Submodule ℚ ℚ) else ⊤) = ⊥
    exact if_pos rfl
  · show (if (1 : ZMod 2) = 0 then (⊥ : Submodule ℚ ℚ) else ⊤) = ⊤
    exact if_neg (by decide)

/-- On the odd line, the odd matrix with the single entry `1` above the diagonal, whose square
is zero, gives a representation on the super vector space with one even and one odd basis
vector. -/
theorem isRepresentation_oddLine_nilpotent (g : LieSuperalgebraB ℚ ℚ) (h0 : g.part 0 = ⊥)
    (hb : g.bracket = 0) :
    g.IsRepresentation ![0, 1]
      (LinearMap.toSpanSingleton ℚ (Matrix (Fin 2) (Fin 2) ℚ) !![0, 1; 0, 0]) := by
  have key : ∀ (i : ZMod 2) (x : ℚ), x ∈ g.part i →
      LinearMap.toSpanSingleton ℚ (Matrix (Fin 2) (Fin 2) ℚ) !![0, 1; 0, 0] x ∈
        parityPart ![0, 1] i := by
    intro i x hx
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · rw [h0] at hx
      rw [(Submodule.mem_bot ℚ).mp hx, map_zero]
      exact Submodule.zero_mem _
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
  refine ⟨key, fun i j x y _ _ => ?_⟩
  rw [hb]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [LinearMap.toSpanSingleton_apply]

/-- On the odd line, the odd matrix that exchanges the two basis vectors does not give a
representation: its square is not zero, while the bracket of the odd line is zero. -/
theorem not_isRepresentation_oddLine_swap (g : LieSuperalgebraB ℚ ℚ) (h1 : g.part 1 = ⊤)
    (hb : g.bracket = 0) :
    ¬ g.IsRepresentation ![0, 1]
      (LinearMap.toSpanSingleton ℚ (Matrix (Fin 2) (Fin 2) ℚ) !![0, 1; 1, 0]) := by
  intro h
  have h2 := h.2 1 1 1 1 (by rw [h1]; exact Submodule.mem_top)
    (by rw [h1]; exact Submodule.mem_top)
  rw [hb] at h2
  have h3 := congrFun (congrFun h2 0) 0
  simp [LinearMap.toSpanSingleton_apply, ZMod.val_one] at h3
  norm_num at h3

end Representation

open Jacobi Jacobi.Diagram LieSuperalgebraB.Witness LieSuperalgebraB.TensorCoeffSanity
  LieSuperalgebraB.HomogeneousBasisSanity

section BasisChange

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  {g : LieSuperalgebraB R L} {B : LinearMap.BilinForm R L}
  {b : g.HomogeneousBasis ι} {b' : g.HomogeneousBasis ι'}

omit [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
/-- The product of the matrices of a linear map at vectors of a basis `b'`, expanded in a basis
`b`. -/
theorem prod_ofFn_basis_eq_sum (b : Module.Basis ι R L) (b' : Module.Basis ι' R L)
    (ρ : L →ₗ[R] Matrix κ κ R) {m : ℕ} (a' : Fin m → ι') :
    (List.ofFn fun i => ρ (b' (a' i))).prod = ∑ a : Fin m → ι,
      (∏ l : Fin m, b.repr (b' (a' l)) (a l)) • (List.ofFn fun i => ρ (b (a i))).prod := by
  have e : ∀ i' : ι', ρ (b' i') = ∑ j, b.repr (b' i') j • ρ (b j) := by
    intro i'
    conv_lhs => rw [← b.sum_repr (b' i')]
    simp only [map_sum, map_smul]
  calc (List.ofFn fun i => ρ (b' (a' i))).prod
      = MultilinearMap.mkPiAlgebraFin R m (Matrix κ κ R)
          (fun i => ∑ j, b.repr (b' (a' i)) j • ρ (b j)) := by
        rw [MultilinearMap.mkPiAlgebraFin_apply]
        congr 2
        funext i
        exact e _
    _ = ∑ a : Fin m → ι, MultilinearMap.mkPiAlgebraFin R m (Matrix κ κ R)
          (fun i => b.repr (b' (a' i)) (a i) • ρ (b (a i))) :=
        MultilinearMap.map_sum _ _
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [MultilinearMap.map_smul_univ, MultilinearMap.mkPiAlgebraFin_apply]

/-- Property. The value on a closed diagram with numbered vertices and legs does not depend on
the homogeneous basis in which the tensor is written; the two bases may be indexed by different
types, and nothing is asked of the form or of the linear map `ρ`. -/
theorem closedValue_eq_of_basis (ε : κ → ZMod 2) (ρ : L →ₗ[R] Matrix κ κ R) {n m : ℕ}
    (D : Diagram (Fin n) (Fin m)) :
    g.closedValue B b' ε ρ D = g.closedValue B b ε ρ D := by
  unfold closedValue
  have h1 : ∀ a' : Fin m → ι', g.tensorCoeff B b' D a' *
      Matrix.supertrace ε (List.ofFn fun i => ρ (b'.basis (a' i))).prod =
      ∑ a : Fin m → ι, g.tensorCoeff B b' D a' *
        (∏ l : Fin m, b.basis.repr (b'.basis (a' l)) (a l)) *
        Matrix.supertrace ε (List.ofFn fun i => ρ (b.basis (a i))).prod := by
    intro a'
    rw [prod_ofFn_basis_eq_sum b.basis b'.basis ρ a', map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun a' _ => h1 a', Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← sum_tensorCoeff_mul_prod_repr b b' D a, Finset.sum_mul]

end BasisChange

section WeightSystem

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {ε : κ → ZMod 2}
  {ρ : L →ₗ[K] Matrix κ κ K}

omit [CharZero K] in
/-- Property. The homomorphism of algebras `U(ρ)` of a representation `ρ` restricts to `ρ` on
`g`: it sends the image in `U(g)` of an element `x` of `g` to the matrix `ρ x`. Two
homomorphisms of algebras on `U(g)` that agree on `g` are equal, so this determines `U(ρ)`. -/
theorem envelopingMap_ι (hρ : g.IsRepresentation ε ρ) (x : L) :
    hρ.envelopingMap (LieSuper.UniversalEnveloping.ι g x) = ρ x :=
  LieSuper.UniversalEnveloping.lift_ι _ _ x

omit [CharZero K] in
/-- Property. The homomorphism `U(ρ)` is the only homomorphism of algebras from `U(g)` to the
matrices that restricts to `ρ` on `g`. -/
theorem envelopingMap_unique (hρ : g.IsRepresentation ε ρ)
    (Φ : LieSuper.UniversalEnveloping g →ₐ[K] Matrix κ κ K)
    (hΦ : ∀ x, Φ (LieSuper.UniversalEnveloping.ι g x) = ρ x) : Φ = hρ.envelopingMap := by
  refine LieSuper.UniversalEnveloping.hom_ext (LinearMap.ext fun x => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, hΦ, envelopingMap_ι]

/-- The value of the weight system of a representation on the class of a closed diagram: the
supertrace of the image under `U(ρ)` of the value of the universal weight system. -/
theorem weightSystem_of_eq_supertrace [FiniteDimensional K L] (k : Type*) [CommRing k]
    [Algebra k K] (hρ : g.IsRepresentation ε ρ) (D : TangleDiagram Unit) :
    g.weightSystem k B ε ρ (TangleSpace.of k _ D) =
      Matrix.supertrace ε (hρ.envelopingMap (g.closedUniversalWeightSystem B
          (TangleSpace.of _ _ D))) := by
  unfold weightSystem
  rw [dif_pos ⟨hρ, ‹_›⟩]
  exact TangleSpace.lift_of _ _ _ _ _ _ D

/-- Property. On a space all of whose basis vectors are even the supertrace is the trace, and
the weight system is that of a representation of a Lie algebra: its value on the class of a
closed diagram `D` is the trace `Tr (U(ρ) (φ_g D))` of the image under `U(ρ)` of the value of
the universal weight system. -/
theorem weightSystem_of_eq_trace [FiniteDimensional K L] (k : Type*) [CommRing k] [Algebra k K]
    (hρ : g.IsRepresentation (fun _ => 0) ρ) (D : TangleDiagram Unit) :
    g.weightSystem k B (fun _ => 0) ρ (TangleSpace.of k _ D) =
      Matrix.trace (hρ.envelopingMap (g.closedUniversalWeightSystem B (TangleSpace.of _ _ D))) := by
  rw [weightSystem_of_eq_supertrace k hρ D]
  simp [Matrix.supertrace, Matrix.trace, LinearMap.sum_apply]

/-- Property. The weight system of a representation is the composition of three maps: the
universal weight system, as a linear map from the space of closed diagrams to `U(g)`, the
homomorphism of algebras `U(ρ)` from `U(g)` to the matrices, and the supertrace. -/
theorem weightSystem_eq_comp [FiniteDimensional K L] (hρ : g.IsRepresentation ε ρ) :
    g.weightSystem K B ε ρ = Matrix.supertrace ε ∘ₗ hρ.envelopingMap.toLinearMap ∘ₗ
      g.closedUniversalWeightSystem B := by
  refine TangleSpace.hom_ext fun D => ?_
  rw [weightSystem_of_eq_supertrace K hρ D, LinearMap.comp_apply, LinearMap.comp_apply]
  rfl

/-- Property. For a metrized Lie superalgebra over a field with a homogeneous basis and a
representation, the weight system is computed in coordinates: its value on the class of a diagram
is the sum over the labellings of the legs of the coefficient of the tensor of the diagram times
the supertrace of the product of the matrices along the Wilson loop, for every homogeneous basis
and every numbering of the trivalent vertices. -/
theorem weightSystem_of (k : Type*) [CommRing k] [Algebra k K] (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (hρ : g.IsRepresentation ε ρ) (D : TangleDiagram Unit) {n : ℕ}
    (e : D.V ≃ Fin n) :
    g.weightSystem k B ε ρ (TangleSpace.of k _ D) = g.closedValue B b ε ρ
      (D.graph.map (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3))) D.legIndex)) := by
  have : FiniteDimensional K L := Module.Finite.of_basis b.basis
  rw [weightSystem_of_eq_supertrace k hρ D]
  exact supertrace_algHom_closedUniversalWeightSystem h b ε hρ.envelopingMap
    (envelopingMap_ι hρ) D e

/-- Property. The weight system is the only linear form on the space of closed diagrams with the
values computed in coordinates: for a representation `ρ` of a metrized Lie superalgebra, a linear
form `w` whose value on every diagram, for every numbering of its trivalent vertices, is, in one
homogeneous basis, the sum over the labellings of the legs of the coefficient of the tensor times
the supertrace of the product of the matrices along the Wilson loop, is the weight system. -/
theorem weightSystem_eq_of_forall (k : Type*) [CommRing k] [Algebra k K] (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (hρ : g.IsRepresentation ε ρ) (w : ClosedSpace k →ₗ[k] K)
    (hw : ∀ (D : TangleDiagram Unit) (n : ℕ) (e : D.V ≃ Fin n),
      w (TangleSpace.of k _ D) = g.closedValue B b ε ρ
        (D.graph.map (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3))) D.legIndex))) :
    g.weightSystem k B ε ρ = w := by
  refine TangleSpace.hom_ext fun D => ?_
  rw [weightSystem_of k h b hρ D (Fintype.equivFin D.V), hw D _ (Fintype.equivFin D.V)]

/-- Degenerate case. For a linear map to the matrices that is not a representation the weight
system is the zero map. -/
theorem weightSystem_of_not_isRepresentation (k : Type*) [CommRing k] [Algebra k K]
    (B : LinearMap.BilinForm K L) (hρ : ¬ g.IsRepresentation ε ρ) :
    g.weightSystem k B ε ρ = 0 := by
  unfold weightSystem
  rw [dif_neg fun h => hρ h.1]

/-- Degenerate case. For a Lie superalgebra of infinite dimension the weight system is the zero
map, whatever the form and the linear map to the matrices. -/
theorem weightSystem_of_not_finiteDimensional (k : Type*) [CommRing k] [Algebra k K]
    (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L) (ε : κ → ZMod 2)
    (ρ : L →ₗ[K] Matrix κ κ K) (hL : ¬ FiniteDimensional K L) :
    g.weightSystem k B ε ρ = 0 := by
  unfold weightSystem
  rw [dif_neg fun h => hL h.2]

/-- Degenerate case. For a form that does not metrize the Lie superalgebra the weight system of
every representation is the zero map, as the universal weight system is zero. -/
theorem weightSystem_of_not_isMetrized (k : Type*) [CommRing k] [Algebra k K]
    (h : ¬ g.IsMetrized B) (ε : κ → ZMod 2) (ρ : L →ₗ[K] Matrix κ κ K) :
    g.weightSystem k B ε ρ = 0 := by
  by_cases hL : FiniteDimensional K L
  · by_cases hρ : g.IsRepresentation ε ρ
    · refine TangleSpace.hom_ext fun D => ?_
      rw [weightSystem_of_eq_supertrace k hρ D, closedUniversalWeightSystem_of_not_isMetrized h,
        map_zero, map_zero, LinearMap.zero_apply]
    · exact weightSystem_of_not_isRepresentation k B hρ
  · exact weightSystem_of_not_finiteDimensional k g B ε ρ hL

omit [CharZero K] in
/-- The sum over the labellings of the legs for a diagram without vertices and legs: the
supertrace of the identity matrix. -/
theorem closedValue_zero_zero (b : g.HomogeneousBasis ι) (D : Diagram (Fin 0) (Fin 0)) :
    g.closedValue B b ε ρ D = Matrix.supertrace ε 1 := by
  unfold closedValue
  rw [Fintype.sum_unique]
  simp [tensorCoeff, superStateSum, edgeWeight, koszul]

omit [CharZero K] in
/-- The sum over the labellings of the legs for the diagram without vertices on two legs: the
supertrace of the Casimir element. -/
theorem closedValue_zero_two (b : g.HomogeneousBasis ι) (D : Diagram (Fin 0) (Fin 2)) :
    g.closedValue B b ε ρ D =
      ∑ i, ∑ j, casimirMatrix B b.basis i j *
        Matrix.supertrace ε (ρ (b.basis i) * ρ (b.basis j)) := by
  unfold closedValue
  rw [← Equiv.sum_comp (finTwoArrowEquiv ι).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [eq_strutGraph D, tensorCoeff_strutGraph]
  simp

/-- Value. On the closed diagram without chords the weight system takes the supertrace of the
identity matrix, the superdimension of the representation. -/
theorem weightSystem_empty (k : Type*) [CommRing k] [Algebra k K] (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι)
    (hρ : g.IsRepresentation ε ρ) :
    g.weightSystem k B ε ρ (TangleSpace.of k _ (TangleDiagram.empty Unit)) =
      Matrix.supertrace ε 1 := by
  rw [weightSystem_of k h b hρ _ (Equiv.equivOfIsEmpty Empty (Fin 0))]
  exact closedValue_zero_zero b _

/-- Value. On the closed diagram with one chord the weight system takes the supertrace of the
Casimir element in the representation: the sum of the Casimir coefficients times the supertraces
of the products of the matrices of two basis vectors. -/
theorem weightSystem_strut (k : Type*) [CommRing k] [Algebra k K] (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι)
    (hρ : g.IsRepresentation ε ρ) :
    g.weightSystem k B ε ρ (TangleSpace.of k _ SmallDiagram.strut) =
      ∑ i, ∑ j, casimirMatrix B b.basis i j *
        Matrix.supertrace ε (ρ (b.basis i) * ρ (b.basis j)) := by
  rw [weightSystem_of k h b hρ _ (Equiv.equivOfIsEmpty Empty (Fin 0))]
  exact closedValue_zero_two b _

end WeightSystem

section Rotation

/-- The adjoint representation of the rotation algebra by matrices: a vector acts as the cross
product with it. -/
def rotationAdMatrix : (Fin 3 → ℚ) →ₗ[ℚ] Matrix (Fin 3) (Fin 3) ℚ :=
  (LinearMap.toMatrix' (R := ℚ) (m := Fin 3) (n := Fin 3)).toLinearMap.comp crossProduct

/-- The matrix of a vector in the adjoint representation is the matrix of the cross product with
it. -/
theorem rotationAdMatrix_apply (x : Fin 3 → ℚ) :
    rotationAdMatrix x = LinearMap.toMatrix' (crossProduct x) :=
  rfl

/-- The matrix of a basis vector in the adjoint representation: minus the alternating tensor. -/
theorem rotationAdMatrix_basisFun (a : Fin 3) :
    rotationAdMatrix (Pi.basisFun ℚ (Fin 3) a) = -so3Matrix ℚ a := by
  ext i j
  rw [rotationAdMatrix_apply, LinearMap.toMatrix'_apply]
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [cross_apply, so3Matrix, epsilon, epsilonInt]

/-- Example. The adjoint representation of the rotation algebra is a representation on a purely
even space. -/
theorem isRepresentation_rotationAdMatrix :
    rotation.IsRepresentation (fun _ : Fin 3 => (0 : ZMod 2)) rotationAdMatrix := by
  refine ⟨fun i x hx => ?_, fun i j x y hx hy => ?_⟩
  · rcases zmod_two_cases i with rfl | rfl
    · intro a b hab
      exact absurd (add_zero _) hab
    · rw [eq_zero_of_mem_evenPart_one hx, map_zero]
      exact Submodule.zero_mem _
  · rcases zmod_two_cases i with rfl | rfl
    · rcases zmod_two_cases j with rfl | rfl
      · rw [ZMod.val_zero, zero_mul, pow_zero, one_smul, rotation_bracket, rotationAdMatrix_apply,
          rotationAdMatrix_apply, rotationAdMatrix_apply, ← LinearMap.toMatrix'_comp,
          ← LinearMap.toMatrix'_comp, ← map_sub]
        congr 1
        refine LinearMap.ext fun v => ?_
        simp only [LinearMap.sub_apply, LinearMap.comp_apply]
        rw [leibniz_cross x y v]
        abel
      · rw [eq_zero_of_mem_evenPart_one hy]
        simp
    · rw [eq_zero_of_mem_evenPart_one hx]
      simp

/-- The Casimir coefficients of the dot product in the standard basis: the identity matrix. -/
theorem casimirMatrix_rotation (i j : Fin 3) :
    casimirMatrix dotForm (Pi.basisFun ℚ (Fin 3)) i j = if i = j then 1 else 0 := by
  have h : LinearMap.BilinForm.toMatrix (Pi.basisFun ℚ (Fin 3)) dotForm = 1 := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, dotForm_basisFun, Matrix.one_apply]
  unfold casimirMatrix
  rw [h, inv_one, Matrix.one_apply]

/-- With all basis vectors even the supertrace is the trace. -/
theorem supertrace_zero {κ : Type*} [Fintype κ] (M : Matrix κ κ ℚ) :
    Matrix.supertrace (fun _ => (0 : ZMod 2)) M = Matrix.trace M := by
  simp [Matrix.supertrace, Matrix.trace, LinearMap.sum_apply]

/-- The state sum of the negative of a tensor: a sign for every trivalent vertex. -/
theorem stateSum_neg {ι R V L : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Fintype V]
    [Fintype L] [DecidableEq V] [DecidableEq L] (f : ι → ι → ι → R) (D : Diagram V L)
    (c : L → ι) :
    stateSum (fun i j k => -f i j k) D c = (-1) ^ Fintype.card V * stateSum f D c := by
  unfold stateSum vertexProd
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun col _ => ?_
  split_ifs
  · rw [Finset.prod_neg, Finset.card_univ]
  · rw [mul_zero]

/-- The number of the vertices of a uni-trivalent graph, trivalent and univalent, is even. -/
theorem even_card_add_card {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
    (D : Diagram V L) : Even (Fintype.card V + Fintype.card L) := by
  have h1 : D.pair ^ 2 = 1 := by
    ext x
    simp [pow_two]
  have h2 := Equiv.Perm.two_dvd_card_support h1
  have h3 : D.pair.support = Finset.univ := by
    ext x
    simp [D.pair_ne]
  rw [h3, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h2
  rw [even_iff_two_dvd]
  omega

/-- The matrices of the labels of the legs, read along the loop by their numbers. -/
theorem ofFn_legIndex_symm {α : Type*} (D : TangleDiagram Unit) (F : D.L → α) :
    List.ofFn (fun i => F (D.legIndex.symm i)) = (D.legs ()).map F := by
  have h : (fun i => F (D.legIndex.symm i)) = F ∘ (D.legs ()).get := rfl
  rw [h, ← List.map_ofFn, List.ofFn_get]

/-- Link. For the rotation algebra with the dot product and its adjoint representation, the weight
system is the weight system of the cross product: the state sum of the alternating tensor on three
colours with the trace of the product of the matrices of the colours along the Wilson loop. -/
theorem weightSystem_rotation_eq_so3Closed :
    rotation.weightSystem ℚ dotForm (fun _ => 0) rotationAdMatrix =
      so3Closed ℚ := by
  refine TangleSpace.hom_ext fun D => ?_
  rw [weightSystem_of ℚ MetrizedSanity.rotation_isMetrized_dotForm rotationBasis
    isRepresentation_rotationAdMatrix D (Fintype.equivFin D.V), so3Closed_of]
  unfold closedValue TangleDiagram.so3Sum
  refine (Fintype.sum_equiv (D.legIndex.arrowCongr (Equiv.refl (Fin 3))) _ _ fun c => ?_).symm
  have hc : (D.legIndex.arrowCongr (Equiv.refl (Fin 3)) c) ∘ D.legIndex = c := by
    funext l
    simp [Equiv.arrowCongr]
  have hm : (D.legs ()).length = Fintype.card D.L := by
    have := Fintype.card_congr D.legIndex
    rw [Fintype.card_fin] at this
    exact this.symm
  rw [tensorCoeff_rotation, stateSum_map_sumCongr, hc, supertrace_zero, Fintype.prod_unique]
  have hL : (List.ofFn fun i => rotationAdMatrix
      (rotationBasis.basis (D.legIndex.arrowCongr (Equiv.refl (Fin 3)) c i))) =
      ((D.legs ()).map fun l => so3Matrix ℚ (c l)).map Neg.neg := by
    rw [List.map_map]
    rw [← ofFn_legIndex_symm D (Neg.neg ∘ fun l => so3Matrix ℚ (c l))]
    congr 1
    funext i
    rw [rotationBasis_basis, rotationAdMatrix_basisFun]
    rfl
  rw [hL, List.prod_map_neg, List.length_map, hm]
  have h1 := stateSum_neg (fun i j k => epsilonInt i j k) D.graph c
  have h2 := stateSum_ringHom (Int.castRingHom ℚ) epsilonInt D.graph c
  have hev := even_card_add_card D.graph
  rw [h1]
  have h3 : D.graph.stateSum (epsilon ℚ) c = ((D.graph.stateSum epsilonInt c : ℤ) : ℚ) := h2
  rw [h3]
  have h4 : ((-1 : ℚ) ^ Fintype.card D.V) * (-1) ^ Fintype.card D.L = 1 := by
    rw [← pow_add]
    exact hev.neg_one_pow
  have h5 : ((-1 : Matrix (Fin 3) (Fin 3) ℚ) ^ Fintype.card D.L *
      (List.map (fun l => so3Matrix ℚ (c l)) (D.legs ())).prod).trace =
      (-1 : ℚ) ^ Fintype.card D.L *
        (List.map (fun l => so3Matrix ℚ (c l)) (D.legs ())).prod.trace := by
    rcases Nat.even_or_odd (Fintype.card D.L) with h | h
    · rw [h.neg_one_pow, h.neg_one_pow, one_mul, one_mul]
    · rw [h.neg_one_pow, h.neg_one_pow, neg_one_mul, neg_one_mul, Matrix.trace_neg]
  have h6 : (fun (_ : Unit) (l : List (Fin 3)) => (List.map (so3Matrix ℚ) l).prod.trace) default
      (List.map c (D.legs default)) =
      (List.map (fun l => so3Matrix ℚ (c l)) (D.legs ())).prod.trace := by
    show (List.map (so3Matrix ℚ) (List.map c (D.legs ()))).prod.trace = _
    rw [List.map_map]
    rfl
  show ((stateSum epsilonInt D.graph c : ℤ) : ℚ) *
      (fun (_ : Unit) (l : List (Fin 3)) => (List.map (so3Matrix ℚ) l).prod.trace) default
      (List.map c (D.legs default)) = _
  rw [h6, h5, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  linear_combination (-((D.graph.stateSum epsilonInt c : ℤ) : ℚ) *
    Matrix.trace (List.map (fun l => so3Matrix ℚ (c l)) (D.legs ())).prod) * h4

/-- Value. For the rotation algebra in its adjoint representation the weight system takes the
value `3`, the dimension, on the circle without chords. -/
theorem weightSystem_rotation_empty :
    rotation.weightSystem ℚ dotForm (fun _ => 0) rotationAdMatrix
      (TangleSpace.of ℚ _ (TangleDiagram.empty Unit)) = 3 := by
  rw [weightSystem_empty ℚ MetrizedSanity.rotation_isMetrized_dotForm rotationBasis
    isRepresentation_rotationAdMatrix, supertrace_zero]
  simp

/-- Value. For the rotation algebra in its adjoint representation the weight system takes the
value `-6` on the circle with one chord: the trace of the Casimir element, which acts as `-2`. -/
theorem weightSystem_rotation_strut :
    rotation.weightSystem ℚ dotForm (fun _ => 0) rotationAdMatrix
      (TangleSpace.of ℚ _ SmallDiagram.strut) = -6 := by
  rw [weightSystem_strut ℚ MetrizedSanity.rotation_isMetrized_dotForm rotationBasis
    isRepresentation_rotationAdMatrix]
  simp only [rotationBasis_basis, supertrace_zero, rotationAdMatrix_basisFun,
    casimirMatrix_rotation]
  simp [Fin.sum_univ_three, Matrix.trace, Matrix.mul_apply, so3Matrix, epsilon, epsilonInt]
  norm_num

/-- Value. For the rotation algebra in its adjoint representation the weight system takes the
value `12` on the wheel with two spokes. -/
theorem weightSystem_rotation_wheel_two :
    rotation.weightSystem ℚ dotForm (fun _ => 0) rotationAdMatrix
      (TangleSpace.of ℚ _ (wheelDiagram 2)) = 12 := by
  rw [weightSystem_rotation_eq_so3Closed, so3Closed_wheelDiagram_two]

/-- Value. For the rotation algebra in its adjoint representation the weight system takes the
value `6` on the tripod with its three legs on the Wilson loop, half the value on the wheel with
two spokes. -/
theorem weightSystem_rotation_tripod :
    rotation.weightSystem ℚ dotForm (fun _ => 0) rotationAdMatrix
      (TangleSpace.of ℚ _ SmallDiagram.tripod) = 6 := by
  have h := weightSystem_rotation_wheel_two
  rw [TangleSpace.of_wheelDiagram_two, ← TangleSpace.of_tripod_eq_sub, map_nsmul] at h
  rw [nsmul_eq_mul, Nat.cast_ofNat] at h
  linarith

/-- Value. For the rotation algebra in its adjoint representation the weight system takes the
value `6` on the Mercedes-Benz diagram, the image of the unit of `Λ` under the vertex action. -/
theorem weightSystem_rotation_mercedesAct_one :
    rotation.weightSystem ℚ dotForm (fun _ => 0) rotationAdMatrix
      (mercedesAct 1) = 6 := by
  rw [weightSystem_rotation_eq_so3Closed]
  exact TangleInsertionSanity.so3Closed_mercedesAct_one

/-- Value. For the rotation algebra in its adjoint representation the weight system takes the
value `-6` on the Mercedes-Benz diagram acted on by the triangle of `Λ`: the triangle acts on
the tensors of the rotation algebra as `-1`. -/
theorem weightSystem_rotation_mercedesAct_triangle :
    rotation.weightSystem ℚ dotForm (fun _ => 0) rotationAdMatrix
      (mercedesAct VertexActionSanity.triangleElement) = -6 := by
  rw [weightSystem_rotation_eq_so3Closed]
  exact TangleInsertionSanity.so3Closed_mercedesAct_triangle

/-- Value. For the zero representation of the rotation algebra on the odd line the weight system
takes the value `-1` on the circle without chords: the superdimension of the odd line. -/
theorem weightSystem_rotation_zero_empty :
    rotation.weightSystem ℚ dotForm (fun _ : Fin 1 => (1 : ZMod 2)) 0
      (TangleSpace.of ℚ _ (TangleDiagram.empty Unit)) = -1 := by
  rw [weightSystem_empty ℚ MetrizedSanity.rotation_isMetrized_dotForm rotationBasis
    (isRepresentation_zero rotation _)]
  simp [Matrix.supertrace, ZMod.val_one]

end Rotation

section ParityReversal

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {ε : κ → ZMod 2}
  {ρ : L →ₗ[K] Matrix κ κ K}

omit [DecidableEq κ] [CharZero K] in
/-- Property. A representation stays a representation when the degrees of all the basis vectors
of its space are changed: the degree of a matrix entry depends on the sum of two of them. -/
theorem isRepresentation_add_one (hρ : g.IsRepresentation ε ρ) :
    g.IsRepresentation (fun a => ε a + 1) ρ := by
  refine ⟨fun i x hx a b hab => hρ.1 i x hx a b fun h => hab ?_, hρ.2⟩
  rw [← h]
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  linear_combination h2

omit [DecidableEq κ] [CharZero K] in
/-- The supertrace changes sign when the degrees of all the basis vectors are changed. -/
theorem supertrace_add_one (ε : κ → ZMod 2) (M : Matrix κ κ K) :
    Matrix.supertrace (fun a => ε a + 1) M = -Matrix.supertrace ε M := by
  have h : ∀ x : ZMod 2, (-1 : K) ^ (x + 1).val = -(-1) ^ x.val := by
    intro x
    rcases zmod_two_cases x with rfl | rfl
    · simp [ZMod.val_one]
    · have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [h2, ZMod.val_one]
  simp [Matrix.supertrace, LinearMap.sum_apply, h, Finset.sum_neg_distrib]

/-- Property. The weight system changes sign when the degrees of all the basis vectors of the
space of the representation are changed: the supertrace does. -/
theorem weightSystem_add_one (k : Type*) [CommRing k] [Algebra k K] (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι)
    (hρ : g.IsRepresentation ε ρ) :
    g.weightSystem k B (fun a => ε a + 1) ρ = -g.weightSystem k B ε ρ := by
  refine weightSystem_eq_of_forall k h b (isRepresentation_add_one hρ) _ fun D n e => ?_
  rw [LinearMap.neg_apply, weightSystem_of k h b hρ D e]
  unfold closedValue
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [supertrace_add_one, mul_neg]

end ParityReversal

section Osp12

/-- The invariant form of `osp(1|2)` in the basis `h, e, f, q₁, q₂`: symmetric on the even part,
with `(h, h) = 2` and `(e, f) = 1`, and antisymmetric on the odd part, with `(q₁, q₂) = 2`. -/
def osp12Form : LinearMap.BilinForm ℚ (Fin 5 → ℚ) :=
  Matrix.toBilin' !![2, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, 2; 0, 0, 0, -2, 0]

/-- The value of the invariant form of `osp(1|2)` in coordinates. -/
theorem osp12Form_apply (v w : Fin 5 → ℚ) :
    osp12Form v w =
      2 * v 0 * w 0 + v 1 * w 2 + v 2 * w 1 + 2 * (v 3 * w 4 - v 4 * w 3) := by
  simp [osp12Form, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_five]
  ring

/-- Example. The form metrizes `osp(1|2)`. -/
theorem osp12_isMetrized_osp12Form : osp12.IsMetrized osp12Form := by
  refine ⟨⟨fun x hx => ?_, fun y hy => ?_⟩, ?_, ?_, ?_⟩
  · have h0 := hx ![1, 0, 0, 0, 0]
    have h1 := hx ![0, 0, 1, 0, 0]
    have h2 := hx ![0, 1, 0, 0, 0]
    have h3 := hx ![0, 0, 0, 0, 1]
    have h4 := hx ![0, 0, 0, 1, 0]
    rw [osp12Form_apply] at h0 h1 h2 h3 h4
    simp at h0 h1 h2 h3 h4
    funext k
    fin_cases k <;> simp [h0, h1, h2, h3, h4]
  · have h0 := hy ![1, 0, 0, 0, 0]
    have h1 := hy ![0, 0, 1, 0, 0]
    have h2 := hy ![0, 1, 0, 0, 0]
    have h3 := hy ![0, 0, 0, 0, 1]
    have h4 := hy ![0, 0, 0, 1, 0]
    rw [osp12Form_apply] at h0 h1 h2 h3 h4
    simp at h0 h1 h2 h3 h4
    funext k
    fin_cases k <;> simp [h0, h1, h2, h3, h4]
  · intro x hx y hy
    rw [mem_osp12_part_zero] at hx
    rw [mem_osp12_part_one] at hy
    rw [osp12Form_apply, osp12Form_apply]
    simp [hx.1, hx.2, hy.1, hy.2.1, hy.2.2]
  · intro i j x y hx hy
    rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl
    all_goals
      first
      | rw [mem_osp12_part_zero] at hx
      | rw [mem_osp12_part_one] at hx
    all_goals
      first
      | rw [mem_osp12_part_zero] at hy
      | rw [mem_osp12_part_one] at hy
    all_goals
      rw [osp12Form_apply, osp12Form_apply]
      simp [hx.1, hx.2, hy.1, hy.2, ZMod.val_one]
    all_goals ring
  · intro x y z
    rw [osp12Form_apply, osp12Form_apply, osp12_bracket_apply, osp12_bracket_apply]
    simp
    ring

/-- The defining representation of `osp(1|2)` on the space with the basis `v₁, v₂, w`: the even
part acts on `v₁, v₂` as the matrices of trace zero, and `q₁`, `q₂` exchange `w` with `v₁, v₂`. -/
def osp12Rep : (Fin 5 → ℚ) →ₗ[ℚ] Matrix (Fin 3) (Fin 3) ℚ where
  toFun v := !![v 0, v 1, v 3; v 2, -v 0, v 4; v 4, -v 3, 0]
  map_add' v w := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> ring
  map_smul' c v := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp

/-- The matrix of an element of `osp(1|2)` in the defining representation. -/
theorem osp12Rep_apply (v : Fin 5 → ℚ) :
    osp12Rep v = !![v 0, v 1, v 3; v 2, -v 0, v 4; v 4, -v 3, 0] :=
  rfl

/-- Example. The defining representation of `osp(1|2)` is a representation on the super vector
space with two even basis vectors and one odd. -/
theorem isRepresentation_osp12Rep : osp12.IsRepresentation ![0, 0, 1] osp12Rep := by
  refine ⟨fun i x hx => ?_, fun i j x y hx hy => ?_⟩
  · rcases zmod_two_cases i with rfl | rfl
    · rw [mem_osp12_part_zero] at hx
      intro a b hab
      rw [osp12Rep_apply]
      fin_cases a <;> fin_cases b <;> simp_all
    · rw [mem_osp12_part_one] at hx
      intro a b hab
      rw [osp12Rep_apply]
      fin_cases a <;> fin_cases b <;> simp_all
  · rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl
    all_goals
      first
      | rw [mem_osp12_part_zero] at hx
      | rw [mem_osp12_part_one] at hx
    all_goals
      first
      | rw [mem_osp12_part_zero] at hy
      | rw [mem_osp12_part_one] at hy
    all_goals
      rw [osp12Rep_apply, osp12Rep_apply, osp12Rep_apply, osp12_bracket_apply]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [hx.1, hx.2, hy.1, hy.2, ZMod.val_one] <;>
        ring

/-- The Casimir coefficients of the invariant form of `osp(1|2)` in the basis `h, e, f, q₁, q₂`:
the Casimir tensor is `h ⊗ h / 2 + e ⊗ f + f ⊗ e - q₁ ⊗ q₂ / 2 + q₂ ⊗ q₁ / 2`. -/
theorem casimirMatrix_osp12 :
    casimirMatrix osp12Form (Pi.basisFun ℚ (Fin 5)) =
      !![1 / 2, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, -1 / 2;
        0, 0, 0, 1 / 2, 0] := by
  have h : LinearMap.BilinForm.toMatrix (Pi.basisFun ℚ (Fin 5)) osp12Form =
      !![2, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, 2; 0, 0, 0, -2, 0] := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, osp12Form_apply]
    fin_cases i <;> fin_cases j <;> simp
  unfold casimirMatrix
  rw [h]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five]
  norm_num

/-- Value. For `osp(1|2)` in its defining representation the weight system takes the value `1`
on the circle without chords: the superdimension `2 - 1` of the representation. -/
theorem weightSystem_osp12_empty :
    osp12.weightSystem ℚ osp12Form ![0, 0, 1] osp12Rep
      (TangleSpace.of ℚ _ (TangleDiagram.empty Unit)) = 1 := by
  rw [weightSystem_empty ℚ osp12_isMetrized_osp12Form osp12Basis isRepresentation_osp12Rep]
  simp [Matrix.supertrace, Fin.sum_univ_three, ZMod.val_one]

/-- Value. For `osp(1|2)` in its defining representation the weight system takes the value `1`
on the circle with one chord: the Casimir element acts as the identity, and its supertrace is
the superdimension. The even part contributes `3`, the odd part `-2`. -/
theorem weightSystem_osp12_strut :
    osp12.weightSystem ℚ osp12Form ![0, 0, 1] osp12Rep
      (TangleSpace.of ℚ _ SmallDiagram.strut) = 1 := by
  rw [weightSystem_strut ℚ osp12_isMetrized_osp12Form osp12Basis isRepresentation_osp12Rep,
    osp12Basis_basis, casimirMatrix_osp12]
  simp [Fin.sum_univ_five, Matrix.supertrace, Fin.sum_univ_three, osp12Rep_apply, ZMod.val_one]
  norm_num

/-- Value. On the space of the defining representation of `osp(1|2)` with the other degrees, two
odd basis vectors and one even, the weight system takes the value `-1` on the circle without
chords and on the circle with one chord. -/
theorem weightSystem_osp12_add_one :
    osp12.weightSystem ℚ osp12Form (fun a => ![0, 0, 1] a + 1) osp12Rep
        (TangleSpace.of ℚ _ (TangleDiagram.empty Unit)) = -1 ∧
      osp12.weightSystem ℚ osp12Form (fun a => ![0, 0, 1] a + 1) osp12Rep
        (TangleSpace.of ℚ _ SmallDiagram.strut) = -1 := by
  rw [weightSystem_add_one ℚ osp12_isMetrized_osp12Form osp12Basis
    isRepresentation_osp12Rep, LinearMap.neg_apply, LinearMap.neg_apply,
    weightSystem_osp12_empty, weightSystem_osp12_strut]
  exact ⟨rfl, rfl⟩

end Osp12

section Chords

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {ε : κ → ZMod 2}
  {ρ : L →ₗ[K] Matrix κ κ K}

/-- The legs of a chord diagram with two chords are numbered along the loop by themselves. -/
theorem chords_map_legIndex (σ : Equiv.Perm (Fin 4)) (hσ : ∀ l, σ (σ l) = l)
    (hσ' : ∀ l, σ l ≠ l) (e : (SmallDiagram.chords σ hσ hσ').V ≃ Fin 0) :
    (SmallDiagram.chords σ hσ hσ').graph.map (Equiv.sumCongr
      (Equiv.prodCongr e (Equiv.refl (Fin 3))) (SmallDiagram.chords σ hσ hσ').legIndex) =
      chordGraph σ hσ hσ' := by
  have hs : ∀ l : Fin 4, (SmallDiagram.chords σ hσ hσ').legIndex.symm l = l := by
    intro l
    fin_cases l <;> rfl
  have hl : ∀ x : Fin 4, (SmallDiagram.chords σ hσ hσ').legIndex x = x := fun x =>
    ((SmallDiagram.chords σ hσ hσ').legIndex.symm_apply_eq.mp (hs x)).symm
  refine Diagram.ext fun x => ?_
  rcases x with ⟨v, _⟩ | l
  · exact v.elim0
  · have h1 : (SmallDiagram.chords σ hσ hσ').legIndex
        (σ ((SmallDiagram.chords σ hσ hσ').legIndex.symm l)) = σ l :=
      (congrArg (fun y => (SmallDiagram.chords σ hσ hσ').legIndex (σ y)) (hs l)).trans (hl (σ l))
    exact congrArg Sum.inr h1

/-- Value. On a chord diagram with two chords the weight system takes the sum over the
labellings of the four ends of the coefficient of the tensor of the two chords times the
supertrace of the product of the four matrices. -/
theorem weightSystem_chords (k : Type*) [CommRing k] [Algebra k K] (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι)
    (hρ : g.IsRepresentation ε ρ) (σ : Equiv.Perm (Fin 4)) (hσ : ∀ l, σ (σ l) = l)
    (hσ' : ∀ l, σ l ≠ l) :
    g.weightSystem k B ε ρ (TangleSpace.of k _ (SmallDiagram.chords σ hσ hσ')) =
      ∑ i, ∑ j, ∑ s, ∑ t, g.tensorCoeff B b (chordGraph σ hσ hσ') ![i, j, s, t] *
        Matrix.supertrace ε (ρ (b.basis i) * ρ (b.basis j) * ρ (b.basis s) * ρ (b.basis t)) := by
  rw [weightSystem_of k h b hρ _ (Equiv.equivOfIsEmpty Empty (Fin 0))]
  refine (congrArg (g.closedValue B b ε ρ (n := 0) (m := 4))
    (chords_map_legIndex σ hσ hσ' (Equiv.equivOfIsEmpty Empty (Fin 0)))).trans ?_
  unfold closedValue
  simp only [sum_fin_succ_fun, sum_fin_zero_fun]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  have h1 : (Fin.cons i (Fin.cons j (Fin.cons s (Fin.cons t Fin.elim0))) : Fin 4 → ι) =
      ![i, j, s, t] := by
    funext x
    fin_cases x <;> rfl
  rw [h1]
  simp [List.ofFn_succ, mul_assoc]

/-- Value. On two crossing chords the weight system takes the sum, over the labellings
`i, j, s, t` of the four ends in the order of the loop, of the Casimir coefficients of the chords
`0 — 2` and `1 — 3` times the supertrace of the product of the four matrices, with the sign `-1`
when the vectors at the places `1` and `2` are both odd. -/
theorem weightSystem_crossedChords (k : Type*) [CommRing k] [Algebra k K] (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι)
    (hρ : g.IsRepresentation ε ρ) :
    g.weightSystem k B ε ρ (TangleSpace.of k _ SmallDiagram.crossedChords) =
      ∑ i, ∑ j, ∑ s, ∑ t,
        (if b.degree j = 1 ∧ b.degree s = 1 then -1 else 1) *
          (casimirMatrix B b.basis i s * casimirMatrix B b.basis j t) *
          Matrix.supertrace ε
            (ρ (b.basis i) * ρ (b.basis j) * ρ (b.basis s) * ρ (b.basis t)) := by
  unfold SmallDiagram.crossedChords
  rw [weightSystem_chords k h b hρ]
  simp only [tensorCoeff_crossed]
  rfl

/-- Value. On two chords side by side the weight system takes the sum, over the labellings of
the four ends, of the Casimir coefficients of the chords `0 — 1` and `2 — 3` times the supertrace
of the product of the four matrices: the supertrace of the square of the Casimir element. -/
theorem weightSystem_parallelChords (k : Type*) [CommRing k] [Algebra k K] (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι)
    (hρ : g.IsRepresentation ε ρ) :
    g.weightSystem k B ε ρ (TangleSpace.of k _ SmallDiagram.parallelChords) =
      ∑ i, ∑ j, ∑ s, ∑ t, casimirMatrix B b.basis i j * casimirMatrix B b.basis s t *
        Matrix.supertrace ε (ρ (b.basis i) * ρ (b.basis j) * ρ (b.basis s) * ρ (b.basis t)) := by
  unfold SmallDiagram.parallelChords
  rw [weightSystem_chords k h b hρ]
  simp only [tensorCoeff_parallel]
  rfl

end Chords

section Osp12Chords

/-- The matrices of the basis `h, e, f, q₁, q₂` of `osp(1|2)` in the defining representation. -/
theorem osp12Rep_basisFun (i : Fin 5) :
    osp12Rep (Pi.basisFun ℚ (Fin 5) i) =
      ![!![1, 0, 0; 0, -1, 0; 0, 0, 0], !![0, 1, 0; 0, 0, 0; 0, 0, 0],
        !![0, 0, 0; 1, 0, 0; 0, 0, 0], !![0, 0, 1; 0, 0, 0; 0, -1, 0],
        !![0, 0, 0; 0, 0, 1; 1, 0, 0]] i := by
  rw [osp12Rep_apply]
  fin_cases i <;> simp

set_option maxHeartbeats 1600000 in
/-- Value. For `osp(1|2)` in its defining representation the weight system takes the value `1`
on two chords side by side and `-1 / 2` on two crossing chords. -/
theorem weightSystem_osp12_chords :
    osp12.weightSystem ℚ osp12Form ![0, 0, 1] osp12Rep
        (TangleSpace.of ℚ _ SmallDiagram.parallelChords) = 1 ∧
      osp12.weightSystem ℚ osp12Form ![0, 0, 1] osp12Rep
        (TangleSpace.of ℚ _ SmallDiagram.crossedChords) = -1 / 2 := by
  rw [weightSystem_parallelChords ℚ osp12_isMetrized_osp12Form osp12Basis
    isRepresentation_osp12Rep, weightSystem_crossedChords ℚ osp12_isMetrized_osp12Form osp12Basis
    isRepresentation_osp12Rep]
  simp only [osp12Basis_basis, osp12Basis_degree, casimirMatrix_osp12, osp12Rep_basisFun]
  constructor
  · simp [Fin.sum_univ_five, Matrix.supertrace, Fin.sum_univ_three, ZMod.val_one]
    norm_num
  · simp [Fin.sum_univ_five, Matrix.supertrace, Fin.sum_univ_three, ZMod.val_one]
    norm_num

/-- Value. For `osp(1|2)` in its defining representation the weight system takes the value
`3 / 2` on the tripod with its three legs on the Wilson loop: the difference of the values on
the two chord diagrams with two chords. -/
theorem weightSystem_osp12_tripod :
    osp12.weightSystem ℚ osp12Form ![0, 0, 1] osp12Rep
      (TangleSpace.of ℚ _ SmallDiagram.tripod) = 3 / 2 := by
  rw [TangleSpace.of_tripod_eq_sub, map_sub, weightSystem_osp12_chords.1,
    weightSystem_osp12_chords.2]
  norm_num

end Osp12Chords

section TraceForm

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- A nonzero multiple of a form that metrizes a Lie superalgebra metrizes it. -/
theorem isMetrized_smul (h : g.IsMetrized B) {c : K} (hc : c ≠ 0) : g.IsMetrized (c • B) := by
  refine ⟨⟨fun x hx => h.nondegenerate.1 x fun y => ?_,
    fun y hy => h.nondegenerate.2 y fun x => ?_⟩,
    fun x hx y hy => ?_, fun i j x y hx hy => ?_, fun x y z => ?_⟩
  · have h1 := hx y
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hc
  · have h1 := hy x
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hc
  · have h1 := h.even x hx y hy
    simp [h1.1, h1.2]
  · have h1 := h.supersymmetric i j x y hx hy
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [h1]
    ring
  · have h1 := h.invariant x y z
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [h1]

/-- The Casimir coefficients of a nonzero multiple of a form: those of the form, divided by the
multiplier. -/
theorem casimirMatrix_smul (B : LinearMap.BilinForm K L) (b : Module.Basis ι K L) {c : K}
    (hc : c ≠ 0) : casimirMatrix (c • B) b = c⁻¹ • casimirMatrix B b := by
  unfold casimirMatrix
  rw [map_smul]
  by_cases hu : IsUnit (LinearMap.BilinForm.toMatrix b B).det
  · have : Invertible c := invertibleOfNonzero hc
    rw [Matrix.inv_smul _ c hu, invOf_eq_inv]
  · have hu2 : ¬ IsUnit (c • LinearMap.BilinForm.toMatrix b B).det := by
      rw [Matrix.det_smul]
      intro h2
      exact hu (isUnit_of_mul_isUnit_right h2)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hu, Matrix.nonsing_inv_apply_not_isUnit _ hu2,
      smul_zero]

/-- The trace form of the rotation algebra in its representation by the matrices of the cross
product, the invariant form `Tr(xy)` of the Lie algebra of the antisymmetric matrices of size
three: minus twice the dot product. -/
theorem trace_rotationAdMatrix_mul (x y : Fin 3 → ℚ) :
    Matrix.trace (rotationAdMatrix x * rotationAdMatrix y) = ((-2 : ℚ) • dotForm) x y := by
  rw [rotationAdMatrix_apply, rotationAdMatrix_apply]
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, LinearMap.toMatrix'_apply, cross_apply,
    dotForm_apply, dotProduct, Pi.single_apply]
  ring

/-- A sum over four indices with the first equal to the third and the second to the fourth. -/
theorem sum_ite_mul_ite {R : Type*} [CommRing R] (c : R) (F : ι → ι → ι → ι → R) :
    ∑ i, ∑ j, ∑ s, ∑ t, (if i = s then c else 0) * (if j = t then c else 0) * F i j s t =
      c * c * ∑ i, ∑ j, F i j i j := by
  have h1 : ∀ i j s, ∑ t, (if i = s then c else 0) * (if j = t then c else 0) * F i j s t =
      (if i = s then c else 0) * (c * F i j s j) := by
    intro i j s
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl, mul_assoc]
    · intro t _ ht
      rw [if_neg (Ne.symm ht), mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have h2 : ∀ i j, ∑ s, (if i = s then c else 0) * (c * F i j s j) = c * (c * F i j i j) := by
    intro i j
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
    · intro s _ hs
      rw [if_neg (Ne.symm hs), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  simp only [h1, h2]
  simp only [Finset.mul_sum, mul_assoc]

/-- The matrices of the alternating tensor with its first colour fixed. -/
theorem so3Matrix_eq (i : Fin 3) :
    so3Matrix ℚ i = ![!![0, 0, 0; 0, 0, 1; 0, -1, 0], !![0, 0, -1; 0, 0, 0; 1, 0, 0],
      !![0, 1, 0; -1, 0, 0; 0, 0, 0]] i := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [so3Matrix, epsilon, epsilonInt]

/-- The trace of the product of the matrices of two basis vectors of the rotation algebra, taken
alternately twice. -/
theorem trace_so3Matrix_alternate (i j : Fin 3) :
    Matrix.trace (-so3Matrix ℚ i * -so3Matrix ℚ j * -so3Matrix ℚ i * -so3Matrix ℚ j) =
      if i = j then 2 else 0 := by
  rw [so3Matrix_eq, so3Matrix_eq]
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace, Fin.sum_univ_three]
  all_goals norm_num

/-- Value. For the rotation algebra with its trace form, the Lie algebra of the antisymmetric
matrices of size `N = 3` with the form `Tr(xy)` in its standard representation, the weight
system takes the value `3 = (N² - N) / 2` on the circle with one chord and the value
`3 / 2 = (N² - N) / 4` on two crossing chords. -/
theorem weightSystem_rotation_traceForm :
    rotation.weightSystem ℚ ((-2 : ℚ) • dotForm) (fun _ => 0)
        rotationAdMatrix (TangleSpace.of ℚ _ SmallDiagram.strut) = 3 ∧
      rotation.weightSystem ℚ ((-2 : ℚ) • dotForm) (fun _ => 0)
        rotationAdMatrix (TangleSpace.of ℚ _ SmallDiagram.crossedChords) = 3 / 2 := by
  have hm := isMetrized_smul MetrizedSanity.rotation_isMetrized_dotForm
    (by norm_num : (-2 : ℚ) ≠ 0)
  have hΩ : ∀ i j, casimirMatrix ((-2 : ℚ) • dotForm) (Pi.basisFun ℚ (Fin 3)) i j =
      if i = j then -1 / 2 else 0 := by
    intro i j
    rw [casimirMatrix_smul _ _ (by norm_num : (-2 : ℚ) ≠ 0), Matrix.smul_apply,
      casimirMatrix_rotation]
    split_ifs <;> norm_num
  have h01 : ((0 : ZMod 2) = 1) = False := by decide
  rw [weightSystem_strut ℚ hm rotationBasis isRepresentation_rotationAdMatrix,
    weightSystem_crossedChords ℚ hm rotationBasis isRepresentation_rotationAdMatrix]
  simp only [rotationBasis_basis, rotationBasis_degree, hΩ, supertrace_zero,
    rotationAdMatrix_basisFun, h01, false_and, if_false, one_mul]
  constructor
  · simp [Fin.sum_univ_three, Matrix.trace, Matrix.mul_apply, so3Matrix, epsilon, epsilonInt]
    norm_num
  · rw [sum_ite_mul_ite (-1 / 2 : ℚ) fun i j s t =>
      Matrix.trace (-so3Matrix ℚ i * -so3Matrix ℚ j * -so3Matrix ℚ s * -so3Matrix ℚ t)]
    simp only [trace_so3Matrix_alternate]
    simp
    norm_num

end TraceForm

section Default

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The product of the multiples of a list of matrices by a scalar. -/
theorem prod_map_smul (c : K) (l : List (Matrix κ κ K)) :
    (l.map fun M => c • M).prod = c ^ l.length • l.prod := by
  induction l with
  | nil => simp
  | cons M l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.prod_cons, List.length_cons, smul_mul_smul_comm,
      pow_succ']

/-- The sum over the labellings of the legs for a multiple of a linear map to the matrices: the
power of the multiplier with the number of the legs as exponent comes out. -/
theorem closedValue_smul (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (b : g.HomogeneousBasis ι) (ε : κ → ZMod 2) (ρ : L →ₗ[K] Matrix κ κ K) (c : K) {n m : ℕ}
    (D : Diagram (Fin n) (Fin m)) :
    g.closedValue B b ε (c • ρ) D = c ^ m * g.closedValue B b ε ρ D := by
  unfold closedValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : (List.ofFn fun i => (c • ρ) (b.basis (a i))) =
      (List.ofFn fun i => ρ (b.basis (a i))).map fun M => c • M := by
    rw [List.map_ofFn]
    rfl
  rw [h, prod_map_smul, List.length_ofFn, map_smul, smul_eq_mul]
  ring

/-- Non-example. Twice the adjoint representation of the rotation algebra is not a
representation. The weight system shows it: the tripod is the difference of the two chord
diagrams with two chords, and for a representation the value on the tripod would be multiplied
by `2 ^ 3` and the values on the two chord diagrams by `2 ^ 4`, while the value `6` of the
adjoint representation on the tripod is not zero. -/
theorem not_isRepresentation_two_smul_rotationAdMatrix :
    ¬rotation.IsRepresentation (fun _ : Fin 3 => (0 : ZMod 2)) ((2 : ℚ) • rotationAdMatrix) := by
  intro h
  have h1 := weightSystem_of ℚ MetrizedSanity.rotation_isMetrized_dotForm rotationBasis
    h SmallDiagram.tripod (Equiv.ofUnique Unit (Fin 1))
  have h2 := weightSystem_of ℚ MetrizedSanity.rotation_isMetrized_dotForm rotationBasis
    h SmallDiagram.parallelChords (Equiv.equivOfIsEmpty Empty (Fin 0))
  have h3 := weightSystem_of ℚ MetrizedSanity.rotation_isMetrized_dotForm rotationBasis
    h SmallDiagram.crossedChords (Equiv.equivOfIsEmpty Empty (Fin 0))
  rw [closedValue_smul] at h1 h2 h3
  have s1 := weightSystem_of ℚ MetrizedSanity.rotation_isMetrized_dotForm rotationBasis
    isRepresentation_rotationAdMatrix SmallDiagram.tripod
    (Equiv.ofUnique Unit (Fin 1))
  have s2 := weightSystem_of ℚ MetrizedSanity.rotation_isMetrized_dotForm rotationBasis
    isRepresentation_rotationAdMatrix SmallDiagram.parallelChords
    (Equiv.equivOfIsEmpty Empty (Fin 0))
  have s3 := weightSystem_of ℚ MetrizedSanity.rotation_isMetrized_dotForm rotationBasis
    isRepresentation_rotationAdMatrix SmallDiagram.crossedChords
    (Equiv.equivOfIsEmpty Empty (Fin 0))
  rw [← s1, weightSystem_rotation_tripod] at h1
  rw [← s2] at h2
  rw [← s3] at h3
  have k1 : rotation.weightSystem ℚ dotForm (fun _ => 0) ((2 : ℚ) • rotationAdMatrix)
      (TangleSpace.of ℚ _ SmallDiagram.tripod) = 2 ^ 3 * 6 := h1
  have k2 : rotation.weightSystem ℚ dotForm (fun _ => 0) ((2 : ℚ) • rotationAdMatrix)
      (TangleSpace.of ℚ _ SmallDiagram.parallelChords) =
      2 ^ 4 * rotation.weightSystem ℚ dotForm (fun _ => 0)
        rotationAdMatrix (TangleSpace.of ℚ _ SmallDiagram.parallelChords) := h2
  have k3 : rotation.weightSystem ℚ dotForm (fun _ => 0) ((2 : ℚ) • rotationAdMatrix)
      (TangleSpace.of ℚ _ SmallDiagram.crossedChords) =
      2 ^ 4 * rotation.weightSystem ℚ dotForm (fun _ => 0)
        rotationAdMatrix (TangleSpace.of ℚ _ SmallDiagram.crossedChords) := h3
  have ht := TangleSpace.of_tripod_eq_sub (k := ℚ)
  have h4 := congrArg (rotation.weightSystem ℚ dotForm (fun _ => 0)
    ((2 : ℚ) • rotationAdMatrix)) ht
  have h5 := congrArg (rotation.weightSystem ℚ dotForm (fun _ => 0)
    rotationAdMatrix) ht
  rw [map_sub] at h4 h5
  rw [weightSystem_rotation_tripod] at h5
  rw [k1, k2, k3] at h4
  linarith

/-- Degenerate case. For twice the adjoint representation of the rotation algebra, which is not
a representation, the weight system is the zero map. -/
theorem weightSystem_rotation_two_smul :
    rotation.weightSystem ℚ dotForm (fun _ => 0)
      ((2 : ℚ) • rotationAdMatrix) = 0 :=
  weightSystem_of_not_isRepresentation ℚ dotForm not_isRepresentation_two_smul_rotationAdMatrix

end Default

section Gl11

open LieSuperalgebraB.FormSanity

/-- Value. For `gl(1|1)` with the form `sTr(xy)`, in its defining representation on the super
vector space of dimension `1 + 1`, the weight system vanishes on the circle without chords: the
superdimension is `1 - 1`. With the trace in place of the supertrace the value would be `2`. -/
theorem weightSystem_gl11_empty :
    gl11.weightSystem ℚ strForm ![0, 1] LinearMap.id
      (TangleSpace.of ℚ _ (TangleDiagram.empty Unit)) = 0 := by
  rw [weightSystem_empty ℚ MetrizedSanity.gl11_isMetrized_strForm gl11Basis
    isRepresentation_id_gl11]
  simp [Matrix.supertrace, Fin.sum_univ_two, ZMod.val_one]

/-- Value. For `gl(1|1)` with the form `sTr(xy)` in its defining representation the weight system
vanishes on the circle with one chord: the Casimir element
`E₁₁ E₁₁ - E₂₂ E₂₂ + E₂₁ E₁₂ - E₁₂ E₂₁` acts as zero. -/
theorem weightSystem_gl11_strut :
    gl11.weightSystem ℚ strForm ![0, 1] LinearMap.id
      (TangleSpace.of ℚ _ SmallDiagram.strut) = 0 := by
  rw [weightSystem_strut ℚ MetrizedSanity.gl11_isMetrized_strForm gl11Basis
    isRepresentation_id_gl11]
  simp only [gl11Basis_basis, casimirMatrix_gl11, Fintype.sum_prod_type, Fin.sum_univ_two,
    stdBasis_eq_single, LinearMap.id_apply]
  simp [Matrix.supertrace, Fin.sum_univ_two, ZMod.val_one]

/-- Value. For `gl(1|1)` with the form `sTr(xy)` in its defining representation the weight system
vanishes on two crossing chords and on two chords side by side. -/
theorem weightSystem_gl11_chords :
    gl11.weightSystem ℚ strForm ![0, 1] LinearMap.id
        (TangleSpace.of ℚ _ SmallDiagram.crossedChords) = 0 ∧
      gl11.weightSystem ℚ strForm ![0, 1] LinearMap.id
        (TangleSpace.of ℚ _ SmallDiagram.parallelChords) = 0 := by
  rw [weightSystem_crossedChords ℚ MetrizedSanity.gl11_isMetrized_strForm gl11Basis
    isRepresentation_id_gl11, weightSystem_parallelChords ℚ MetrizedSanity.gl11_isMetrized_strForm
    gl11Basis isRepresentation_id_gl11]
  simp only [gl11Basis_basis, gl11Basis_degree, casimirMatrix_gl11, Fintype.sum_prod_type,
    Fin.sum_univ_two, stdBasis_eq_single, LinearMap.id_apply]
  constructor <;> simp [Matrix.supertrace, Fin.sum_univ_two, ZMod.val_one]

end Gl11

section GlN

variable (N : ℕ)

/-- The commutator of square matrices of size `N`, as a bilinear map. -/
def matrixCommutator : Matrix (Fin N) (Fin N) ℚ →ₗ[ℚ] Matrix (Fin N) (Fin N) ℚ →ₗ[ℚ]
    Matrix (Fin N) (Fin N) ℚ :=
  LinearMap.mul ℚ (Matrix (Fin N) (Fin N) ℚ) - (LinearMap.mul ℚ (Matrix (Fin N) (Fin N) ℚ)).flip

/-- The value of the commutator. -/
theorem matrixCommutator_apply (x y : Matrix (Fin N) (Fin N) ℚ) :
    matrixCommutator N x y = x * y - y * x :=
  rfl

/-- The Lie algebra `gl_N` of the square matrices of size `N` over the rationals with the
commutator, as a purely even Lie superalgebra. -/
def glN : LieSuperalgebraB ℚ (Matrix (Fin N) (Fin N) ℚ) :=
  ofBracket (matrixCommutator N) (fun x y => by simp [matrixCommutator_apply])
    (fun x y z => by
      simp only [matrixCommutator_apply]
      noncomm_ring)

/-- The form `⟨x, y⟩ = Tr(xy)` on the square matrices of size `N`. -/
def glTraceForm : LinearMap.BilinForm ℚ (Matrix (Fin N) (Fin N) ℚ) :=
  (LinearMap.mul ℚ (Matrix (Fin N) (Fin N) ℚ)).compr₂ (Matrix.traceLinearMap (Fin N) ℚ ℚ)

/-- The value of the form `Tr(xy)`. -/
theorem glTraceForm_apply (x y : Matrix (Fin N) (Fin N) ℚ) :
    glTraceForm N x y = Matrix.trace (x * y) :=
  rfl

/-- The trace of a matrix times a matrix unit is an entry of the matrix. -/
theorem trace_mul_single_one (x : Matrix (Fin N) (Fin N) ℚ) (i j : Fin N) :
    Matrix.trace (x * Matrix.single i j 1) = x j i := by
  simp [Matrix.trace_mul_single]

/-- Example. The Lie algebra `gl_N` is metrized by the form `Tr(xy)`. -/
theorem glN_isMetrized_glTraceForm : (glN N).IsMetrized (glTraceForm N) := by
  refine (MetrizedSanity.isMetrized_ofBracket_iff _ _ _ _).2 ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    ext i j
    have h := hx (Matrix.single j i 1)
    rw [glTraceForm_apply, trace_mul_single_one] at h
    exact h
  · intro y hy
    ext i j
    have h := hy (Matrix.single j i 1)
    rw [glTraceForm_apply, Matrix.trace_mul_comm, trace_mul_single_one] at h
    exact h
  · intro x y
    exact Matrix.trace_mul_comm x y
  · intro x y z
    simp only [glTraceForm_apply, matrixCommutator_apply, sub_mul, mul_sub, Matrix.trace_sub]
    rw [Matrix.mul_assoc x y z, Matrix.mul_assoc y x z, Matrix.trace_mul_comm y (x * z),
      Matrix.mul_assoc]

/-- Example. The matrix units, a homogeneous basis of `gl_N` all of whose vectors are even. -/
noncomputable def glNBasis : (glN N).HomogeneousBasis (Fin N × Fin N) where
  basis := Matrix.stdBasis ℚ (Fin N) (Fin N)
  degree _ := 0
  mem_part _ := mem_evenPart_zero _

/-- The vectors of the homogeneous basis of `gl_N`. -/
theorem glNBasis_basis : (glNBasis N).basis = Matrix.stdBasis ℚ (Fin N) (Fin N) :=
  rfl

/-- The degrees of the homogeneous basis of `gl_N`. -/
theorem glNBasis_degree (x : Fin N × Fin N) : (glNBasis N).degree x = 0 :=
  rfl

/-- The Casimir coefficients of the form `Tr(xy)` in the basis of the matrix units: the Casimir
tensor is the sum of the `E_ij ⊗ E_ji`. -/
theorem casimirMatrix_glN (x y : Fin N × Fin N) :
    casimirMatrix (glTraceForm N) (Matrix.stdBasis ℚ (Fin N) (Fin N)) x y =
      if y = x.swap then 1 else 0 := by
  have h : (LinearMap.BilinForm.toMatrix (Matrix.stdBasis ℚ (Fin N) (Fin N)) (glTraceForm N))⁻¹ =
      Matrix.of fun x y : Fin N × Fin N => if y = x.swap then (1 : ℚ) else 0 := by
    refine Matrix.inv_eq_right_inv ?_
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [Matrix.mul_apply]
    simp only [LinearMap.BilinForm.toMatrix_apply, Matrix.stdBasis_eq_single, glTraceForm_apply,
      Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (l, k)]
    · simp [Matrix.stdBasis_eq_single, Matrix.trace_single_mul, Matrix.single_apply, eq_comm,
        and_comm]
    · rintro ⟨a, b⟩ - hab
      rw [if_neg, mul_zero]
      intro h
      rw [Prod.swap_prod_mk] at h
      exact hab (Prod.ext (Prod.mk.inj h).2.symm (Prod.mk.inj h).1.symm)
    · intro h
      exact absurd (Finset.mem_univ _) h
  unfold casimirMatrix
  rw [h]
  rfl

/-- Example. The identity map is a representation of `gl_N`, the standard representation on the
purely even space of dimension `N`. -/
theorem isRepresentation_id_glN :
    (glN N).IsRepresentation (fun _ : Fin N => (0 : ZMod 2))
      (LinearMap.id : Matrix (Fin N) (Fin N) ℚ →ₗ[ℚ] _) := by
  refine ⟨fun i x hx => ?_, fun i j x y hx hy => ?_⟩
  · rcases zmod_two_cases i with rfl | rfl
    · intro a b hab
      exact absurd (add_zero _) hab
    · rw [eq_zero_of_mem_evenPart_one hx, map_zero]
      exact Submodule.zero_mem _
  · rcases zmod_two_cases i with rfl | rfl
    · rcases zmod_two_cases j with rfl | rfl
      · rw [ZMod.val_zero, zero_mul, pow_zero, one_smul]
        rfl
      · rw [eq_zero_of_mem_evenPart_one hy]
        simp
    · rw [eq_zero_of_mem_evenPart_one hx]
      simp

/-- The sum of the `E_ij M E_ji` over all matrix units is the trace of `M` times the identity. -/
theorem sum_stdBasis_mul_mul_stdBasis (M : Matrix (Fin N) (Fin N) ℚ) :
    ∑ x : Fin N × Fin N, Matrix.stdBasis ℚ (Fin N) (Fin N) x * M *
        Matrix.stdBasis ℚ (Fin N) (Fin N) x.swap =
      Matrix.trace M • (1 : Matrix (Fin N) (Fin N) ℚ) := by
  rw [Fintype.sum_prod_type]
  simp only [Prod.swap_prod_mk, Matrix.stdBasis_eq_single, Matrix.single_mul_mul_single, one_mul,
    mul_one]
  have h : ∀ i j : Fin N, Matrix.single i i (M j j) = M j j • Matrix.single i i (1 : ℚ) := by
    intro i j
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  simp only [h, ← Finset.sum_smul]
  rw [← Finset.smul_sum, Matrix.sum_single_one]
  rfl

/-- The Casimir element of `gl_N` in the standard representation: the sum of the `E_ij E_ji` is
`N` times the identity. -/
theorem sum_stdBasis_mul_stdBasis :
    ∑ x : Fin N × Fin N, Matrix.stdBasis ℚ (Fin N) (Fin N) x *
        Matrix.stdBasis ℚ (Fin N) (Fin N) x.swap = (N : ℚ) • (1 : Matrix (Fin N) (Fin N) ℚ) := by
  have h := sum_stdBasis_mul_mul_stdBasis N 1
  simpa [Matrix.trace_one] using h

/-- The trace of a matrix unit. -/
theorem trace_stdBasis (x : Fin N × Fin N) :
    Matrix.trace (Matrix.stdBasis ℚ (Fin N) (Fin N) x) = if x.1 = x.2 then 1 else 0 := by
  obtain ⟨i, j⟩ := x
  rw [Matrix.stdBasis_eq_single]
  by_cases h : i = j
  · subst h
    simp
  · simp [h, Matrix.trace_single_eq_of_ne _ _ _ h]

/-- A sum over four matrix units weighted by the Casimir coefficients of two chords. -/
theorem sum_casimir_glN (σ τ : Fin N × Fin N → Fin N × Fin N)
    (F : Fin N × Fin N → Fin N × Fin N → Fin N × Fin N → Fin N × Fin N → ℚ) :
    ∑ i, ∑ j, ∑ s, ∑ t, ((if s = σ i then (1 : ℚ) else 0) * (if t = τ j then 1 else 0)) *
      F i j s t = ∑ i, ∑ j, F i j (σ i) (τ j) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (σ i)]
  · rw [Finset.sum_eq_single (τ j)]
    · simp
    · intro t _ ht
      simp [ht]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro s _ hs
    simp [hs]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Value. For `gl_N` with the form `Tr(xy)` in its standard representation the weight system
takes the value `N` on the circle without chords. -/
theorem weightSystem_glN_empty :
    (glN N).weightSystem ℚ (glTraceForm N) (fun _ => 0)
      LinearMap.id (TangleSpace.of ℚ _ (TangleDiagram.empty Unit)) = N := by
  rw [weightSystem_empty ℚ (glN_isMetrized_glTraceForm N) (glNBasis N)
    (isRepresentation_id_glN N), supertrace_zero]
  simp

/-- Value. For `gl_N` with the form `Tr(xy)` in its standard representation the weight system
takes the value `N ^ 2` on the circle with one chord: doubling the chord gives two curves. -/
theorem weightSystem_glN_strut :
    (glN N).weightSystem ℚ (glTraceForm N) (fun _ => 0)
      LinearMap.id (TangleSpace.of ℚ _ SmallDiagram.strut) = (N : ℚ) ^ 2 := by
  rw [weightSystem_strut ℚ (glN_isMetrized_glTraceForm N) (glNBasis N)
    (isRepresentation_id_glN N)]
  simp only [glNBasis_basis, casimirMatrix_glN, supertrace_zero, LinearMap.id_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Matrix.trace_sum, sum_stdBasis_mul_stdBasis]
  simp [Matrix.trace_smul, Matrix.trace_one, sq]

/-- Value. For `gl_N` with the form `Tr(xy)` in its standard representation the weight system
takes the value `N` on two crossing chords, where doubling the chords gives one curve, and the
value `N ^ 3` on two chords side by side, where it gives three curves. -/
theorem weightSystem_glN_chords :
    (glN N).weightSystem ℚ (glTraceForm N) (fun _ => 0)
        LinearMap.id (TangleSpace.of ℚ _ SmallDiagram.crossedChords) = N ∧
      (glN N).weightSystem ℚ (glTraceForm N) (fun _ => 0)
        LinearMap.id (TangleSpace.of ℚ _ SmallDiagram.parallelChords) = (N : ℚ) ^ 3 := by
  rw [weightSystem_crossedChords ℚ (glN_isMetrized_glTraceForm N) (glNBasis N)
    (isRepresentation_id_glN N), weightSystem_parallelChords ℚ (glN_isMetrized_glTraceForm N)
    (glNBasis N) (isRepresentation_id_glN N)]
  have h01 : ((0 : ZMod 2) = 1) = False := by decide
  simp only [glNBasis_basis, glNBasis_degree, h01, false_and, if_false, one_mul, casimirMatrix_glN,
    supertrace_zero, LinearMap.id_apply]
  constructor
  · rw [sum_casimir_glN N Prod.swap Prod.swap fun i j s t =>
      Matrix.trace (Matrix.stdBasis ℚ (Fin N) (Fin N) i * Matrix.stdBasis ℚ (Fin N) (Fin N) j *
        Matrix.stdBasis ℚ (Fin N) (Fin N) s * Matrix.stdBasis ℚ (Fin N) (Fin N) t)]
    have h1 : ∀ j : Fin N × Fin N, (∑ i : Fin N × Fin N,
        Matrix.trace (Matrix.stdBasis ℚ (Fin N) (Fin N) i * Matrix.stdBasis ℚ (Fin N) (Fin N) j *
          Matrix.stdBasis ℚ (Fin N) (Fin N) i.swap *
          Matrix.stdBasis ℚ (Fin N) (Fin N) j.swap)) = if j.1 = j.2 then 1 else 0 := by
      intro j
      rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_stdBasis_mul_mul_stdBasis, Matrix.smul_mul,
        Matrix.one_mul, Matrix.trace_smul, trace_stdBasis, trace_stdBasis]
      obtain ⟨c, d⟩ := j
      by_cases hcd : c = d
      · simp [hcd]
      · simp [hcd]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h1 j, Fintype.sum_prod_type]
    simp
  · have h2 : ∀ i : Fin N × Fin N, (∑ j : Fin N × Fin N, ∑ s : Fin N × Fin N,
        ∑ t : Fin N × Fin N, ((if j = i.swap then (1 : ℚ) else 0) * if t = s.swap then 1 else 0) *
          Matrix.trace (Matrix.stdBasis ℚ (Fin N) (Fin N) i *
            Matrix.stdBasis ℚ (Fin N) (Fin N) j * Matrix.stdBasis ℚ (Fin N) (Fin N) s *
            Matrix.stdBasis ℚ (Fin N) (Fin N) t)) =
        Matrix.trace (Matrix.stdBasis ℚ (Fin N) (Fin N) i *
          Matrix.stdBasis ℚ (Fin N) (Fin N) i.swap * ((N : ℚ) • 1)) := by
      intro i
      rw [Finset.sum_eq_single i.swap]
      · rw [← sum_stdBasis_mul_stdBasis, Finset.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_eq_single s.swap]
        · simp [Matrix.mul_assoc]
        · intro t _ ht
          simp [ht]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · intro j _ hj
        simp [hj]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← Matrix.trace_sum, ← Finset.sum_mul,
      sum_stdBasis_mul_stdBasis]
    simp [Matrix.trace_smul, Matrix.trace_one]
    ring

/-- Value. For `gl_N` with the form `Tr(xy)` in its standard representation the weight system
takes the value `N ^ 3 - N` on the tripod with its three legs on the Wilson loop: the two
resolutions of the trivalent vertex give three curves and one curve, with opposite signs. -/
theorem weightSystem_glN_tripod :
    (glN N).weightSystem ℚ (glTraceForm N) (fun _ => 0)
      LinearMap.id (TangleSpace.of ℚ _ SmallDiagram.tripod) = (N : ℚ) ^ 3 - N := by
  rw [TangleSpace.of_tripod_eq_sub, map_sub, (weightSystem_glN_chords N).1,
    (weightSystem_glN_chords N).2]

end GlN

section Sl2

/-- The bracket of `sl_2` in the coordinates of the basis `h, e, f`: `[h, e] = 2e`,
`[h, f] = -2f` and `[e, f] = h`. -/
def sl2Bracket : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun x y => ![x 1 * y 2 - x 2 * y 1, 2 * (x 0 * y 1 - x 1 * y 0), 2 * (x 2 * y 0 - x 0 * y 2)])
    (fun x x' y => by
      ext i
      fin_cases i <;> simp <;> ring)
    (fun c x y => by
      ext i
      fin_cases i <;> simp <;> ring)
    (fun x y y' => by
      ext i
      fin_cases i <;> simp <;> ring)
    (fun c x y => by
      ext i
      fin_cases i <;> simp <;> ring)

/-- The bracket of `sl_2` in coordinates. -/
theorem sl2Bracket_apply (x y : Fin 3 → ℚ) :
    sl2Bracket x y =
      ![x 1 * y 2 - x 2 * y 1, 2 * (x 0 * y 1 - x 1 * y 0), 2 * (x 2 * y 0 - x 0 * y 2)] :=
  rfl

/-- The Lie algebra `sl_2` over the rationals in the basis `h, e, f`, as a purely even Lie
superalgebra. -/
def sl2 : LieSuperalgebraB ℚ (Fin 3 → ℚ) :=
  ofBracket sl2Bracket
    (fun x y => by
      rw [sl2Bracket_apply, sl2Bracket_apply]
      ext i
      fin_cases i <;> simp <;> ring)
    (fun x y z => by
      simp only [sl2Bracket_apply]
      ext i
      fin_cases i <;> simp <;> ring)

/-- The form `⟨x, y⟩ = Tr(xy)` of `sl_2` in the basis `h, e, f`: `⟨h, h⟩ = 2` and
`⟨e, f⟩ = 1`. -/
def sl2Form : LinearMap.BilinForm ℚ (Fin 3 → ℚ) :=
  Matrix.toBilin' !![2, 0, 0; 0, 0, 1; 0, 1, 0]

/-- The value of the form of `sl_2` in coordinates. -/
theorem sl2Form_apply (v w : Fin 3 → ℚ) :
    sl2Form v w = 2 * v 0 * w 0 + v 1 * w 2 + v 2 * w 1 := by
  simp [sl2Form, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

/-- Example. The form `Tr(xy)` metrizes `sl_2`. -/
theorem sl2_isMetrized_sl2Form : sl2.IsMetrized sl2Form := by
  refine (MetrizedSanity.isMetrized_ofBracket_iff _ _ _ _).2 ⟨⟨fun x hx => ?_, fun y hy => ?_⟩,
    fun x y => ?_, fun x y z => ?_⟩
  · have h0 := hx ![1, 0, 0]
    have h1 := hx ![0, 0, 1]
    have h2 := hx ![0, 1, 0]
    rw [sl2Form_apply] at h0 h1 h2
    simp at h0 h1 h2
    funext k
    fin_cases k <;> simp [h0, h1, h2]
  · have h0 := hy ![1, 0, 0]
    have h1 := hy ![0, 0, 1]
    have h2 := hy ![0, 1, 0]
    rw [sl2Form_apply] at h0 h1 h2
    simp at h0 h1 h2
    funext k
    fin_cases k <;> simp [h0, h1, h2]
  · rw [sl2Form_apply, sl2Form_apply]
    ring
  · rw [sl2Form_apply, sl2Form_apply, sl2Bracket_apply, sl2Bracket_apply]
    simp
    ring

/-- Example. The basis `h, e, f` of `sl_2`, a homogeneous basis all of whose vectors are even. -/
noncomputable def sl2Basis : sl2.HomogeneousBasis (Fin 3) where
  basis := Pi.basisFun ℚ (Fin 3)
  degree _ := 0
  mem_part _ := mem_evenPart_zero _

/-- The standard representation of `sl_2` on the plane: the matrices of trace zero. -/
def sl2Rep : (Fin 3 → ℚ) →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ where
  toFun v := !![v 0, v 1; v 2, -v 0]
  map_add' v w := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [add_comm]
  map_smul' c v := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp

/-- The matrix of an element of `sl_2` in the standard representation. -/
theorem sl2Rep_apply (v : Fin 3 → ℚ) : sl2Rep v = !![v 0, v 1; v 2, -v 0] :=
  rfl

/-- Example. The standard representation of `sl_2` is a representation on the purely even
plane. -/
theorem isRepresentation_sl2Rep :
    sl2.IsRepresentation (fun _ : Fin 2 => (0 : ZMod 2)) sl2Rep := by
  refine ⟨fun i x hx => ?_, fun i j x y hx hy => ?_⟩
  · rcases zmod_two_cases i with rfl | rfl
    · intro a b hab
      exact absurd (add_zero _) hab
    · rw [eq_zero_of_mem_evenPart_one hx, map_zero]
      exact Submodule.zero_mem _
  · rcases zmod_two_cases i with rfl | rfl
    · rcases zmod_two_cases j with rfl | rfl
      · rw [ZMod.val_zero, zero_mul, pow_zero, one_smul]
        change sl2Rep (sl2Bracket x y) = _
        rw [sl2Rep_apply, sl2Rep_apply, sl2Rep_apply, sl2Bracket_apply]
        ext a b
        fin_cases a <;> fin_cases b <;> simp <;> ring
      · rw [eq_zero_of_mem_evenPart_one hy]
        simp
    · rw [eq_zero_of_mem_evenPart_one hx]
      simp

/-- The Casimir coefficients of the form `Tr(xy)` of `sl_2` in the basis `h, e, f`: the Casimir
tensor is `h ⊗ h / 2 + e ⊗ f + f ⊗ e`. -/
theorem casimirMatrix_sl2 :
    casimirMatrix sl2Form (Pi.basisFun ℚ (Fin 3)) = !![1 / 2, 0, 0; 0, 0, 1; 0, 1, 0] := by
  have h : LinearMap.BilinForm.toMatrix (Pi.basisFun ℚ (Fin 3)) sl2Form =
      !![2, 0, 0; 0, 0, 1; 0, 1, 0] := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, sl2Form_apply]
    fin_cases i <;> fin_cases j <;> simp
  unfold casimirMatrix
  rw [h]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Value. For `sl_2` with the form `Tr(xy)` in its standard representation the weight system
takes the value `2` on the circle without chords, the dimension of the plane. -/
theorem weightSystem_sl2_empty :
    sl2.weightSystem ℚ sl2Form (fun _ => 0) sl2Rep
      (TangleSpace.of ℚ _ (TangleDiagram.empty Unit)) = 2 := by
  rw [weightSystem_empty ℚ sl2_isMetrized_sl2Form sl2Basis isRepresentation_sl2Rep,
    supertrace_zero]
  simp

/-- Value. For `sl_2` with the form `Tr(xy)` in its standard representation the weight system
takes the value `3` on the circle with one chord: the Casimir element `hh / 2 + ef + fe` acts on
the plane as `3 / 2` times the identity, and its trace is `3`. -/
theorem weightSystem_sl2_strut :
    sl2.weightSystem ℚ sl2Form (fun _ => 0) sl2Rep
      (TangleSpace.of ℚ _ SmallDiagram.strut) = 3 := by
  rw [weightSystem_strut ℚ sl2_isMetrized_sl2Form sl2Basis isRepresentation_sl2Rep]
  change ∑ i, ∑ j, casimirMatrix sl2Form (Pi.basisFun ℚ (Fin 3)) i j *
    Matrix.supertrace (fun _ : Fin 2 => (0 : ZMod 2))
      (sl2Rep (Pi.basisFun ℚ (Fin 3) i) * sl2Rep (Pi.basisFun ℚ (Fin 3) j)) = 3
  rw [casimirMatrix_sl2]
  simp [Fin.sum_univ_three, supertrace_zero, sl2Rep_apply, Matrix.trace, Fin.sum_univ_two]
  norm_num

/-- Value. For `sl_2` with the form `Tr(xy)` in its standard representation, where the Casimir
element `c` acts as `3 / 2`, the weight system takes the value `9 / 2` on two chords side by
side, the trace of `c ^ 2`, and the value `-3 / 2` on two crossing chords, the trace of
`c (c - 2)`. -/
theorem weightSystem_sl2_chords :
    sl2.weightSystem ℚ sl2Form (fun _ => 0) sl2Rep
        (TangleSpace.of ℚ _ SmallDiagram.parallelChords) = 9 / 2 ∧
      sl2.weightSystem ℚ sl2Form (fun _ => 0) sl2Rep
        (TangleSpace.of ℚ _ SmallDiagram.crossedChords) = -3 / 2 := by
  rw [weightSystem_crossedChords ℚ sl2_isMetrized_sl2Form sl2Basis isRepresentation_sl2Rep,
    weightSystem_parallelChords ℚ sl2_isMetrized_sl2Form sl2Basis isRepresentation_sl2Rep]
  have h01 : ((0 : ZMod 2) = 1) = False := by decide
  have hb : sl2Basis.basis = Pi.basisFun ℚ (Fin 3) := rfl
  have hd : ∀ i, sl2Basis.degree i = 0 := fun _ => rfl
  simp only [hb, hd, h01, false_and, if_false, one_mul, casimirMatrix_sl2, supertrace_zero]
  constructor
  · simp [Fin.sum_univ_three, sl2Rep_apply, Matrix.trace, Fin.sum_univ_two]
    norm_num
  · simp [Fin.sum_univ_three, sl2Rep_apply, Matrix.trace, Fin.sum_univ_two]
    norm_num

end Sl2

section NotMultiplicative

/-- Property. The weight system of a representation is not multiplicative in general: for
`gl_2` in its standard representation the value `8` on two chords side by side, the square of the
diagram with one chord in the algebra of chord diagrams, is not the square `16` of the value `4`
on one chord. -/
theorem weightSystem_glN_two_parallelChords_ne :
    (glN 2).weightSystem ℚ (glTraceForm 2) (fun _ => 0) LinearMap.id
        (TangleSpace.of ℚ _ SmallDiagram.parallelChords) ≠
      (glN 2).weightSystem ℚ (glTraceForm 2) (fun _ => 0) LinearMap.id
          (TangleSpace.of ℚ _ SmallDiagram.strut) *
        (glN 2).weightSystem ℚ (glTraceForm 2) (fun _ => 0) LinearMap.id
          (TangleSpace.of ℚ _ SmallDiagram.strut) := by
  rw [(weightSystem_glN_chords 2).2, weightSystem_glN_strut]
  norm_num

end NotMultiplicative

section Mercedes

open TangleDiagram TangleInsertionSanity

variable {K : Type*} [Field K] [Algebra ℚ K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {ε : κ → ZMod 2}
  {ρ : L →ₗ[K] Matrix κ κ K}

/-- The linear form on the coordinates of a tensor with three factors that applies the matrices
of `ρ` to the factors and takes the supertrace of the product. -/
noncomputable def closeThree (b : Module.Basis ι K L) (ε : κ → ZMod 2)
    (ρ : L →ₗ[K] Matrix κ κ K) : ((Fin 3 → ι) → K) →ₗ[K] K :=
  ∑ a : Fin 3 → ι, Matrix.supertrace ε (List.ofFn fun i => ρ (b (a i))).prod •
    (LinearMap.proj a : ((Fin 3 → ι) → K) →ₗ[K] K)

omit [Algebra ℚ K] [DecidableEq ι] in
/-- The value of the linear form `closeThree`. -/
theorem closeThree_apply (b : Module.Basis ι K L) (f : (Fin 3 → ι) → K) :
    closeThree b ε ρ f =
      ∑ a : Fin 3 → ι, f a * Matrix.supertrace ε (List.ofFn fun i => ρ (b (a i))).prod := by
  simp [closeThree, LinearMap.sum_apply, mul_comm]

/-- The linear map that puts a graph with three numbered legs on the Wilson loop, the legs being
met in the order `0, 1, 2`; a graph with a trivalent vertex that no chain of edges joins to a leg
goes to zero. -/
noncomputable def closeOnLoop : Space ℚ (Fin 3) →ₗ[ℚ] ClosedSpace ℚ :=
  TangleSpace.ofGraph (fun _ : Unit => SiteKind.circle) mercedesDiagram

/-- The vertex action of `u` on the Mercedes-Benz diagram is `u` itself, a combination of graphs
with three legs, put on the Wilson loop. -/
theorem mercedesAct_eq_closeOnLoop (u : Lambda) : mercedesAct u = closeOnLoop (Lambda.val u) :=
  congrArg (TangleSpace.ofGraph (fun _ : Unit => SiteKind.circle) mercedesDiagram)
    (Diagram.tripod_insertAt (Lambda.val_mem_conn u))

/-- Value. The weight system on a graph with three legs, all of whose trivalent vertices are
joined to legs, put on the Wilson loop with the legs in the order `0, 1, 2`: the sum over the
labellings of the legs of the coefficient of the tensor of the graph times the supertrace of the
product of the three matrices. -/
theorem weightSystem_closeOnLoop_of (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hρ : g.IsRepresentation ε ρ) {n : ℕ} (E : Diagram (Fin n) (Fin 3))
    (hl : ∀ v : Fin n, ∃ l : Fin 3, E.Linked (Sum.inl v) (Sum.inr l)) :
    g.weightSystem ℚ B ε ρ (closeOnLoop (Space.of ℚ n E)) = g.closedValue B b ε ρ E := by
  have e1 : closeOnLoop (Space.of ℚ n E) = TangleSpace.of ℚ (fun _ : Unit => SiteKind.circle)
      ⟨Fin n, Fin 3, E, mercedesDiagram.legs, mercedesDiagram.legs_nodup,
        mercedesDiagram.legs_disjoint, mercedesDiagram.legs_cover, hl⟩ := by
    rw [← Diagram.cls_fin (R := ℚ) n E]
    exact TangleSpace.ofGraph_cls (fun _ : Unit => SiteKind.circle) mercedesDiagram E hl
  rw [e1, weightSystem_of ℚ h b hρ _ (Equiv.refl (Fin n))]
  refine congrArg (g.closedValue B b ε ρ (n := n) (m := 3)) ?_
  set D' : TangleDiagram Unit := ⟨Fin n, Fin 3, E, mercedesDiagram.legs,
    mercedesDiagram.legs_nodup, mercedesDiagram.legs_disjoint, mercedesDiagram.legs_cover, hl⟩
    with hD'
  have hs : ∀ l : Fin 3, D'.legIndex.symm l = l := by
    intro l
    fin_cases l <;> rfl
  have hx : ∀ x : Fin 3, D'.legIndex x = x := fun x =>
    (D'.legIndex.symm_apply_eq.mp (hs x)).symm
  have he : ∀ y : HalfEdge (Fin n) (Fin 3),
      (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.refl (Fin 3))) D'.legIndex) y =
        y := by
    rintro (⟨v, i⟩ | l)
    · rfl
    · exact congrArg Sum.inr (hx l)
  have he' : ∀ y : HalfEdge (Fin n) (Fin 3),
      (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.refl (Fin 3)))
        D'.legIndex).symm y = y := fun y => (Equiv.symm_apply_eq _).mpr (he y).symm
  refine Diagram.ext fun x => ?_
  rw [Diagram.map_pair]
  exact (he _).trans (congrArg E.pair (he' x))

/-- The weight system on a combination of connected graphs with three legs, put on the Wilson
loop: the matrices of the representation are applied to the three factors of its tensor and the
supertrace of the product is taken. -/
theorem weightSystem_closeOnLoop (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hρ : g.IsRepresentation ε ρ) {x : Space ℚ (Fin 3)} (hx : x ∈ connSubmodule ℚ (Fin 3)) :
    g.weightSystem ℚ B ε ρ (closeOnLoop x) =
      closeThree b.basis ε ρ (g.diagramTensor ℚ B b 3 x) := by
  have key : Set.EqOn ((g.weightSystem ℚ B ε ρ).comp closeOnLoop)
      (((closeThree b.basis ε ρ).restrictScalars ℚ).comp (g.diagramTensor ℚ B b 3))
      (connSubmodule ℚ (Fin 3)) := by
    refine LinearMap.eqOn_span ?_
    rintro x ⟨n', D', hD', rfl⟩
    show g.weightSystem ℚ B ε ρ (closeOnLoop (Space.of ℚ n' D')) =
      closeThree b.basis ε ρ (g.diagramTensor ℚ B b 3 (Space.of ℚ n' D'))
    have hT : g.diagramTensor ℚ B b 3 (Space.of ℚ n' D') = g.tensorCoeff B b D' := by
      unfold diagramTensor
      rw [dif_pos h]
      exact Space.lift_of _ _ _ _ n' D'
    rw [hT, closeThree_apply]
    exact weightSystem_closeOnLoop_of h b hρ D' fun v => ⟨(0 : Fin 3), hD'.2 _ _⟩
  exact key hx

/-- Property. The vertex action of `Λ` multiplies the weight systems by the same scalar as the
tensors: if the vertex action of `u` multiplies the tensors of all connected diagrams with a
trivalent vertex by `c`, in the coordinates of a homogeneous basis, then the weight system of
every representation takes on `u · t₁` the value `c` times its value on the Mercedes-Benz
diagram `t₁`. -/
theorem weightSystem_mercedesAct_of_forall (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hρ : g.IsRepresentation ε ρ) {u : Lambda}
    {c : K} (hc : ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c • g.diagramTensor ℚ B b m (Space.of ℚ n D)) :
    g.weightSystem ℚ B ε ρ (mercedesAct u) = c * g.weightSystem ℚ B ε ρ (mercedesAct 1) := by
  have h1 : g.diagramTensor ℚ B b 3 (Lambda.val u) =
      c • g.diagramTensor ℚ B b 3 (Lambda.val 1) := by
    have h2 := hc 3 1 Diagram.tripod Diagram.tripod_connected one_pos
    rwa [← Diagram.cls_fin (R := ℚ), Lambda.act_tripod, ← Lambda.val_one] at h2
  rw [mercedesAct_eq_closeOnLoop, mercedesAct_eq_closeOnLoop,
    weightSystem_closeOnLoop h b hρ (Lambda.val_mem_conn u),
    weightSystem_closeOnLoop h b hρ (Lambda.val_mem_conn 1), h1, map_smul, smul_eq_mul]

end Mercedes

end ClosedWeightSystemSanity

end LieSuperalgebraB
