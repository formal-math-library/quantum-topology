/-
Tests for the Lie algebra of a complex linear algebraic group, the Lie algebra of a subgroup
inside it, and the character lattice.
-/
import Canon.Lemmas.Checks.AlgebraicGroup.NormalSubgroup
import Canon.Lemmas.LinearAlgebraicGroup.Adjoint
import Canon.Lemmas.LinearAlgebraicGroup.Differential
import Canon.Lemmas.LinearAlgebraicGroup.DualNumbers
import Canon.Lemmas.LinearAlgebraicGroup.JordanParts
import Canon.LinearAlgebraicGroup.LieAlgebra
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Tests for `LinearAlgebraicGroup.lieAlgebra`, `lieSubalgebra` and `characterLattice`

For every Zariski closed subgroup of `GL n ℂ` the matrices whose exponential curve stays in the
group are exactly the tangent space at `1`, which is the kernel of the reduction from the points
with values in the dual numbers and the fibre over `1` of `Hom(ℂ[G], ℂ[ε])`, with the bracket of
left invariant derivations; a discrete group shows that the group has to be Zariski closed.  The Lie
algebras of the full group, of the trivial group, of the diagonal torus, of `SL n ℂ`, of a unipotent
group and of finite, orthogonal and symplectic groups are computed, and the Lie algebra of a
subgroup inside that of the group is compared with them.  The Lie algebra is stable under
conjugation and contains the Jordan parts of its elements, normal subgroups correspond to ideals,
and rational representations have differentials.

For the diagonal tori of `GL n ℂ` and of `SL n ℂ` it is a Cartan subalgebra: abelian, equal to its
centraliser and to its normaliser, of dimension `n` and `n - 1`; for a unipotent subgroup of
`SL 2 ℂ` it is not.  The character lattice of `GL 1 ℂ` is found to consist of the integer multiples of the
entry, that of the diagonal torus of `GL n ℂ` of the integer combinations of the diagonal entries,
that of the diagonal torus of `SL n ℂ` of the linear forms with integer values on the coroots.  The
normaliser of the latter torus for `n = 2` has the same Lie algebra and no character with a non-zero
differential, and a unipotent group has no rational character besides the trivial one.
-/

namespace LinearAlgebraicGroup

open scoped Matrix.Norms.L2Operator

attribute [local instance] LieRing.ofAssociativeRing

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Topology in
/-- The common zero set of a set of regular functions is closed for the Zariski topology. -/
theorem isClosed_of_eq_zeroSet {G : Subgroup (GL n ℂ)}
    (hG : ∃ S ⊆ (regularFunctions n ℂ : Set (GL n ℂ → ℂ)),
      (G : Set (GL n ℂ)) = {g | ∀ f ∈ S, f g = 0}) :
    IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ)) := by
  obtain ⟨S, hS, hU⟩ := hG
  refine (AlgebraicSet.isClosed_iff (regularFunctions n ℂ) _).2
    ⟨{f | (f : GL n ℂ → ℂ) ∈ S}, ?_⟩
  rw [hU]
  ext g
  exact ⟨fun hg f hf => hg _ hf, fun hg f hf => hg ⟨f, hS hf⟩ hf⟩

/-- **Exponential curves and dual numbers.**  For every linear algebraic group `G`, that is, a
subgroup of `GL n ℂ` which is the set of common zeros of a set of regular functions, the tangent
space at the identity, given by the points of `G` with values in the dual numbers, consists exactly
of the matrices `X` such that `exp (t X)` lies in `G` for every real number `t`. -/
theorem mem_tangentSpace_iff_forall_exp_mem {G : Subgroup (GL n ℂ)}
    (hG : ∃ S ⊆ (regularFunctions n ℂ : Set (GL n ℂ → ℂ)),
      (G : Set (GL n ℂ)) = {g | ∀ f ∈ S, f g = 0}) (X : Matrix n n ℂ) :
    X ∈ FurtherNotions.tangentSpace G ↔
      ∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n ℂ) = NormedSpace.exp (t • X) :=
  FurtherNotions.TangentSpace.exists_iff_forall_exp_mem (isClosed_of_eq_zeroSet hG)

/-- **The Lie algebra is the tangent space** at the identity, for every linear algebraic group. -/
theorem coe_lieAlgebra_eq_tangentSpace {G : Subgroup (GL n ℂ)}
    (hG : ∃ S ⊆ (regularFunctions n ℂ : Set (GL n ℂ → ℂ)),
      (G : Set (GL n ℂ)) = {g | ∀ f ∈ S, f g = 0}) :
    (lieAlgebra G : Set (Matrix n n ℂ)) = FurtherNotions.tangentSpace G := by
  ext X
  exact FurtherNotions.TangentSpace.mem_lieSpan_iff (isClosed_of_eq_zeroSet hG)

/-- **The exponential description.**  For every linear algebraic group the Lie algebra consists
exactly of the matrices `X` such that `exp (t X)` lies in the group for every real number `t`. -/
theorem mem_lieAlgebra_iff_forall_exp_mem {G : Subgroup (GL n ℂ)}
    (hG : ∃ S ⊆ (regularFunctions n ℂ : Set (GL n ℂ → ℂ)),
      (G : Set (GL n ℂ)) = {g | ∀ f ∈ S, f g = 0}) (X : Matrix n n ℂ) :
    X ∈ lieAlgebra G ↔ ∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n ℂ) = NormedSpace.exp (t • X) :=
  (Set.ext_iff.1 (coe_lieAlgebra_eq_tangentSpace hG) X).trans
    (mem_tangentSpace_iff_forall_exp_mem hG X)

/-- The tangent space depends only on the regular functions that vanish on the group, that is, on
its closure in the Zariski topology. -/
theorem tangentSpace_eq_of_forall_vanishing_iff {G G' : Subgroup (GL n ℂ)}
    (h : ∀ f ∈ regularFunctions n ℂ, (∀ g ∈ G, f g = 0) ↔ ∀ g ∈ G', f g = 0) :
    FurtherNotions.tangentSpace G = FurtherNotions.tangentSpace G' := by
  have key : ∀ I J : Ideal (regularFunctions n ℂ), I = J →
      {X : Matrix n n ℂ | ∃ x : (regularFunctions n ℂ ⧸ I) →ₐ[ℂ] DualNumber ℂ,
        (∀ f : regularFunctions n ℂ, TrivSqZeroExt.fst (x (Ideal.Quotient.mk _ f)) =
          (f : GL n ℂ → ℂ) 1) ∧
        ∀ i j, TrivSqZeroExt.snd (x (Ideal.Quotient.mk _ ⟨_, entry_mem_regularFunctions ℂ i j⟩)) =
          X i j} =
      {X : Matrix n n ℂ | ∃ x : (regularFunctions n ℂ ⧸ J) →ₐ[ℂ] DualNumber ℂ,
        (∀ f : regularFunctions n ℂ, TrivSqZeroExt.fst (x (Ideal.Quotient.mk _ f)) =
          (f : GL n ℂ → ℂ) 1) ∧
        ∀ i j, TrivSqZeroExt.snd (x (Ideal.Quotient.mk _ ⟨_, entry_mem_regularFunctions ℂ i j⟩)) =
          X i j} := by
    rintro I _ rfl
    rfl
  exact key _ _ (Ideal.ext fun f => h f f.2)

/-- The matrices of a subgroup are the matrices of its elements. -/
theorem mem_matrices_iff (G : Subgroup (GL n ℂ)) (A : Matrix n n ℂ) :
    A ∈ matrices G ↔ ∃ g ∈ G, (g : Matrix n n ℂ) = A :=
  Iff.rfl

/-- A matrix whose one-parameter group lies in `G` belongs to the Lie algebra of `G`. -/
theorem mem_lieAlgebra_of_forall_exp_mem (G : Subgroup (GL n ℂ)) (X : Matrix n n ℂ)
    (h : ∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n ℂ) = NormedSpace.exp (t • X)) : X ∈ lieAlgebra G :=
  LieSubalgebra.subset_lieSpan h

/-- The Lie algebra of `G` lies in every Lie algebra of matrices that contains the matrices whose
one-parameter group lies in `G`. -/
theorem lieAlgebra_le_iff (G : Subgroup (GL n ℂ)) (K : LieSubalgebra ℂ (Matrix n n ℂ)) :
    lieAlgebra G ≤ K ↔
      ∀ X : Matrix n n ℂ, (∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n ℂ) = NormedSpace.exp (t • X)) →
        X ∈ K :=
  LieSubalgebra.lieSpan_le

/-- A larger group has a larger Lie algebra. -/
theorem lieAlgebra_mono {G G' : Subgroup (GL n ℂ)} (h : G ≤ G') : lieAlgebra G ≤ lieAlgebra G' :=
  LieSubalgebra.lieSpan_mono fun _ hX t => (hX t).imp fun _ hg => ⟨h hg.1, hg.2⟩

/-- When the matrices whose one-parameter group lies in `G` already form a Lie algebra of
matrices, that Lie algebra is the Lie algebra of `G`. -/
theorem lieAlgebra_eq_of_forall_mem_iff (G : Subgroup (GL n ℂ))
    (K : LieSubalgebra ℂ (Matrix n n ℂ))
    (hK : ∀ X : Matrix n n ℂ,
      X ∈ K ↔ ∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n ℂ) = NormedSpace.exp (t • X)) :
    lieAlgebra G = K :=
  le_antisymm ((lieAlgebra_le_iff G K).2 fun X hX => (hK X).2 hX)
    fun X hX => mem_lieAlgebra_of_forall_exp_mem G X ((hK X).1 hX)

/-- The Lie algebra of the full group `GL n ℂ` consists of all matrices. -/
theorem lieAlgebra_top : lieAlgebra (⊤ : Subgroup (GL n ℂ)) = ⊤ := by
  rw [eq_top_iff]
  intro X _
  refine mem_lieAlgebra_of_forall_exp_mem ⊤ X fun t => ?_
  obtain ⟨g, hg⟩ := Matrix.isUnit_exp (t • X)
  exact ⟨g, Subgroup.mem_top g, hg⟩

/-- The Lie algebra of the trivial group is zero. -/
theorem lieAlgebra_bot : lieAlgebra (⊥ : Subgroup (GL n ℂ)) = ⊥ := by
  rw [eq_bot_iff, lieAlgebra_le_iff]
  intro X hX
  have h1 : (fun t : ℝ => NormedSpace.exp (t • X)) = fun _ => (1 : Matrix n n ℂ) := by
    funext t
    obtain ⟨g, hg, hgt⟩ := hX t
    rw [← hgt, Subgroup.mem_bot.1 hg, Units.val_one]
  have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  rw [h1] at h2
  exact (LieSubalgebra.mem_bot _).2 (h2.unique (hasDerivAt_const (0 : ℝ) (1 : Matrix n n ℂ)))

open TrivSqZeroExt in
/-- **The notion for linear algebraic groups.**  For a subgroup cut out by regular functions, that
is, Zariski closed, the Lie algebra is the kernel of `G(ℂ[ε]) → G(ℂ)`: the matrices `X` such that
some homomorphism of algebras from the regular functions to the dual numbers kills the functions
vanishing on `G`, has constant part the evaluation at `1` and has the entries of `X` as `ε`-parts
at the matrix entries. -/
theorem lieAlgebra_eq_kernel_dualNumber {G : Subgroup (GL n ℂ)}
    (hG : ∃ S ⊆ (regularFunctions n ℂ : Set (GL n ℂ → ℂ)),
      (G : Set (GL n ℂ)) = {g | ∀ f ∈ S, f g = 0}) (X : Matrix n n ℂ) :
    X ∈ lieAlgebra G ↔ ∃ φ : regularFunctions n ℂ →ₐ[ℂ] DualNumber ℂ,
      (∀ f : regularFunctions n ℂ, fst (φ f) = (f : GL n ℂ → ℂ) 1) ∧
      (∀ f : regularFunctions n ℂ, (∀ g ∈ G, (f : GL n ℂ → ℂ) g = 0) → φ f = 0) ∧
      ∀ i j, snd (φ ⟨_, entry_mem_regularFunctions ℂ i j⟩) = X i j :=
  mem_lieAlgebra_iff_exists_dualNumber (isClosed_of_eq_zeroSet hG) X

/-- The algebra `ℂ[G]` of a subgroup `G` of `GL n ℂ`: the restrictions to `G` of the regular
functions, that is, of the polynomials in the matrix entries and the inverse determinant. -/
noncomputable def coordinateAlgebra (G : Subgroup (GL n ℂ)) : Subalgebra ℂ (G → ℂ) :=
  (regularFunctions n ℂ).map (AlgHom.pi fun g : G => Pi.evalAlgHom ℂ _ (g : GL n ℂ))

/-- The restriction to `G` of a regular function, as a member of the algebra of `G`. -/
noncomputable def restrictRegular (G : Subgroup (GL n ℂ)) :
    regularFunctions n ℂ →ₐ[ℂ] coordinateAlgebra G :=
  ((AlgHom.pi fun g : G => Pi.evalAlgHom ℂ _ (g : GL n ℂ)).comp
    (regularFunctions n ℂ).val).codRestrict (coordinateAlgebra G)
    fun f => ⟨f, f.2, rfl⟩

theorem restrictRegular_surjective (G : Subgroup (GL n ℂ)) :
    Function.Surjective (restrictRegular G) := by
  rintro ⟨_, f, hf, rfl⟩
  exact ⟨⟨f, hf⟩, rfl⟩

open TrivSqZeroExt in
/-- **The tangent space at the identity.**  For a group cut out by regular functions the Lie
algebra is the fibre over `1` of `Hom(ℂ[G], ℂ[ε]) → Hom(ℂ[G], ℂ)`: a matrix `X` belongs to it
exactly when one, and then only one, homomorphism `ℂ[G] → ℂ[ε]` lies over the evaluation at `1`
and has `X i j` as `ε`-part at the entry `(i, j)`. -/
theorem mem_lieAlgebra_iff_existsUnique_coordinateAlgebra_hom {G : Subgroup (GL n ℂ)}
    (hG : ∃ S ⊆ (regularFunctions n ℂ : Set (GL n ℂ → ℂ)),
      (G : Set (GL n ℂ)) = {g | ∀ f ∈ S, f g = 0}) (X : Matrix n n ℂ) :
    X ∈ lieAlgebra G ↔ ∃! ψ : coordinateAlgebra G →ₐ[ℂ] DualNumber ℂ,
      (∀ u : coordinateAlgebra G, fst (ψ u) = (u : G → ℂ) 1) ∧
      ∀ i j, snd (ψ (restrictRegular G ⟨_, entry_mem_regularFunctions ℂ i j⟩)) = X i j := by
  constructor
  · intro hX
    obtain ⟨φ, hfst, hker, hent⟩ := (lieAlgebra_eq_kernel_dualNumber hG X).1 hX
    have hle : RingHom.ker (restrictRegular G).toRingHom ≤ RingHom.ker φ.toRingHom := by
      intro f hf
      exact hker f fun g hg => congrFun (congrArg Subtype.val hf) ⟨g, hg⟩
    let ψ := AlgHom.liftOfSurjective (restrictRegular G) (restrictRegular_surjective G) φ hle
    have hψ : ∀ f, ψ (restrictRegular G f) = φ f := fun f =>
      AlgHom.liftOfSurjective_apply _ _ _ _ f
    refine ⟨ψ, ⟨fun u => ?_, fun i j => by rw [hψ, hent]⟩, fun ψ' ⟨hfst', hent'⟩ => ?_⟩
    · obtain ⟨f, rfl⟩ := restrictRegular_surjective G u
      rw [hψ, hfst]
      rfl
    · have h : ψ'.comp (restrictRegular G) = φ := dualNumber_point_ext fun i j => by
        ext
        · exact (hfst' _).trans (hfst ⟨_, entry_mem_regularFunctions ℂ i j⟩).symm
        · exact (hent' i j).trans (hent i j).symm
      refine AlgHom.ext fun u => ?_
      obtain ⟨f, rfl⟩ := restrictRegular_surjective G u
      rw [hψ, ← h]
      rfl
  · rintro ⟨ψ, ⟨hfst, hent⟩, -⟩
    refine (lieAlgebra_eq_kernel_dualNumber hG X).2
      ⟨ψ.comp (restrictRegular G), fun f => hfst _, fun f hf => ?_, hent⟩
    have h0 : restrictRegular G f = 0 := Subtype.ext (funext fun g => hf g g.2)
    rw [AlgHom.comp_apply, h0, map_zero]

open TrivSqZeroExt in
/-- Conversely every point of `Hom(ℂ[G], ℂ[ε])` over the identity comes from the Lie algebra, so
that the Lie algebra is in bijection with the tangent space at `1`. -/
theorem snd_entry_mem_lieAlgebra {G : Subgroup (GL n ℂ)}
    (hG : ∃ S ⊆ (regularFunctions n ℂ : Set (GL n ℂ → ℂ)),
      (G : Set (GL n ℂ)) = {g | ∀ f ∈ S, f g = 0})
    (ψ : coordinateAlgebra G →ₐ[ℂ] DualNumber ℂ)
    (hψ : ∀ u : coordinateAlgebra G, fst (ψ u) = (u : G → ℂ) 1) :
    (Matrix.of fun i j =>
      snd (ψ (restrictRegular G ⟨_, entry_mem_regularFunctions ℂ i j⟩))) ∈ lieAlgebra G :=
  (lieAlgebra_eq_kernel_dualNumber hG _).2 ⟨ψ.comp (restrictRegular G), fun f => hψ _,
    fun f hf => by
      have h0 : restrictRegular G f = 0 := Subtype.ext (funext fun g => hf g g.2)
      rw [AlgHom.comp_apply, h0, map_zero],
    fun i j => rfl⟩

/-- The left invariant derivations of the regular functions bracket as the matrices do: the
derivation of the commutator `X Y - Y X` is the commutator of the derivations of `X` and `Y`. -/
theorem rightDeriv_commutator (X Y : Matrix n n ℂ) (f : regularFunctions n ℂ) :
    rightDeriv (X * Y - Y * X) f =
      rightDeriv X (rightDeriv Y f) - rightDeriv Y (rightDeriv X f) := by
  let S : Subalgebra ℂ (regularFunctions n ℂ) :=
    { carrier := {f | rightDeriv (X * Y - Y * X) f =
        rightDeriv X (rightDeriv Y f) - rightDeriv Y (rightDeriv X f)}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        simp only [rightDeriv_mul, map_add, ha, hb]
        ring
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        simp only [map_add, ha, hb]
        abel
      algebraMap_mem' := fun c => by
        simp [Algebra.algebraMap_eq_smul_one, rightDeriv_one] }
  have hvec : ∀ a v, vectorFunction a v ∈ S := fun a v => by
    change rightDeriv (X * Y - Y * X) _ = rightDeriv X (rightDeriv Y _) - rightDeriv Y (rightDeriv X _)
    simp [rightDeriv_vectorFunction, Matrix.mulVec_mulVec, Matrix.sub_mulVec]
  let d : regularFunctions n ℂ := ⟨_, det_mem_regularFunctions ℂ⟩
  let e : regularFunctions n ℂ := ⟨_, det_inv_mem_regularFunctions ℂ⟩
  have hde : d * e = 1 := Subtype.ext (funext fun g =>
    mul_inv_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero)
  have hd : d ∈ S := by
    have hs : d = ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) •
        ∏ i, vectorFunction (σ i) (Pi.single i (1 : ℂ)) := by
      refine Subtype.ext (funext fun g => ?_)
      simp [d, vectorFunction_apply, Matrix.det_apply']
    rw [hs]
    exact Subalgebra.sum_mem _ fun σ _ =>
      Subalgebra.smul_mem _ (Subalgebra.prod_mem _ fun i _ => hvec _ _) _
  have he : e ∈ S := by
    have hΔ : ∀ a b : regularFunctions n ℂ,
        rightDeriv (X * Y - Y * X) (a * b) -
          (rightDeriv X (rightDeriv Y (a * b)) - rightDeriv Y (rightDeriv X (a * b))) =
        (rightDeriv (X * Y - Y * X) a - (rightDeriv X (rightDeriv Y a) -
          rightDeriv Y (rightDeriv X a))) * b +
        a * (rightDeriv (X * Y - Y * X) b - (rightDeriv X (rightDeriv Y b) -
          rightDeriv Y (rightDeriv X b))) := fun a b => by
      simp only [rightDeriv_mul, map_add]
      ring
    have h1 := hΔ d e
    rw [hde, show rightDeriv (X * Y - Y * X) d - (rightDeriv X (rightDeriv Y d) -
      rightDeriv Y (rightDeriv X d)) = 0 from sub_eq_zero.2 hd] at h1
    simp only [rightDeriv_one, map_zero, sub_self, zero_mul, zero_add] at h1
    change rightDeriv (X * Y - Y * X) e = rightDeriv X (rightDeriv Y e) - rightDeriv Y (rightDeriv X e)
    refine sub_eq_zero.1 ?_
    calc _ = (d * e) * (rightDeriv (X * Y - Y * X) e -
            (rightDeriv X (rightDeriv Y e) - rightDeriv Y (rightDeriv X e))) := by
          rw [hde, one_mul]
      _ = 0 := by rw [mul_comm d e, mul_assoc, ← h1, mul_zero]
  have hS : S = ⊤ :=
    eq_top_of_vectorFunction_mem (s := Set.univ) Submodule.span_univ (fun a v _ => hvec a v) he
  exact show f ∈ S from hS ▸ Algebra.mem_top

/-- **The bracket.**  The bracket of the Lie algebra of `G` is the one of left invariant
derivations, `δ_[A,B] = δ_A ∘ δ_B - δ_B ∘ δ_A`. -/
theorem rightDeriv_lie (G : Subgroup (GL n ℂ)) (A B : lieAlgebra G) (f : regularFunctions n ℂ) :
    rightDeriv ((⁅A, B⁆ : lieAlgebra G) : Matrix n n ℂ) f =
      rightDeriv (A : Matrix n n ℂ) (rightDeriv (B : Matrix n n ℂ) f) -
        rightDeriv (B : Matrix n n ℂ) (rightDeriv (A : Matrix n n ℂ) f) := by
  rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
  exact rightDeriv_commutator _ _ f

/-- **A finite group, connected or not, has Lie algebra zero.** -/
theorem lieAlgebra_finite_group_eq_bot (G : Subgroup (GL n ℂ)) [Finite G] : lieAlgebra G = ⊥ :=
  lieAlgebra_eq_bot_of_finite G

/-- **The adjoint action.**  Conjugation by an element of `G` preserves its Lie algebra. -/
theorem conj_mem_lieAlgebra_self (G : Subgroup (GL n ℂ)) {g : GL n ℂ} (hg : g ∈ G)
    {X : Matrix n n ℂ} (hX : X ∈ lieAlgebra G) :
    (g : Matrix n n ℂ) * X * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) ∈ lieAlgebra G :=
  conj_mem_lieAlgebra_of_mem G hg hX

/-- **A normal subgroup has an ideal as Lie algebra.**  If the algebraic group `G` normalises the
algebraic subgroup `N`, the bracket of the Lie algebra of `G` maps that of `N` to itself. -/
theorem lie_mem_lieAlgebra_of_normalizes {G N : Subgroup (GL n ℂ)}
    (hG : ∃ S ⊆ (regularFunctions n ℂ : Set (GL n ℂ → ℂ)),
      (G : Set (GL n ℂ)) = {g | ∀ f ∈ S, f g = 0})
    (hN : ∀ g ∈ G, ∀ u ∈ N, g * u * g⁻¹ ∈ N) {X Y : Matrix n n ℂ}
    (hX : X ∈ lieAlgebra G) (hY : Y ∈ lieAlgebra N) : X * Y - Y * X ∈ lieAlgebra N := by
  have hconj : ∀ g ∈ G, ∀ Z ∈ lieAlgebra N,
      (g : Matrix n n ℂ) * Z * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) ∈ lieAlgebra N := by
    intro g hg Z hZ
    have hNN : ∀ u ∈ N, g * u * g⁻¹ ∈ N := hN g hg
    induction hZ using LieSubalgebra.lieSpan_induction with
    | mem x hx =>
      refine mem_lieAlgebra_of_forall_exp_mem N _ fun t => ?_
      obtain ⟨u, hu, hut⟩ := hx t
      refine ⟨g * u * g⁻¹, hNN u hu, ?_⟩
      have hut' : (u : Matrix n n ℂ) = NormedSpace.exp (t • x) := hut
      rw [show t • ((g : Matrix n n ℂ) * x * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ)) =
        (g : Matrix n n ℂ) * (t • x) * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) by
          rw [Matrix.mul_smul, Matrix.smul_mul], Matrix.exp_units_conj, ← hut']
      rfl
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, add_mul]; exact add_mem hx hy
    | smul a x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact LieSubalgebra.smul_mem _ a hx
    | lie x y _ _ hx hy =>
      have h := LieSubalgebra.lie_mem _ hx hy
      rw [LieRing.of_associative_ring_bracket] at h
      rw [LieRing.of_associative_ring_bracket, mul_sub, sub_mul]
      simpa [mul_assoc] using h
  have hmem : ∀ s : ℝ,
      NormedSpace.exp (s • X) * Y * NormedSpace.exp (s • (-X)) ∈ lieAlgebra N := by
    intro s
    have hX' := (mem_lieAlgebra_iff_of_isClosed_zariski (isClosed_of_eq_zeroSet hG) X).1 hX
    obtain ⟨g, hg, hgs⟩ := hX' s
    have hinv : ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (s • (-X)) := by
      have hgs' : (g : Matrix n n ℂ) = NormedSpace.exp (s • X) := hgs
      rw [Matrix.coe_units_inv, hgs', smul_neg, Matrix.exp_neg]
    rw [← hgs, ← hinv]
    exact hconj g hg Y hY
  exact (lieAlgebra N).toSubmodule.closed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_exp_mul_mul_exp_neg X Y).tendsto_slope
    (Filter.Eventually.of_forall fun s => by
      rw [slope, sub_zero, vsub_eq_sub]
      have h0 : NormedSpace.exp ((0 : ℝ) • X) * Y * NormedSpace.exp ((0 : ℝ) • (-X)) = Y := by
        simp
      have h1 : NormedSpace.exp (s • X) * Y * NormedSpace.exp (s • (-X)) - Y ∈
          (lieAlgebra N).toSubmodule := sub_mem (hmem s) hY
      simp only [h0]
      rw [← Complex.coe_smul]
      exact Submodule.smul_mem _ _ h1)

/-- **Normal subgroups and ideals.**  Let `H ≤ G` be connected linear algebraic groups.  Then `H` is
normal in `G` exactly when its Lie algebra is an ideal of that of `G`. -/
theorem normal_iff_lie_mem_lieSubalgebra {G H : Subgroup (GL n ℂ)}
    (hG : ∃ S ⊆ (regularFunctions n ℂ : Set (GL n ℂ → ℂ)),
      (G : Set (GL n ℂ)) = {g | ∀ f ∈ S, f g = 0})
    (hH : ∃ S ⊆ (regularFunctions n ℂ : Set (GL n ℂ → ℂ)),
      (H : Set (GL n ℂ)) = {g | ∀ f ∈ S, f g = 0})
    (hGc : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
    (hHc : @IsConnected _ (zariskiTopology n ℂ) (H : Set (GL n ℂ))) (h : H ≤ G) :
    (∀ g ∈ G, ∀ u ∈ H, g * u * g⁻¹ ∈ H) ↔
      ∀ X Y : lieAlgebra G, Y ∈ lieSubalgebra G H → ⁅X, Y⁆ ∈ lieSubalgebra G H :=
  Checks.AlgebraicGroup.normal_iff_lie_mem (isClosed_of_eq_zeroSet hG) hGc
    (isClosed_of_eq_zeroSet hH) hHc h

/-- **The Jordan decomposition.**  Every matrix `X` of the Lie algebra of a linear algebraic group
is the sum of a diagonalisable matrix `s` and a nilpotent matrix `N` of this Lie algebra that
commute with each other. -/
theorem exists_jordan_parts_of_mem_lieAlgebra {G : Subgroup (GL n ℂ)}
    (hG : ∃ S ⊆ (regularFunctions n ℂ : Set (GL n ℂ → ℂ)),
      (G : Set (GL n ℂ)) = {g | ∀ f ∈ S, f g = 0}) {X : Matrix n n ℂ} (hX : X ∈ lieAlgebra G) :
    ∃ s ∈ lieAlgebra G, ∃ N ∈ lieAlgebra G, X = s + N ∧ s * N = N * s ∧ IsNilpotent N ∧
      ⨆ μ, Module.End.eigenspace (Matrix.toLin' s) μ = ⊤ := by
  obtain ⟨s, N, hs, hN, hX, hss, hNn, hc, -⟩ := exists_jordan_parts (isClosed_of_eq_zeroSet hG) hX
  exact ⟨s, hs, N, hN, hX, hc, hNn, hss⟩

/-- **The differential of a rational representation** of an algebraic group is a homomorphism of
Lie algebras on the Lie algebra of the group. -/
theorem exists_lieHom_differential {G : Subgroup (GL n ℂ)}
    (hG : ∃ S ⊆ (regularFunctions n ℂ : Set (GL n ℂ → ℂ)),
      (G : Set (GL n ℂ)) = {g | ∀ f ∈ S, f g = 0})
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (R : Representation ℂ G V) (hR : IsRational G R) :
    ∃ ρ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V, IsDifferential G R ρ :=
  hR.exists_lieHom_isDifferential (isClosed_of_eq_zeroSet hG)

open scoped Matrix in
/-- The group of the invertible matrices that preserve the bilinear form of the matrix `J`: an
orthogonal group for a symmetric `J`, a symplectic group for an antisymmetric one. -/
def formSubgroup (J : Matrix n n ℂ) : Subgroup (GL n ℂ) where
  carrier := {g | (g : Matrix n n ℂ)ᵀ * J * (g : Matrix n n ℂ) = J}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.transpose_mul] at ha hb ⊢
    calc (b : Matrix n n ℂ)ᵀ * (a : Matrix n n ℂ)ᵀ * J * ((a : Matrix n n ℂ) * b)
        = (b : Matrix n n ℂ)ᵀ * ((a : Matrix n n ℂ)ᵀ * J * a) * b := by simp only [mul_assoc]
      _ = J := by rw [ha, hb]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have h1 : (a : Matrix n n ℂ) * ((a⁻¹ : GL n ℂ) : Matrix n n ℂ) = 1 := Units.mul_inv a
    calc ((a⁻¹ : GL n ℂ) : Matrix n n ℂ)ᵀ * J * ((a⁻¹ : GL n ℂ) : Matrix n n ℂ)
        = ((a : Matrix n n ℂ) * ((a⁻¹ : GL n ℂ) : Matrix n n ℂ))ᵀ * J *
            ((a : Matrix n n ℂ) * ((a⁻¹ : GL n ℂ) : Matrix n n ℂ)) := by
          rw [Matrix.transpose_mul]
          nth_rewrite 1 [← ha]
          simp only [mul_assoc]
      _ = J := by rw [h1]; simp

open scoped Matrix in
/-- **Orthogonal and symplectic groups.**  The Lie algebra of the group of a bilinear form `J`,
which need not be connected, consists of the matrices `X` with `Xᵀ J + J X = 0`. -/
theorem mem_lieAlgebra_formSubgroup_iff (J X : Matrix n n ℂ) :
    X ∈ lieAlgebra (formSubgroup J) ↔ Xᵀ * J + J * X = 0 := by
  constructor
  · intro hX
    induction hX using LieSubalgebra.lieSpan_induction with
    | mem x hx =>
      have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • xᵀ) * J * NormedSpace.exp (t • x))
          (xᵀ * J + J * x) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • xᵀ)) xᵀ 0 := by
          simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) xᵀ (0 : ℝ)
        have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • x)) x 0 := by
          simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) x (0 : ℝ)
        have h3 := (h1.mul_const J).fun_mul h2
        simpa using h3
      have hc : (fun t : ℝ => NormedSpace.exp (t • xᵀ) * J * NormedSpace.exp (t • x)) =
          fun _ => J := by
        funext t
        obtain ⟨g, hg, hgt⟩ := hx t
        have hgt' : (g : Matrix n n ℂ) = NormedSpace.exp (t • x) := hgt
        rw [← Matrix.transpose_smul, Matrix.exp_transpose, ← hgt']
        exact hg
      rw [hc] at hd
      exact hd.unique (hasDerivAt_const 0 J)
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Matrix.transpose_add, add_mul, mul_add, add_add_add_comm, hx, hy, add_zero]
    | smul a x _ hx =>
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]
    | lie x y _ _ hx hy =>
      have ex : xᵀ * J = -(J * x) := eq_neg_of_add_eq_zero_left hx
      have ey : yᵀ * J = -(J * y) := eq_neg_of_add_eq_zero_left hy
      have e : yᵀ * xᵀ * J = J * y * x ∧ xᵀ * yᵀ * J = J * x * y := by
        constructor
        · rw [mul_assoc, ex, mul_neg, ← mul_assoc, ey, neg_mul, neg_neg]
        · rw [mul_assoc, ey, mul_neg, ← mul_assoc, ex, neg_mul, neg_neg]
      rw [LieRing.of_associative_ring_bracket, Matrix.transpose_sub, Matrix.transpose_mul,
        Matrix.transpose_mul, sub_mul, e.1, e.2, mul_sub, ← mul_assoc, ← mul_assoc]
      abel
  · intro hX
    refine mem_lieAlgebra_of_forall_exp_mem _ X fun t => ?_
    obtain ⟨g, hg⟩ := Matrix.isUnit_exp (t • X)
    refine ⟨g, ?_, hg⟩
    have ex : (t • X)ᵀ * J = J * -(t • X) := by
      rw [Matrix.transpose_smul, Matrix.smul_mul, eq_neg_of_add_eq_zero_left hX, mul_neg,
        Matrix.mul_smul, smul_neg]
    have hs : SemiconjBy J (-(t • X)) (t • X)ᵀ := ex.symm
    let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
    have h : J * NormedSpace.exp (-(t • X)) = NormedSpace.exp ((t • X)ᵀ) * J := hs.exp_right
    change (g : Matrix n n ℂ)ᵀ * J * (g : Matrix n n ℂ) = J
    rw [hg, ← Matrix.exp_transpose, ← h, mul_assoc,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • X)).neg_left, neg_add_cancel,
      NormedSpace.exp_zero, mul_one]

/-- An element of the Lie algebra of `G` lies in `lieSubalgebra G T` exactly when, as a matrix,
it lies in the Lie algebra of `T`. -/
theorem mem_lieSubalgebra_iff (G T : Subgroup (GL n ℂ)) (X : lieAlgebra G) :
    X ∈ lieSubalgebra G T ↔ (X : Matrix n n ℂ) ∈ lieAlgebra T :=
  Iff.rfl

/-- A larger subgroup has a larger Lie algebra inside that of `G`. -/
theorem lieSubalgebra_mono (G : Subgroup (GL n ℂ)) {T T' : Subgroup (GL n ℂ)} (h : T ≤ T') :
    lieSubalgebra G T ≤ lieSubalgebra G T' :=
  fun _ hX => lieAlgebra_mono h hX

/-- For a subgroup `T` of `G`, every matrix in the Lie algebra of `T` is an element of
`lieSubalgebra G T`. -/
theorem exists_mem_lieSubalgebra_of_mem_lieAlgebra {G T : Subgroup (GL n ℂ)} (h : T ≤ G)
    (X : Matrix n n ℂ) (hX : X ∈ lieAlgebra T) :
    ∃ Y : lieAlgebra G, Y ∈ lieSubalgebra G T ∧ (Y : Matrix n n ℂ) = X :=
  ⟨⟨X, lieAlgebra_mono h hX⟩, hX, rfl⟩

/-- Taking the whole group for the subgroup gives the whole Lie algebra. -/
theorem lieSubalgebra_self (G : Subgroup (GL n ℂ)) : lieSubalgebra G G = ⊤ := by
  rw [eq_top_iff]
  intro X _
  exact X.2

/-- Taking the trivial group for the subgroup gives zero. -/
theorem lieSubalgebra_bot (G : Subgroup (GL n ℂ)) : lieSubalgebra G ⊥ = ⊥ := by
  rw [eq_bot_iff]
  intro X hX
  have h : (X : Matrix n n ℂ) ∈ lieAlgebra (⊥ : Subgroup (GL n ℂ)) := hX
  rw [lieAlgebra_bot, LieSubalgebra.mem_bot] at h
  exact (LieSubalgebra.mem_bot _).2 (Subtype.ext h)

end General

section Torus

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real-linear function of matrices that is constant along the one-parameter group of `X`
vanishes at `X`: its derivative at `t = 0` is its value at `X`. -/
theorem linearMap_apply_eq_zero_of_exp_const (L : Matrix n n ℂ →ₗ[ℝ] ℂ) (X : Matrix n n ℂ) (c : ℂ)
    (h : ∀ t : ℝ, L (NormedSpace.exp (t • X)) = c) : L X = 0 := by
  have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  have h3 : HasDerivAt (fun t : ℝ => L (NormedSpace.exp (t • X))) (L X) 0 :=
    (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt 0 h2
  have h4 : (fun t : ℝ => L (NormedSpace.exp (t • X))) = fun _ => c := funext h
  rw [h4] at h3
  exact h3.unique (hasDerivAt_const 0 c)

/-- The product of two diagonal matrices is diagonal. -/
theorem isDiag_mul {A B : Matrix n n ℂ} (hA : A.IsDiag) (hB : B.IsDiag) : (A * B).IsDiag := by
  rw [← hA.diagonal_diag, ← hB.diagonal_diag, Matrix.diagonal_mul_diagonal]
  exact Matrix.isDiag_diagonal _

/-- The diagonal torus of `GL n ℂ`: the invertible matrices that are diagonal. -/
def diagonalSubgroup (n : Type*) [Fintype n] [DecidableEq n] : Subgroup (GL n ℂ) where
  carrier := {g | (g : Matrix n n ℂ).IsDiag}
  mul_mem' := fun {a b} ha hb => by
    change ((a * b : GL n ℂ) : Matrix n n ℂ).IsDiag
    rw [Units.val_mul]
    exact isDiag_mul ha hb
  one_mem' := Matrix.isDiag_one
  inv_mem' := fun {a} ha => by
    change ((a⁻¹ : GL n ℂ) : Matrix n n ℂ).IsDiag
    intro i j hij
    have h1 : ((a : Matrix n n ℂ) * ((a⁻¹ : GL n ℂ) : Matrix n n ℂ)) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have ha' : (a : Matrix n n ℂ).IsDiag := ha
    rw [← ha'.diagonal_diag] at h1
    have h2 := congrFun (congrFun h1 i) j
    have h3 := congrFun (congrFun h1 i) i
    rw [Matrix.diagonal_mul, Matrix.one_apply_ne hij] at h2
    rw [Matrix.diagonal_mul, Matrix.one_apply_eq] at h3
    rcases mul_eq_zero.1 h2 with h | h
    · rw [h, zero_mul] at h3
      exact absurd h3 zero_ne_one
    · exact h

/-- The diagonal matrices, a Lie algebra of matrices. -/
def diagonalMatrices (n : Type*) [Fintype n] [DecidableEq n] : LieSubalgebra ℂ (Matrix n n ℂ) where
  carrier := {X | X.IsDiag}
  add_mem' := fun hX hY => hX.add hY
  zero_mem' := Matrix.isDiag_zero
  smul_mem' := fun c _ hX => hX.smul c
  lie_mem' := fun {X Y} hX hY => by
    change (X * Y - Y * X).IsDiag
    exact (isDiag_mul hX hY).sub (isDiag_mul hY hX)

/-- The one-parameter group of a diagonal matrix lies in the diagonal torus. -/
theorem exists_mem_diagonalSubgroup_exp (X : Matrix n n ℂ) (hX : X.IsDiag) (t : ℝ) :
    ∃ g ∈ diagonalSubgroup n, (g : Matrix n n ℂ) = NormedSpace.exp (t • X) := by
  obtain ⟨g, hg⟩ := Matrix.isUnit_exp (t • X)
  refine ⟨g, ?_, hg⟩
  change (g : Matrix n n ℂ).IsDiag
  rw [hg, ← hX.diagonal_diag, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  exact Matrix.isDiag_diagonal _

/-- **The torus.** The Lie algebra of the diagonal torus consists of the diagonal matrices. -/
theorem mem_lieAlgebra_diagonalSubgroup_iff (X : Matrix n n ℂ) :
    X ∈ lieAlgebra (diagonalSubgroup n) ↔ X.IsDiag := by
  constructor
  · intro hX
    have hle : lieAlgebra (diagonalSubgroup n) ≤ diagonalMatrices n := by
      rw [lieAlgebra_le_iff]
      intro Y hY i j hij
      refine linearMap_apply_eq_zero_of_exp_const (Matrix.entryLinearMap ℝ ℂ i j) Y 0 fun t => ?_
      obtain ⟨g, hg, hgt⟩ := hY t
      rw [← hgt]
      exact hg hij
    exact hle hX
  · intro hX
    exact mem_lieAlgebra_of_forall_exp_mem _ X (exists_mem_diagonalSubgroup_exp X hX)

/-- Inside the Lie algebra of `GL n ℂ`, the Lie algebra of the diagonal torus consists of the
diagonal matrices. -/
theorem mem_lieSubalgebra_top_diagonalSubgroup_iff (X : lieAlgebra (⊤ : Subgroup (GL n ℂ))) :
    X ∈ lieSubalgebra ⊤ (diagonalSubgroup n) ↔ (X : Matrix n n ℂ).IsDiag :=
  mem_lieAlgebra_diagonalSubgroup_iff (X : Matrix n n ℂ)

/-- The Lie algebra of the diagonal torus inside that of `GL n ℂ` is abelian. -/
theorem lie_eq_zero_of_mem_lieSubalgebra_top_diagonalSubgroup
    (X Y : lieSubalgebra (⊤ : Subgroup (GL n ℂ)) (diagonalSubgroup n)) : ⁅X, Y⁆ = 0 := by
  obtain ⟨⟨A, hA⟩, hA'⟩ := X
  obtain ⟨⟨B, hB⟩, hB'⟩ := Y
  have hAd : A.IsDiag := (mem_lieAlgebra_diagonalSubgroup_iff A).1 hA'
  have hBd : B.IsDiag := (mem_lieAlgebra_diagonalSubgroup_iff B).1 hB'
  apply Subtype.ext
  apply Subtype.ext
  change A * B - B * A = 0
  rw [← hAd.diagonal_diag, ← hBd.diagonal_diag, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, sub_eq_zero]
  congr 1
  funext i
  exact mul_comm _ _

/-- A matrix whose commutator with every diagonal matrix of trace zero is diagonal is itself
diagonal. -/
theorem isDiag_of_forall_isDiag_lie (X : Matrix n n ℂ)
    (h : ∀ d : n → ℂ, ∑ i, d i = 0 →
      (Matrix.diagonal d * X - X * Matrix.diagonal d).IsDiag) : X.IsDiag := by
  intro i j hij
  have h1 : (Matrix.diagonal (Pi.single i 1 - Pi.single j 1) * X -
      X * Matrix.diagonal (Pi.single i 1 - Pi.single j 1) : Matrix n n ℂ) i j = 0 :=
    h (Pi.single i 1 - Pi.single j 1) (by simp [Finset.sum_sub_distrib]) hij
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at h1
  simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij,
    Pi.single_eq_of_ne hij.symm] at h1
  linear_combination h1 / 2

/-- **The centraliser in `gl n`.** Inside the Lie algebra of `GL n ℂ`, the Lie algebra of the
diagonal torus is its own centraliser: an element of the Lie algebra of `GL n ℂ` belongs to it
exactly when its bracket with every element of it vanishes. -/
theorem mem_lieSubalgebra_top_diagonalSubgroup_iff_forall_lie_eq_zero
    (X : lieAlgebra (⊤ : Subgroup (GL n ℂ))) :
    X ∈ lieSubalgebra ⊤ (diagonalSubgroup n) ↔
      ∀ H ∈ lieSubalgebra (⊤ : Subgroup (GL n ℂ)) (diagonalSubgroup n), ⁅H, X⁆ = 0 := by
  constructor
  · intro hX H hH
    exact congrArg Subtype.val
      (lie_eq_zero_of_mem_lieSubalgebra_top_diagonalSubgroup ⟨H, hH⟩ ⟨X, hX⟩)
  · intro h
    refine (mem_lieSubalgebra_top_diagonalSubgroup_iff X).2
      (isDiag_of_forall_isDiag_lie _ fun d _ => ?_)
    have h1 := h ⟨Matrix.diagonal d, by
      rw [lieAlgebra_top]
      exact LieSubalgebra.mem_top _⟩
      ((mem_lieAlgebra_diagonalSubgroup_iff _).2 (Matrix.isDiag_diagonal d))
    have h2 : Matrix.diagonal d * (X : Matrix n n ℂ) - (X : Matrix n n ℂ) * Matrix.diagonal d =
        0 :=
      congrArg Subtype.val h1
    rw [h2]
    exact Matrix.isDiag_zero

/-- **A Cartan subalgebra of `gl n`.** Inside the Lie algebra of `GL n ℂ`, the Lie algebra of the
diagonal torus is a Cartan subalgebra in the sense of Mathlib: it is nilpotent and equal to its
normaliser. -/
theorem isCartanSubalgebra_lieSubalgebra_top_diagonalSubgroup :
    (lieSubalgebra (⊤ : Subgroup (GL n ℂ)) (diagonalSubgroup n)).IsCartanSubalgebra := by
  have : IsLieAbelian (lieSubalgebra (⊤ : Subgroup (GL n ℂ)) (diagonalSubgroup n)) :=
    ⟨fun X Y => lie_eq_zero_of_mem_lieSubalgebra_top_diagonalSubgroup X Y⟩
  refine ⟨inferInstance, le_antisymm (fun X hX => ?_) (LieSubalgebra.le_normalizer _)⟩
  rw [LieSubalgebra.mem_normalizer_iff'] at hX
  refine (mem_lieSubalgebra_top_diagonalSubgroup_iff X).2
    (isDiag_of_forall_isDiag_lie _ fun d _ => ?_)
  exact (mem_lieSubalgebra_top_diagonalSubgroup_iff _).1 (hX ⟨Matrix.diagonal d, by
    rw [lieAlgebra_top]
    exact LieSubalgebra.mem_top _⟩
    ((mem_lieAlgebra_diagonalSubgroup_iff _).2 (Matrix.isDiag_diagonal d)))

end Torus

section SpecialLinear

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The special linear group inside `GL n ℂ`: the matrices of determinant one. -/
def specialLinearSubgroup (n : Type*) [Fintype n] [DecidableEq n] : Subgroup (GL n ℂ) where
  carrier := {g | (g : Matrix n n ℂ).det = 1}
  mul_mem' := fun {a b} ha hb => by
    change ((a * b : GL n ℂ) : Matrix n n ℂ).det = 1
    have ha' : (a : Matrix n n ℂ).det = 1 := ha
    have hb' : (b : Matrix n n ℂ).det = 1 := hb
    rw [Units.val_mul, Matrix.det_mul, ha', hb', one_mul]
  one_mem' := by
    change ((1 : GL n ℂ) : Matrix n n ℂ).det = 1
    rw [Units.val_one, Matrix.det_one]
  inv_mem' := fun {a} ha => by
    change ((a⁻¹ : GL n ℂ) : Matrix n n ℂ).det = 1
    have ha' : (a : Matrix n n ℂ).det = 1 := ha
    have h1 : ((a : Matrix n n ℂ) * ((a⁻¹ : GL n ℂ) : Matrix n n ℂ)).det = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rwa [Matrix.det_mul, ha', one_mul] at h1

/-- The derivative at `t = 0` of the determinant of `exp (t X)` is the trace of `X`. -/
theorem hasDerivAt_det_exp_smul_zero (X : Matrix n n ℂ) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • X)).det) X.trace 0 := by
  have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  have he : ∀ i j : n,
      HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • X)) i j) (X i j) 0 := fun i j =>
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).hasFDerivAt.comp_hasDerivAt
      0 h2
  have hσ : ∀ σ : Equiv.Perm n,
      HasDerivAt (fun t : ℝ => ∏ i, (NormedSpace.exp (t • X)) (σ i) i)
        (∑ i, (∏ j ∈ Finset.univ.erase i, (NormedSpace.exp ((0 : ℝ) • X)) (σ j) j) • X (σ i) i)
        0 :=
    fun σ => HasDerivAt.fun_finsetProd fun i _ => he (σ i) i
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm n)))
    fun σ _ => (hσ σ).const_mul (((Equiv.Perm.sign σ : ℤ) : ℂ))
  have e : (fun t : ℝ => (NormedSpace.exp (t • X)).det) = fun t : ℝ =>
      ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i, (NormedSpace.exp (t • X)) (σ i) i :=
    funext fun t => Matrix.det_apply' _
  have hd : X.trace = ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∑ i, (∏ j ∈ Finset.univ.erase i, (NormedSpace.exp ((0 : ℝ) • X)) (σ j) j) • X (σ i) i := by
    rw [zero_smul, NormedSpace.exp_zero, Finset.sum_eq_single (1 : Equiv.Perm n)]
    · rw [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : ∏ j ∈ Finset.univ.erase i, (1 : Matrix n n ℂ) ((1 : Equiv.Perm n) j) j = 1 :=
        Finset.prod_eq_one fun j _ => Matrix.one_apply_eq j
      rw [h1, one_smul, Matrix.diag_apply, Equiv.Perm.one_apply]
    · intro σ _ hσ1
      obtain ⟨k, hk⟩ : ∃ k, σ k ≠ k := by
        by_contra hcon
        exact hσ1 (Equiv.ext fun k => not_not.1 fun hk => hcon ⟨k, hk⟩)
      have hk' : σ (σ k) ≠ σ k := fun h => hk (σ.injective h)
      rw [Finset.sum_eq_zero, mul_zero]
      intro i _
      rcases eq_or_ne k i with hki | hki
      · have hmem : σ k ∈ Finset.univ.erase i :=
          Finset.mem_erase.2 ⟨fun h => hk (h.trans hki.symm), Finset.mem_univ _⟩
        rw [Finset.prod_eq_zero (f := fun j => (1 : Matrix n n ℂ) (σ j) j) hmem
          (Matrix.one_apply_ne hk'), zero_smul]
      · have hmem : k ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hki, Finset.mem_univ _⟩
        rw [Finset.prod_eq_zero (f := fun j => (1 : Matrix n n ℂ) (σ j) j) hmem
          (Matrix.one_apply_ne hk), zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [e, hd]
  exact hsum

/-- The one-parameter group of a matrix of trace zero lies in `SL n ℂ`. -/
theorem exists_mem_specialLinearSubgroup_exp (X : Matrix n n ℂ) (hX : X.trace = 0) (t : ℝ) :
    ∃ g ∈ specialLinearSubgroup n, (g : Matrix n n ℂ) = NormedSpace.exp (t • X) := by
  obtain ⟨g, hg⟩ := Matrix.isUnit_exp (t • X)
  refine ⟨g, ?_, hg⟩
  change (g : Matrix n n ℂ).det = 1
  rw [hg]
  have hmul : ∀ s r : ℝ, (NormedSpace.exp ((s + r) • X)).det =
      (NormedSpace.exp (s • X)).det * (NormedSpace.exp (r • X)).det := by
    intro s r
    rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left s).smul_right r),
      Matrix.det_mul]
  have hderiv : ∀ s : ℝ, HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • X)).det) 0 s := by
    intro s
    have h0 := hasDerivAt_det_exp_smul_zero X
    rw [hX] at h0
    have h1 : HasDerivAt (fun t : ℝ => (NormedSpace.exp ((t - s) • X)).det) 0 s :=
      HasDerivAt.comp_sub_const s s (by rwa [sub_self])
    have h2 := h1.const_mul ((NormedSpace.exp (s • X)).det)
    rw [mul_zero] at h2
    have e : (fun t : ℝ => (NormedSpace.exp (t • X)).det) =
        fun t : ℝ => (NormedSpace.exp (s • X)).det * (NormedSpace.exp ((t - s) • X)).det := by
      funext r
      rw [← hmul, add_sub_cancel]
    rw [e]
    exact h2
  have hconst := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0
  rw [hconst, zero_smul, NormedSpace.exp_zero, Matrix.det_one]

/-- **The special linear group.** The Lie algebra of `SL n ℂ` consists of the matrices of trace
zero. -/
theorem mem_lieAlgebra_specialLinearSubgroup_iff (X : Matrix n n ℂ) :
    X ∈ lieAlgebra (specialLinearSubgroup n) ↔ X.trace = 0 := by
  constructor
  · intro hX
    let K : LieSubalgebra ℂ (Matrix n n ℂ) :=
      { carrier := {Y | Y.trace = 0}
        add_mem' := fun {Y Z} hY hZ => by
          change (Y + Z).trace = 0
          rw [Matrix.trace_add, hY, hZ, add_zero]
        zero_mem' := Matrix.trace_zero _ _
        smul_mem' := fun c Y hY => by
          change (c • Y).trace = 0
          rw [Matrix.trace_smul, hY, smul_zero]
        lie_mem' := fun {Y Z} _ _ => by
          change (Y * Z - Z * Y).trace = 0
          rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self] }
    have hle : lieAlgebra (specialLinearSubgroup n) ≤ K := by
      rw [lieAlgebra_le_iff]
      intro Y hY
      have h1 : (fun t : ℝ => (NormedSpace.exp (t • Y)).det) = fun _ => (1 : ℂ) := by
        funext t
        obtain ⟨g, hg, hgt⟩ := hY t
        rw [← hgt]
        exact hg
      have h2 := hasDerivAt_det_exp_smul_zero Y
      rw [h1] at h2
      exact h2.unique (hasDerivAt_const (0 : ℝ) (1 : ℂ))
    exact hle hX
  · intro hX
    exact mem_lieAlgebra_of_forall_exp_mem _ X (exists_mem_specialLinearSubgroup_exp X hX)

/-- The real group `SU n` of the unitary matrices of determinant one, as a subgroup of `GL n ℂ`. -/
def specialUnitarySubgroup (n : Type*) [Fintype n] [DecidableEq n] : Subgroup (GL n ℂ) where
  carrier := {g | star (g : Matrix n n ℂ) * g = 1 ∧ (g : Matrix n n ℂ).det = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    refine ⟨?_, by rw [Units.val_mul, Matrix.det_mul, ha.2, hb.2, one_mul]⟩
    calc star ((a * b : GL n ℂ) : Matrix n n ℂ) * ((a * b : GL n ℂ) : Matrix n n ℂ)
        = star (b : Matrix n n ℂ) * (star (a : Matrix n n ℂ) * a) * b := by
          simp only [Units.val_mul, star_mul, mul_assoc]
      _ = 1 := by rw [ha.1, mul_one, hb.1]
  inv_mem' {a} ha := by
    have h1 : ((a⁻¹ : GL n ℂ) : Matrix n n ℂ) = star (a : Matrix n n ℂ) :=
      Units.inv_eq_of_mul_eq_one_left ha.1
    refine ⟨?_, ?_⟩
    · rw [h1, star_star, ← h1, Units.mul_inv]
    · rw [h1, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, ha.2, star_one]

/-- **Outside the domain.**  For the real Lie group `SU n`, which is not Zariski closed in
`GL n ℂ`, the default value is the complex Lie algebra of all matrices of trace zero. -/
theorem mem_lieAlgebra_specialUnitarySubgroup_iff (X : Matrix n n ℂ) :
    X ∈ lieAlgebra (specialUnitarySubgroup n) ↔ X.trace = 0 := by
  constructor
  · intro hX
    exact (mem_lieAlgebra_specialLinearSubgroup_iff X).1
      (lieAlgebra_mono (fun g (hg : _ ∧ _) => hg.2) hX)
  · intro hX
    have key : ∀ A : Matrix n n ℂ, star A = -A → A.trace = 0 →
        A ∈ lieAlgebra (specialUnitarySubgroup n) := by
      intro A hA htr
      refine mem_lieAlgebra_of_forall_exp_mem _ A fun t => ?_
      obtain ⟨g, hg, hgt⟩ := exists_mem_specialLinearSubgroup_exp A htr t
      refine ⟨g, ⟨?_, hg⟩, hgt⟩
      have hs : t • A ∈ skewAdjoint (Matrix n n ℂ) := by
        rw [skewAdjoint.mem_iff, star_smul, hA, star_trivial, smul_neg]
      rw [hgt]
      let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
      exact (Unitary.mem_iff.1 (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hs)).1
    have htr : (star X).trace = 0 := by
      rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, hX, star_zero]
    have h1 := key ((1 / 2 : ℂ) • (X - star X))
      (by rw [star_smul, star_sub, star_star, ← smul_neg, neg_sub]; simp)
      (by rw [Matrix.trace_smul, Matrix.trace_sub, hX, htr, sub_zero, smul_zero])
    have h2 := key ((Complex.I / 2 : ℂ) • (X + star X))
      (by rw [star_smul, star_add, star_star, ← neg_smul, add_comm]; simp [neg_div])
      (by rw [Matrix.trace_smul, Matrix.trace_add, hX, htr, add_zero, smul_zero])
    have e : X = (1 / 2 : ℂ) • (X - star X) +
        (-Complex.I) • (Complex.I / 2 : ℂ) • (X + star X) := by
      rw [smul_smul, show -Complex.I * (Complex.I / 2) = 1 / 2 by
        rw [neg_mul, ← mul_div_assoc, Complex.I_mul_I]; ring, ← smul_add]
      rw [show X - star X + (X + star X) = (2 : ℂ) • X by rw [two_smul]; abel, smul_smul]
      norm_num
    rw [e]
    exact add_mem h1 (LieSubalgebra.smul_mem _ _ h2)

/-- **The dimension of `sl n`.** The Lie algebra of `SL n ℂ` has dimension `n ^ 2 - 1`. -/
theorem finrank_lieAlgebra_specialLinearSubgroup :
    Module.finrank ℂ (lieAlgebra (specialLinearSubgroup n)) = Fintype.card n ^ 2 - 1 := by
  have h1 : (lieAlgebra (specialLinearSubgroup n)).toSubmodule =
      LinearMap.ker (Matrix.traceLinearMap n ℂ ℂ) := by
    ext X
    exact mem_lieAlgebra_specialLinearSubgroup_iff X
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap n ℂ ℂ)
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← h1] at h2
  change Module.finrank ℂ (lieAlgebra (specialLinearSubgroup n)).toSubmodule = _
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i⟩⟩
  · have h3 : Fintype.card n = 0 := Fintype.card_eq_zero
    rw [h3] at h2 ⊢
    omega
  · have h3 : LinearMap.range (Matrix.traceLinearMap n ℂ ℂ) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro c
      refine ⟨Matrix.single i i c, ?_⟩
      simp
    rw [h3, finrank_top, Module.finrank_self] at h2
    rw [pow_two]
    omega

/-- **The standard basis of `sl 2`.** The matrices `e = !![0, 1; 0, 0]`, `f = !![0, 0; 1, 0]` and
`h = !![1, 0; 0, -1]` belong to the Lie algebra of `SL 2 ℂ`, in which `[e, f] = h`,
`[h, e] = 2 e` and `[h, f] = -2 f`. -/
theorem exists_sl2_triple :
    ∃ e f h : lieAlgebra (specialLinearSubgroup (Fin 2)),
      (e : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 0, 0] ∧
      (f : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 0; 1, 0] ∧
      (h : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 0, -1] ∧
      ⁅e, f⁆ = h ∧ ⁅h, e⁆ = (2 : ℂ) • e ∧ ⁅h, f⁆ = -((2 : ℂ) • f) := by
  refine ⟨⟨!![0, 1; 0, 0], (mem_lieAlgebra_specialLinearSubgroup_iff _).2
      (by simp [Matrix.trace_fin_two])⟩,
    ⟨!![0, 0; 1, 0], (mem_lieAlgebra_specialLinearSubgroup_iff _).2
      (by simp [Matrix.trace_fin_two])⟩,
    ⟨!![1, 0; 0, -1], (mem_lieAlgebra_specialLinearSubgroup_iff _).2
      (by simp [Matrix.trace_fin_two])⟩, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 0; 1, 0] -
      !![0, 0; 1, 0] * !![0, 1; 0, 0] = !![1, 0; 0, -1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · apply Subtype.ext
    change (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 0, 0] -
      !![0, 1; 0, 0] * !![1, 0; 0, -1] = (2 : ℂ) • !![0, 1; 0, 0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring
  · apply Subtype.ext
    change (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 0; 1, 0] -
      !![0, 0; 1, 0] * !![1, 0; 0, -1] = -((2 : ℂ) • !![0, 0; 1, 0])
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring

/-- A diagonal matrix of trace zero lies in the Lie algebra of the group of diagonal matrices of
determinant one. -/
theorem mem_lieAlgebra_inf_of_isDiag_of_trace_eq_zero (X : Matrix n n ℂ) (hd : X.IsDiag)
    (htr : X.trace = 0) : X ∈ lieAlgebra (diagonalSubgroup n ⊓ specialLinearSubgroup n) := by
  refine mem_lieAlgebra_of_forall_exp_mem _ _ fun t => ?_
  obtain ⟨g, hg, hgt⟩ := exists_mem_diagonalSubgroup_exp _ hd t
  obtain ⟨g', hg', hgt'⟩ := exists_mem_specialLinearSubgroup_exp _ htr t
  have hgg : g = g' := Units.ext (hgt.trans hgt'.symm)
  exact ⟨g, ⟨hg, hgg ▸ hg'⟩, hgt⟩

/-- Inside the Lie algebra of `SL n ℂ`, the Lie algebra of the diagonal matrices of determinant
one consists of the diagonal matrices. -/
theorem mem_lieSubalgebra_specialLinearSubgroup_iff (X : lieAlgebra (specialLinearSubgroup n)) :
    X ∈ lieSubalgebra (specialLinearSubgroup n) (diagonalSubgroup n ⊓ specialLinearSubgroup n) ↔
      (X : Matrix n n ℂ).IsDiag := by
  constructor
  · intro hX
    exact (mem_lieAlgebra_diagonalSubgroup_iff _).1 (lieAlgebra_mono inf_le_left hX)
  · intro hX
    exact mem_lieAlgebra_inf_of_isDiag_of_trace_eq_zero _ hX
      ((mem_lieAlgebra_specialLinearSubgroup_iff _).1 X.2)

/-- The matrix with diagonal entries `1`, `-1` lies in the Lie algebra of the group of diagonal
matrices of determinant one. -/
theorem diagonal_mem_lieAlgebra_inf :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      lieAlgebra (diagonalSubgroup (Fin 2) ⊓ specialLinearSubgroup (Fin 2)) := by
  refine mem_lieAlgebra_inf_of_isDiag_of_trace_eq_zero _ (fun i j hij => ?_)
    (by simp [Matrix.trace_fin_two])
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- The Lie algebra of the diagonal matrices of determinant one inside that of `SL n ℂ` is
abelian. -/
theorem lie_eq_zero_of_mem_lieSubalgebra_specialLinearSubgroup
    (X Y : lieSubalgebra (specialLinearSubgroup n) (diagonalSubgroup n ⊓ specialLinearSubgroup n)) :
    ⁅X, Y⁆ = 0 := by
  obtain ⟨⟨A, hA⟩, hA'⟩ := X
  obtain ⟨⟨B, hB⟩, hB'⟩ := Y
  have hAd : A.IsDiag := (mem_lieSubalgebra_specialLinearSubgroup_iff ⟨A, hA⟩).1 hA'
  have hBd : B.IsDiag := (mem_lieSubalgebra_specialLinearSubgroup_iff ⟨B, hB⟩).1 hB'
  apply Subtype.ext
  apply Subtype.ext
  change A * B - B * A = 0
  rw [← hAd.diagonal_diag, ← hBd.diagonal_diag, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, sub_eq_zero]
  congr 1
  funext i
  exact mul_comm _ _

/-- **The centraliser in `sl n`.** Inside the Lie algebra of `SL n ℂ`, the Lie algebra of the
diagonal matrices of determinant one, which consists of the diagonal matrices of trace zero, is
its own centraliser: an element of the Lie algebra of `SL n ℂ` belongs to it exactly when its
bracket with every element of it vanishes. -/
theorem mem_lieSubalgebra_specialLinearSubgroup_iff_forall_lie_eq_zero
    (X : lieAlgebra (specialLinearSubgroup n)) :
    X ∈ lieSubalgebra (specialLinearSubgroup n) (diagonalSubgroup n ⊓ specialLinearSubgroup n) ↔
      ∀ H ∈ lieSubalgebra (specialLinearSubgroup n) (diagonalSubgroup n ⊓ specialLinearSubgroup n),
        ⁅H, X⁆ = 0 := by
  constructor
  · intro hX H hH
    exact congrArg Subtype.val
      (lie_eq_zero_of_mem_lieSubalgebra_specialLinearSubgroup ⟨H, hH⟩ ⟨X, hX⟩)
  · intro h
    refine (mem_lieSubalgebra_specialLinearSubgroup_iff X).2
      (isDiag_of_forall_isDiag_lie _ fun d hd => ?_)
    have htr : (Matrix.diagonal d).trace = 0 := by
      rw [Matrix.trace_diagonal, hd]
    have h1 := h ⟨Matrix.diagonal d, (mem_lieAlgebra_specialLinearSubgroup_iff _).2 htr⟩
      (mem_lieAlgebra_inf_of_isDiag_of_trace_eq_zero _ (Matrix.isDiag_diagonal d) htr)
    have h2 : Matrix.diagonal d * (X : Matrix n n ℂ) - (X : Matrix n n ℂ) * Matrix.diagonal d =
        0 :=
      congrArg Subtype.val h1
    rw [h2]
    exact Matrix.isDiag_zero

/-- **A Cartan subalgebra of `sl n`.** Inside the Lie algebra of `SL n ℂ`, the Lie algebra of the
diagonal matrices of determinant one is a Cartan subalgebra in the sense of Mathlib: it is
nilpotent and equal to its normaliser. -/
theorem isCartanSubalgebra_lieSubalgebra_specialLinearSubgroup :
    (lieSubalgebra (specialLinearSubgroup n)
      (diagonalSubgroup n ⊓ specialLinearSubgroup n)).IsCartanSubalgebra := by
  have : IsLieAbelian (lieSubalgebra (specialLinearSubgroup n)
      (diagonalSubgroup n ⊓ specialLinearSubgroup n)) :=
    ⟨fun X Y => lie_eq_zero_of_mem_lieSubalgebra_specialLinearSubgroup X Y⟩
  refine ⟨inferInstance, le_antisymm (fun X hX => ?_) (LieSubalgebra.le_normalizer _)⟩
  rw [LieSubalgebra.mem_normalizer_iff'] at hX
  refine (mem_lieSubalgebra_specialLinearSubgroup_iff X).2
    (isDiag_of_forall_isDiag_lie _ fun d hd => ?_)
  have htr : (Matrix.diagonal d).trace = 0 := by
    rw [Matrix.trace_diagonal, hd]
  exact (mem_lieSubalgebra_specialLinearSubgroup_iff _).1
    (hX ⟨Matrix.diagonal d, (mem_lieAlgebra_specialLinearSubgroup_iff _).2 htr⟩
      (mem_lieAlgebra_inf_of_isDiag_of_trace_eq_zero _ (Matrix.isDiag_diagonal d) htr))

end SpecialLinear

section GLOne

/-- The integer powers of the entry of a `1 × 1` matrix are regular functions on `GL 1 ℂ`. -/
theorem zpow_entry_mem_regularFunctions (k : ℤ) :
    (fun u : GL (Fin 1) ℂ => ((u : Matrix (Fin 1) (Fin 1) ℂ) 0 0) ^ k) ∈
      regularFunctions (Fin 1) ℂ := by
  have he : (fun u : GL (Fin 1) ℂ => (u : Matrix (Fin 1) (Fin 1) ℂ) 0 0) ∈
      regularFunctions (Fin 1) ℂ :=
    Algebra.subset_adjoin (Or.inl ⟨(0, 0), rfl⟩)
  have hd : (fun u : GL (Fin 1) ℂ => ((u : Matrix (Fin 1) (Fin 1) ℂ).det)⁻¹) ∈
      regularFunctions (Fin 1) ℂ :=
    Algebra.subset_adjoin (Or.inr rfl)
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have h := pow_mem he m
    have e : (fun u : GL (Fin 1) ℂ => ((u : Matrix (Fin 1) (Fin 1) ℂ) 0 0) ^ (m : ℤ)) =
        (fun u : GL (Fin 1) ℂ => (u : Matrix (Fin 1) (Fin 1) ℂ) 0 0) ^ m := by
      funext u
      rw [Pi.pow_apply, zpow_natCast]
    rw [e]
    exact h
  · have h := pow_mem hd m
    have e : (fun u : GL (Fin 1) ℂ => ((u : Matrix (Fin 1) (Fin 1) ℂ) 0 0) ^ (-(m : ℤ))) =
        (fun u : GL (Fin 1) ℂ => ((u : Matrix (Fin 1) (Fin 1) ℂ).det)⁻¹) ^ m := by
      funext u
      rw [Pi.pow_apply, Matrix.det_fin_one, zpow_neg, zpow_natCast, inv_pow]
    rw [e]
    exact h

/-- The entry of an invertible `1 × 1` matrix is not zero. -/
theorem entry_ne_zero_of_fin_one (u : GL (Fin 1) ℂ) : (u : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ≠ 0 := by
  have h := ((Matrix.isUnit_iff_isUnit_det _).1 u.isUnit).ne_zero
  rwa [Matrix.det_fin_one] at h

/-- The exponential of a `1 × 1` matrix is the exponential of its entry. -/
theorem exp_apply_fin_one (H : Matrix (Fin 1) (Fin 1) ℂ) :
    (NormedSpace.exp H) 0 0 = Complex.exp (H 0 0) := by
  have hH : H = Matrix.diagonal fun _ => H 0 0 := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  conv_lhs => rw [hH]
  rw [Matrix.exp_diagonal, Matrix.diagonal_apply_eq, Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- The exponential of the `1 × 1` matrix `2πi` is the identity matrix. -/
theorem exp_two_pi_I_smul_one :
    NormedSpace.exp ((2 * Real.pi * Complex.I : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1 := by
  rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
    ← Complex.exp_eq_exp_ℂ, Complex.exp_two_pi_mul_I, map_one]

/-- **The character lattice of `GL 1 ℂ`.** A linear form on the Lie algebra of `GL 1 ℂ`, the
`1 × 1` matrices, is the differential of a rational character exactly when it is an integer
multiple of the entry: the characters are the powers `z ↦ z ^ k`. -/
theorem mem_characterLattice_top_iff (G : Subgroup (GL (Fin 1) ℂ)) (hG : G = ⊤)
    (l : Module.Dual ℂ (lieSubalgebra G G)) :
    l ∈ characterLattice G G ↔
      ∃ k : ℤ, ∀ H : lieSubalgebra G G,
        l H = k * ((H : lieAlgebra G) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by
  subst hG
  constructor
  · rintro ⟨f, -, g, -, -, -, hexp⟩
    have hmem : ∀ X : Matrix (Fin 1) (Fin 1) ℂ, X ∈ lieAlgebra (⊤ : Subgroup (GL (Fin 1) ℂ)) :=
      fun X => by
        rw [lieAlgebra_top]
        exact LieSubalgebra.mem_top X
    let E : lieSubalgebra (⊤ : Subgroup (GL (Fin 1) ℂ)) ⊤ := ⟨⟨1, hmem 1⟩, hmem 1⟩
    have hlin : ∀ H : lieSubalgebra (⊤ : Subgroup (GL (Fin 1) ℂ)) ⊤,
        l H = ((H : lieAlgebra (⊤ : Subgroup (GL (Fin 1) ℂ))) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 *
          l E := by
      intro H
      have hH : H =
          (((H : lieAlgebra (⊤ : Subgroup (GL (Fin 1) ℂ))) : Matrix (Fin 1) (Fin 1) ℂ) 0 0) •
            E := by
        apply Subtype.ext
        apply Subtype.ext
        change ((H : lieAlgebra (⊤ : Subgroup (GL (Fin 1) ℂ))) : Matrix (Fin 1) (Fin 1) ℂ) =
          (((H : lieAlgebra (⊤ : Subgroup (GL (Fin 1) ℂ))) : Matrix (Fin 1) (Fin 1) ℂ) 0 0) •
            (1 : Matrix (Fin 1) (Fin 1) ℂ)
        ext i j
        fin_cases i
        fin_cases j
        simp
      conv_lhs => rw [hH]
      rw [map_smul, smul_eq_mul]
    have h1 : f 1 = 1 := by
      have h := hexp 0 1 (Subgroup.mem_top _) (by
        change ((1 : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) =
          NormedSpace.exp (0 : Matrix (Fin 1) (Fin 1) ℂ)
        rw [NormedSpace.exp_zero, Units.val_one])
      rwa [map_zero, Complex.exp_zero] at h
    have h2 : f 1 = Complex.exp (l ((2 * Real.pi * Complex.I : ℂ) • E)) := by
      refine hexp _ 1 (Subgroup.mem_top _) ?_
      change ((1 : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) =
        NormedSpace.exp ((2 * Real.pi * Complex.I : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
      rw [exp_two_pi_I_smul_one, Units.val_one]
    rw [h1, map_smul, smul_eq_mul] at h2
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h2.symm
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    have hc : l E = k := by
      apply mul_left_cancel₀ h2pi
      rw [hk]
      ring
    exact ⟨k, fun H => by rw [hlin H, hc, mul_comm]⟩
  · rintro ⟨k, hk⟩
    refine ⟨fun u => ((u : Matrix (Fin 1) (Fin 1) ℂ) 0 0) ^ k, zpow_entry_mem_regularFunctions k,
      fun u => ((u : Matrix (Fin 1) (Fin 1) ℂ) 0 0) ^ (-k),
      zpow_entry_mem_regularFunctions (-k), ?_, ?_, ?_⟩
    · intro a _ b _
      have hab : ((a * b : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 =
          (a : Matrix (Fin 1) (Fin 1) ℂ) 0 0 * (b : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]
      change ((a * b : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ^ k = _ ^ k * _ ^ k
      rw [hab, mul_zpow]
    · intro a _
      change (a : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ^ k * (a : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ^ (-k) = 1
      rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero k (entry_ne_zero_of_fin_one a))]
    · intro H u _ hu
      change (u : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ^ k = Complex.exp (l H)
      rw [hu, exp_apply_fin_one, hk H, Complex.exp_int_mul]

/-- The entry itself is the differential of a character of `GL 1 ℂ`, the character `z ↦ z`. -/
theorem entry_mem_characterLattice_top (G : Subgroup (GL (Fin 1) ℂ)) (hG : G = ⊤)
    (l : Module.Dual ℂ (lieSubalgebra G G))
    (hl : ∀ H : lieSubalgebra G G, l H = ((H : lieAlgebra G) : Matrix (Fin 1) (Fin 1) ℂ) 0 0) :
    l ∈ characterLattice G G :=
  (mem_characterLattice_top_iff G hG l).2 ⟨1, fun H => by rw [hl H, Int.cast_one, one_mul]⟩

/-- Half of the entry is not the differential of a character of `GL 1 ℂ`: there is no square
root character. -/
theorem half_entry_not_mem_characterLattice_top (G : Subgroup (GL (Fin 1) ℂ)) (hG : G = ⊤)
    (l : Module.Dual ℂ (lieSubalgebra G G))
    (hl : ∀ H : lieSubalgebra G G, l H = ((H : lieAlgebra G) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 / 2) :
    l ∉ characterLattice G G := by
  intro h
  obtain ⟨k, hk⟩ := (mem_characterLattice_top_iff G hG l).1 h
  subst hG
  have hmem : (1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ lieAlgebra (⊤ : Subgroup (GL (Fin 1) ℂ)) := by
    rw [lieAlgebra_top]
    exact LieSubalgebra.mem_top _
  have h1 := hk ⟨⟨1, hmem⟩, hmem⟩
  rw [hl] at h1
  have h2 : ((1 : ℂ) / 2) = (k : ℂ) * 1 := by
    simpa using h1
  have h3 : ((2 * k : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    push_cast
    rw [mul_one] at h2
    rw [← h2]
    norm_num
  have h4 : 2 * k = 1 := Int.cast_injective h3
  omega

end GLOne

section TorusLattice

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Lie algebra of the diagonal torus inside that of `GL n ℂ` is the space of diagonal
matrices: the linear equivalence that sends the diagonal entries to the matrix. -/
def lieSubalgebraDiagonalEquiv (n : Type*) [Fintype n] [DecidableEq n] :
    (n → ℂ) ≃ₗ[ℂ] lieSubalgebra (⊤ : Subgroup (GL n ℂ)) (diagonalSubgroup n) where
  toFun d := ⟨⟨Matrix.diagonal d, by
    rw [lieAlgebra_top]
    exact LieSubalgebra.mem_top _⟩,
    (mem_lieAlgebra_diagonalSubgroup_iff _).2 (Matrix.isDiag_diagonal d)⟩
  map_add' d d' := by
    apply Subtype.ext
    apply Subtype.ext
    exact (Matrix.diagonal_add d d').symm
  map_smul' c d := by
    apply Subtype.ext
    apply Subtype.ext
    exact Matrix.diagonal_smul c d
  invFun H := fun i => ((H : lieAlgebra (⊤ : Subgroup (GL n ℂ))) : Matrix n n ℂ) i i
  left_inv d := by
    funext i
    exact Matrix.diagonal_apply_eq d i
  right_inv H := by
    apply Subtype.ext
    apply Subtype.ext
    exact ((mem_lieSubalgebra_top_diagonalSubgroup_iff _).1 H.2).diagonal_diag

/-- **The rank of `GL n ℂ`.** The Lie algebra of the diagonal torus inside that of `GL n ℂ` has
dimension `n`. -/
theorem finrank_lieSubalgebra_top_diagonalSubgroup :
    Module.finrank ℂ (lieSubalgebra (⊤ : Subgroup (GL n ℂ)) (diagonalSubgroup n)) =
      Fintype.card n := by
  rw [← (lieSubalgebraDiagonalEquiv n).finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- The diagonal entries of the exponential of a diagonal matrix are the exponentials of its
diagonal entries. -/
theorem exp_apply_of_isDiag (H : Matrix n n ℂ) (hH : H.IsDiag) (i : n) :
    (NormedSpace.exp H) i i = Complex.exp (H i i) := by
  conv_lhs => rw [← hH.diagonal_diag]
  rw [Matrix.exp_diagonal, Matrix.diagonal_apply_eq, Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  rfl

/-- Each diagonal entry is the differential of a character of the diagonal torus of `GL n ℂ`,
the character that sends a diagonal matrix to that entry. -/
theorem entry_mem_characterLattice_diagonalSubgroup (i : n)
    (l : Module.Dual ℂ (lieSubalgebra (⊤ : Subgroup (GL n ℂ)) (diagonalSubgroup n)))
    (hl : ∀ H : lieSubalgebra (⊤ : Subgroup (GL n ℂ)) (diagonalSubgroup n),
      l H = ((H : lieAlgebra (⊤ : Subgroup (GL n ℂ))) : Matrix n n ℂ) i i) :
    l ∈ characterLattice ⊤ (diagonalSubgroup n) := by
  have hentry : ∀ j : n, (fun u : GL n ℂ => (u : Matrix n n ℂ) j j) ∈ regularFunctions n ℂ :=
    fun j => Algebra.subset_adjoin (Or.inl ⟨(j, j), rfl⟩)
  have hdet : (fun u : GL n ℂ => ((u : Matrix n n ℂ).det)⁻¹) ∈ regularFunctions n ℂ :=
    Algebra.subset_adjoin (Or.inr rfl)
  have hg : (fun u : GL n ℂ => ((u : Matrix n n ℂ).det)⁻¹ *
      ∏ j ∈ Finset.univ.erase i, (u : Matrix n n ℂ) j j) ∈ regularFunctions n ℂ := by
    have h := mul_mem hdet
      (Subalgebra.prod_mem _ (fun j (_ : j ∈ Finset.univ.erase i) => hentry j))
    have e : (fun u : GL n ℂ => ((u : Matrix n n ℂ).det)⁻¹ *
        ∏ j ∈ Finset.univ.erase i, (u : Matrix n n ℂ) j j) =
        (fun u : GL n ℂ => ((u : Matrix n n ℂ).det)⁻¹) *
          ∏ j ∈ Finset.univ.erase i, fun u : GL n ℂ => (u : Matrix n n ℂ) j j := by
      funext u
      rw [Pi.mul_apply, Finset.prod_apply]
    rw [e]
    exact h
  refine ⟨_, hentry i, _, hg, ?_, ?_, ?_⟩
  · intro a ha b _
    have ha' : (a : Matrix n n ℂ).IsDiag := ha
    change ((a * b : GL n ℂ) : Matrix n n ℂ) i i =
      (a : Matrix n n ℂ) i i * (b : Matrix n n ℂ) i i
    rw [Units.val_mul]
    conv_lhs => rw [← ha'.diagonal_diag]
    rw [Matrix.diagonal_mul]
    rfl
  · intro a ha
    have ha' : (a : Matrix n n ℂ).IsDiag := ha
    have hdet' : (a : Matrix n n ℂ).det = ∏ j, (a : Matrix n n ℂ) j j := by
      conv_lhs => rw [← ha'.diagonal_diag]
      rw [Matrix.det_diagonal]
      rfl
    have hne : (a : Matrix n n ℂ).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).1 a.isUnit).ne_zero
    change (a : Matrix n n ℂ) i i * (((a : Matrix n n ℂ).det)⁻¹ *
      ∏ j ∈ Finset.univ.erase i, (a : Matrix n n ℂ) j j) = 1
    have hp : (a : Matrix n n ℂ) i i * ∏ j ∈ Finset.univ.erase i, (a : Matrix n n ℂ) j j =
        ∏ j, (a : Matrix n n ℂ) j j :=
      Finset.mul_prod_erase Finset.univ (fun j => (a : Matrix n n ℂ) j j) (Finset.mem_univ i)
    rw [mul_left_comm, hp, ← hdet', inv_mul_cancel₀ hne]
  · intro H u _ hu
    change (u : Matrix n n ℂ) i i = Complex.exp (l H)
    rw [hu, hl H, exp_apply_of_isDiag _ ((mem_lieSubalgebra_top_diagonalSubgroup_iff _).1 H.2)]

/-- **The character lattice of the diagonal torus of `GL n ℂ`.** A linear form on the diagonal
matrices is the differential of a rational character of the diagonal torus exactly when it is a
combination of the diagonal entries with integer coefficients. -/
theorem mem_characterLattice_diagonalSubgroup_iff
    (l : Module.Dual ℂ (lieSubalgebra (⊤ : Subgroup (GL n ℂ)) (diagonalSubgroup n))) :
    l ∈ characterLattice ⊤ (diagonalSubgroup n) ↔
      ∃ k : n → ℤ, ∀ H : lieSubalgebra (⊤ : Subgroup (GL n ℂ)) (diagonalSubgroup n),
        l H = ∑ i, k i * ((H : lieAlgebra (⊤ : Subgroup (GL n ℂ))) : Matrix n n ℂ) i i := by
  constructor
  · rintro ⟨f, -, g, -, -, -, hexp⟩
    have h1 : f 1 = 1 := by
      have h := hexp 0 1 (one_mem _) (by
        change ((1 : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (0 : Matrix n n ℂ)
        rw [NormedSpace.exp_zero, Units.val_one])
      rwa [map_zero, Complex.exp_zero] at h
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    have hint : ∀ i : n, ∃ k : ℤ,
        l (lieSubalgebraDiagonalEquiv n fun j => if i = j then 1 else 0) = k := by
      intro i
      have h2 : f 1 = Complex.exp (l (lieSubalgebraDiagonalEquiv n
          ((2 * Real.pi * Complex.I : ℂ) • fun j => if i = j then 1 else 0))) := by
        refine hexp _ 1 (one_mem _) ?_
        change ((1 : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (Matrix.diagonal
          ((2 * Real.pi * Complex.I : ℂ) • fun j => if i = j then (1 : ℂ) else 0))
        rw [Matrix.exp_diagonal, Units.val_one, ← Matrix.diagonal_one]
        congr 1
        funext j
        rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
        by_cases hj : i = j
        · simp [hj, Complex.exp_two_pi_mul_I]
        · simp [hj]
      rw [h1, map_smul, map_smul, smul_eq_mul] at h2
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h2.symm
      exact ⟨k, mul_left_cancel₀ h2pi (by rw [hk]; ring)⟩
    choose k hk using hint
    refine ⟨k, fun H => ?_⟩
    have hH : H = lieSubalgebraDiagonalEquiv n ((lieSubalgebraDiagonalEquiv n).symm H) :=
      ((lieSubalgebraDiagonalEquiv n).apply_symm_apply H).symm
    have hsum := LinearMap.pi_apply_eq_sum_univ (l.comp (lieSubalgebraDiagonalEquiv n).toLinearMap)
      ((lieSubalgebraDiagonalEquiv n).symm H)
    have hsum' : l (lieSubalgebraDiagonalEquiv n ((lieSubalgebraDiagonalEquiv n).symm H)) =
        ∑ i, ((lieSubalgebraDiagonalEquiv n).symm H) i •
          l (lieSubalgebraDiagonalEquiv n fun j => if i = j then 1 else 0) := hsum
    conv_lhs => rw [hH]
    rw [hsum']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hk i, smul_eq_mul, mul_comm]
    rfl
  · rintro ⟨k, hk⟩
    have hε : ∀ i : n, (Matrix.entryLinearMap ℂ ℂ i i).comp
        ((lieAlgebra (⊤ : Subgroup (GL n ℂ))).toSubmodule.subtype.comp
          (lieSubalgebra (⊤ : Subgroup (GL n ℂ)) (diagonalSubgroup n)).toSubmodule.subtype) ∈
        characterLattice ⊤ (diagonalSubgroup n) :=
      fun i => entry_mem_characterLattice_diagonalSubgroup i _ fun _ => rfl
    have hl : l = ∑ i, k i • (Matrix.entryLinearMap ℂ ℂ i i).comp
        ((lieAlgebra (⊤ : Subgroup (GL n ℂ))).toSubmodule.subtype.comp
          (lieSubalgebra (⊤ : Subgroup (GL n ℂ)) (diagonalSubgroup n)).toSubmodule.subtype) := by
      refine LinearMap.ext fun H => ?_
      rw [hk H, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.smul_apply, zsmul_eq_mul]
      rfl
    rw [hl]
    exact sum_mem fun i _ => zsmul_mem (hε i) (k i)

/-- **The rank of `SL n ℂ`.** The Lie algebra of the diagonal matrices of determinant one inside
that of `SL n ℂ` has dimension `n - 1`. -/
theorem finrank_lieSubalgebra_specialLinearSubgroup :
    Module.finrank ℂ (lieSubalgebra (specialLinearSubgroup n)
      (diagonalSubgroup n ⊓ specialLinearSubgroup n)) = Fintype.card n - 1 := by
  let φ : lieSubalgebra (specialLinearSubgroup n)
      (diagonalSubgroup n ⊓ specialLinearSubgroup n) →ₗ[ℂ] (n → ℂ) :=
    (Matrix.diagLinearMap n ℂ ℂ).comp
      ((lieAlgebra (specialLinearSubgroup n)).toSubmodule.subtype.comp
        (lieSubalgebra (specialLinearSubgroup n)
          (diagonalSubgroup n ⊓ specialLinearSubgroup n)).toSubmodule.subtype)
  let s : (n → ℂ) →ₗ[ℂ] ℂ := (Matrix.traceLinearMap n ℂ ℂ).comp (Matrix.diagonalLinearMap n ℂ ℂ)
  have hs : ∀ d : n → ℂ, s d = ∑ i, d i := fun d => Matrix.trace_diagonal d
  have hφ : Function.Injective φ := by
    intro H H' h
    apply Subtype.ext
    apply Subtype.ext
    have hd := ((mem_lieSubalgebra_specialLinearSubgroup_iff _).1 H.2).diagonal_diag
    have hd' := ((mem_lieSubalgebra_specialLinearSubgroup_iff _).1 H'.2).diagonal_diag
    have h' : Matrix.diag ((H : lieAlgebra (specialLinearSubgroup n)) : Matrix n n ℂ) =
        Matrix.diag ((H' : lieAlgebra (specialLinearSubgroup n)) : Matrix n n ℂ) := h
    rw [← hd, ← hd', h']
  have hrange : LinearMap.range φ = LinearMap.ker s := by
    ext d
    rw [LinearMap.mem_range, LinearMap.mem_ker, hs]
    constructor
    · rintro ⟨H, rfl⟩
      exact (mem_lieAlgebra_specialLinearSubgroup_iff
        ((H : lieAlgebra (specialLinearSubgroup n)) : Matrix n n ℂ)).1
          (H : lieAlgebra (specialLinearSubgroup n)).2
    · intro hd
      have htr : (Matrix.diagonal d).trace = 0 := by
        rw [Matrix.trace_diagonal, hd]
      exact ⟨⟨⟨Matrix.diagonal d, (mem_lieAlgebra_specialLinearSubgroup_iff _).2 htr⟩,
        mem_lieAlgebra_inf_of_isDiag_of_trace_eq_zero _ (Matrix.isDiag_diagonal d) htr⟩,
        Matrix.diag_diagonal d⟩
  have h1 := LinearMap.finrank_range_of_inj hφ
  have h2 := LinearMap.finrank_range_add_finrank_ker s
  rw [Module.finrank_fintype_fun_eq_card, ← hrange, h1] at h2
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i⟩⟩
  · have h3 : Fintype.card n = 0 := Fintype.card_eq_zero
    rw [h3] at h2 ⊢
    omega
  · have h3 : LinearMap.range s = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro c
      refine ⟨Pi.single i c, ?_⟩
      rw [hs, Finset.sum_pi_single']
      simp
    rw [h3, finrank_top, Module.finrank_self] at h2
    omega

/-- Each diagonal entry is the differential of a character of the group of diagonal matrices of
determinant one, the character that sends a diagonal matrix to that entry. -/
theorem entry_mem_characterLattice_specialLinearSubgroup (i : n)
    (l : Module.Dual ℂ (lieSubalgebra (specialLinearSubgroup n)
      (diagonalSubgroup n ⊓ specialLinearSubgroup n)))
    (hl : ∀ H : lieSubalgebra (specialLinearSubgroup n)
        (diagonalSubgroup n ⊓ specialLinearSubgroup n),
      l H = ((H : lieAlgebra (specialLinearSubgroup n)) : Matrix n n ℂ) i i) :
    l ∈ characterLattice (specialLinearSubgroup n)
      (diagonalSubgroup n ⊓ specialLinearSubgroup n) := by
  have hentry : ∀ j : n, (fun u : GL n ℂ => (u : Matrix n n ℂ) j j) ∈ regularFunctions n ℂ :=
    fun j => Algebra.subset_adjoin (Or.inl ⟨(j, j), rfl⟩)
  have hg : (fun u : GL n ℂ => ∏ j ∈ Finset.univ.erase i, (u : Matrix n n ℂ) j j) ∈
      regularFunctions n ℂ := by
    have h := Subalgebra.prod_mem (regularFunctions n ℂ)
      (fun j (_ : j ∈ Finset.univ.erase i) => hentry j)
    have e : (fun u : GL n ℂ => ∏ j ∈ Finset.univ.erase i, (u : Matrix n n ℂ) j j) =
        ∏ j ∈ Finset.univ.erase i, fun u : GL n ℂ => (u : Matrix n n ℂ) j j := by
      funext u
      rw [Finset.prod_apply]
    rw [e]
    exact h
  refine ⟨_, hentry i, _, hg, ?_, ?_, ?_⟩
  · intro a ha b _
    have ha' : (a : Matrix n n ℂ).IsDiag := ha.1
    change ((a * b : GL n ℂ) : Matrix n n ℂ) i i =
      (a : Matrix n n ℂ) i i * (b : Matrix n n ℂ) i i
    rw [Units.val_mul]
    conv_lhs => rw [← ha'.diagonal_diag]
    rw [Matrix.diagonal_mul]
    rfl
  · intro a ha
    have ha' : (a : Matrix n n ℂ).IsDiag := ha.1
    have hdet : (a : Matrix n n ℂ).det = 1 := ha.2
    have hdet' : (a : Matrix n n ℂ).det = ∏ j, (a : Matrix n n ℂ) j j := by
      conv_lhs => rw [← ha'.diagonal_diag]
      rw [Matrix.det_diagonal]
      rfl
    change (a : Matrix n n ℂ) i i * ∏ j ∈ Finset.univ.erase i, (a : Matrix n n ℂ) j j = 1
    rw [Finset.mul_prod_erase Finset.univ (fun j => (a : Matrix n n ℂ) j j) (Finset.mem_univ i),
      ← hdet', hdet]
  · intro H u _ hu
    change (u : Matrix n n ℂ) i i = Complex.exp (l H)
    rw [hu, hl H, exp_apply_of_isDiag _ ((mem_lieSubalgebra_specialLinearSubgroup_iff _).1 H.2)]

/-- The coroots of `sl n`: for indices `i` and `j`, the diagonal matrix with entry `1` at `i`
and `-1` at `j` (zero when `i = j`) is an element of the Lie algebra of the diagonal matrices of
determinant one inside that of `SL n ℂ`. -/
theorem exists_coroot_mem_lieSubalgebra_specialLinearSubgroup (i j : n) :
    ∃ H : lieSubalgebra (specialLinearSubgroup n) (diagonalSubgroup n ⊓ specialLinearSubgroup n),
      ((H : lieAlgebra (specialLinearSubgroup n)) : Matrix n n ℂ) =
        Matrix.diagonal (Pi.single i 1 - Pi.single j 1) := by
  have htr : (Matrix.diagonal (Pi.single i 1 - Pi.single j 1 : n → ℂ)).trace = 0 := by
    simp [Matrix.trace_diagonal, Finset.sum_sub_distrib]
  exact ⟨⟨⟨_, (mem_lieAlgebra_specialLinearSubgroup_iff _).2 htr⟩,
    mem_lieAlgebra_inf_of_isDiag_of_trace_eq_zero _ (Matrix.isDiag_diagonal _) htr⟩, rfl⟩

/-- **The weight lattice of `sl n`.** A linear form on the diagonal matrices of trace zero is the
differential of a rational character of the group of diagonal matrices of determinant one, the
maximal torus of the simply connected group `SL n ℂ`, exactly when it takes an integer value on
every coroot, the diagonal matrix with entry `1` at `i` and `-1` at `j`. -/
theorem mem_characterLattice_specialLinearSubgroup_iff
    (l : Module.Dual ℂ (lieSubalgebra (specialLinearSubgroup n)
      (diagonalSubgroup n ⊓ specialLinearSubgroup n))) :
    l ∈ characterLattice (specialLinearSubgroup n)
        (diagonalSubgroup n ⊓ specialLinearSubgroup n) ↔
      ∀ (H : lieSubalgebra (specialLinearSubgroup n) (diagonalSubgroup n ⊓ specialLinearSubgroup n))
        (i j : n), ((H : lieAlgebra (specialLinearSubgroup n)) : Matrix n n ℂ) =
          Matrix.diagonal (Pi.single i 1 - Pi.single j 1) → ∃ k : ℤ, l H = k := by
  constructor
  · rintro ⟨f, -, g, -, -, -, hexp⟩ H i j hH
    have h1 : f 1 = 1 := by
      have h := hexp 0 1 (one_mem _) (by
        change ((1 : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (0 : Matrix n n ℂ)
        rw [NormedSpace.exp_zero, Units.val_one])
      rwa [map_zero, Complex.exp_zero] at h
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    have h2 : f 1 = Complex.exp (l ((2 * Real.pi * Complex.I : ℂ) • H)) := by
      refine hexp _ 1 (one_mem _) ?_
      change ((1 : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp ((2 * Real.pi * Complex.I : ℂ) •
        ((H : lieAlgebra (specialLinearSubgroup n)) : Matrix n n ℂ))
      rw [hH, ← Matrix.diagonal_smul, Matrix.exp_diagonal, Units.val_one, ← Matrix.diagonal_one]
      congr 1
      funext a
      rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
      refine (Complex.exp_eq_one_iff.2 ⟨(Pi.single i 1 - Pi.single j 1 : n → ℤ) a, ?_⟩).symm
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [h1, map_smul, smul_eq_mul] at h2
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h2.symm
    exact ⟨k, mul_left_cancel₀ h2pi (by rw [hk]; ring)⟩
  · intro h
    rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
    · have hl : l = 0 := by
        refine LinearMap.ext fun H => ?_
        have hH : H = 0 := by
          apply Subtype.ext
          apply Subtype.ext
          exact Subsingleton.elim _ _
        rw [hH, map_zero, map_zero]
      rw [hl]
      exact zero_mem _
    · choose c hc using fun i : n => exists_coroot_mem_lieSubalgebra_specialLinearSubgroup i i₀
      choose k hk using fun i : n => h (c i) i i₀ (hc i)
      have hε : ∀ i : n, (Matrix.entryLinearMap ℂ ℂ i i).comp
          ((lieAlgebra (specialLinearSubgroup n)).toSubmodule.subtype.comp
            (lieSubalgebra (specialLinearSubgroup n)
              (diagonalSubgroup n ⊓ specialLinearSubgroup n)).toSubmodule.subtype) ∈
          characterLattice (specialLinearSubgroup n)
            (diagonalSubgroup n ⊓ specialLinearSubgroup n) :=
        fun i => entry_mem_characterLattice_specialLinearSubgroup i _ fun _ => rfl
      have hl : l = ∑ i, k i • (Matrix.entryLinearMap ℂ ℂ i i).comp
          ((lieAlgebra (specialLinearSubgroup n)).toSubmodule.subtype.comp
            (lieSubalgebra (specialLinearSubgroup n)
              (diagonalSubgroup n ⊓ specialLinearSubgroup n)).toSubmodule.subtype) := by
        refine LinearMap.ext fun H => ?_
        have hHd : ((H : lieAlgebra (specialLinearSubgroup n)) : Matrix n n ℂ).IsDiag :=
          (mem_lieSubalgebra_specialLinearSubgroup_iff _).1 H.2
        have hHtr : ∑ i, ((H : lieAlgebra (specialLinearSubgroup n)) : Matrix n n ℂ) i i = 0 :=
          (mem_lieAlgebra_specialLinearSubgroup_iff _).1
            (H : lieAlgebra (specialLinearSubgroup n)).2
        have hH : H = ∑ i, ((H : lieAlgebra (specialLinearSubgroup n)) : Matrix n n ℂ) i i •
            c i := by
          have hinj : Function.Injective
              ((lieAlgebra (specialLinearSubgroup n)).toSubmodule.subtype.comp
                (lieSubalgebra (specialLinearSubgroup n)
                  (diagonalSubgroup n ⊓ specialLinearSubgroup n)).toSubmodule.subtype) :=
            (Submodule.injective_subtype _).comp (Submodule.injective_subtype _)
          apply hinj
          rw [map_sum]
          simp_rw [map_smul]
          change ((H : lieAlgebra (specialLinearSubgroup n)) : Matrix n n ℂ) =
            ∑ i, ((H : lieAlgebra (specialLinearSubgroup n)) : Matrix n n ℂ) i i •
              (((c i : lieSubalgebra (specialLinearSubgroup n)
                (diagonalSubgroup n ⊓ specialLinearSubgroup n)) :
                  lieAlgebra (specialLinearSubgroup n)) : Matrix n n ℂ)
          simp_rw [hc]
          conv_lhs => rw [← hHd.diagonal_diag]
          ext a b
          rw [Matrix.sum_apply]
          by_cases hab : a = b
          · subst hab
            simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Pi.sub_apply, smul_eq_mul,
              Matrix.diag_apply, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_ite,
              mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
            by_cases ha : a = i₀
            · simp [ha, hHtr]
            · simp [ha]
          · simp [Matrix.diagonal_apply_ne _ hab]
        conv_lhs => rw [hH]
        rw [map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, hk i, LinearMap.smul_apply, zsmul_eq_mul, smul_eq_mul, mul_comm]
        rfl
      rw [hl]
      exact sum_mem fun i _ => zsmul_mem (hε i) (k i)

end TorusLattice

section Monomial

/-- The monomial matrices of determinant one in `GL 2 ℂ`, the diagonal and the antidiagonal ones:
the normaliser of the diagonal torus of `SL 2 ℂ`. -/
def monomialSubgroup : Subgroup (GL (Fin 2) ℂ) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1 ∧
    ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ∨
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0)}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by rw [Units.val_mul, Matrix.det_mul, ha, hb, one_mul], ?_⟩
    rw [Units.val_mul]
    rcases ha' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hb' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      simp [Matrix.mul_apply, h1, h2, h3, h4]
  one_mem' := by simp
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    have h : ((a⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        (a : Matrix (Fin 2) (Fin 2) ℂ).adjugate := by
      rw [Matrix.coe_units_inv, Matrix.inv_def, ha, Ring.inverse_one, one_smul]
    refine ⟨by rw [h, Matrix.det_adjugate, ha, one_pow], ?_⟩
    rw [h, Matrix.adjugate_fin_two]
    rcases ha' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

/-- The Lie algebra of the group of monomial matrices of determinant one is that of its diagonal
torus: the diagonal matrices with diagonal sum zero. -/
theorem mem_lieAlgebra_monomialSubgroup_iff (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X ∈ lieAlgebra monomialSubgroup ↔ X.IsDiag ∧ X.trace = 0 := by
  have hle : monomialSubgroup ≤ specialLinearSubgroup (Fin 2) := fun _ hg => hg.1
  have hle' : diagonalSubgroup (Fin 2) ⊓ specialLinearSubgroup (Fin 2) ≤ monomialSubgroup := by
    rintro g ⟨hd, hs⟩
    exact ⟨hs, Or.inl ⟨hd (show (0 : Fin 2) ≠ 1 by decide), hd (show (1 : Fin 2) ≠ 0 by decide)⟩⟩
  refine ⟨fun hX => ⟨?_, (mem_lieAlgebra_specialLinearSubgroup_iff X).1 (lieAlgebra_mono hle hX)⟩,
    fun ⟨hd, htr⟩ =>
      lieAlgebra_mono hle' (mem_lieAlgebra_inf_of_isDiag_of_trace_eq_zero X hd htr)⟩
  refine (lieAlgebra_le_iff monomialSubgroup (diagonalMatrices (Fin 2))).2 (fun Y hY i j hij => ?_)
    hX
  have h (a b : Fin 2) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Y) a b) (Y a b) 0 :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)).hasFDerivAt.comp_hasDerivAt
      0 (by simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0 : ℝ))
  have h0 : (fun t : ℝ => NormedSpace.exp (t • Y) 0 0) * (fun t => NormedSpace.exp (t • Y) i j) =
      fun _ => 0 := by
    funext t
    obtain ⟨g, ⟨-, hg⟩, hgt⟩ := hY t
    rw [Pi.mul_apply, ← hgt]
    rcases hg with ⟨h1, h2⟩ | ⟨h1, -⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · rw [h1, zero_mul]
  have h1 := (h 0 0).mul (h i j)
  rw [h0] at h1
  simpa [hij] using h1.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))

/-- **Characters are multiplicative.** The group of monomial matrices of determinant one has the
Lie algebra of its diagonal torus, but its character lattice is zero: it contains a matrix by which
conjugation inverts the torus, so that a character takes equal values at `u` and `u⁻¹`. -/
theorem characterLattice_monomialSubgroup :
    characterLattice monomialSubgroup monomialSubgroup = ⊥ := by
  rw [eq_bot_iff]
  rintro l ⟨f, -, g, -, hmul, hinv, hexp⟩
  refine (AddSubgroup.mem_bot).2 (LinearMap.ext fun H => ?_)
  have h1 : f 1 = 1 := by
    have h := hmul 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at h
    exact (mul_eq_left₀ (left_ne_zero_of_mul_eq_one (hinv 1 (one_mem _)))).1 h.symm
  let w : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; -1, 0] (by simp)
  have hwv : (w : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -1, 0] := rfl
  have hw : w ∈ monomialSubgroup := ⟨by simp [hwv], by simp [hwv]⟩
  have key (K : lieSubalgebra monomialSubgroup monomialSubgroup) : Complex.exp (2 * l K) = 1 := by
    obtain ⟨X, hX⟩ : ∃ X, X = ((K : lieAlgebra monomialSubgroup) : Matrix (Fin 2) (Fin 2) ℂ) :=
      ⟨_, rfl⟩
    obtain ⟨hd, htr⟩ := (mem_lieAlgebra_monomialSubgroup_iff X).1 (hX ▸ (K : lieAlgebra monomialSubgroup).2)
    obtain ⟨u, hu⟩ := Matrix.isUnit_exp X
    have hu' : (u : Matrix (Fin 2) (Fin 2) ℂ) =
        !![Complex.exp (X 0 0), 0; 0, Complex.exp (-X 0 0)] := by
      have h11 : X 1 1 = -X 0 0 := by
        rw [Matrix.trace_fin_two] at htr
        linear_combination htr
      have hE : (NormedSpace.exp X).IsDiag := by
        rw [← hd.diagonal_diag, Matrix.exp_diagonal]
        exact Matrix.isDiag_diagonal _
      rw [hu, ← h11, ← exp_apply_of_isDiag X hd 0, ← exp_apply_of_isDiag X hd 1]
      ext i j
      fin_cases i <;> fin_cases j
      exacts [rfl, hE (by decide), hE (by decide), rfl]
    have humem : u ∈ monomialSubgroup :=
      ⟨by simp [hu', ← Complex.exp_add], by simp [hu']⟩
    have huw : u * w * u = w := Units.ext (by
      rw [Units.val_mul, Units.val_mul, hu', hwv]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, ← Complex.exp_add])
    have h2 := hmul (u * w) (mul_mem humem hw) u humem
    rw [huw, hmul u humem w hw, hexp K u humem (hX ▸ hu)] at h2
    rw [two_mul, Complex.exp_add]
    refine mul_right_cancel₀ (left_ne_zero_of_mul_eq_one (hinv w hw)) ?_
    linear_combination -h2
  by_contra hne
  have h2 := key ((Real.pi * Complex.I / (2 * l H)) • H)
  have h3 : 2 * l ((Real.pi * Complex.I / (2 * l H)) • H) = Real.pi * Complex.I := by
    have : l H ≠ 0 := hne
    rw [map_smul, smul_eq_mul]
    field_simp
  rw [h3, Complex.exp_pi_mul_I] at h2
  norm_num at h2

end Monomial

section Unipotent

/-- The exponential of a matrix of square zero is the identity plus the matrix. -/
theorem exp_eq_one_add_of_mul_self_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (h : X * X = 0) : NormedSpace.exp X = 1 + X := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  change ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • X ^ k = 1 + X
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro k hk
    have hk2 : 2 ≤ k := by
      rw [Finset.mem_range, not_lt] at hk
      exact hk
    have hX2 : X ^ 2 = 0 := by rw [pow_two, h]
    rw [pow_eq_zero_of_le hk2 hX2, smul_zero]

/-- The unipotent group of the matrices `!![1, a; 0, 1]`, a subgroup of `GL 2 ℂ`. -/
def unipotentSubgroup : Subgroup (GL (Fin 2) ℂ) where
  carrier := {g | ∃ a : ℂ, (g : Matrix (Fin 2) (Fin 2) ℂ) = !![1, a; 0, 1]}
  mul_mem' := by
    rintro g g' ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [Units.val_mul, ha, hb]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  one_mem' := ⟨0, by
    rw [Units.val_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp⟩
  inv_mem' := by
    rintro g ⟨a, ha⟩
    refine ⟨-a, Units.inv_eq_of_mul_eq_one_right ?_⟩
    rw [ha]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **A unipotent group.** The Lie algebra of the group of the matrices `!![1, a; 0, 1]` consists
of the matrices `!![0, c; 0, 0]`. -/
theorem mem_lieAlgebra_unipotentSubgroup_iff (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X ∈ lieAlgebra unipotentSubgroup ↔ ∃ c : ℂ, X = !![0, c; 0, 0] := by
  constructor
  · intro hX
    let K : LieSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
      { carrier := {Y | Y 0 0 = 0 ∧ Y 1 0 = 0 ∧ Y 1 1 = 0}
        add_mem' := fun {Y Z} hY hZ => by
          refine ⟨?_, ?_, ?_⟩
          · rw [Matrix.add_apply, hY.1, hZ.1, add_zero]
          · rw [Matrix.add_apply, hY.2.1, hZ.2.1, add_zero]
          · rw [Matrix.add_apply, hY.2.2, hZ.2.2, add_zero]
        zero_mem' := ⟨rfl, rfl, rfl⟩
        smul_mem' := fun c Y hY => by
          refine ⟨?_, ?_, ?_⟩
          · rw [Matrix.smul_apply, hY.1, smul_zero]
          · rw [Matrix.smul_apply, hY.2.1, smul_zero]
          · rw [Matrix.smul_apply, hY.2.2, smul_zero]
        lie_mem' := fun {Y Z} hY hZ => by
          change (Y * Z - Z * Y) 0 0 = 0 ∧ (Y * Z - Z * Y) 1 0 = 0 ∧ (Y * Z - Z * Y) 1 1 = 0
          simp [Matrix.mul_apply, Fin.sum_univ_two, hY.1, hY.2.1, hY.2.2, hZ.1, hZ.2.1, hZ.2.2] }
    have hle : lieAlgebra unipotentSubgroup ≤ K := by
      rw [lieAlgebra_le_iff]
      intro Y hY
      refine ⟨?_, ?_, ?_⟩
      · refine linearMap_apply_eq_zero_of_exp_const (Matrix.entryLinearMap ℝ ℂ 0 0) Y 1 fun t => ?_
        obtain ⟨g, ⟨a, ha⟩, hgt⟩ := hY t
        rw [← hgt, ha]
        rfl
      · refine linearMap_apply_eq_zero_of_exp_const (Matrix.entryLinearMap ℝ ℂ 1 0) Y 0 fun t => ?_
        obtain ⟨g, ⟨a, ha⟩, hgt⟩ := hY t
        rw [← hgt, ha]
        rfl
      · refine linearMap_apply_eq_zero_of_exp_const (Matrix.entryLinearMap ℝ ℂ 1 1) Y 1 fun t => ?_
        obtain ⟨g, ⟨a, ha⟩, hgt⟩ := hY t
        rw [← hgt, ha]
        rfl
    obtain ⟨h00, h10, h11⟩ := hle hX
    refine ⟨X 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h10, h11]
  · rintro ⟨c, rfl⟩
    refine mem_lieAlgebra_of_forall_exp_mem _ _ fun t => ?_
    obtain ⟨g, hg⟩ := Matrix.isUnit_exp (t • (!![0, c; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ))
    refine ⟨g, ⟨t * c, ?_⟩, hg⟩
    rw [hg, exp_eq_one_add_of_mul_self_eq_zero]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Not a Cartan subalgebra.** Inside the Lie algebra of `SL 2 ℂ`, the Lie algebra of the
unipotent group of the matrices `!![1, a; 0, 1]` is not a Cartan subalgebra in the sense of
Mathlib: the matrix with diagonal entries `1`, `-1` normalises it without belonging to it. -/
theorem not_isCartanSubalgebra_lieSubalgebra_unipotentSubgroup :
    ¬ (lieSubalgebra (specialLinearSubgroup (Fin 2)) unipotentSubgroup).IsCartanSubalgebra := by
  intro hC
  have htr : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := by
    simp [Matrix.trace_fin_two]
  have hmem : (⟨!![1, 0; 0, -1], (mem_lieAlgebra_specialLinearSubgroup_iff _).2 htr⟩ :
      lieAlgebra (specialLinearSubgroup (Fin 2))) ∈
      (lieSubalgebra (specialLinearSubgroup (Fin 2)) unipotentSubgroup).normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff]
    rintro ⟨Y, hY⟩ hY'
    obtain ⟨c, rfl⟩ := (mem_lieAlgebra_unipotentSubgroup_iff Y).1 hY'
    refine (mem_lieAlgebra_unipotentSubgroup_iff _).2 ⟨2 * c, ?_⟩
    change (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, c; 0, 0] -
      !![0, c; 0, 0] * !![1, 0; 0, -1] = !![0, 2 * c; 0, 0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring
  rw [hC.self_normalizing] at hmem
  obtain ⟨c, hc⟩ := (mem_lieAlgebra_unipotentSubgroup_iff _).1 hmem
  have h00 := congrFun (congrFun hc 0) 0
  simp at h00

/-- The matrix `!![1, a; 0, 1]` as an element of `GL 2 ℂ`. -/
def unipotentElement (a : ℂ) : GL (Fin 2) ℂ where
  val := !![1, a; 0, 1]
  inv := !![1, -a; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- A regular function on `GL 2 ℂ` is a polynomial in `a` along the matrices `!![1, a; 0, 1]`. -/
theorem exists_polynomial_of_mem_regularFunctions (f : GL (Fin 2) ℂ → ℂ)
    (hf : f ∈ regularFunctions (Fin 2) ℂ) :
    ∃ p : Polynomial ℂ, ∀ a : ℂ, f (unipotentElement a) = p.eval a := by
  unfold regularFunctions at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨⟨i, j⟩, rfl⟩ | rfl
    · fin_cases i <;> fin_cases j
      · exact ⟨1, fun a => by simp [unipotentElement]⟩
      · exact ⟨Polynomial.X, fun a => by simp [unipotentElement]⟩
      · exact ⟨0, fun a => by simp [unipotentElement]⟩
      · exact ⟨1, fun a => by simp [unipotentElement]⟩
    · exact ⟨1, fun a => by simp [unipotentElement, Matrix.det_fin_two]⟩
  | algebraMap r => exact ⟨Polynomial.C r, fun a => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, fun a => by rw [Pi.add_apply, hp, hq, Polynomial.eval_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p * q, fun a => by rw [Pi.mul_apply, hp, hq, Polynomial.eval_mul]⟩

/-- **No characters on a unipotent group.** The character lattice of the group of the matrices
`!![1, a; 0, 1]` is zero: a character is a polynomial in `a`, and a polynomial that equals
`exp (c * a)` for every `a` is constant. -/
theorem characterLattice_unipotentSubgroup :
    characterLattice unipotentSubgroup unipotentSubgroup = ⊥ := by
  rw [eq_bot_iff]
  rintro l ⟨f, hf, g, -, -, -, hexp⟩
  obtain ⟨p, hp⟩ := exists_polynomial_of_mem_regularFunctions f hf
  have hE : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ lieAlgebra unipotentSubgroup :=
    (mem_lieAlgebra_unipotentSubgroup_iff _).2 ⟨1, rfl⟩
  let E : lieSubalgebra unipotentSubgroup unipotentSubgroup := ⟨⟨_, hE⟩, hE⟩
  have hval : ∀ a : ℂ, p.eval a = Complex.exp (a * l E) := by
    intro a
    rw [← hp a]
    have h := hexp (a • E) (unipotentElement a) ⟨a, rfl⟩ (by
      change (unipotentElement a : Matrix (Fin 2) (Fin 2) ℂ) =
        NormedSpace.exp (a • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ))
      rw [exp_eq_one_add_of_mul_self_eq_zero]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [unipotentElement]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    rw [h, map_smul, smul_eq_mul]
  have hc : l E = 0 := by
    by_contra hne
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    have hinf : Set.Infinite {x : ℂ | p.eval x = (1 : Polynomial ℂ).eval x} := by
      refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective
        (f := fun k : ℕ => (k : ℂ) * (2 * Real.pi * Complex.I) / l E) ?_)
      · rintro _ ⟨k, rfl⟩
        change p.eval _ = (1 : Polynomial ℂ).eval _
        rw [hval, Polynomial.eval_one, div_mul_cancel₀ _ hne]
        exact Complex.exp_nat_mul_two_pi_mul_I k
      · intro j k hjk
        have h1 : (j : ℂ) * (2 * Real.pi * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) :=
          (div_left_inj' hne).1 hjk
        exact Nat.cast_injective (mul_right_cancel₀ h2pi h1)
    have hp1 : p = 1 := Polynomial.eq_of_infinite_eval_eq p 1 hinf
    have h := hval (Real.pi * Complex.I / l E)
    rw [hp1, Polynomial.eval_one, div_mul_cancel₀ _ hne, Complex.exp_pi_mul_I] at h
    norm_num at h
  rw [AddSubgroup.mem_bot]
  refine LinearMap.ext fun H => ?_
  obtain ⟨h, hh⟩ := (mem_lieAlgebra_unipotentSubgroup_iff _).1 (H : lieAlgebra unipotentSubgroup).2
  have hH : H = h • E := by
    apply Subtype.ext
    apply Subtype.ext
    change ((H : lieAlgebra unipotentSubgroup) : Matrix (Fin 2) (Fin 2) ℂ) =
      h • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)
    rw [hh]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hH, map_smul, hc, smul_zero, LinearMap.zero_apply]

/-- The group of the matrices `!![1, k; 0, 1]` with an integer `k`, a subgroup of `GL 2 ℂ` that is
discrete and not Zariski closed. -/
def integerUnipotentSubgroup : Subgroup (GL (Fin 2) ℂ) where
  carrier := {g | ∃ k : ℤ, (g : Matrix (Fin 2) (Fin 2) ℂ) = !![1, (k : ℂ); 0, 1]}
  mul_mem' := by
    rintro g g' ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    rw [Units.val_mul, hk, hl]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  one_mem' := ⟨0, by
    rw [Units.val_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp⟩
  inv_mem' := by
    rintro g ⟨k, hk⟩
    refine ⟨-k, Units.inv_eq_of_mul_eq_one_right ?_⟩
    rw [hk]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Powers of a matrix `!![1, a; 0, 1]`. -/
theorem pow_unipotent (a : ℂ) (N : ℕ) :
    (!![1, a; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ N = !![1, N * a; 0, 1] := by
  induction N with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ N ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul, add_comm]

/-- **Outside the domain.**  A discrete group contains no one-parameter group, so the default value
for the group of the matrices `!![1, k; 0, 1]` with an integer `k` is zero. -/
theorem lieAlgebra_integerUnipotentSubgroup : lieAlgebra integerUnipotentSubgroup = ⊥ := by
  rw [eq_bot_iff, lieAlgebra_le_iff]
  intro X hX
  have h1 : (fun t : ℝ => NormedSpace.exp (t • X)) = fun _ => 1 := by
    funext t
    obtain ⟨g, ⟨k, hk⟩, hgt⟩ := hX t
    obtain ⟨g', ⟨l, hl⟩, hgt'⟩ := hX (t / ((k.natAbs + 1 : ℕ) : ℝ))
    have h2 : NormedSpace.exp (t • X) = (g' : Matrix (Fin 2) (Fin 2) ℂ) ^ (k.natAbs + 1) := by
      rw [hgt', ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_div_cancel₀ t (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))]
    have h3 : (k : ℂ) = ((k.natAbs + 1 : ℕ) : ℂ) * (l : ℂ) := by
      have h := congrFun (congrFun (hk.symm.trans (hgt.trans h2)) 0) 1
      rw [hl, pow_unipotent] at h
      simpa using h
    have h4 : k = ((k.natAbs + 1 : ℕ) : ℤ) * l :=
      Int.cast_injective (α := ℂ) (by rw [Int.cast_mul, Int.cast_natCast]; exact h3)
    have h5 : k = 0 := by
      by_contra hne
      have hdvd : ((k.natAbs + 1 : ℕ) : ℤ) ∣ k := ⟨l, h4⟩
      have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hne) (Int.natAbs_dvd_natAbs.2 hdvd)
      rw [Int.natAbs_natCast] at hle
      omega
    rw [← hgt, hk, h5]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  rw [h1] at h2
  exact (LieSubalgebra.mem_bot _).2 (h2.unique (hasDerivAt_const (0 : ℝ) _))

/-- The unipotent group of the matrices `!![1, a; 0, 1]` is the set of common zeros of three
regular functions. -/
theorem unipotentSubgroup_eq_zeroSet :
    ∃ S ⊆ (regularFunctions (Fin 2) ℂ : Set (GL (Fin 2) ℂ → ℂ)),
      (unipotentSubgroup : Set (GL (Fin 2) ℂ)) = {g | ∀ f ∈ S, f g = 0} := by
  have he := fun i j : Fin 2 => entry_mem_regularFunctions (n := Fin 2) ℂ i j
  refine ⟨{(fun g : GL (Fin 2) ℂ => (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) - 1,
    fun g : GL (Fin 2) ℂ => (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0,
    (fun g : GL (Fin 2) ℂ => (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) - 1}, ?_, ?_⟩
  · rintro f (rfl | rfl | rfl)
    exacts [sub_mem (he 0 0) (one_mem _), he 1 0, sub_mem (he 1 1) (one_mem _)]
  · ext g
    constructor
    · rintro ⟨a, ha⟩ f (rfl | rfl | rfl) <;> simp [ha]
    · intro hg
      have h0 := hg _ (Or.inl rfl)
      have h1 := hg _ (Or.inr (Or.inl rfl))
      have h2 := hg _ (Or.inr (Or.inr rfl))
      refine ⟨(g : Matrix (Fin 2) (Fin 2) ℂ) 0 1, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j
      exacts [sub_eq_zero.1 h0, rfl, h1, sub_eq_zero.1 h2]

/-- **The group has to be Zariski closed.**  The matrix `!![0, 1; 0, 0]` is tangent at the identity
to the group of the matrices `!![1, k; 0, 1]` with an integer `k`, because a regular function that
vanishes on it vanishes for every complex `k`; but it does not lie in the Lie algebra generated by
the one-parameter groups, which is zero. -/
theorem mem_tangentSpace_integerUnipotentSubgroup_not_mem_lieAlgebra :
    (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈
        FurtherNotions.tangentSpace integerUnipotentSubgroup ∧
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∉ lieAlgebra integerUnipotentSubgroup := by
  constructor
  · rw [tangentSpace_eq_of_forall_vanishing_iff (G' := unipotentSubgroup) fun f hf => ?_,
      ← coe_lieAlgebra_eq_tangentSpace unipotentSubgroup_eq_zeroSet]
    · exact (mem_lieAlgebra_unipotentSubgroup_iff _).2 ⟨1, rfl⟩
    · refine ⟨?_, fun h g ⟨k, hk⟩ => h g ⟨k, hk⟩⟩
      rintro h g ⟨a, ha⟩
      obtain ⟨p, hp⟩ := exists_polynomial_of_mem_regularFunctions f hf
      have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
        (Set.Infinite.mono (s := Set.range fun k : ℤ => (k : ℂ)) (by
          rintro _ ⟨k, rfl⟩
          exact (hp k).symm.trans (h _ ⟨k, rfl⟩))
          (Set.infinite_range_of_injective Int.cast_injective))
      have hg : g = unipotentElement a := Units.ext ha
      rw [hg, hp, hp0, Polynomial.eval_zero]
  · rw [lieAlgebra_integerUnipotentSubgroup, LieSubalgebra.mem_bot]
    intro h
    simpa using congrFun (congrFun h 0) 1

end Unipotent

end LinearAlgebraicGroup
