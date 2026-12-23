import Canon.AlgebraicGeometry.Group.Algebraic.AdjointPoints.GeneralLinear
import Canon.Models.GeneralLinearCorep
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Complex.Basic

noncomputable section

namespace HeisenbergForm

open CategoryTheory MonoidalCategory TensorProduct AlgebraicGroup
open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.AffineGroupScheme.LieBracket

/-- The Heisenberg group on `R³`: `(a, b, c)(a', b', c') = (a + a', b + b', c + c' + a b')`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394 (a linear algebraic group).
-/
def Heis (R : Type) : Type := R × R × R

/-- The law of `Heis R`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
-/
instance instMulHeis (R : Type) [CommRing R] : Mul (Heis R) :=
  ⟨fun x y => ((x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2 + x.1 * y.2.1) : R × R × R)⟩

/-- The unit `(0, 0, 0)` of `Heis R`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
-/
instance instOneHeis (R : Type) [CommRing R] : One (Heis R) := ⟨((0, 0, 0) : R × R × R)⟩

/-- The inverse `(a, b, c)⁻¹ = (-a, -b, -c + a b)` in `Heis R`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
-/
instance instInvHeis (R : Type) [CommRing R] : Inv (Heis R) :=
  ⟨fun x => ((-x.1, -x.2.1, -x.2.2 + x.1 * x.2.1) : R × R × R)⟩

/-- `Heis R` is a group.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
-/
instance instGroupHeis (R : Type) [CommRing R] : Group (Heis R) :=
  Group.ofLeftAxioms
    (fun x y z => Prod.ext (add_assoc _ _ _) (Prod.ext (add_assoc _ _ _) (by
      change x.2.2 + y.2.2 + x.1 * y.2.1 + z.2.2 + (x.1 + y.1) * z.2.1 =
        x.2.2 + (y.2.2 + z.2.2 + y.1 * z.2.1) + x.1 * (y.2.1 + z.2.1)
      ring)))
    (fun x => Prod.ext (zero_add _) (Prod.ext (zero_add _) (by
      change 0 + x.2.2 + 0 * x.2.1 = x.2.2
      ring)))
    (fun x => Prod.ext (neg_add_cancel _) (Prod.ext (neg_add_cancel _) (by
      change -x.2.2 + x.1 * x.2.1 + x.2.2 + -x.1 * x.2.1 = 0
      ring)))

/-- The Heisenberg group functor on `F`-algebras, `R ↦ Heis R`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
-/
def heis (F : Type) [Field F] : CommAlgCat.{0} F ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Heis R)
  map φ := GrpCat.ofHom
    { toFun := fun x => ((φ.hom x.1, φ.hom x.2.1, φ.hom x.2.2) : _ × _ × _)
      map_one' := Prod.ext (map_zero _) (Prod.ext (map_zero _) (map_zero _))
      map_mul' := fun x y => Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _) (by
        change φ.hom (x.2.2 + y.2.2 + x.1 * y.2.1) =
          φ.hom x.2.2 + φ.hom y.2.2 + φ.hom x.1 * φ.hom y.2.1
        simp)) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `Spec F[x, y, z]` corepresents the Heisenberg group: `f ↦ (f x, f y, f z)`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
-/
def heisCorep (F : Type) [Field F] :
    (heis F ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of F (MvPolynomial (Fin 3) F)) where
  homEquiv {Y} :=
    { toFun := fun f => (show Heis Y from
        (f.hom (MvPolynomial.X 0), f.hom (MvPolynomial.X 1), f.hom (MvPolynomial.X 2)))
      invFun := fun y => CommAlgCat.ofHom (MvPolynomial.aeval
        ![(show Heis Y from y).1, (show Heis Y from y).2.1, (show Heis Y from y).2.2])
      left_inv := fun f => CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i => by
        fin_cases i <;> simp)
      right_inv := fun y => by
        change ((MvPolynomial.aeval _ (MvPolynomial.X 0), MvPolynomial.aeval _ (MvPolynomial.X 1),
          MvPolynomial.aeval _ (MvPolynomial.X 2)) : Y × Y × Y) = (show Heis Y from y)
        simp
        rfl }
  homEquiv_comp _ _ := rfl

/-- The Heisenberg group is corepresentable.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
-/
instance instIsCorepresentableHeis (F : Type) [Field F] :
    (heis F ⋙ forget GrpCat).IsCorepresentable :=
  (heisCorep F).isCorepresentable

/-- The Heisenberg group is an algebraic group: `O ≅ F[x, y, z]` is of finite type.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
-/
theorem isAlgebraicGroup_heis (F : Type) [Field F] : IsAlgebraicGroup (heis F) := by
  have e := (heisCorep F).isoCoreprX
  refine Algebra.FiniteType.of_surjective e.hom.hom fun y => ⟨e.inv.hom y, ?_⟩
  change (e.inv ≫ e.hom).hom y = y
  rw [e.inv_hom_id]
  rfl

/-- The Heisenberg group over `ℚ`, restricted to `ℝ`-algebras, is the Heisenberg group over `ℝ`;
the isomorphism is the identity.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
-/
def heisFormIso : CommAlgCat.restrictScalarsToBase ℚ ⋙ heis ℚ ≅ heis ℝ :=
  Iso.refl _

/-- The standard `ℚ`-structure on the Heisenberg group over `ℝ`: the `ℚ`-form is the Heisenberg
group over `ℚ`, and the comparison is the identity.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
-/
def heisForm : RationalGroupStructure ℚ (heis ℝ) where
  form := heis ℚ
  hom := heisFormIso.hom

/-- `GL_ℚ(g(ℚ))`, `g(ℚ)` the Lie algebra of the Heisenberg group over `ℚ`, is corepresentable:
`g(ℚ)` is finite-dimensional (the dual of the cotangent space at the unit of the finite-type
`O(G₀)`), so `g(ℚ) ≅ ℚⁿ` and the library's `GL_{ℚⁿ}` is carried along `glMapIso`.
See more: getz-hahn, Example 2.5 (`GL_V` affine for `V` finite free).
-/
instance instIsCorepresentableGLLieHeis :
    (Module.generalLinearGroupFunctor ℚ (LieVec heisForm.form) ⋙
      forget GrpCat).IsCorepresentable := by
  have hA : Algebra.FiniteType ℚ (heisForm.form ⋙ forget GrpCat).coreprX :=
    isAlgebraicGroup_heis ℚ
  have h1 := finite_cotangent (counit heisForm.form)
  have h2 : Module.Finite ℚ (pointDer (counit heisForm.form) ℚ) :=
    Module.Finite.equiv (pointDerEquivCotangentDual (counit heisForm.form) ℚ).symm
  have h3 : Module.Finite ℚ (LieVec heisForm.form) :=
    Module.Finite.equiv (lieVecEquivPointDer heisForm.form).symm
  exact corepresentable_of_natIso _ (Functor.isoWhiskerRight
    (glMapIso (Module.finBasis ℚ (LieVec heisForm.form)).equivFun.symm) (forget GrpCat))

/-- The point `x₀ = (0, ε, 0)` of `Lie` of the Heisenberg group over `ℚ`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
-/
def x0H : lieAlgebra heisForm.form :=
  ⟨show Heis (DualNumber ℚ) from (0, DualNumber.eps, 0), by
    refine MonoidHom.mem_ker.mpr ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact map_zero _
    · change TrivSqZeroExt.fst (DualNumber.eps : DualNumber ℚ) = 0
      simp
    · exact map_zero _⟩

/-- The point `(0, ε ⊗ 2, 0)` of `𝔤₀(ℝ)`, where `G₀` is the Heisenberg group over `ℚ` and `ℝ` is
viewed as a `ℚ`-algebra.
Original citation: Poonen (2017), Rational points on varieties, Remark 5.6.24.
See more: Gille, Introduction to reductive group schemes over rings, §8.2.
-/
def xR : lieAlgebraPoints heisForm.form
    ((CommAlgCat.restrictScalarsToBase ℚ).obj (CommAlgCat.of ℝ ℝ)) :=
  ⟨show Heis (DualNumber ℚ ⊗[ℚ] ((CommAlgCat.restrictScalarsToBase ℚ).obj (CommAlgCat.of ℝ ℝ)))
    from (0, (DualNumber.eps : DualNumber ℚ) ⊗ₜ[ℚ]
      (2 : (CommAlgCat.restrictScalarsToBase ℚ).obj (CommAlgCat.of ℝ ℝ)), 0), by
    refine MonoidHom.mem_ker.mpr ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact map_zero _
    · change ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom ℚ ℚ ℚ) ▷ _) ≫ (λ_ _).hom).hom
        ((DualNumber.eps : DualNumber ℚ) ⊗ₜ[ℚ]
          (2 : (CommAlgCat.restrictScalarsToBase ℚ).obj (CommAlgCat.of ℝ ℝ))) = 0
      rw [constPart_tmul]
      simp
    · exact map_zero _⟩

/-- The point `g₀ = (1, 0, 0)` of the Heisenberg group over `ℚ` at `ℝ` (seen over `ℚ`).
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
-/
def g0R : heisForm.form.obj ((CommAlgCat.restrictScalarsToBase ℚ).obj (CommAlgCat.of ℝ ℝ)) :=
  show Heis ((CommAlgCat.restrictScalarsToBase ℚ).obj (CommAlgCat.of ℝ ℝ)) from (1, 0, 0)

/-- The point `(i, 0, 0)` of the Heisenberg group at `ℂ` (seen over `ℚ`): not `ℚ`-rational, and not
central.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
-/
def gI : (CommAlgCat.restrictScalarsToBase ℚ ⋙ heisForm.form).obj (CommAlgCat.of ℝ ℂ) :=
  show Heis ℂ from (Complex.I, 0, 0)

/-- The point `(1, 0, 0)` of the Heisenberg group over `ℝ` (not central).
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
-/
def gRe : (heis ℝ).obj (CommAlgCat.of ℝ ℝ) := show Heis ℝ from (1, 0, 0)

/-- The point `(0, ε, 0)` of `Lie` of the Heisenberg group over `ℝ`.
See more: clay-harmonic-analysis-trace-formula, §3, pdf p. 394.
-/
def xRe : lieAlgebra (heis ℝ) :=
  ⟨show Heis (DualNumber ℝ) from (0, DualNumber.eps, 0), by
    refine MonoidHom.mem_ker.mpr ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact map_zero _
    · change TrivSqZeroExt.fst (DualNumber.eps : DualNumber ℝ) = 0
      simp
    · exact map_zero _⟩

end HeisenbergForm
