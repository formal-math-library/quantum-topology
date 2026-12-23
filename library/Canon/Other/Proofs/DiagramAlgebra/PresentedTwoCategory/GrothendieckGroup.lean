import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Completion
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.HomGroup
import Canon.Other.Proofs.QuantumGroup.GenericParameter

/-!
# The decategorification of a presented linear 2-category

For each pair of objects we take the split Grothendieck group of the additive idempotent
completed category of 1-arrows. Horizontal composition multiplies classes; when the grading group
is `ℤ` the shift makes the groups modules over `ℤ[q, q⁻¹]`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L X Γ}

namespace TwoPresentation

variable {lam mu nu : X}

namespace K0

variable (S lam) in
/-- The class of the identity 1-arrow of an object.


-/
def one : K0 S lam lam := of (Completion.of (ShiftedPath.identity S lam))

/-- The class of the unshifted 1-arrow of a path.

-/
def ofPath (x : List L) (h : lam + S.quiver.pathWeight x = mu) : K0 S lam mu :=
  of (Completion.of ⟨x, h, 0⟩)

variable (S) in
/-- The composition `K₀(μ, ν) × K₀(λ, μ) → K₀(λ, ν)` induced by horizontal composition of
1-arrows.



-/
def mul (lam mu nu : X) : K0 S mu nu →+ K0 S lam mu →+ K0 S lam nu :=
  SplitK0.lift (fun F => SplitK0.map (Completion.leftComposition (S := S) (lam := lam) F))
    (fun F F' e => SplitK0.hom_ext fun G => by
      rw [SplitK0.map_of, SplitK0.map_of]
      exact SplitK0.of_eq_of_iso ((Completion.rightComposition G).mapIso e))
    fun F F' b hb => SplitK0.hom_ext fun G => by
      have := Limits.preservesBinaryBiproducts_of_preservesBiproducts
        (Completion.rightComposition (S := S) (nu := nu) G)
      refine (SplitK0.map_of _ G).trans ((SplitK0.of_bicone
        ((Completion.rightComposition G).mapBinaryBicone b)
        (Limits.isBinaryBilimitOfPreserves _ hb)).trans ?_)
      exact congrArg₂ (· + ·) (SplitK0.map_of (Completion.leftComposition F) G).symm
        (SplitK0.map_of (Completion.leftComposition F') G).symm

@[simp] lemma mul_of_of (F : Completion S mu nu) (G : Completion S lam mu) :
    mul S lam mu nu (of F) (of G) = of (Completion.hcomp F G) :=
  SplitK0.map_of _ G

section Graded

variable {S : TwoPresentation.{w} k L X ℤ}

/-- Laurent polynomials act with the variable acting by the shift by one.


-/
def action : LaurentPolynomial ℤ →+* AddMonoid.End (K0 S lam mu) :=
  SplitK0.laurentAction (Completion.shiftEquivalence (S := S) 1)

instance : Module (LaurentPolynomial ℤ) (K0 S lam mu) :=
  Module.compHom _ (action (S := S) (lam := lam) (mu := mu))

/-- Laurent polynomials and the subring `ℤ[q, q⁻¹]` of `ℚ(q)` are isomorphic. -/
def laurentIso : LaurentPolynomial ℤ ≃+* integralLaurent :=
  RingEquiv.ofBijective integralLaurentHom.rangeRestrict
    ⟨fun _ _ h => integralLaurentHom_injective (congrArg Subtype.val h),
      integralLaurentHom.rangeRestrict_surjective⟩

instance : Module integralLaurent (K0 S lam mu) :=
  Module.compHom _ laurentIso.symm.toRingHom

lemma T_one_smul_of (F : Completion S lam mu) :
    (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • of F = of (F.shiftBy 1) := by
  show action (S := S) (LaurentPolynomial.T 1) (of F) = _
  refine (DFunLike.congr_fun (SplitK0.laurentAction_T (Completion.shiftEquivalence (S := S) 1) 1)
    (of F)).trans ?_
  simp [SplitK0.autOfEquivalence]
  exact SplitK0.map_of _ F

/-- An additive map that commutes with `q` is linear over `ℤ[q, q⁻¹]`. -/
lemma map_smul_of_map_T_one {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (LaurentPolynomial ℤ) M] [Module (LaurentPolynomial ℤ) N] (f : M →+ N)
    (h : ∀ x, f ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • x) =
      (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • f x)
    (p : LaurentPolynomial ℤ) (x : M) : f (p • x) = p • f x := by
  have hi : ∀ (n : ℕ) (x : M), f ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • x) =
      (LaurentPolynomial.T n : LaurentPolynomial ℤ) • f x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      rw [Nat.cast_succ, LaurentPolynomial.T_add, mul_smul, ih, h, mul_smul]
  have hz : ∀ (n : ℤ) (x : M), f ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • x) =
      (LaurentPolynomial.T n : LaurentPolynomial ℤ) • f x := by
    intro n x
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact hi m x
    · have h' := hi m ((LaurentPolynomial.T (-(m : ℤ)) : LaurentPolynomial ℤ) • x)
      rw [← mul_smul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
        one_smul] at h'
      rw [h', ← mul_smul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
        one_smul]
  induction p using LaurentPolynomial.induction_on' with
  | add p r hp hr => rw [add_smul, map_add, hp, hr, add_smul]
  | C_mul_T n a =>
    rw [eq_intCast LaurentPolynomial.C a, mul_smul, mul_smul, Int.cast_smul_eq_zsmul,
      Int.cast_smul_eq_zsmul, map_zsmul, hz]

lemma hcomp_shiftBy_left (n : ℤ) (F : S.ShiftedPath mu nu) (G : S.ShiftedPath lam mu) :
    (F.shiftBy n).hcomp G = (F.hcomp G).shiftBy n :=
  ShiftedPath.ext' rfl (add_right_comm _ n _)

lemma hcomp_shiftBy_right (n : ℤ) (F : S.ShiftedPath mu nu) (G : S.ShiftedPath lam mu) :
    F.hcomp (G.shiftBy n) = (F.hcomp G).shiftBy n :=
  ShiftedPath.ext' rfl (add_assoc _ _ n).symm

lemma hcompHom_shiftFunctor_left (n : ℤ) {F F' : S.ShiftedPath mu nu} {G G' : S.ShiftedPath lam mu}
    (f : F ⟶ F') (g : G ⟶ G') :
    ShiftedPath.hcompHom ((ShiftedPath.shiftFunctor n).map f) g ≫
        eqToHom (hcomp_shiftBy_left n F' G') =
      eqToHom (hcomp_shiftBy_left n F G) ≫
        (ShiftedPath.shiftFunctor n).map (ShiftedPath.hcompHom f g) := by
  induction f using Submodule.Quotient.induction_on with
  | H a =>
    induction g using Submodule.Quotient.induction_on with
    | H b =>
      exact ShiftedPath.mk_comp_eqToHom (hcomp_shiftBy_left n F G)
        (hcomp_shiftBy_left n F' G') _ _ rfl

lemma hcompHom_shiftFunctor_right (n : ℤ) {F F' : S.ShiftedPath mu nu} {G G' : S.ShiftedPath lam mu}
    (f : F ⟶ F') (g : G ⟶ G') :
    ShiftedPath.hcompHom f ((ShiftedPath.shiftFunctor n).map g) ≫
        eqToHom (hcomp_shiftBy_right n F' G') =
      eqToHom (hcomp_shiftBy_right n F G) ≫
        (ShiftedPath.shiftFunctor n).map (ShiftedPath.hcompHom f g) := by
  induction f using Submodule.Quotient.induction_on with
  | H a =>
    induction g using Submodule.Quotient.induction_on with
    | H b =>
      exact ShiftedPath.mk_comp_eqToHom (hcomp_shiftBy_right n F G)
        (hcomp_shiftBy_right n F' G') _ _ rfl

/-- Horizontal composition with shifted factor on the left. -/
def hcompShiftLeftIso (n : ℤ) (F : Completion S mu nu) (G : Completion S lam mu) :
    Completion.hcomp (F.shiftBy n) G ≅ (Completion.hcomp F G).shiftBy n :=
  Mat_.karoubiDiagonalIso
    (fun p => eqToIso (hcomp_shiftBy_left n (F.X.X p.1) (G.X.X p.2)))
    fun p q => by
      show ShiftedPath.hcompHom ((ShiftedPath.shiftFunctor n).map (F.p p.1 q.1)) (G.p p.2 q.2) ≫ _ =
        _ ≫ (ShiftedPath.shiftFunctor n).map (ShiftedPath.hcompHom (F.p p.1 q.1) (G.p p.2 q.2))
      exact hcompHom_shiftFunctor_left n (F.p p.1 q.1) (G.p p.2 q.2)

/-- Horizontal composition with shifted factor on the right. -/
def hcompShiftRightIso (n : ℤ) (F : Completion S mu nu) (G : Completion S lam mu) :
    Completion.hcomp F (G.shiftBy n) ≅ (Completion.hcomp F G).shiftBy n :=
  Mat_.karoubiDiagonalIso
    (fun p => eqToIso (hcomp_shiftBy_right n (F.X.X p.1) (G.X.X p.2)))
    fun p q => by
      show ShiftedPath.hcompHom (F.p p.1 q.1) ((ShiftedPath.shiftFunctor n).map (G.p p.2 q.2)) ≫ _ =
        _ ≫ (ShiftedPath.shiftFunctor n).map (ShiftedPath.hcompHom (F.p p.1 q.1) (G.p p.2 q.2))
      exact hcompHom_shiftFunctor_right n (F.p p.1 q.1) (G.p p.2 q.2)

/-- The product `K₀(μ, ν) × K₀(λ, μ) → K₀(λ, ν)` of horizontal composition as a bilinear map over
`ℤ[q, q⁻¹]`.


-/
def mulLinear (S : TwoPresentation.{w} k L X ℤ) (lam mu nu : X) :
    K0 S mu nu →ₗ[LaurentPolynomial ℤ]
      K0 S lam mu →ₗ[LaurentPolynomial ℤ] K0 S lam nu where
  toFun x :=
    { toFun := mul S lam mu nu x
      map_add' := map_add _
      map_smul' := fun p y => map_smul_of_map_T_one (mul S lam mu nu x) (fun y => by
        refine DFunLike.congr_fun (f := (mul S lam mu nu x).comp
          (DistribSMul.toAddMonoidHom _ (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)))
          (g := (DistribSMul.toAddMonoidHom _ (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)).comp
            (mul S lam mu nu x)) (SplitK0.hom_ext fun G => ?_) y
        refine DFunLike.congr_fun (f := ((mul S lam mu nu).flip
            ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • of G)))
          (g := (DistribSMul.toAddMonoidHom _ (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)).comp
            ((mul S lam mu nu).flip (of G))) (SplitK0.hom_ext fun F => ?_) x
        show mul S lam mu nu (of F) ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • of G) =
          (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • mul S lam mu nu (of F) (of G)
        rw [T_one_smul_of, mul_of_of, mul_of_of, T_one_smul_of]
        exact SplitK0.of_eq_of_iso (hcompShiftRightIso 1 F G)) p y }
  map_add' x x' := LinearMap.ext fun y => by simp
  map_smul' p x := LinearMap.ext fun y => by
    show (mul S lam mu nu).flip y (p • x) = p • (mul S lam mu nu).flip y x
    refine map_smul_of_map_T_one ((mul S lam mu nu).flip y) (fun x => ?_) p x
    refine DFunLike.congr_fun (f := ((mul S lam mu nu).flip y).comp
      (DistribSMul.toAddMonoidHom _ (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)))
      (g := (DistribSMul.toAddMonoidHom _ (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)).comp
        ((mul S lam mu nu).flip y)) (SplitK0.hom_ext fun F => ?_) x
    refine DFunLike.congr_fun (f := mul S lam mu nu
        ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • of F))
      (g := (DistribSMul.toAddMonoidHom _ (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)).comp
        (mul S lam mu nu (of F))) (SplitK0.hom_ext fun G => ?_) y
    show mul S lam mu nu ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • of F) (of G) =
      (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • mul S lam mu nu (of F) (of G)
    rw [T_one_smul_of, mul_of_of, mul_of_of, T_one_smul_of]
    exact SplitK0.of_eq_of_iso (hcompShiftLeftIso 1 F G)

@[simp] lemma mulLinear_apply (x : K0 S mu nu) (y : K0 S lam mu) :
    mulLinear S lam mu nu x y = mul S lam mu nu x y :=
  rfl

end Graded

end K0

end TwoPresentation

end Canon
