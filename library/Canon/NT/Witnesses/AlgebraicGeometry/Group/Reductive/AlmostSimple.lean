import Canon.AlgebraicGeometry.Group.Reductive.AlmostSimple
import Canon.AlgebraicGeometry.Group.Reductive.AlmostSimple.Sanity
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineGroupScheme
open AlgebraicGeometry.AffineGroupScheme.SimpleSanity TensorProduct

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Group.Reductive.AlmostSimple

variable {K : Type u} [Field K]

/-- `SL₂` is not its own centre: `!![1, 1; 0, 1]` and `!![1, 0; -1, 1]` do not commute in
`SL₂(K)`. This is the conjunct `∃ R, Z(R) ≠ G(R)` of `IsAlmostSimple (SL₂)`. -/
theorem exists_center_specialLinear_two_ne_top :
    ∃ R, AlgebraicGroup.center (specialLinear K 2) R ≠ ⊤ := by
  refine ⟨CommAlgCat.of K K, fun htop => ?_⟩
  let g : Matrix.SpecialLinearGroup (Fin 2) K := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let h : Matrix.SpecialLinearGroup (Fin 2) K := ⟨!![1, 0; -1, 1], by simp [Matrix.det_fin_two]⟩
  have hg : g ∈ AlgebraicGroup.center (specialLinear K 2) (CommAlgCat.of K K) :=
    htop ▸ Subgroup.mem_top _
  have hcomm : g * h = h * g := hg.2 (CommAlgCat.of K K) (𝟙 _) h trivial
  have h00 := congrArg (fun m : Matrix.SpecialLinearGroup (Fin 2) K =>
    (m : Matrix (Fin 2) (Fin 2) K) 0 0) hcomm
  change (!![1, 1; 0, 1] * !![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) K) 0 0 =
    (!![1, 0; -1, 1] * !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) K) 0 0 at h00
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two] at h00
  simp at h00

section Corep

variable (K) in
/-- The generic matrix `(x_{ij})` over `K[x_{ij}]`. -/
def genericMatrix : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2) K) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

variable (K) in
/-- The ideal `(det (x_{ij}) - 1)`. -/
def sl2Ideal : Ideal (MvPolynomial (Fin 2 × Fin 2) K) :=
  Ideal.span {(genericMatrix K).det - 1}

variable (K) in
/-- The coordinate ring `K[x_{ij}] / (det - 1)` of `SL₂`. -/
abbrev sl2Ring : Type u := MvPolynomial (Fin 2 × Fin 2) K ⧸ sl2Ideal K

/-- Evaluation of `K[x_{ij}]` at a matrix. -/
def evalAt {R : Type u} [CommRing R] [Algebra K R] (M : Matrix (Fin 2) (Fin 2) R) :
    MvPolynomial (Fin 2 × Fin 2) K →ₐ[K] R :=
  MvPolynomial.aeval fun ij => M ij.1 ij.2

theorem evalAt_det {R : Type u} [CommRing R] [Algebra K R] (M : Matrix (Fin 2) (Fin 2) R) :
    evalAt M (genericMatrix K).det = M.det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp [evalAt, genericMatrix]

theorem mk_det : Ideal.Quotient.mk (sl2Ideal K) (genericMatrix K).det = 1 := by
  rw [← map_one (Ideal.Quotient.mk (sl2Ideal K)), Ideal.Quotient.eq]
  exact Ideal.subset_span rfl

/-- The evaluation `K[x_{ij}] / (det - 1) → R` at a point of `SL₂(R)`. -/
def evalSL {R : Type u} [CommRing R] [Algebra K R] (M : Matrix.SpecialLinearGroup (Fin 2) R) :
    sl2Ring K →ₐ[K] R :=
  Ideal.Quotient.liftₐ (sl2Ideal K) (evalAt (M : Matrix (Fin 2) (Fin 2) R)) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, map_sub, map_one, evalAt_det, M.2, sub_self, mul_zero]

/-- The point of `SL₂(R)` of a homomorphism `K[x_{ij}] / (det - 1) → R`. -/
def pointOf {R : Type u} [CommRing R] [Algebra K R] (f : sl2Ring K →ₐ[K] R) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨Matrix.of fun i j => f (Ideal.Quotient.mk _ (MvPolynomial.X (i, j))), by
    have h := congrArg f (mk_det (K := K))
    rw [map_one, ← Ideal.Quotient.mkₐ_eq_mk K, ← AlgHom.comp_apply, AlgHom.map_det] at h
    rw [← h]
    congr 1⟩

variable (K) in
/-- `SL₂ = Spec K[x_{ij}] / (det - 1)`: `specialLinear K 2` is corepresented by its coordinate
ring. -/
def sl2Corep : (specialLinear K 2 ⋙ forget GrpCat).CorepresentableBy
    (CommAlgCat.of K (sl2Ring K)) where
  homEquiv {R} :=
    { toFun := fun f => (pointOf f.hom : Matrix.SpecialLinearGroup (Fin 2) R)
      invFun := fun M => CommAlgCat.ofHom (evalSL (show Matrix.SpecialLinearGroup (Fin 2) R
        from M))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        apply Ideal.Quotient.algHom_ext
        apply MvPolynomial.algHom_ext
        intro ij
        simp only [evalSL, evalAt, pointOf, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        erw [Ideal.Quotient.lift_mk]
        simp
      right_inv := fun (M : Matrix.SpecialLinearGroup (Fin 2) R) => by
        apply Subtype.ext
        ext i j
        change evalAt (M : Matrix (Fin 2) (Fin 2) R) (MvPolynomial.X (i, j)) = M i j
        simp [evalAt] }
  homEquiv_comp _ _ := rfl

instance isCorepresentable_specialLinear_two :
    (specialLinear K 2 ⋙ forget GrpCat).IsCorepresentable :=
  (sl2Corep K).isCorepresentable

/-- `SL₂` is an algebraic group: `O(SL₂) = K[x_{ij}]/(det - 1)` is of finite type. -/
theorem isAlgebraicGroup_specialLinear_two : IsAlgebraicGroup (specialLinear K 2) :=
  Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType K (sl2Ring K)))
    (CommAlgCat.algEquivOfIso (sl2Corep K).isoCoreprX)

end Corep

section SixStep

open AlgebraicGroup

/-- The ring isomorphism `ℚ ⊗_ℚ R ≅ R`. -/
def lidHom (R : CommAlgCat.{0} ℚ) :
    (CommAlgCat.extendScalars ℚ ℚ).obj R →+* R :=
  (Algebra.TensorProduct.lid ℚ R).toRingHom

theorem lid_map_natural {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (x : ℚ ⊗[ℚ] R) :
    Algebra.TensorProduct.lid ℚ S (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) φ x) =
      φ (Algebra.TensorProduct.lid ℚ R x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.lid_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem lidHom_natural {R S : CommAlgCat.{0} ℚ} (φ : R ⟶ S)
    (x : (CommAlgCat.extendScalars ℚ ℚ).obj R) :
    lidHom S (((CommAlgCat.extendScalars ℚ ℚ).map φ).hom x) = φ.hom (lidHom R x) :=
  lid_map_natural φ.hom x

/-- `Res_{ℚ/ℚ} SL₂ → SL₂`, from `ℚ ⊗_ℚ R ≅ R` (an isomorphism of group functors). -/
def resToSL2 :
    pi (fun _ : Fin 1 => restrictionOfScalars ℚ (specialLinear ℚ 2)) ⟶ specialLinear ℚ 2 where
  app R := GrpCat.ofHom ((Matrix.SpecialLinearGroup.map (lidHom R)).comp
    (Pi.evalMonoidHom _ 0))
  naturality R S φ := by
    ext x
    apply Subtype.ext
    ext i j
    exact lidHom_natural φ ((show Matrix.SpecialLinearGroup (Fin 2)
      ((CommAlgCat.extendScalars ℚ ℚ).obj R) from x 0).1 i j)

/-- `ℚ ⊗_ℚ R → R` is injective, so `SL₂(ℚ ⊗_ℚ R) → SL₂(R)` is. -/
theorem map_lidHom_symm (R : CommAlgCat.{0} ℚ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ((CommAlgCat.extendScalars ℚ ℚ).obj R)) :
    Matrix.SpecialLinearGroup.map (Algebra.TensorProduct.lid ℚ R).symm.toRingHom
      (Matrix.SpecialLinearGroup.map (lidHom R) g) = g := by
  apply Subtype.ext
  ext a b
  exact (Algebra.TensorProduct.lid ℚ R).symm_apply_apply (g.1 a b)

theorem isCentralQuotient_resToSL2 : IsCentralQuotient resToSL2 := by
  refine ⟨fun R x hx => ?_, fun R b => ⟨R, 𝟙 R,
    AlgebraicGroup.AlmostSimpleSanity.faithfullyFlat_id R,
    AlgebraicGroup.AlmostSimpleSanity.finitePresentation_id R,
    fun _ => Matrix.SpecialLinearGroup.map (Algebra.TensorProduct.lid ℚ R).symm.toRingHom b, ?_⟩⟩
  · have h : Matrix.SpecialLinearGroup.map (lidHom R) (x 0) = 1 := MonoidHom.mem_ker.1 hx
    have hx1 : x = 1 := by
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      change x 0 = (1 : Matrix.SpecialLinearGroup (Fin 2) ((CommAlgCat.extendScalars ℚ ℚ).obj R))
      rw [← map_lidHom_symm R (x 0), h, map_one]
      rfl
    rw [hx1]
    exact Subgroup.one_mem _
  · rw [CategoryTheory.Functor.map_id]
    apply Subtype.ext
    ext i j
    change (Algebra.TensorProduct.lid ℚ R) ((Algebra.TensorProduct.lid ℚ R).symm _) = _
    rw [AlgEquiv.apply_symm_apply]
    rfl

theorem isTorus_splitTorus_rat_zero : AffineGroupScheme.IsTorus (splitTorus ℚ 0) :=
  ⟨0, ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)⟩⟩

theorem isCentralQuotient_fst_splitTorus_zero :
    IsCentralQuotient
      (AlgebraicGroup.AlmostSimpleSanity.fstHom (specialLinear ℚ 2) (splitTorus ℚ 0)) := by
  refine ⟨fun R x hx => ?_, fun R b => ⟨R, 𝟙 R,
    AlgebraicGroup.AlmostSimpleSanity.faithfullyFlat_id R,
    AlgebraicGroup.AlmostSimpleSanity.finitePresentation_id R, (b, 1), ?_⟩⟩
  · obtain ⟨s, t⟩ := x
    have hs : s = 1 := MonoidHom.mem_ker.1 hx
    have ht : t = 1 := funext fun i => Fin.elim0 i
    have hx1 : ((s, t) : (prod (specialLinear ℚ 2) (splitTorus ℚ 0)).obj R) = 1 := by
      rw [hs, ht]; rfl
    rw [hx1]
    exact Subgroup.one_mem _
  · rw [CategoryTheory.Functor.map_id]
    rfl

/-- Reduction of the first genuine six-step presentation to the structure theory of `SL₂`: if
`SL₂` over `ℚ` is split, geometrically almost simple and simply connected, then `SL₂` has the
presentation `n = 1`, `L₁ = ℚ`, `H₁ = SL₂`, `S = Res_{ℚ/ℚ} SL₂ = SL₂`, `T = 1`. -/
theorem nonempty_sixStepPresentation_specialLinear_two_of
    (hsplit : AffineGroupScheme.IsSplit (specialLinear ℚ 2))
    (hgas : IsGeometricallyAlmostSimple (specialLinear ℚ 2))
    (hsc : IsSimplyConnected (specialLinear ℚ 2)) :
    Nonempty (SixStepPresentation (specialLinear ℚ 2)) :=
  ⟨{ n := 1
     L := fun _ => ℚ
     field := fun _ => inferInstance
     algebra := fun _ => inferInstance
     finiteDimensional := fun _ => inferInstance
     isSeparable := fun _ => inferInstance
     H := fun _ => specialLinear ℚ 2
     corep := fun _ => inferInstance
     isTwist := fun _ => ⟨specialLinear ℚ 2, inferInstance, hsplit, hgas, hsc, ⟨Iso.refl _⟩⟩
     S := specialLinear ℚ 2
     corepS := inferInstance
     π₁ := resToSL2
     isCentralQuotient_π₁ := isCentralQuotient_resToSL2
     T := splitTorus ℚ 0
     corepT := inferInstance
     isTorus := isTorus_splitTorus_rat_zero
     π₂ := AlgebraicGroup.AlmostSimpleSanity.fstHom _ _
     isCentralQuotient_π₂ := isCentralQuotient_fst_splitTorus_zero }⟩

end SixStep

end NT.Witnesses.AlgebraicGeometry.Group.Reductive.AlmostSimple
