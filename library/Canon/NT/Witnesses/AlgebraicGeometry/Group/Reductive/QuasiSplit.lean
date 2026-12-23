import Canon.AlgebraicGeometry.Group.Reductive.QuasiSplit
import Canon.AlgebraicGeometry.Group.Reductive.QuasiSplit.Sanity
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.LinearCombination

universe u

open CategoryTheory

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Group.Reductive.QuasiSplit

variable (k : Type) [Field k]

/-- The multiplicative group `𝔾_m` over `k`, `A ↦ Aˣ`, commutative. -/
def gm : CommAlgCat.{0} k ⥤ CommGrpCat.{0} where
  obj A := CommGrpCat.of Aˣ
  map f := CommGrpCat.ofHom (Units.map (f.hom : _ →* _))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `𝔾_m` is corepresented by the Laurent polynomials `k[T, T⁻¹]`. -/
def gmCorep :
    (gm k ⋙ forget CommGrpCat).CorepresentableBy (CommAlgCat.of k (LaurentPolynomial k)) where
  homEquiv {Y} :=
    { toFun := fun f => (⟨f.hom (LaurentPolynomial.T 1), f.hom (LaurentPolynomial.T (-1)),
        by rw [← map_mul, ← LaurentPolynomial.T_add]; simp,
        by rw [← map_mul, ← LaurentPolynomial.T_add]; simp⟩ : Yˣ)
      invFun := fun u => CommAlgCat.ofHom (AddMonoidAlgebra.lift k Y ℤ
        ((Units.coeHom Y).comp (zpowersHom Yˣ u)))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        rw [CommAlgCat.hom_ofHom]
        conv_rhs => rw [← (AddMonoidAlgebra.lift k Y ℤ).apply_symm_apply f.hom]
        congr 1
        apply MonoidHom.ext_mint
        simp [AddMonoidAlgebra.lift_symm_apply]
      right_inv := fun u => by
        apply Units.ext
        show (AddMonoidAlgebra.lift k Y ℤ ((Units.coeHom Y).comp (zpowersHom Yˣ u)))
          (AddMonoidAlgebra.single 1 1) = Units.val (α := ↑Y) u
        have hz : zpowersHom Yˣ u (Multiplicative.ofAdd 1) = u := zpow_one (u : Yˣ)
        rw [AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply, hz]
        rfl }
  homEquiv_comp g f := by apply Units.ext; rfl

/-- `𝔾_m` is a torus (split over `k` itself, corepresented by `k[T, T⁻¹]`). -/
theorem isTorus_gm : AlgebraicTorus.IsTorus (gm k) :=
  ⟨(gmCorep k).isCorepresentable, k, inferInstance, inferInstance, 1, inferInstance,
    inferInstance, fun R _ _ _ _ => (MulEquiv.funUnique (Fin 1) Rˣ).symm,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

/-- The group functor `GL₂`, `A ↦ GL₂(A)`. -/
def gl2 : CommAlgCat.{0} k ⥤ GrpCat.{0} where
  obj A := GrpCat.of (GL (Fin 2) A)
  map f := GrpCat.ofHom (Matrix.GeneralLinearGroup.map f.hom.toRingHom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext (Matrix.ext fun _ _ => rfl))
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext (Matrix.ext fun _ _ => rfl))

/-- The group functor `SL₂`, `A ↦ SL₂(A)`. -/
def sl2 : CommAlgCat.{0} k ⥤ GrpCat.{0} where
  obj A := GrpCat.of (Matrix.SpecialLinearGroup (Fin 2) A)
  map f := GrpCat.ofHom (Matrix.SpecialLinearGroup.map f.hom.toRingHom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Subtype.ext (Matrix.ext fun _ _ => rfl))
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Subtype.ext (Matrix.ext fun _ _ => rfl))

/-- The inclusion `SL₂ ⟶ GL₂`. -/
def slToGl : sl2 k ⟶ gl2 k where
  app _ := GrpCat.ofHom Matrix.SpecialLinearGroup.toGL
  naturality _ _ _ :=
    GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext (Matrix.ext fun _ _ => rfl))

/-- The determinant `det : GL₂ ⟶ 𝔾_m`. -/
def det : gl2 k ⟶ gm k ⋙ forget₂ CommGrpCat GrpCat where
  app A := GrpCat.ofHom Matrix.GeneralLinearGroup.det
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun (g : GL (Fin 2) _) => by
    change Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map f.hom.toRingHom g) =
      Units.map f.hom.toRingHom.toMonoidHom (Matrix.GeneralLinearGroup.det g)
    exact Matrix.GeneralLinearGroup.map_det f.hom.toRingHom g)

/-- The scalar embedding `𝔾_m ⟶ GL₂`, `u ↦ u · 1`. -/
def scalar : gm k ⋙ forget₂ CommGrpCat GrpCat ⟶ gl2 k where
  app A := GrpCat.ofHom (Units.map (Matrix.scalar (Fin 2) : A →+* _).toMonoidHom)
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun (u : _ˣ) =>
    Units.ext (Matrix.ext fun i j => by
      change Matrix.scalar (Fin 2) (f.hom u) i j = f.hom (Matrix.scalar (Fin 2) (u : _) i j)
      by_cases h : i = j <;> simp [h]))

/-- `GL₂(𝟙)` is the identity. -/
theorem gl2_map_id_apply (A : CommAlgCat.{0} k) (g : GL (Fin 2) A) :
    ((gl2 k).map (𝟙 A)).hom g = g := by
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- The scheme-theoretic centre of `GL₂` is the scalar torus. -/
theorem range_scalar (A : CommAlgCat.{0} k) :
    ((scalar k).app A).hom.range = AlgebraicGroup.center (gl2 k) A := by
  ext (g : GL (Fin 2) A)
  constructor
  · rintro ⟨(u : Aˣ), rfl⟩
    refine ⟨trivial, fun S f (h : GL (Fin 2) S) _ => ?_⟩
    apply Units.ext
    change Matrix.map (Matrix.scalar (Fin 2) (u : A)) f.hom * (h : Matrix (Fin 2) (Fin 2) S) =
      h * Matrix.map (Matrix.scalar (Fin 2) (u : A)) f.hom
    rw [Matrix.scalar_apply, Matrix.diagonal_map (map_zero _)]
    exact (Matrix.scalar_commute (f.hom u) (fun _ => Commute.all _ _) _).eq
  · rintro ⟨-, hg⟩
    let U : GL (Fin 2) A := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by
      rw [Matrix.one_fin_two]; simp, by rw [Matrix.one_fin_two]; simp⟩
    let L : GL (Fin 2) A := ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by
      rw [Matrix.one_fin_two]; simp, by rw [Matrix.one_fin_two]; simp⟩
    have hU := hg A (𝟙 A) U trivial
    have hL := hg A (𝟙 A) L trivial
    rw [gl2_map_id_apply] at hU hL
    have hU' : (g : Matrix (Fin 2) (Fin 2) A) * !![1, 1; 0, 1] =
        !![1, 1; 0, 1] * (g : Matrix (Fin 2) (Fin 2) A) := congrArg Units.val hU.eq
    have hL' : (g : Matrix (Fin 2) (Fin 2) A) * !![1, 0; 1, 1] =
        !![1, 0; 1, 1] * (g : Matrix (Fin 2) (Fin 2) A) := congrArg Units.val hL.eq
    have hc := congrFun (congrFun hU' 0) 0
    have hU01 := congrFun (congrFun hU' 0) 1
    have hb := congrFun (congrFun hL' 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at hc hU01 hb
    have had : (g : Matrix (Fin 2) (Fin 2) A) 1 1 = (g : Matrix (Fin 2) (Fin 2) A) 0 0 := by
      linear_combination -hU01
    have hdet : IsUnit (g : Matrix (Fin 2) (Fin 2) A).det :=
      (Matrix.GeneralLinearGroup.det g).isUnit
    rw [Matrix.det_fin_two, hc, hb, had] at hdet
    simp only [mul_zero, sub_zero] at hdet
    obtain ⟨a, ha⟩ := isUnit_of_mul_isUnit_left hdet
    refine ⟨a, Units.ext (Matrix.ext fun i j => ?_)⟩
    change Matrix.scalar (Fin 2) (a : A) i j = (g : Matrix (Fin 2) (Fin 2) A) i j
    fin_cases i <;> fin_cases j <;> simp [ha, hc, hb, had]

/-- `SL₂ = ker (det : GL₂ → 𝔾_m)`. -/
theorem ker_det_eq_range (A : CommAlgCat.{0} k) :
    ((det k).app A).hom.ker = ((slToGl k).app A).hom.range := by
  ext (g : GL (Fin 2) A)
  constructor
  · intro hg
    have h1 : (g : Matrix (Fin 2) (Fin 2) A).det = 1 := congrArg Units.val hg
    exact ⟨⟨g, h1⟩, Units.ext rfl⟩
  · rintro ⟨(s : Matrix.SpecialLinearGroup (Fin 2) A), rfl⟩
    exact Units.ext s.2

section SplitTorus

open AlgebraicGeometry.AffineGroupScheme

variable (K : Type) [Field K] (n : ℕ)

/-- The split torus `𝔾_mⁿ` over `K`, `A ↦ (Aˣ)ⁿ`. -/
def torus : CommAlgCat.{0} K ⥤ CommGrpCat.{0} where
  obj A := CommGrpCat.of (Fin n → Aˣ)
  map f := CommGrpCat.ofHom ((Units.map (f.hom : _ →* _)).compLeft (Fin n))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `𝔾_mⁿ` as a group functor. -/
abbrev torusG : CommAlgCat.{0} K ⥤ GrpCat.{0} := torus K n ⋙ forget₂ CommGrpCat GrpCat

/-- The coordinate ring `K[ℤⁿ] = K[T₁^±, …, Tₙ^±]` of `𝔾_mⁿ`. -/
abbrev torusRing : Type := MonoidAlgebra K (Fin n → Multiplicative ℤ)

/-- The character `χ ↦ ∏ tᵢ^{χᵢ}` of `ℤⁿ` attached to `t ∈ (Aˣ)ⁿ`. -/
def torusChar {A : Type} [CommRing A] (t : Fin n → Aˣ) : (Fin n → Multiplicative ℤ) →* Aˣ where
  toFun χ := ∏ i, t i ^ (Multiplicative.toAdd (χ i))
  map_one' := by simp
  map_mul' χ ψ := by
    simp only [Pi.mul_apply, toAdd_mul, zpow_add, Finset.prod_mul_distrib]

theorem torusChar_mulSingle {A : Type} [CommRing A] (t : Fin n → Aˣ) (i : Fin n) :
    torusChar n t (Pi.mulSingle i (Multiplicative.ofAdd 1)) = t i := by
  simp only [torusChar, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.mulSingle_eq_of_ne hj]
  · simp

/-- A character of `ℤⁿ` is determined by its values on the basis. -/
theorem torusChar_ext {A : Type} [CommMonoid A] {f g : (Fin n → Multiplicative ℤ) →* A}
    (h : ∀ i, f (Pi.mulSingle i (Multiplicative.ofAdd 1)) =
      g (Pi.mulSingle i (Multiplicative.ofAdd 1))) : f = g := by
  refine MonoidHom.functions_ext _ _ _ fun i x => ?_
  have := MonoidHom.ext_mint (f := f.comp (MonoidHom.mulSingle (fun _ : Fin n => _) i))
    (g := g.comp (MonoidHom.mulSingle (fun _ : Fin n => _) i)) (h i)
  exact DFunLike.congr_fun this x

/-- `K[ℤⁿ]` corepresents `𝔾_mⁿ`. -/
def torusCorep :
    (torusG K n ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K (torusRing K n)) where
  homEquiv {Y} :=
    { toFun := fun f => fun i =>
        ((MonoidAlgebra.lift K Y (Fin n → Multiplicative ℤ)).symm f.hom).toHomUnits
          (Pi.mulSingle i (Multiplicative.ofAdd 1))
      invFun := fun t => CommAlgCat.ofHom (MonoidAlgebra.lift K Y (Fin n → Multiplicative ℤ)
        ((Units.coeHom Y).comp (torusChar n (t : Fin n → (Y : Type)ˣ))))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        rw [CommAlgCat.hom_ofHom]
        conv_rhs =>
          rw [← (MonoidAlgebra.lift K Y (Fin n → Multiplicative ℤ)).apply_symm_apply f.hom]
        congr 1
        refine torusChar_ext n fun i => ?_
        rw [MonoidHom.comp_apply, torusChar_mulSingle]
        rfl
      right_inv := fun t => by
        funext i
        apply Units.ext
        let t' : Fin n → (Y : Type)ˣ := t
        change (MonoidAlgebra.lift K Y (Fin n → Multiplicative ℤ)
          ((Units.coeHom Y).comp (torusChar n t'))) (MonoidAlgebra.single _ 1) = (t' i : Y)
        rw [MonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply, torusChar_mulSingle]
        rfl }
  homEquiv_comp g f := by
    funext i
    apply Units.ext
    rfl

instance : (torusG K n ⋙ forget GrpCat).IsCorepresentable :=
  (torusCorep K n).isCorepresentable

/-- `𝔾_mⁿ` is a (split) torus. -/
theorem isTorus_torus : AlgebraicTorus.IsTorus (torus K n) :=
  ⟨(torusCorep K n).isCorepresentable, K, inferInstance, inferInstance, n, inferInstance,
    inferInstance, fun _ _ _ _ _ => MulEquiv.refl _, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

/-- `𝔾_mⁿ` is smooth: `K̄ ⊗_K K[ℤⁿ] ≅ K̄[ℤⁿ]` is a domain, hence reduced. -/
theorem isSmooth_torus : IsSmooth (torusG K n) := by
  let e := CommAlgCat.algEquivOfIso (torusCorep K n).isoCoreprX
  refine ⟨Algebra.FiniteType.equiv
    (inferInstanceAs (Algebra.FiniteType K (torusRing K n))) e, ?_⟩
  have : Algebra.IsGeometricallyReduced K (torusRing K n) := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective (MonoidAlgebra.scalarTensorEquiv K (AlgebraicClosure K))
      (MonoidAlgebra.scalarTensorEquiv K (AlgebraicClosure K)).injective
  exact Algebra.IsGeometricallyReduced.of_injective e.symm.toAlgHom e.symm.injective

/-- `𝔾_mⁿ` is connected: `Spec K[ℤⁿ]` is irreducible. -/
theorem isConnected_torus : IsConnected (torusG K n) := by
  let e := PrimeSpectrum.homeomorphOfRingEquiv
    (CommAlgCat.algEquivOfIso (torusCorep K n).isoCoreprX).toRingEquiv
  exact e.connectedSpace_iff.mp inferInstance

end SplitTorus

section GeneralLinear

open AlgebraicGeometry.AffineGroupScheme TensorProduct

variable (K : Type) [Field K] (n : ℕ)

/-- `R ⊗_K Kⁿ ≃ Rⁿ`. -/
def stdEquiv (R : Type) [CommRing R] [Algebra K R] : R ⊗[K] (Fin n → K) ≃ₗ[R] (Fin n → R) :=
  TensorProduct.piScalarRight K R R (Fin n)

/-- `GL(R ⊗_K Kⁿ) ≃ GLₙ(R)`, taking matrices in the standard basis. -/
def glMatEquiv (R : Type) [CommRing R] [Algebra K R] :
    (Module.End R (R ⊗[K] (Fin n → K)))ˣ ≃* (Matrix (Fin n) (Fin n) R)ˣ :=
  Units.mapEquiv (((stdEquiv K n R).conjRingEquiv).trans
    (LinearMap.toMatrixAlgEquiv' (R := R) (n := Fin n)).toRingEquiv).toMulEquiv

theorem glMatEquiv_apply (R : Type) [CommRing R] [Algebra K R]
    (g : (Module.End R (R ⊗[K] (Fin n → K)))ˣ) (i j : Fin n) :
    ((glMatEquiv K n R g : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) i j =
      stdEquiv K n R ((g : Module.End R _) ((1 : R) ⊗ₜ Pi.single j 1)) i := by
  simp [glMatEquiv, LinearMap.toMatrixAlgEquiv'_apply, LinearEquiv.conjRingEquiv,
    stdEquiv]

theorem stdEquiv_rTensor {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (φ : R →ₐ[K] S) (w : R ⊗[K] (Fin n → K)) (i : Fin n) :
    stdEquiv K n S (φ.toLinearMap.rTensor _ w) i = φ (stdEquiv K n R w i) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul r v => simp [stdEquiv, TensorProduct.piScalarRightHom_tmul, map_smul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- Base change of `GL(R ⊗ Kⁿ)` is the entrywise map on matrices. -/
theorem glMatEquiv_map {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (φ : R →ₐ[K] S) (g : (Module.End R (R ⊗[K] (Fin n → K)))ˣ) :
    glMatEquiv K n S (Units.map (Module.End.baseChangeAlgHom φ) g) =
      Units.map (φ.toRingHom.mapMatrix : Matrix (Fin n) (Fin n) R →+* _).toMonoidHom
        (glMatEquiv K n R g) := by
  apply Units.ext
  ext i j
  rw [glMatEquiv_apply]
  change _ = φ (((glMatEquiv K n R g : (Matrix (Fin n) (Fin n) R)ˣ) :
    Matrix (Fin n) (Fin n) R) i j)
  rw [glMatEquiv_apply, ← stdEquiv_rTensor]
  simp [Module.End.baseChangeAlgHom]

/-- The polynomial ring in the entries `x_{ij}` (`false`) and `y_{ij}` (`true`). -/
abbrev glPoly : Type := MvPolynomial (Bool × Fin n × Fin n) K

/-- The generic matrices `X = (x_{ij})` (`b = false`), `Y = (y_{ij})` (`b = true`). -/
def glMat (b : Bool) : Matrix (Fin n) (Fin n) (glPoly K n) :=
  Matrix.of fun i j => MvPolynomial.X (b, i, j)

/-- The relations `XY = 1`, `YX = 1`. -/
def glRel : Set (glPoly K n) :=
  Set.range (fun ij : Fin n × Fin n => (glMat K n false * glMat K n true - 1) ij.1 ij.2) ∪
  Set.range (fun ij : Fin n × Fin n => (glMat K n true * glMat K n false - 1) ij.1 ij.2)

/-- The coordinate ring `K[x_{ij}, y_{ij}] / (XY - 1, YX - 1)` of `GLₙ`. -/
abbrev glRing : Type := glPoly K n ⧸ Ideal.span (glRel K n)

theorem glMat_map_mul {Y : Type} [CommRing Y] [Algebra K Y] (g : glPoly K n →ₐ[K] Y)
    (hg : ∀ r ∈ glRel K n, g r = 0) (b : Bool) :
    (glMat K n b).map g * (glMat K n (!b)).map g = 1 := by
  have hb : ∀ i j, ((glMat K n b * glMat K n (!b) - 1) i j) ∈ glRel K n := by
    intro i j
    cases b
    · exact Or.inl ⟨(i, j), rfl⟩
    · exact Or.inr ⟨(i, j), rfl⟩
  have key : g.toRingHom.mapMatrix (glMat K n b * glMat K n (!b) - 1) = 0 := by
    ext i j
    exact hg _ (hb i j)
  rw [map_sub, map_mul, map_one, sub_eq_zero] at key
  exact key

/-- Evaluation of `x_{ij}`, `y_{ij}` at an invertible matrix and its inverse. -/
def glEval {Y : Type} [CommRing Y] [Algebra K Y] (U : (Matrix (Fin n) (Fin n) Y)ˣ) :
    glPoly K n →ₐ[K] Y :=
  MvPolynomial.aeval fun x : Bool × Fin n × Fin n =>
    if x.1 then ((U⁻¹ : (Matrix (Fin n) (Fin n) Y)ˣ) : Matrix _ _ Y) x.2.1 x.2.2
    else (U : Matrix (Fin n) (Fin n) Y) x.2.1 x.2.2

theorem glEval_glMat {Y : Type} [CommRing Y] [Algebra K Y] (U : (Matrix (Fin n) (Fin n) Y)ˣ)
    (b : Bool) : (glEval K n U).toRingHom.mapMatrix (glMat K n b) =
      if b then ((U⁻¹ : (Matrix (Fin n) (Fin n) Y)ˣ) : Matrix _ _ Y) else U := by
  ext i j
  cases b <;> simp [glEval, glMat]

theorem glEval_rel {Y : Type} [CommRing Y] [Algebra K Y] (U : (Matrix (Fin n) (Fin n) Y)ˣ) :
    Ideal.span (glRel K n) ≤ RingHom.ker (glEval K n U).toRingHom := by
  rw [Ideal.span_le]
  rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
  · change (glEval K n U).toRingHom ((glMat K n false * glMat K n true - 1) i j) = 0
    rw [show (glEval K n U).toRingHom ((glMat K n false * glMat K n true - 1) i j) =
      ((glEval K n U).toRingHom.mapMatrix (glMat K n false * glMat K n true - 1)) i j from rfl,
      map_sub, map_mul, map_one, glEval_glMat, glEval_glMat]
    simp
  · change (glEval K n U).toRingHom ((glMat K n true * glMat K n false - 1) i j) = 0
    rw [show (glEval K n U).toRingHom ((glMat K n true * glMat K n false - 1) i j) =
      ((glEval K n U).toRingHom.mapMatrix (glMat K n true * glMat K n false - 1)) i j from rfl,
      map_sub, map_mul, map_one, glEval_glMat, glEval_glMat]
    simp

/-- `K`-algebra maps `glRing → Y` are the invertible `n × n` matrices over `Y`. -/
def glPoints (Y : Type) [CommRing Y] [Algebra K Y] :
    (glRing K n →ₐ[K] Y) ≃ (Matrix (Fin n) (Fin n) Y)ˣ where
  toFun f :=
    have hg : ∀ r ∈ glRel K n, (f.comp (Ideal.Quotient.mkₐ K _)) r = 0 := fun r hr => by
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hr)]
    ⟨(glMat K n false).map (f.comp (Ideal.Quotient.mkₐ K _)),
      (glMat K n true).map (f.comp (Ideal.Quotient.mkₐ K _)),
      glMat_map_mul K n _ hg false, glMat_map_mul K n _ hg true⟩
  invFun U := Ideal.Quotient.liftₐ _ (glEval K n U) fun r hr => glEval_rel K n U hr
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    rintro ⟨b, i, j⟩
    cases b
    · exact congrFun (congrFun (glEval_glMat K n _ false) i) j |>.trans (by simp [glMat])
    · exact congrFun (congrFun (glEval_glMat K n _ true) i) j |>.trans (by simp [glMat])
  right_inv U := by
    apply Units.ext
    exact glEval_glMat K n U false

/-- The group functor `GL_{Kⁿ}` of the library is corepresented by `glRing`. -/
def glCorep :
    (Module.generalLinearGroupFunctor K (Fin n → K) ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of K (glRing K n)) where
  homEquiv {Y} :=
    { toFun := fun f => (glMatEquiv K n Y).symm (glPoints K n Y f.hom)
      invFun := fun g => CommAlgCat.ofHom ((glPoints K n Y).symm (glMatEquiv K n Y g))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        simp
      right_inv := fun g => by
        change (glMatEquiv K n Y).symm ((glPoints K n Y) ((glPoints K n Y).symm
          (glMatEquiv K n Y g))) = g
        rw [Equiv.apply_symm_apply]
        exact (glMatEquiv K n Y).symm_apply_apply (g : (Module.End Y (Y ⊗[K] (Fin n → K)))ˣ) }
  homEquiv_comp {Y Y'} f g := by
    apply (glMatEquiv K n Y').injective
    change glMatEquiv K n Y' ((glMatEquiv K n Y').symm _) =
      glMatEquiv K n Y' (Units.map (Module.End.baseChangeAlgHom f.hom)
        ((glMatEquiv K n Y).symm _))
    rw [glMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    apply Units.ext
    ext i j
    rfl

instance : (Module.generalLinearGroupFunctor K (Fin n → K) ⋙ forget GrpCat).IsCorepresentable :=
  (glCorep K n).isCorepresentable

end GeneralLinear

section DiagonalRep

open AlgebraicGeometry.AffineGroupScheme TensorProduct

/-- A closed embedding may be tested on any pair of corepresentations. -/
theorem isClosedEmbedding_of_corep {k : Type} [CommRing k] {H G : CommAlgCat.{0} k ⥤ GrpCat.{0}}
    [(H ⋙ forget GrpCat).IsCorepresentable] [(G ⋙ forget GrpCat).IsCorepresentable]
    {A B : CommAlgCat.{0} k} (eH : (H ⋙ forget GrpCat).CorepresentableBy A)
    (eG : (G ⋙ forget GrpCat).CorepresentableBy B) (f : H ⟶ G)
    (hs : Function.Surjective (eG.homEquiv.symm ((f.app A).hom (eH.homEquiv (𝟙 A)))).hom) :
    IsClosedEmbedding f := by
  let cH := (H ⋙ forget GrpCat).corepresentableBy
  let cG := (G ⋙ forget GrpCat).corepresentableBy
  let a : _ ⟶ A := cH.homEquiv.symm (eH.homEquiv (𝟙 A))
  let b : A ⟶ _ := eH.homEquiv.symm (cH.homEquiv (𝟙 _))
  let a' : _ ⟶ B := cG.homEquiv.symm (eG.homEquiv (𝟙 B))
  let b' : B ⟶ _ := eG.homEquiv.symm (cG.homEquiv (𝟙 _))
  have hab : a ≫ b = 𝟙 _ := cH.homEquiv.injective (by
    rw [cH.homEquiv_comp, Equiv.apply_symm_apply, ← eH.homEquiv_comp, Category.id_comp,
      Equiv.apply_symm_apply])
  have hba : b' ≫ a' = 𝟙 _ := eG.homEquiv.injective (by
    rw [eG.homEquiv_comp, Equiv.apply_symm_apply, ← cG.homEquiv_comp, Category.id_comp,
      Equiv.apply_symm_apply])
  let c' := eG.homEquiv.symm ((f.app A).hom (eH.homEquiv (𝟙 A)))
  have key : comorphism (Functor.whiskerRight f (forget GrpCat)) ≫ a = a' ≫ c' := by
    apply cG.homEquiv.injective
    have hc : cG.homEquiv (comorphism (Functor.whiskerRight f (forget GrpCat))) =
        (f.app _).hom (cH.homEquiv (𝟙 _)) := Equiv.apply_symm_apply _ _
    rw [cG.homEquiv_comp, hc, cG.homEquiv_comp, Equiv.apply_symm_apply, ← eG.homEquiv_comp,
      Category.id_comp, Equiv.apply_symm_apply]
    have hn := NatTrans.naturality_apply (Functor.whiskerRight f (forget GrpCat)) a
      (cH.homEquiv (𝟙 _))
    refine hn.symm.trans ?_
    change (f.app A).hom ((H ⋙ forget GrpCat).map a (cH.homEquiv (𝟙 _))) = _
    rw [← cH.homEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  intro y
  obtain ⟨w, hw⟩ := hs (a.hom y)
  refine ⟨b'.hom w, ?_⟩
  have h1 := congrArg (fun φ => φ.hom (b'.hom w)) key
  have h2 : a'.hom (b'.hom w) = w := congrArg (fun φ => φ.hom w) hba
  simp only [CommAlgCat.hom_comp, AlgHom.coe_comp, Function.comp_apply] at h1
  rw [h2, hw] at h1
  have h3 := congrArg b.hom h1
  have h4 : ∀ z, b.hom (a.hom z) = z := fun z => congrArg (fun φ => φ.hom z) hab
  rwa [h4, h4] at h3

variable (K : Type) [Field K] (n : ℕ)

/-- The diagonal matrix `diag(t₁, …, tₙ)` of `t ∈ (Rˣ)ⁿ`. -/
def diagUnits (R : Type) [CommRing R] : (Fin n → Rˣ) →* (Matrix (Fin n) (Fin n) R)ˣ where
  toFun t := ⟨Matrix.diagonal fun i => (t i : R), Matrix.diagonal fun i => (((t i)⁻¹ : Rˣ) : R),
    by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩
  map_one' := Units.ext (by simp)
  map_mul' s t := Units.ext (by simp [Matrix.diagonal_mul_diagonal])

theorem diagUnits_val (R : Type) [CommRing R] (t : Fin n → Rˣ) :
    ((diagUnits n R t : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) =
      Matrix.diagonal fun i => (t i : R) := rfl

theorem diagUnits_inv_val (R : Type) [CommRing R] (t : Fin n → Rˣ) :
    (((diagUnits n R t)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) =
      Matrix.diagonal fun i => (((t i)⁻¹ : Rˣ) : R) := rfl

/-- The diagonal representation `𝔾_mⁿ → GL_{Kⁿ}`, `t ↦ diag(t₁, …, tₙ)`. -/
def diagRep : torusG K n ⟶ Module.generalLinearGroupFunctor K (Fin n → K) where
  app R := GrpCat.ofHom (((glMatEquiv K n R).symm.toMonoidHom).comp (diagUnits n R))
  naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun (t : Fin n → Rˣ) =>
    (glMatEquiv K n S).injective (by
      change glMatEquiv K n S ((glMatEquiv K n S).symm (diagUnits n S
          ((Units.map (φ.hom : R →* S)).compLeft (Fin n) t))) =
        glMatEquiv K n S (Units.map (Module.End.baseChangeAlgHom φ.hom)
          ((glMatEquiv K n R).symm (diagUnits n R t)))
      rw [glMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      apply Units.ext
      ext i j
      change (Matrix.diagonal fun i => φ.hom (t i : R)) i j =
        φ.hom ((Matrix.diagonal fun i => (t i : R)) i j)
      by_cases h : i = j <;> simp [h]))

theorem glCorep_symm_apply (Y : CommAlgCat.{0} K)
    (g : (Module.generalLinearGroupFunctor K (Fin n → K) ⋙ forget GrpCat).obj Y)
    (b : Bool) (i j : Fin n) :
    ((glCorep K n).homEquiv.symm g).hom (Ideal.Quotient.mk _ (MvPolynomial.X (b, i, j))) =
      if b then (((glMatEquiv K n Y g)⁻¹ : (Matrix (Fin n) (Fin n) Y)ˣ) :
        Matrix (Fin n) (Fin n) Y) i j
      else ((glMatEquiv K n Y g : (Matrix (Fin n) (Fin n) Y)ˣ) : Matrix (Fin n) (Fin n) Y) i j := by
  change glEval K n (glMatEquiv K n Y g) (MvPolynomial.X (b, i, j)) = _
  cases b <;> simp [glEval]

/-- The diagonal representation is faithful (a closed embedding). -/
theorem isFaithful_diagRep :
    AlgebraicGeometry.AffineGroupScheme.Representation.IsFaithful (diagRep K n) := by
  refine isClosedEmbedding_of_corep (torusCorep K n) (glCorep K n) _ ?_
  set c' := (glCorep K n).homEquiv.symm (((diagRep K n).app _).hom
    ((torusCorep K n).homEquiv (𝟙 _)))
  let A := torusRing K n
  let e : Fin n → (Fin n → Multiplicative ℤ) := fun i => Pi.mulSingle i (Multiplicative.ofAdd 1)
  let u : Fin n → Aˣ := (torusCorep K n).homEquiv (𝟙 (CommAlgCat.of K A))
  have hg : glMatEquiv K n _ (((diagRep K n).app _).hom ((torusCorep K n).homEquiv (𝟙 _))) =
      diagUnits n A u :=
    MulEquiv.apply_symm_apply _ _
  have hu : ∀ i, (u i : A) = MonoidAlgebra.of K _ (e i) := fun i => rfl
  have h1 : ∀ i, MonoidAlgebra.of K _ (e i) ∈ c'.hom.range := fun i =>
    (AlgHom.mem_range _).mpr ⟨Ideal.Quotient.mk _ (MvPolynomial.X (false, i, i)),
      (glCorep_symm_apply K n _ _ false i i).trans (by
        rw [if_neg Bool.false_ne_true, hg]
        exact (Matrix.diagonal_apply_eq (fun j => (u j : A)) i).trans (hu i))⟩
  have h2 : ∀ i, MonoidAlgebra.of K _ (e i)⁻¹ ∈ c'.hom.range := fun i =>
    (AlgHom.mem_range _).mpr ⟨Ideal.Quotient.mk _ (MvPolynomial.X (true, i, i)),
      (glCorep_symm_apply K n _ _ true i i).trans (by
        rw [if_pos rfl, hg]
        refine (Matrix.diagonal_apply_eq (fun j => (((u j)⁻¹ : Aˣ) : A)) i).trans ?_
        refine Units.inv_eq_of_mul_eq_one_right ?_
        rw [hu, ← map_mul, mul_inv_cancel, map_one])⟩
  let Hs : Subgroup (Fin n → Multiplicative ℤ) :=
    { carrier := {χ | MonoidAlgebra.of K _ χ ∈ c'.hom.range ∧
        MonoidAlgebra.of K _ χ⁻¹ ∈ c'.hom.range}
      mul_mem' := fun {x y} hx hy => ⟨by rw [map_mul]; exact mul_mem hx.1 hy.1,
        by rw [mul_inv, map_mul]; exact mul_mem hx.2 hy.2⟩
      one_mem' := ⟨by rw [map_one]; exact one_mem _, by rw [inv_one, map_one]; exact one_mem _⟩
      inv_mem' := fun {x} hx => ⟨hx.2, by rw [inv_inv]; exact hx.1⟩ }
  have htop : ∀ χ, χ ∈ Hs := by
    have := torusChar_ext n (f := QuotientGroup.mk' Hs) (g := 1) fun i =>
      (QuotientGroup.eq_one_iff _).mpr ⟨h1 i, h2 i⟩
    exact fun χ => (QuotientGroup.eq_one_iff _).mp (DFunLike.congr_fun this χ)
  intro y
  have hy : y ∈ c'.hom.range := by
    induction y using MonoidAlgebra.induction_on with
    | of m => exact (htop m).1
    | add x y hx hy => exact add_mem hx hy
    | smul r x hx => exact Subalgebra.smul_mem _ hx r
  exact (AlgHom.mem_range _).mp hy

/-- `𝔾_mⁿ` is linear: `diag : 𝔾_mⁿ → GLₙ` is a faithful representation on `Kⁿ`. -/
theorem isLinear_torus : IsLinear (torusG K n) :=
  ⟨Fin n → K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    diagRep K n, isFaithful_diagRep K n⟩

end DiagonalRep

section Radical

open AlgebraicGeometry.AffineGroupScheme TensorProduct

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

/-- In an algebra over `𝔽̄_p`, a unipotent element has `p`-power order. -/
theorem exists_pow_eq_one_of_isNilpotent {E : Type} [Ring E]
    [Algebra (AlgebraicClosure (ZMod p)) E] {x : E} (hx : IsNilpotent (x - 1)) :
    ∃ m : ℕ, x ^ (p ^ m) = 1 := by
  obtain ⟨N, hN⟩ := hx
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : CharP (AlgebraicClosure (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  have : CharP E p :=
    charP_of_injective_algebraMap (algebraMap (AlgebraicClosure (ZMod p)) E).injective p
  refine ⟨N, ?_⟩
  have hle : N ≤ p ^ N := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have h0 : (x - 1) ^ (p ^ N) = 0 := pow_eq_zero_of_le hle hN
  rw [sub_pow_char_pow_of_commute p N (Commute.one_right x), one_pow, sub_eq_zero] at h0
  exact h0

end Radical

section ZExtensionTorus

open AlgebraicGeometry.AffineGroupScheme

variable (p : ℕ) [Fact p.Prime]

/-- `𝔾_m → 𝔾_m²`, `t ↦ (t, 1)`. -/
def torusInl : torusG (ZMod p) 1 ⟶ torusG (ZMod p) 2 where
  app R := GrpCat.ofHom ((MonoidHom.mulSingle (fun _ : Fin 2 => (R : Type)ˣ) 0).comp
    (Pi.evalMonoidHom (fun _ : Fin 1 => (R : Type)ˣ) 0))
  naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun (t : Fin 1 → (R : Type)ˣ) => by
    funext j
    change Pi.mulSingle (M := fun _ : Fin 2 => (S : Type)ˣ) 0 (Units.map (φ.hom : R →* S) (t 0)) j
      = Units.map (φ.hom : R →* S) (Pi.mulSingle (M := fun _ : Fin 2 => (R : Type)ˣ) 0 (t 0) j)
    by_cases hj : j = 0
    · subst hj
      simp
    · simp [Pi.mulSingle_eq_of_ne hj])

/-- `𝔾_m² → 𝔾_m`, `(t₁, t₂) ↦ t₂`. -/
def torusSnd : torusG (ZMod p) 2 ⟶ torus (ZMod p) 1 ⋙ forget₂ CommGrpCat GrpCat where
  app R := GrpCat.ofHom ((Pi.constMonoidHom (Fin 1) (R : Type)ˣ).comp
    (Pi.evalMonoidHom (fun _ : Fin 2 => (R : Type)ˣ) 1))
  naturality _ _ _ := rfl

end ZExtensionTorus

end NT.Witnesses.AlgebraicGeometry.Group.Reductive.QuasiSplit
