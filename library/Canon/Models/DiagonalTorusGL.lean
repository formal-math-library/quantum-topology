import Canon.AlgebraicGeometry.Group.Affine.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.Tactic.FinCases

universe u

open CategoryTheory AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints
open TensorProduct

noncomputable section

namespace DiagonalTorusGL

section GeneralLinear

variable (K : Type) [Field K] (n : ℕ)

/-- The isomorphism `R ⊗_K Kⁿ ≃ Rⁿ` of `R`-modules. -/
def stdEquiv (R : Type) [CommRing R] [Algebra K R] : R ⊗[K] (Fin n → K) ≃ₗ[R] (Fin n → R) :=
  TensorProduct.piScalarRight K R R (Fin n)

/-- The isomorphism `GL(R ⊗_K Kⁿ) ≃ GLₙ(R)`, taking matrices in the standard basis. -/
def glMatEquiv (R : Type) [CommRing R] [Algebra K R] :
    (Module.End R (R ⊗[K] (Fin n → K)))ˣ ≃* (Matrix (Fin n) (Fin n) R)ˣ :=
  Units.mapEquiv (((stdEquiv K n R).conjRingEquiv).trans
    (LinearMap.toMatrixAlgEquiv' (R := R) (n := Fin n)).toRingEquiv).toMulEquiv

/-- The entries of the matrix `glMatEquiv g`: the coordinates of `g (1 ⊗ e_j)`. -/
theorem glMatEquiv_apply (R : Type) [CommRing R] [Algebra K R]
    (g : (Module.End R (R ⊗[K] (Fin n → K)))ˣ) (i j : Fin n) :
    ((glMatEquiv K n R g : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) i j =
      stdEquiv K n R ((g : Module.End R _) ((1 : R) ⊗ₜ Pi.single j 1)) i := by
  simp [glMatEquiv, LinearMap.toMatrixAlgEquiv'_apply, LinearEquiv.conjRingEquiv,
    stdEquiv]

/-- `stdEquiv` commutes with base change along a `K`-algebra map `R → S`. -/
theorem stdEquiv_rTensor {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (φ : R →ₐ[K] S) (w : R ⊗[K] (Fin n → K)) (i : Fin n) :
    stdEquiv K n S (φ.toLinearMap.rTensor _ w) i = φ (stdEquiv K n R w i) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul r v => simp [stdEquiv, TensorProduct.piScalarRightHom_tmul, map_smul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- Base change of `GL(R ⊗_K Kⁿ)` along `R → S` is the entrywise map on matrices. -/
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

/-- The polynomial ring over `K` in the entries `x_{ij}` (`false`) and `y_{ij}` (`true`). -/
abbrev glPoly : Type := MvPolynomial (Bool × Fin n × Fin n) K

/-- The generic matrices `X = (x_{ij})` (`b = false`) and `Y = (y_{ij})` (`b = true`). -/
def glMat (b : Bool) : Matrix (Fin n) (Fin n) (glPoly K n) :=
  Matrix.of fun i j => MvPolynomial.X (b, i, j)

/-- The entries of `XY - 1` and of `YX - 1`. -/
def glRel : Set (glPoly K n) :=
  Set.range (fun ij : Fin n × Fin n => (glMat K n false * glMat K n true - 1) ij.1 ij.2) ∪
  Set.range (fun ij : Fin n × Fin n => (glMat K n true * glMat K n false - 1) ij.1 ij.2)

/-- The coordinate ring `K[x_{ij}, y_{ij}] / (XY - 1, YX - 1)` of `GLₙ`. -/
abbrev glRing : Type := glPoly K n ⧸ Ideal.span (glRel K n)

/-- The images of the generic matrices under a map killing the relations are mutually
inverse. -/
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

/-- Evaluation of `x_{ij}` and `y_{ij}` at an invertible matrix `U` and at `U⁻¹`. -/
def glEval {Y : Type} [CommRing Y] [Algebra K Y] (U : (Matrix (Fin n) (Fin n) Y)ˣ) :
    glPoly K n →ₐ[K] Y :=
  MvPolynomial.aeval fun x : Bool × Fin n × Fin n =>
    if x.1 then ((U⁻¹ : (Matrix (Fin n) (Fin n) Y)ˣ) : Matrix _ _ Y) x.2.1 x.2.2
    else (U : Matrix (Fin n) (Fin n) Y) x.2.1 x.2.2

/-- `glEval U` sends `X` to `U` and `Y` to `U⁻¹`. -/
theorem glEval_glMat {Y : Type} [CommRing Y] [Algebra K Y] (U : (Matrix (Fin n) (Fin n) Y)ˣ)
    (b : Bool) : (glEval K n U).toRingHom.mapMatrix (glMat K n b) =
      if b then ((U⁻¹ : (Matrix (Fin n) (Fin n) Y)ˣ) : Matrix _ _ Y) else U := by
  ext i j
  cases b <;> simp [glEval, glMat]

/-- `glEval U` kills the relations `XY - 1`, `YX - 1`. -/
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

/-- `GL_{Kⁿ}` is affine: the instance form of `glCorep`, scoped to this namespace. -/
scoped instance isCorepresentable_gl :
    (Module.generalLinearGroupFunctor K (Fin n → K) ⋙ forget GrpCat).IsCorepresentable :=
  (glCorep K n).isCorepresentable

/-- The value of `glCorep⁻¹(g)` on a generator `x_{ij}` or `y_{ij}`: an entry of `g` or of
`g⁻¹`. -/
theorem glCorep_symm_apply (Y : CommAlgCat.{0} K)
    (g : (Module.generalLinearGroupFunctor K (Fin n → K) ⋙ forget GrpCat).obj Y)
    (b : Bool) (i j : Fin n) :
    ((glCorep K n).homEquiv.symm g).hom (Ideal.Quotient.mk _ (MvPolynomial.X (b, i, j))) =
      if b then (((glMatEquiv K n Y g)⁻¹ : (Matrix (Fin n) (Fin n) Y)ˣ) :
        Matrix (Fin n) (Fin n) Y) i j
      else ((glMatEquiv K n Y g : (Matrix (Fin n) (Fin n) Y)ˣ) : Matrix (Fin n) (Fin n) Y) i j := by
  change glEval K n (glMatEquiv K n Y g) (MvPolynomial.X (b, i, j)) = _
  cases b <;> simp [glEval]

end GeneralLinear

/-- A closed embedding may be tested on any pair of corepresentations of source and target. -/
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
  rw [h4, h4] at h3
  exact h3

/-- Getz–Hahn, Remark 2.7: a closed embedding `f : H → G` of affine group schemes is injective
on `R`-points for every `k`-algebra `R`. -/
theorem injective_app_of_isClosedEmbedding {k : Type u} [CommRing k]
    {H G : CommAlgCat.{u} k ⥤ GrpCat.{u}} [(H ⋙ forget GrpCat).IsCorepresentable]
    [(G ⋙ forget GrpCat).IsCorepresentable] {f : H ⟶ G} (hf : IsClosedEmbedding f)
    (R : CommAlgCat.{u} k) : Function.Injective (f.app R).hom := by
  let cH := (H ⋙ forget GrpCat).corepresentableBy
  let cG := (G ⋙ forget GrpCat).corepresentableBy
  let c := comorphism (Functor.whiskerRight f (forget GrpCat))
  have hpt : ∀ g : _ ⟶ R, (f.app R).hom (cH.homEquiv g) = cG.homEquiv (c ≫ g) := fun g => by
    rw [cG.homEquiv_comp]
    have hc : cG.homEquiv c = (f.app _).hom (cH.homEquiv (𝟙 _)) := Equiv.apply_symm_apply _ _
    rw [hc, cH.homEquiv_eq g]
    exact (congrArg (fun φ => φ.hom (cH.homEquiv (𝟙 _))) (f.naturality g) :)
  intro x y hxy
  rw [← cH.homEquiv.apply_symm_apply x, ← cH.homEquiv.apply_symm_apply y, hpt, hpt] at hxy
  have h := cG.homEquiv.injective hxy
  rw [← cH.homEquiv.apply_symm_apply x, ← cH.homEquiv.apply_symm_apply y]
  congr 1
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro z
  obtain ⟨w, rfl⟩ := hf z
  exact congrArg (fun φ => φ.hom w) h

/-- The torus `D(R) = (Rˣ)²` of diagonal matrices, as a group functor on `ℚ`-algebras (the
split torus `𝔾_m²`). -/
def diagonalGroup : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Fin 2 → Rˣ)
  map φ := GrpCat.ofHom ((Units.map (φ.hom : _ →* _)).compLeft (Fin 2))

/-- `D = Spec ℚ[ℤ²]`: `Hom_ℚ(ℚ[ℤ²], R) ≃ (Rˣ)²`, `f ↦ (f(e_i))_i`. -/
def diagonalGroupCorepresentableBy : (diagonalGroup ⋙ forget GrpCat).CorepresentableBy
    (CommAlgCat.of ℚ (MonoidAlgebra ℚ (Multiplicative (Fin 2 → ℤ)))) where
  homEquiv {R} :=
    { toFun := fun f i => ((MonoidAlgebra.lift _ _ _).symm f.hom).toHomUnits
        (.ofAdd (Pi.single i 1))
      invFun := fun t => CommAlgCat.ofHom (MonoidAlgebra.lift _ _ _ ((Units.coeHom R).comp
        { toFun := fun x => ∏ i, t i ^ (x.toAdd i)
          map_one' := by
            simp only [toAdd_one, Pi.zero_apply, zpow_ofNat, pow_zero, Finset.prod_const_one]
          map_mul' := fun x y => by
            simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib] }))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        apply (MonoidAlgebra.lift _ _ _).symm.injective
        ext i
        simp only [ConcreteCategory.hom_ofHom, Equiv.symm_apply_apply, AddMonoidHom.coe_comp,
          MonoidHom.coe_toAdditiveRight, MonoidHom.coe_comp, MonoidHom.coe_mk, OneHom.coe_mk,
          AddMonoidHom.coe_single, Function.comp_apply, toAdd_ofAdd, Pi.single_apply, pow_ite,
          zpow_ofNat, pow_one, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte,
          Units.coeHom_apply, MonoidHom.coe_toHomUnits, MonoidAlgebra.lift_symm_apply, toMul_ofMul]
      right_inv := fun t => by
        funext i
        apply Units.ext
        simp only [ConcreteCategory.hom_ofHom, Equiv.symm_apply_apply, MonoidHom.coe_toHomUnits,
          MonoidHom.coe_comp, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply, toAdd_ofAdd,
          Pi.single_apply, pow_ite, zpow_ofNat, pow_one, pow_zero, map_prod, Units.coeHom_apply,
          apply_ite Units.val, Units.val_one, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte] }
  homEquiv_comp _ _ := funext fun _ => Units.ext rfl

/-- `D` is affine: the instance form of `diagonalGroupCorepresentableBy`, scoped to this
namespace. -/
scoped instance isCorepresentable_diagonalGroup :
    (diagonalGroup ⋙ forget GrpCat).IsCorepresentable :=
  diagonalGroupCorepresentableBy.isCorepresentable

/-- `t ↦ diag(t₀, t₁)`, `(Rˣ)² → GL₂(R)`. -/
def diagHom (R : Type) [CommRing R] : (Fin 2 → Rˣ) →* GL (Fin 2) R :=
  (Units.map (Matrix.diagonalRingHom (Fin 2) R).toMonoidHom).comp
    MulEquiv.piUnits.symm.toMonoidHom

/-- The matrix of `diagHom R t` is `diag(t₀, t₁)`. -/
theorem diagHom_apply (R : Type) [CommRing R] (t : Fin 2 → Rˣ) :
    (diagHom R t : Matrix (Fin 2) (Fin 2) R) = Matrix.diagonal fun i => (t i : R) := rfl

/-- The embedding `D → GL_{ℚ²}` of the diagonal torus, `t ↦ diag(t₀, t₁)` in the standard
basis. -/
def diagonalEmbedding : diagonalGroup ⟶ Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ) where
  app R := GrpCat.ofHom ((glMatEquiv ℚ 2 R).symm.toMonoidHom.comp (diagHom R))
  naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun x =>
    (glMatEquiv ℚ 2 S).injective (by
      change glMatEquiv ℚ 2 S ((glMatEquiv ℚ 2 S).symm _) =
        glMatEquiv ℚ 2 S (Units.map (Module.End.baseChangeAlgHom φ.hom)
          ((glMatEquiv ℚ 2 R).symm _))
      rw [glMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      apply Units.ext
      ext i j
      change (Matrix.diagonal _ : Matrix (Fin 2) (Fin 2) S) i j =
        φ.hom ((Matrix.diagonal _ : Matrix (Fin 2) (Fin 2) R) i j)
      by_cases h : i = j
      · subst h; simp only [Matrix.diagonal_apply_eq]; rfl
      · simp only [Matrix.diagonal_apply_ne _ h, map_zero]))

/-- The matrix of the image of `t` under `diagonalEmbedding` is `diag(t₀, t₁)`. -/
theorem glMatEquiv_diagonalEmbedding (R : CommAlgCat.{0} ℚ) (t : diagonalGroup.obj R) :
    glMatEquiv ℚ 2 R ((diagonalEmbedding.app R).hom t) = diagHom R t :=
  MulEquiv.apply_symm_apply _ _

/-- `ℤ²` is generated as a monoid by `±e₀, ±e₁`. -/
theorem pi_mem {S : Submonoid (Multiplicative (Fin 2 → ℤ))}
    (h : ∀ i, ∀ k : ℤ, k = 1 ∨ k = -1 → Multiplicative.ofAdd (Pi.single i k) ∈ S)
    (m : Multiplicative (Fin 2 → ℤ)) : m ∈ S := by
  have hs : ∀ i (k : ℤ), Multiplicative.ofAdd (Pi.single i k) ∈ S := fun i k => by
    obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg k
    · have : Multiplicative.ofAdd (Pi.single i k) =
          (Multiplicative.ofAdd (Pi.single i (1 : ℤ) : Fin 2 → ℤ)) ^ n := by
        rw [← ofAdd_nsmul, ← Pi.single_smul, hn, nsmul_eq_mul, mul_one]
      exact this ▸ pow_mem (h i 1 (Or.inl rfl)) n
    · have : Multiplicative.ofAdd (Pi.single i k) =
          (Multiplicative.ofAdd (Pi.single i (-1 : ℤ) : Fin 2 → ℤ)) ^ n := by
        rw [← ofAdd_nsmul, ← Pi.single_smul, hn, nsmul_eq_mul, mul_neg, mul_one]
      exact this ▸ pow_mem (h i (-1) (Or.inr rfl)) n
  have hm : m = Multiplicative.ofAdd (Pi.single 0 (m.toAdd 0)) *
      Multiplicative.ofAdd (Pi.single 1 (m.toAdd 1)) := by
    apply Multiplicative.toAdd.injective
    ext i; fin_cases i <;> simp
  rw [hm]
  exact mul_mem (hs 0 _) (hs 1 _)

/-- The diagonal torus is a closed embedding `D → GL₂`: the comorphism
`ℚ[x_{ij}, y_{ij}]/(XY - 1, YX - 1) → ℚ[ℤ²]` sends `x_{ii} ↦ t_i` and `y_{ii} ↦ t_i⁻¹`, which
generate `ℚ[ℤ²]`. -/
theorem isClosedEmbedding_diagonalEmbedding : IsClosedEmbedding diagonalEmbedding := by
  refine isClosedEmbedding_of_corep diagonalGroupCorepresentableBy (glCorep ℚ 2) _ ?_
  set c' := (glCorep ℚ 2).homEquiv.symm
    ((diagonalEmbedding.app _).hom (diagonalGroupCorepresentableBy.homEquiv (𝟙 _)))
  let A := MonoidAlgebra ℚ (Multiplicative (Fin 2 → ℤ))
  let u : Fin 2 → Aˣ := diagonalGroupCorepresentableBy.homEquiv (𝟙 _)
  have hu : ∀ i, u i = MonoidHom.toHomUnits (MonoidAlgebra.of ℚ (Multiplicative (Fin 2 → ℤ)))
      (Multiplicative.ofAdd (Pi.single i 1)) := fun i => Units.ext rfl
  have hc : ∀ b i, c'.hom (Ideal.Quotient.mk _ (MvPolynomial.X (b, i, i))) =
      MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd (Pi.single i (if b then -1 else 1))) := by
    intro b i
    rw [glCorep_symm_apply ℚ 2 _ _ b i i]
    erw [glMatEquiv_diagonalEmbedding]
    cases b
    · change (Matrix.diagonal fun k => ((u k : Aˣ) : A)) i i = _
      rw [Matrix.diagonal_apply_eq, hu i, if_neg Bool.false_ne_true]
      rfl
    · have hinv : ((diagHom A u)⁻¹ : GL (Fin 2) A) = diagHom A u⁻¹ := (map_inv _ _).symm
      erw [hinv]
      change (Matrix.diagonal fun k => (((u⁻¹) k : Aˣ) : A)) i i = _
      rw [Matrix.diagonal_apply_eq, Pi.inv_apply, hu i, ← map_inv, MonoidHom.coe_toHomUnits,
        if_pos rfl, ← ofAdd_neg, Pi.single_neg]
  have hS : ∀ m, MonoidAlgebra.of ℚ (Multiplicative (Fin 2 → ℤ)) m ∈ c'.hom.range := by
    let S : Submonoid (Multiplicative (Fin 2 → ℤ)) :=
      { carrier := {m | MonoidAlgebra.of ℚ _ m ∈ c'.hom.range}
        mul_mem' := fun {x y} hx hy => by
          simp only [Set.mem_ofPred_eq, map_mul] at *
          exact mul_mem hx hy
        one_mem' := by simp only [Set.mem_ofPred_eq, map_one]; exact one_mem _ }
    refine pi_mem (S := S) fun i k hk => ?_
    rcases hk with rfl | rfl
    · exact ⟨_, hc false i⟩
    · exact ⟨_, hc true i⟩
  intro y
  have hy : y ∈ c'.hom.range := by
    induction y using MonoidAlgebra.induction_on with
    | of m => exact hS m
    | add x y hx hy => exact add_mem hx hy
    | smul r x hx => exact Subalgebra.smul_mem _ hx r
  exact (AlgHom.mem_range _).mp hy

/-- The point `(2, 1)` of `D(ℚ)`: `diag(2, 1)`, not the identity. -/
def twoOne : diagonalGroup.obj (.of ℚ ℚ) := ![Units.mk0 2 two_ne_zero, 1]

/-- `(2, 1) ≠ 1` in `D(ℚ)`: the group `D` is not trivial. -/
theorem twoOne_ne_one : twoOne ≠ 1 := fun h => by
  have : ((twoOne 0 : ℚˣ) : ℚ) = 1 := congrArg Units.val (congrFun h 0)
  norm_num [twoOne] at this

/-- The embedding of `D` is not onto `GL₂(ℚ)`: the matrix `[[1, 1], [0, 1]]` is not diagonal. -/
theorem diagonalEmbedding_not_surjective :
    ¬ Function.Surjective (diagonalEmbedding.app (.of ℚ ℚ)).hom := fun h => by
  let U : GL (Fin 2) ℚ := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
    by rw [Matrix.one_fin_two]; simp, by rw [Matrix.one_fin_two]; simp⟩
  obtain ⟨t, ht⟩ := h ((glMatEquiv ℚ 2 ℚ).symm U)
  have h1 : diagHom ℚ t = U := by
    rw [← glMatEquiv_diagonalEmbedding (.of ℚ ℚ) t, ht]
    exact MulEquiv.apply_symm_apply _ _
  have := congrArg (fun V : GL (Fin 2) ℚ => (V : Matrix (Fin 2) (Fin 2) ℚ) 0 1) h1
  change Matrix.diagonal (fun i => ((t i : ℚˣ) : ℚ)) 0 1 = (1 : ℚ) at this
  rw [Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)] at this
  exact zero_ne_one this

/-- The trivial morphism `D → GL₂`, `t ↦ 1`: a morphism of group functors with the same source
and target as the diagonal embedding. -/
def trivialEmbedding : diagonalGroup ⟶ Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ) where
  app _ := GrpCat.ofHom 1
  naturality _ _ φ := GrpCat.hom_ext (MonoidHom.ext fun _ =>
    (map_one ((Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ)).map φ).hom).symm)

/-- The trivial morphism `D → GL₂` is not a closed embedding: it is not injective on
`ℚ`-points (`(2, 1) ↦ 1`), against Getz–Hahn, Remark 2.7. -/
theorem not_isClosedEmbedding_trivialEmbedding : ¬ IsClosedEmbedding trivialEmbedding :=
  fun h => twoOne_ne_one (injective_app_of_isClosedEmbedding h (.of ℚ ℚ) (by rfl))

end DiagonalTorusGL
