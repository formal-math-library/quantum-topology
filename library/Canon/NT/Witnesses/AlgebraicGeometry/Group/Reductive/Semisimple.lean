import Canon.AlgebraicGeometry.Group.Reductive.Semisimple
import Canon.AlgebraicGeometry.Group.Reductive.Semisimple.Sanity
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.TensorProduct.Pi


open CategoryTheory AlgebraicGeometry Polynomial TensorProduct
open scoped MonObj

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Group.Reductive.Semisimple

section Hopf

variable (k : Type) [CommRing k]

def gaComul : k[X] →ₐ[k] k[X] ⊗[k] k[X] := aeval (X ⊗ₜ 1 + 1 ⊗ₜ X)

def gaCounit : k[X] →ₐ[k] k := aeval 0

def gaAntipode : k[X] →ₐ[k] k[X] := aeval (-X)

instance gaBialgebra : Bialgebra k k[X] :=
  Bialgebra.ofAlgHom (gaComul k) (gaCounit k)
    (by
      apply Polynomial.algHom_ext
      simp [gaComul, Algebra.TensorProduct.one_def, add_tmul, tmul_add]
      abel)
    (by
      apply Polynomial.algHom_ext
      simp [gaComul, gaCounit])
    (by
      apply Polynomial.algHom_ext
      simp [gaComul, gaCounit])

theorem ga_comul_X : Coalgebra.comul (R := k) (X : k[X]) = X ⊗ₜ[k] 1 + 1 ⊗ₜ X := by
  change gaComul k X = _
  simp [gaComul]

theorem ga_counit_X : Coalgebra.counit (R := k) (X : k[X]) = 0 := by
  change gaCounit k X = _
  simp [gaCounit]

instance gaHopf : HopfAlgebra k k[X] :=
  HopfAlgebra.ofAlgHom (gaAntipode k)
    (by
      apply Polynomial.algHom_ext
      simp [gaAntipode, Bialgebra.comulAlgHom, Bialgebra.counitAlgHom, ga_comul_X, ga_counit_X])
    (by
      apply Polynomial.algHom_ext
      simp [gaAntipode, Bialgebra.comulAlgHom, Bialgebra.counitAlgHom, ga_comul_X, ga_counit_X])

end Hopf

abbrev gaScheme : Over (Spec (.of ℚ)) := (Spec (.of ℚ[X])).asOver (Spec (.of ℚ))

def convEquiv (R : Type) [CommRing R] [Algebra ℚ R] :
    Multiplicative R ≃* WithConv (ℚ[X] →ₐ[ℚ] R) where
  toFun r := WithConv.toConv (aeval (Multiplicative.toAdd r))
  invFun f := Multiplicative.ofAdd (f.ofConv X)
  left_inv r := by simp
  right_inv f := by
    apply WithConv.ofConv_injective
    apply Polynomial.algHom_ext
    simp
  map_mul' r s := by
    apply WithConv.ofConv_injective
    apply Polynomial.algHom_ext
    rw [show ∀ f g : WithConv (ℚ[X] →ₐ[ℚ] R), (f * g).ofConv X = (f * g) X from fun _ _ => rfl,
      AlgHom.convMul_apply, ga_comul_X]
    simp

def pointsIso : AffineGroupScheme.Example.additiveGroup ℚ ≅
    GroupScheme.pointsFunctor gaScheme :=
  NatIso.ofComponents
    (fun R => MulEquiv.toGrpIso ((convEquiv R).trans Spec.mapMulEquiv))
    (fun {R S} φ => by
      ext r
      apply Over.OverMorphism.ext
      change Spec.map (CommRingCat.ofHom
          ((aeval (φ.hom (Multiplicative.toAdd (α := R) r)) : ℚ[X] →ₐ[ℚ] S) : ℚ[X] →+* S)) =
        Spec.map (CommRingCat.ofHom (φ.hom : R →+* S)) ≫
          Spec.map (CommRingCat.ofHom
            ((aeval (Multiplicative.toAdd (α := R) r) : ℚ[X] →ₐ[ℚ] R) : ℚ[X] →+* R))
      rw [← Spec.map_comp]
      congr 1
      ext1
      apply Polynomial.ringHom_ext
      · intro a
        simp
      · simp)

section GeneralLinear

open AlgebraicGeometry.AffineGroupScheme TensorProduct

variable (K : Type) [Field K] (n : ℕ)

def stdEquiv (R : Type) [CommRing R] [Algebra K R] : R ⊗[K] (Fin n → K) ≃ₗ[R] (Fin n → R) :=
  TensorProduct.piScalarRight K R R (Fin n)

def glRingEquiv (R : Type) [CommRing R] [Algebra K R] :
    Module.End R (R ⊗[K] (Fin n → K)) ≃+* Matrix (Fin n) (Fin n) R :=
  ((stdEquiv K n R).conjRingEquiv).trans
    (LinearMap.toMatrixAlgEquiv' (R := R) (n := Fin n)).toRingEquiv

def glMatEquiv (R : Type) [CommRing R] [Algebra K R] :
    (Module.End R (R ⊗[K] (Fin n → K)))ˣ ≃* (Matrix (Fin n) (Fin n) R)ˣ :=
  Units.mapEquiv (glRingEquiv K n R).toMulEquiv

theorem glMatEquiv_apply (R : Type) [CommRing R] [Algebra K R]
    (g : (Module.End R (R ⊗[K] (Fin n → K)))ˣ) (i j : Fin n) :
    ((glMatEquiv K n R g : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) i j =
      stdEquiv K n R ((g : Module.End R _) ((1 : R) ⊗ₜ Pi.single j 1)) i := by
  simp [glMatEquiv, glRingEquiv, LinearMap.toMatrixAlgEquiv'_apply, LinearEquiv.conjRingEquiv,
    stdEquiv]

theorem stdEquiv_rTensor {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (φ : R →ₐ[K] S) (w : R ⊗[K] (Fin n → K)) (i : Fin n) :
    stdEquiv K n S (φ.toLinearMap.rTensor _ w) i = φ (stdEquiv K n R w i) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul r v => simp [stdEquiv, TensorProduct.piScalarRightHom_tmul, map_smul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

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

abbrev glPoly : Type := MvPolynomial (Bool × Fin n × Fin n) K

def glMat (b : Bool) : Matrix (Fin n) (Fin n) (glPoly K n) :=
  Matrix.of fun i j => MvPolynomial.X (b, i, j)

def glRel : Set (glPoly K n) :=
  Set.range (fun ij : Fin n × Fin n => (glMat K n false * glMat K n true - 1) ij.1 ij.2) ∪
  Set.range (fun ij : Fin n × Fin n => (glMat K n true * glMat K n false - 1) ij.1 ij.2)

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

section Chain

open AffineGroupScheme AffineGroupScheme.Example AffineGroupScheme.ReductiveExample
  AffineGroupScheme.SemisimpleExample

def gaPointsCorep : (GroupScheme.pointsFunctor gaScheme ⋙ forget GrpCat).CorepresentableBy
    (CommAlgCat.of ℚ ℚ[X]) :=
  (additiveGroupCorep ℚ).ofIso (Functor.isoWhiskerRight pointsIso (forget GrpCat))

instance : (GroupScheme.pointsFunctor gaScheme ⋙ forget GrpCat).IsCorepresentable :=
  gaPointsCorep.isCorepresentable

theorem isSmooth_gaPoints : IsSmooth (GroupScheme.pointsFunctor gaScheme) := by
  let e := CommAlgCat.algEquivOfIso gaPointsCorep.isoCoreprX
  refine ⟨Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType ℚ ℚ[X])) e, ?_⟩
  have : Algebra.IsGeometricallyReduced ℚ ℚ[X] := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective (polyEquivTensor ℚ (AlgebraicClosure ℚ)).symm
      (polyEquivTensor ℚ (AlgebraicClosure ℚ)).symm.injective
  exact Algebra.IsGeometricallyReduced.of_injective e.symm.toAlgHom e.symm.injective

theorem isConnected_gaPoints : AffineGroupScheme.IsConnected
    (GroupScheme.pointsFunctor gaScheme) := by
  let e := PrimeSpectrum.homeomorphOfRingEquiv
    (CommAlgCat.algEquivOfIso gaPointsCorep.isoCoreprX).toRingEquiv
  exact e.connectedSpace_iff.mp inferInstance

theorem gaPoints_mul_comm (R : CommAlgCat.{0} ℚ)
    (a b : (GroupScheme.pointsFunctor gaScheme).obj R) : a * b = b * a := by
  apply (ConcreteCategory.bijective_of_isIso (pointsIso.inv.app R)).1
  change (pointsIso.inv.app R).hom (a * b) = (pointsIso.inv.app R).hom (b * a)
  rw [map_mul, map_mul]
  exact @mul_comm (Multiplicative R) _ _ _

def gaSelf : SmoothConnectedNormalSubgroup (GroupScheme.pointsFunctor gaScheme) :=
  selfSubgroup ℚ _ isSmooth_gaPoints isConnected_gaPoints

def unipMat (R : Type) [CommRing R] : Multiplicative R →* (Matrix (Fin 2) (Fin 2) R)ˣ where
  toFun r := ⟨!![1, Multiplicative.toAdd r; 0, 1], !![1, -Multiplicative.toAdd r; 0, 1],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  map_one' := Units.ext (by simp [Matrix.one_fin_two])
  map_mul' r s := Units.ext (by simp [add_comm])

def unipRep : additiveGroup ℚ ⟶ Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ) where
  app R := GrpCat.ofHom (((glMatEquiv ℚ 2 R).symm.toMonoidHom).comp (unipMat R))
  naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun (r : Multiplicative R) =>
    (glMatEquiv ℚ 2 S).injective (by
      change glMatEquiv ℚ 2 S ((glMatEquiv ℚ 2 S).symm (unipMat S
          (Multiplicative.ofAdd (φ.hom (Multiplicative.toAdd r))))) =
        glMatEquiv ℚ 2 S (Units.map (Module.End.baseChangeAlgHom φ.hom)
          ((glMatEquiv ℚ 2 R).symm (unipMat R r)))
      rw [glMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [unipMat]))

theorem isNilpotent_unipRep (R : CommAlgCat.{0} ℚ) (r : (additiveGroup ℚ).obj R) :
    IsNilpotent (Units.val (α := Module.End R (R ⊗[ℚ] (Fin 2 → ℚ)))
      ((unipRep.app R).hom r) - 1) := by
  let u : (Module.End R (R ⊗[ℚ] (Fin 2 → ℚ)))ˣ := (unipRep.app R).hom r
  have h : glRingEquiv ℚ 2 R (u : Module.End R (R ⊗[ℚ] (Fin 2 → ℚ))) =
      !![1, Multiplicative.toAdd (α := R) r; 0, 1] :=
    congrArg Units.val ((glMatEquiv ℚ 2 R).apply_symm_apply (unipMat R r))
  change IsNilpotent ((u : Module.End R (R ⊗[ℚ] (Fin 2 → ℚ))) - 1)
  refine ⟨2, (glRingEquiv ℚ 2 R).injective ?_⟩
  calc glRingEquiv ℚ 2 R (((u : Module.End R (R ⊗[ℚ] (Fin 2 → ℚ))) - 1) ^ 2)
      = (glRingEquiv ℚ 2 R (u : Module.End R (R ⊗[ℚ] (Fin 2 → ℚ))) - 1) ^ 2 := by
        have hs := map_sub (glRingEquiv ℚ 2 R) (u : Module.End R (R ⊗[ℚ] (Fin 2 → ℚ))) 1
        rw [map_one] at hs
        rw [map_pow]
        exact congrArg (· ^ 2) hs
    _ = 0 := by
        rw [h]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [sq, Matrix.one_fin_two]
    _ = glRingEquiv ℚ 2 R 0 := (map_zero _).symm

theorem isFaithful_gaRep : Representation.IsFaithful (pointsIso.inv ≫ unipRep) := by
  let A := CommAlgCat.of ℚ ℚ[X]
  refine isClosedEmbedding_of_corep gaPointsCorep (glCorep ℚ 2) _ ?_
  set c' := (glCorep ℚ 2).homEquiv.symm (((pointsIso.inv ≫ unipRep).app A).hom
    (gaPointsCorep.homEquiv (𝟙 A)))
  have hx : (pointsIso.inv.app A).hom (gaPointsCorep.homEquiv (𝟙 A)) =
      (additiveGroupCorep ℚ).homEquiv (𝟙 A) :=
    congrArg (fun f => f.hom ((additiveGroupCorep ℚ).homEquiv (𝟙 A)))
      (pointsIso.hom_inv_id_app A)
  have hg : glMatEquiv ℚ 2 A (((pointsIso.inv ≫ unipRep).app A).hom
      (gaPointsCorep.homEquiv (𝟙 A))) = unipMat A ((additiveGroupCorep ℚ).homEquiv (𝟙 A)) := by
    rw [← hx]
    exact MulEquiv.apply_symm_apply _ _
  have hX : (X : ℚ[X]) ∈ c'.hom.range :=
    (AlgHom.mem_range _).mpr ⟨Ideal.Quotient.mk _ (MvPolynomial.X (false, 0, 1)),
      (glCorep_symm_apply ℚ 2 _ _ false 0 1).trans (by rw [if_neg Bool.false_ne_true, hg]; rfl)⟩
  have htop : c'.hom.range = ⊤ := by
    rw [eq_top_iff, ← Polynomial.adjoin_X]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hX)
  intro y
  exact (AlgHom.mem_range _).mp (htop ▸ Algebra.mem_top)

abbrev gaClosedSelf : GroupScheme.ClosedSubgroup gaScheme where
  X := gaScheme
  incl := 𝟙 gaScheme
  isClosedImmersion := by
    rw [Over.id_left]
    infer_instance

instance : ConnectedSpace gaScheme.left :=
  inferInstanceAs (ConnectedSpace (Spec (.of ℚ[X])))

theorem range_gaClosedSelf :
    Set.range gaClosedSelf.incl.left = GroupScheme.identityComponent gaScheme := by
  rw [GroupScheme.identityComponent, PreconnectedSpace.connectedComponent_eq_univ]
  exact Set.range_eq_univ.mpr fun x => ⟨x, rfl⟩

theorem smooth_gaScheme : Smooth gaScheme.hom := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X])))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (algebraMap ℚ ℚ[X]).Smooth
  rw [RingHom.smooth_algebraMap]
  constructor <;> infer_instance

theorem isAffinePart_gaClosedSelf : gaClosedSelf.IsAffinePart := by
  refine ⟨smooth_gaScheme, ?_, ⟨smooth_gaScheme, inferInstance, ?_⟩, fun H' _ T x _ => ?_⟩
  · change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X])))
    infer_instance
  · change IsAffine (Spec (.of ℚ[X]))
    infer_instance
  · exact ⟨x, Category.comp_id x⟩

end Chain

end NT.Witnesses.AlgebraicGeometry.Group.Reductive.Semisimple
