import Canon.AlgebraicGeometry.Group.Reductive.Parabolic
import Canon.AlgebraicGeometry.Group.Reductive.Parabolic.Sanity
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.GroupTheory.Solvable
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

universe u

open CategoryTheory TensorProduct AlgebraicGeometry.FunctorOfPoints
open AlgebraicGeometry.AffineGroupScheme

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Group.Reductive.Parabolic

section ScalarRep

variable (K : Type u) [Field K]

/-- Every vector of `R ⊗_K K` is `r • (1 ⊗ 1)`. -/
theorem eq_rid_smul (R : Type u) [CommRing R] [Algebra K R] (x : R ⊗[K] K) :
    x = (Algebra.TensorProduct.rid K R R x) • ((1 : R) ⊗ₜ[K] (1 : K)) := by
  conv_lhs => rw [← (Algebra.TensorProduct.rid K R R).symm_apply_apply x]
  rw [Algebra.TensorProduct.rid_symm_apply, smul_tmul', smul_eq_mul, mul_one]

/-- `R ≅ End_R(R ⊗_K K)`, `r ↦ r · id`. -/
def scalarEquiv (R : Type u) [CommRing R] [Algebra K R] : R ≃+* Module.End R (R ⊗[K] K) :=
  RingEquiv.ofBijective (algebraMap R (Module.End R (R ⊗[K] K))) <| by
    refine ⟨fun u v h => ?_, fun g => ?_⟩
    · have h1 : algebraMap R (Module.End R (R ⊗[K] K)) u (1 ⊗ₜ 1) =
          algebraMap R (Module.End R (R ⊗[K] K)) v (1 ⊗ₜ 1) := by rw [h]
      rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, smul_tmul', smul_tmul',
        smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
      simpa using congrArg (TensorProduct.rid K R) h1
    · refine ⟨Algebra.TensorProduct.rid K R R (g (1 ⊗ₜ 1)), LinearMap.ext fun x => ?_⟩
      rw [Module.algebraMap_end_apply]
      conv_rhs => rw [eq_rid_smul K R x, map_smul]
      conv_lhs => rw [eq_rid_smul K R x]
      rw [smul_comm, ← eq_rid_smul K R (g (1 ⊗ₜ 1))]

/-- `𝔾_m ≅ GL_1`, the scalars `u ↦ u · id` on `R ⊗_K K`, natural in `R`. -/
def gmIsoGL : multiplicativeGroup K ≅ Module.generalLinearGroupFunctor K K :=
  NatIso.ofComponents (fun R => (Units.mapEquiv (scalarEquiv K R).toMulEquiv).toGrpIso)
    fun {R S} φ => GrpCat.hom_ext <| MonoidHom.ext fun x => Units.ext <| LinearMap.ext fun y => by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul s c =>
        change algebraMap S (Module.End S (S ⊗[K] K))
            (φ.hom (Units.val (α := (R : Type u)) x)) (s ⊗ₜ c) =
          LinearMap.liftBaseChange S (φ.hom.toLinearMap.rTensor K ∘ₗ
            (algebraMap R (Module.End R (R ⊗[K] K))
              (Units.val (α := (R : Type u)) x)).restrictScalars K ∘ₗ
                TensorProduct.mk K R K 1) (s ⊗ₜ c)
        simp [smul_tmul', mul_comm]
      | add y z hy hz => rw [map_add, map_add, hy, hz]

/-- `GL_1 = GL_K` is corepresented by `K[ℤ]`, through `𝔾_m ≅ GL_1`. -/
instance isCorepresentable_generalLinearGroupFunctor_self :
    (Module.generalLinearGroupFunctor K K ⋙ forget GrpCat).IsCorepresentable :=
  ((multiplicativeGroupCorepresentableBy K).ofIso
    (Functor.isoWhiskerRight (gmIsoGL K) (forget GrpCat))).isCorepresentable

/-- `𝔾_m` is linear: `𝔾_m ≅ GL_1` is a faithful representation on `V = K`. -/
theorem isLinear_multiplicativeGroup : IsLinear (multiplicativeGroup K) :=
  ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (gmIsoGL K).hom,
    ReductiveExample.isClosedEmbedding_of_comp_eq_id _ _ (gmIsoGL K).hom_inv_id⟩

end ScalarRep

section Radical

variable (p : ℕ) [Fact p.Prime]

local notation "F̄" => AlgebraicClosure (ZMod p)

/-- In an algebra over `𝔽̄_p`, a unipotent element has `p`-power order. -/
theorem exists_pow_eq_one_of_isNilpotent {E : Type} [Ring E] [Algebra F̄ E] {x : E}
    (hx : IsNilpotent (x - 1)) : ∃ m : ℕ, x ^ (p ^ m) = 1 := by
  obtain ⟨N, hN⟩ := hx
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : CharP F̄ p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F̄ E).injective p
  refine ⟨N, ?_⟩
  have hle : N ≤ p ^ N := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have h0 : (x - 1) ^ (p ^ N) = 0 := pow_eq_zero_of_le hle hN
  rw [sub_pow_char_pow_of_commute p N (Commute.one_right x), one_pow, sub_eq_zero] at h0
  exact h0

/-- `𝔾_m` is a maximal torus of itself. -/
theorem isMaximalTorus_self_multiplicativeGroup :
    (TorusExample.selfSub (multiplicativeGroup (ZMod p))).IsMaximalTorus :=
  ⟨TorusExample.isTorus_multiplicativeGroup _, fun _ _ _ _ x _ => ⟨x, rfl⟩⟩

end Radical

namespace GL2Model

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

/-- The entries of `glMatEquiv`. -/
theorem glMatEquiv_apply (R : Type) [CommRing R] [Algebra K R]
    (g : (Module.End R (R ⊗[K] (Fin n → K)))ˣ) (i j : Fin n) :
    ((glMatEquiv K n R g : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) i j =
      stdEquiv K n R ((g : Module.End R _) ((1 : R) ⊗ₜ Pi.single j 1)) i := by
  simp [glMatEquiv, LinearMap.toMatrixAlgEquiv'_apply, LinearEquiv.conjRingEquiv,
    stdEquiv]

/-- `stdEquiv` commutes with base change. -/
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

/-- The generic matrices are mutually inverse modulo the relations. -/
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

/-- `glEval` on the generic matrices. -/
theorem glEval_glMat {Y : Type} [CommRing Y] [Algebra K Y] (U : (Matrix (Fin n) (Fin n) Y)ˣ)
    (b : Bool) : (glEval K n U).toRingHom.mapMatrix (glMat K n b) =
      if b then ((U⁻¹ : (Matrix (Fin n) (Fin n) Y)ˣ) : Matrix _ _ Y) else U := by
  ext i j
  cases b <;> simp [glEval, glMat]

/-- `glEval` kills the relations. -/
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

/-- The value of `glCorep⁻¹(g)` on a generator. -/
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

section ClosedEmbedding

open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints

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

/-- A closed embedding is injective on `R`-points. -/
theorem injective_app_of_isClosedEmbedding {k : Type} [CommRing k]
    {H G : CommAlgCat.{0} k ⥤ GrpCat.{0}}
    [(H ⋙ forget GrpCat).IsCorepresentable] [(G ⋙ forget GrpCat).IsCorepresentable]
    {f : H ⟶ G} (hf : IsClosedEmbedding f) (R : CommAlgCat.{0} k) :
    Function.Injective (f.app R).hom := by
  have key : ∀ c : ringOfFunctions (H ⋙ forget GrpCat) ⟶ R,
      comorphism (Functor.whiskerRight f (forget GrpCat)) ≫ c =
        (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
          ((f.app R).hom ((H ⋙ forget GrpCat).corepresentableBy.homEquiv c)) := by
    intro c
    have h1 : (H ⋙ forget GrpCat).corepresentableBy.homEquiv c =
        (H ⋙ forget GrpCat).map c (H ⋙ forget GrpCat).coreprx := by
      rw [Functor.coreprx, ← Functor.CorepresentableBy.homEquiv_comp, Category.id_comp]
    rw [comorphism, Functor.CorepresentableBy.homEquiv_symm_comp, h1]
    congr 1
    exact (NatTrans.naturality_apply (Functor.whiskerRight f (forget GrpCat)) c _).symm
  intro a b hab
  obtain ⟨a', rfl⟩ := (H ⋙ forget GrpCat).corepresentableBy.homEquiv.surjective a
  obtain ⟨b', rfl⟩ := (H ⋙ forget GrpCat).corepresentableBy.homEquiv.surjective b
  have h3 : comorphism (Functor.whiskerRight f (forget GrpCat)) ≫ a' =
      comorphism (Functor.whiskerRight f (forget GrpCat)) ≫ b' := by
    rw [key, key, hab]
  have h4 : a' = b' := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨y, rfl⟩ := hf x
    exact congrArg (fun φ => φ.hom y) h3)
  rw [h4]

/-- An affine group corepresented by a domain `K[M]` of finite type is smooth. -/
theorem isSmooth_of_corep {K : Type} [Field K] {M : Type} [CommMonoid M]
    [IsDomain (MonoidAlgebra (AlgebraicClosure K) M)] [Algebra.FiniteType K (MonoidAlgebra K M)]
    {H : CommAlgCat.{0} K ⥤ GrpCat.{0}} [(H ⋙ forget GrpCat).IsCorepresentable]
    (e : (H ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K (MonoidAlgebra K M))) :
    IsSmooth H := by
  let e' := CommAlgCat.algEquivOfIso e.isoCoreprX
  refine ⟨Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType K (MonoidAlgebra K M)))
    e', ?_⟩
  have : Algebra.IsGeometricallyReduced K (MonoidAlgebra K M) := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective (MonoidAlgebra.scalarTensorEquiv K (AlgebraicClosure K))
      (MonoidAlgebra.scalarTensorEquiv K (AlgebraicClosure K)).injective
  exact Algebra.IsGeometricallyReduced.of_injective e'.symm.toAlgHom e'.symm.injective

/-- An affine group corepresented by a domain `K[M]` is connected. -/
theorem isConnected_of_corep {K : Type} [Field K] {M : Type} [CommMonoid M]
    [IsDomain (MonoidAlgebra K M)]
    {H : CommAlgCat.{0} K ⥤ GrpCat.{0}} [(H ⋙ forget GrpCat).IsCorepresentable]
    (e : (H ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K (MonoidAlgebra K M))) :
    IsConnected H := by
  let e' := PrimeSpectrum.homeomorphOfRingEquiv
    (CommAlgCat.algEquivOfIso e.isoCoreprX).toRingEquiv
  exact e'.connectedSpace_iff.mp inferInstance

end ClosedEmbedding

section Groups

open AlgebraicGeometry.AffineGroupScheme

variable (K : Type) [Field K]

/-- `GL₂ = GL_{K²}` over `K`. -/
abbrev GL2 : CommAlgCat.{0} K ⥤ GrpCat.{0} := Module.generalLinearGroupFunctor K (Fin 2 → K)

/-- An upper triangular invertible matrix has invertible diagonal. -/
theorem isUnit_diag {R : Type} [CommRing R] (g : (Matrix (Fin 2) (Fin 2) R)ˣ)
    (hg : (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0) :
    IsUnit ((g : Matrix (Fin 2) (Fin 2) R) 0 0) ∧ IsUnit ((g : Matrix (Fin 2) (Fin 2) R) 1 1) := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
  rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at h
  exact ⟨isUnit_of_mul_isUnit_left h, isUnit_of_mul_isUnit_right h⟩

/-- The inverse of an upper triangular matrix is upper triangular. -/
theorem inv_upper {R : Type} [CommRing R] (g : (Matrix (Fin 2) (Fin 2) R)ˣ)
    (hg : (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0) :
    ((g⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by
  have h := congrFun (congrFun g.inv_mul 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hg, mul_zero, add_zero,
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at h
  exact (isUnit_diag g hg).1.mul_left_eq_zero.mp h

/-- The upper triangular invertible `2 × 2` matrices over `R`. -/
def bSub (R : Type) [CommRing R] : Subgroup (Matrix (Fin 2) (Fin 2) R)ˣ where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] at *
    rw [ha, hb]
    ring
  inv_mem' := fun {g} hg => inv_upper g hg

/-- The Borel `B ⊆ GL₂` of upper triangular matrices, as a group functor. -/
def bFun : CommAlgCat.{0} K ⥤ GrpCat.{0} where
  obj R := GrpCat.of (bSub R)
  map {R S} φ := GrpCat.ofHom (((Units.map (φ.hom.toRingHom.mapMatrix :
      Matrix (Fin 2) (Fin 2) R →+* Matrix (Fin 2) (Fin 2) S).toMonoidHom).comp
      (bSub R).subtype).codRestrict (bSub S) fun g => by
        change φ.hom (g.1.1 1 0) = 0
        rw [show g.1.1 1 0 = 0 from g.2, map_zero])
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The monoid `ℤ² × ℕ` of exponents of `a^i d^j b^k`. -/
abbrev BM : Type := Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℕ

/-- The coordinate ring `K[a^±, d^±, b] = K[ℤ² × ℕ]` of `B`. -/
abbrev bRing : Type := MonoidAlgebra K BM

/-- A character of `ℤ² × ℕ` is determined by its values on the three generators. -/
theorem bm_ext {A : Type} [Monoid A] {f g : BM →* A}
    (h1 : f (Multiplicative.ofAdd 1, 1, 1) = g (Multiplicative.ofAdd 1, 1, 1))
    (h2 : f (1, Multiplicative.ofAdd 1, 1) = g (1, Multiplicative.ofAdd 1, 1))
    (h3 : f (1, 1, Multiplicative.ofAdd 1) = g (1, 1, Multiplicative.ofAdd 1)) : f = g := by
  have e1 := MonoidHom.ext_mint (f := f.comp (MonoidHom.inl _ _))
    (g := g.comp (MonoidHom.inl _ _)) h1
  have e2 := MonoidHom.ext_mint (f := f.comp ((MonoidHom.inr _ _).comp (MonoidHom.inl _ _)))
    (g := g.comp ((MonoidHom.inr _ _).comp (MonoidHom.inl _ _))) h2
  have e3 := MonoidHom.ext_mnat (f := f.comp ((MonoidHom.inr _ _).comp (MonoidHom.inr _ _)))
    (g := g.comp ((MonoidHom.inr _ _).comp (MonoidHom.inr _ _))) h3
  ext ⟨x, y, z⟩
  have hm : ((x, y, z) : BM) = (x, 1, 1) * ((1, y, 1) * (1, 1, z)) := by simp
  rw [hm, map_mul, map_mul, map_mul, map_mul]
  exact congrArg₂ _ (DFunLike.congr_fun e1 x)
    (congrArg₂ _ (DFunLike.congr_fun e2 y) (DFunLike.congr_fun e3 z))

/-- The character `(i, j, k) ↦ a^i d^j b^k` of `ℤ² × ℕ`. -/
def bChar {Y : Type} [CommRing Y] (a d : Yˣ) (b : Y) : BM →* Y where
  toFun m := ((a ^ Multiplicative.toAdd m.1 * d ^ Multiplicative.toAdd m.2.1 : Yˣ) : Y) *
    b ^ Multiplicative.toAdd m.2.2
  map_one' := by simp
  map_mul' m m' := by
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add, pow_add, Units.val_mul]
    ring

/-- The upper triangular matrix `[[a, b], [0, d]]` as a unit. -/
def bmat {Y : Type} [CommRing Y] (a d : Yˣ) (b : Y) : (Matrix (Fin 2) (Fin 2) Y)ˣ where
  val := !![(a : Y), b; 0, (d : Y)]
  inv := !![((a⁻¹ : Yˣ) : Y), -b * ((a⁻¹ : Yˣ) : Y) * ((d⁻¹ : Yˣ) : Y); 0, ((d⁻¹ : Yˣ) : Y)]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-b * ((d⁻¹ : Yˣ) : Y)) * a.mul_inv
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- The units `a = [1, 0, 0]`, `d = [0, 1, 0]` of `ℤ² × ℕ`. -/
def bmA : BMˣ := ⟨(Multiplicative.ofAdd 1, 1, 1), (Multiplicative.ofAdd (-1), 1, 1),
  by ext <;> simp, by ext <;> simp⟩

/-- The unit `d` of `ℤ² × ℕ`. -/
def bmD : BMˣ := ⟨(1, Multiplicative.ofAdd 1, 1), (1, Multiplicative.ofAdd (-1), 1),
  by ext <;> simp, by ext <;> simp⟩

/-- `K[ℤ² × ℕ]` corepresents `B`. -/
def bCorep : (bFun K ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K (bRing K)) where
  homEquiv {Y} :=
    { toFun := fun f => ⟨bmat (Units.map ((f.hom : bRing K →* Y).comp (MonoidAlgebra.of K BM)) bmA)
          (Units.map ((f.hom : bRing K →* Y).comp (MonoidAlgebra.of K BM)) bmD)
          (f.hom (MonoidAlgebra.of K BM (1, 1, Multiplicative.ofAdd 1))), rfl⟩
      invFun := fun g => CommAlgCat.ofHom (MonoidAlgebra.lift K Y BM
        (bChar ((isUnit_diag g.1 g.2).1.unit) ((isUnit_diag g.1 g.2).2.unit)
          ((g.1 : Matrix (Fin 2) (Fin 2) Y) 0 1)))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        rw [CommAlgCat.hom_ofHom]
        conv_rhs => rw [← (MonoidAlgebra.lift K Y BM).apply_symm_apply f.hom]
        congr 1
        refine bm_ext ?_ ?_ ?_ <;> simp [bChar, bmat] <;> rfl
      right_inv := fun g => by
        apply Subtype.ext
        apply Units.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [bmat, bChar, bmA, bmD, MonoidAlgebra.lift_single]
        exact g.2.symm }
  homEquiv_comp f g := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact (map_zero f.hom).symm

instance : (bFun K ⋙ forget GrpCat).IsCorepresentable :=
  (bCorep K).isCorepresentable

end Groups

section Unipotent

open AlgebraicGeometry.AffineGroupScheme

variable (K : Type) [Field K]

/-- `U ≅ 𝔾_a`, `R ↦ (R, +)`, as a group functor. -/
def uFun : CommAlgCat.{0} K ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Multiplicative R)
  map φ := GrpCat.ofHom (AddMonoidHom.toMultiplicative (φ.hom : _ →+* _).toAddMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The coordinate ring `K[x] = K[ℕ]` of `U`. -/
abbrev uRing : Type := MonoidAlgebra K (Multiplicative ℕ)

/-- `K[ℕ]` corepresents `𝔾_a`. -/
def uCorep : (uFun K ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K (uRing K)) where
  homEquiv {Y} :=
    { toFun := fun f => Multiplicative.ofAdd
        (f.hom (MonoidAlgebra.of K (Multiplicative ℕ) (Multiplicative.ofAdd 1)))
      invFun := fun x => CommAlgCat.ofHom (MonoidAlgebra.lift K Y _
        (powersHom Y (Multiplicative.toAdd x)))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        rw [CommAlgCat.hom_ofHom]
        conv_rhs => rw [← (MonoidAlgebra.lift K Y _).apply_symm_apply f.hom]
        congr 1
        exact MonoidHom.ext_mnat (by simp; rfl)
      right_inv := fun x => by
        simp [MonoidAlgebra.lift_single]
        rfl }
  homEquiv_comp _ _ := rfl

instance : (uFun K ⋙ forget GrpCat).IsCorepresentable :=
  (uCorep K).isCorepresentable

/-- `x ↦ [[1, x], [0, 1]]`. -/
def upHom (R : Type) [CommRing R] : Multiplicative R →* (Matrix (Fin 2) (Fin 2) R)ˣ where
  toFun x := bmat 1 1 (Multiplicative.toAdd x)
  map_one' := Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [bmat])
  map_mul' x y := Units.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bmat, Matrix.mul_apply, add_comm])

/-- The inclusion `B → GL₂`. -/
def ιB : bFun K ⟶ GL2 K where
  app R := GrpCat.ofHom ((glMatEquiv K 2 R).symm.toMonoidHom.comp (bSub R).subtype)
  naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun x =>
    (glMatEquiv K 2 S).injective (by
      change glMatEquiv K 2 S ((glMatEquiv K 2 S).symm _) =
        glMatEquiv K 2 S (Units.map (Module.End.baseChangeAlgHom φ.hom)
          ((glMatEquiv K 2 R).symm _))
      rw [glMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      rfl))

/-- The inclusion `U → GL₂`, `x ↦ [[1, x], [0, 1]]`. -/
def ιU : uFun K ⟶ GL2 K where
  app R := GrpCat.ofHom ((glMatEquiv K 2 R).symm.toMonoidHom.comp (upHom R))
  naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun x =>
    (glMatEquiv K 2 S).injective (by
      change glMatEquiv K 2 S ((glMatEquiv K 2 S).symm _) =
        glMatEquiv K 2 S (Units.map (Module.End.baseChangeAlgHom φ.hom)
          ((glMatEquiv K 2 R).symm _))
      rw [glMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [upHom, bmat]; rfl))

/-- The matrix of `ιB` is the inclusion. -/
theorem glMatEquiv_ιB (R : CommAlgCat.{0} K) (x : (bFun K).obj R) :
    glMatEquiv K 2 R (((ιB K).app R).hom x) = x.1 :=
  MulEquiv.apply_symm_apply _ _

/-- The matrix of `ιU` is `[[1, x], [0, 1]]`. -/
theorem glMatEquiv_ιU (R : CommAlgCat.{0} K) (x : (uFun K).obj R) :
    glMatEquiv K 2 R (((ιU K).app R).hom x) = upHom R x :=
  MulEquiv.apply_symm_apply _ _

/-- `ℤ² × ℕ` is generated as a monoid by `a^±, d^±, b`. -/
theorem bm_mem {S : Submonoid BM} (ha : (Multiplicative.ofAdd 1, 1, 1) ∈ S)
    (ha' : (Multiplicative.ofAdd (-1), 1, 1) ∈ S) (hd : (1, Multiplicative.ofAdd 1, 1) ∈ S)
    (hd' : (1, Multiplicative.ofAdd (-1), 1) ∈ S) (hb : (1, 1, Multiplicative.ofAdd 1) ∈ S)
    (m : BM) : m ∈ S := by
  obtain ⟨x, y, z⟩ := m
  have hm : ((x, y, z) : BM) = (x, 1, 1) * ((1, y, 1) * (1, 1, z)) := by simp
  rw [hm]
  refine mul_mem ?_ (mul_mem ?_ ?_)
  · obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (Multiplicative.toAdd x)
    · have : ((x, 1, 1) : BM) = (Multiplicative.ofAdd 1, 1, 1) ^ k := by
        ext <;> simp [← hk, ← ofAdd_nsmul]
      exact this ▸ pow_mem ha k
    · have : ((x, 1, 1) : BM) = (Multiplicative.ofAdd (-1), 1, 1) ^ k := by
        ext <;> simp [← ofAdd_nsmul, hk]
      exact this ▸ pow_mem ha' k
  · obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (Multiplicative.toAdd y)
    · have : ((1, y, 1) : BM) = (1, Multiplicative.ofAdd 1, 1) ^ k := by
        ext <;> simp [← hk, ← ofAdd_nsmul]
      exact this ▸ pow_mem hd k
    · have : ((1, y, 1) : BM) = (1, Multiplicative.ofAdd (-1), 1) ^ k := by
        ext <;> simp [← ofAdd_nsmul, hk]
      exact this ▸ pow_mem hd' k
  · have : ((1, 1, z) : BM) = (1, 1, Multiplicative.ofAdd 1) ^ (Multiplicative.toAdd z) := by
      ext <;> simp [← ofAdd_nsmul]
    exact this ▸ pow_mem hb _

/-- `B → GL₂` is a closed embedding. -/
theorem isClosedEmbedding_ιB : IsClosedEmbedding (ιB K) := by
  refine isClosedEmbedding_of_corep (bCorep K) (glCorep K 2) _ ?_
  set c' := (glCorep K 2).homEquiv.symm (((ιB K).app _).hom ((bCorep K).homEquiv (𝟙 _)))
  let M := bmat (Units.map (MonoidAlgebra.of K BM) bmA) (Units.map (MonoidAlgebra.of K BM) bmD)
    (MonoidAlgebra.of K BM (1, 1, Multiplicative.ofAdd 1))
  have hx : glMatEquiv K 2 _ (((ιB K).app _).hom ((bCorep K).homEquiv (𝟙 _))) = M :=
    glMatEquiv_ιB K _ _
  have hc : ∀ b i j, c'.hom (Ideal.Quotient.mk _ (MvPolynomial.X (b, i, j))) =
      if b then ((M⁻¹ : (Matrix (Fin 2) (Fin 2) (bRing K))ˣ) : Matrix _ _ _) i j
      else (M : Matrix (Fin 2) (Fin 2) (bRing K)) i j := fun b i j => by
    rw [glCorep_symm_apply K 2 _ _ b i j]
    erw [hx]
  have hS : ∀ m, MonoidAlgebra.of K BM m ∈ c'.hom.range := by
    let S : Submonoid BM :=
      { carrier := {m | MonoidAlgebra.of K BM m ∈ c'.hom.range}
        mul_mem' := fun {x y} hx hy => by
          simp only [Set.mem_ofPred_eq, map_mul] at *
          exact mul_mem hx hy
        one_mem' := by simp only [Set.mem_ofPred_eq, map_one]; exact one_mem _ }
    refine bm_mem (S := S) ?_ ?_ ?_ ?_ ?_
    · exact ⟨_, (hc false 0 0).trans rfl⟩
    · exact ⟨_, (hc true 0 0).trans rfl⟩
    · exact ⟨_, (hc false 1 1).trans rfl⟩
    · exact ⟨_, (hc true 1 1).trans rfl⟩
    · exact ⟨_, (hc false 0 1).trans rfl⟩
  intro y
  have hy : y ∈ c'.hom.range := by
    induction y using MonoidAlgebra.induction_on with
    | of m => exact hS m
    | add x y hx hy => exact add_mem hx hy
    | smul r x hx => exact Subalgebra.smul_mem _ hx r
  exact (AlgHom.mem_range _).mp hy

/-- `U → GL₂` is a closed embedding. -/
theorem isClosedEmbedding_ιU : IsClosedEmbedding (ιU K) := by
  refine isClosedEmbedding_of_corep (uCorep K) (glCorep K 2) _ ?_
  set c' := (glCorep K 2).homEquiv.symm (((ιU K).app _).hom ((uCorep K).homEquiv (𝟙 _)))
  let M := upHom (uRing K) (Multiplicative.ofAdd
    (MonoidAlgebra.of K (Multiplicative ℕ) (Multiplicative.ofAdd 1)))
  have hx : glMatEquiv K 2 _ (((ιU K).app _).hom ((uCorep K).homEquiv (𝟙 _))) = M :=
    glMatEquiv_ιU K _ _
  have h1 : MonoidAlgebra.of K (Multiplicative ℕ) (Multiplicative.ofAdd 1) ∈ c'.hom.range := by
    refine ⟨_, (glCorep_symm_apply K 2 _ _ false 0 1).trans ?_⟩
    erw [hx]
    rfl
  have hS : ∀ m, MonoidAlgebra.of K (Multiplicative ℕ) m ∈ c'.hom.range := fun m => by
    have : m = Multiplicative.ofAdd 1 ^ Multiplicative.toAdd m := by simp [← ofAdd_nsmul]
    rw [this, map_pow]
    exact pow_mem h1 _
  intro y
  have hy : y ∈ c'.hom.range := by
    induction y using MonoidAlgebra.induction_on with
    | of m => exact hS m
    | add x y hx hy => exact add_mem hx hy
    | smul r x hx => exact Subalgebra.smul_mem _ hx r
  exact (AlgHom.mem_range _).mp hy

end Unipotent

section NonSolvable

variable {F : Type} [Field F]

/-- `[[1, 0], [y, 1]]`. -/
def lo (y : F) : (Matrix (Fin 2) (Fin 2) F)ˣ where
  val := !![1, 0; y, 1]
  inv := !![1, 0; -y, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `[[1, y], [0, 1]]`. -/
abbrev up (y : F) : (Matrix (Fin 2) (Fin 2) F)ˣ := upHom F (Multiplicative.ofAdd y)

/-- `diag(s, s⁻¹)`. -/
def dg (s : F) (hs : s ≠ 0) : (Matrix (Fin 2) (Fin 2) F)ˣ :=
  bmat (Units.mk0 s hs) (Units.mk0 s hs)⁻¹ 0

/-- `diag(s, s⁻¹)` is a product of root elements (`w(s) w(-1)`). -/
theorem dg_eq (s : F) (hs : s ≠ 0) :
    dg s hs = up s * lo (-s⁻¹) * up s * (up (-1) * lo 1 * up (-1)) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dg, bmat, lo, up, upHom, Matrix.mul_apply] <;> (try field_simp) <;> (try ring_nf) <;> simp

/-- `[diag(s, s⁻¹), u(z)] = u((s² - 1) z)`. -/
theorem comm_up (s : F) (hs : s ≠ 0) (z : F) :
    dg s hs * up z * (dg s hs)⁻¹ * (up z)⁻¹ = up ((s ^ 2 - 1) * z) := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dg, bmat, up, upHom, Matrix.mul_apply] <;> field_simp <;> ring

/-- `[diag(s, s⁻¹), l(z)] = l((s⁻² - 1) z)`. -/
theorem comm_lo (s : F) (hs : s ≠ 0) (z : F) :
    dg s hs * lo z * (dg s hs)⁻¹ * (lo z)⁻¹ = lo ((s⁻¹ ^ 2 - 1) * z) := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dg, bmat, lo, Matrix.mul_apply] <;> field_simp <;> ring

/-- Over an infinite field, a solvable subgroup of `GL₂` containing `B` is contained in
`B`: otherwise it contains both root groups, which lie in every derived subgroup. -/
theorem upper_of_isSolvable [Infinite F] (M : Subgroup (Matrix (Fin 2) (Fin 2) F)ˣ)
    [Group.IsSolvable M] (hB : bSub F ≤ M) (h : (Matrix (Fin 2) (Fin 2) F)ˣ) (hh : h ∈ M) :
    (h : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
  classical
  by_contra hc
  have hup : ∀ y : F, up y ∈ M := fun y => hB (show (up y : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    from rfl)
  have hlo : ∀ z : F, lo z ∈ M := by
    intro z
    obtain ⟨w, hwdef⟩ : ∃ w, w = up (-(h : Matrix (Fin 2) (Fin 2) F) 0 0 /
        (h : Matrix (Fin 2) (Fin 2) F) 1 0) * h *
        up (-(h : Matrix (Fin 2) (Fin 2) F) 1 1 / (h : Matrix (Fin 2) (Fin 2) F) 1 0) := ⟨_, rfl⟩
    have hw : w ∈ M := hwdef ▸ mul_mem (mul_mem (hup _) hh) (hup _)
    have hwv : (w : Matrix (Fin 2) (Fin 2) F) = !![0, -(h : Matrix (Fin 2) (Fin 2) F).det /
        (h : Matrix (Fin 2) (Fin 2) F) 1 0; (h : Matrix (Fin 2) (Fin 2) F) 1 0, 0] := by
      rw [hwdef, Units.val_mul, Units.val_mul]
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [up, upHom, bmat, Matrix.det_fin_two] <;>
        field_simp <;> ring
    have e : lo z = w * up (-z * ((h : Matrix (Fin 2) (Fin 2) F).det) /
        (h : Matrix (Fin 2) (Fin 2) F) 1 0 ^ 2) * w⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, hwv]
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [lo, up, upHom, bmat] <;> field_simp
    rw [e]
    exact mul_mem (mul_mem hw (hup _)) (inv_mem hw)
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset F)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  obtain ⟨hs0, hs1, hs2⟩ := hs
  have hsq : s ^ 2 - 1 ≠ 0 := by
    intro e
    have : (s - 1) * (s + 1) = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hs1 (sub_eq_zero.mp h1)
    · exact hs2 (eq_neg_of_add_eq_zero_left h1)
  have hsq' : s⁻¹ ^ 2 - 1 ≠ 0 := by
    intro e
    apply hsq
    have : s⁻¹ ^ 2 = 1 := sub_eq_zero.mp e
    rw [inv_pow, inv_eq_one] at this
    rw [this, sub_self]
  have hdg : dg s hs0 ∈ M :=
    hB (show ((dg s hs0 : (Matrix (Fin 2) (Fin 2) F)ˣ) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 from rfl)
  have key : ∀ n y, (⟨up y, hup y⟩ : M) ∈ derivedSeries M n ∧
      (⟨lo y, hlo y⟩ : M) ∈ derivedSeries M n := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨trivial, trivial⟩
    | succ n ih =>
      intro y
      rw [derivedSeries_succ]
      have hd : (⟨dg s hs0, hdg⟩ : M) ∈ derivedSeries M n := by
        have e : (⟨dg s hs0, hdg⟩ : M) = ⟨up s, hup s⟩ * ⟨lo (-s⁻¹), hlo _⟩ * ⟨up s, hup s⟩ *
            (⟨up (-1), hup _⟩ * ⟨lo 1, hlo 1⟩ * ⟨up (-1), hup _⟩) := Subtype.ext (dg_eq s hs0)
        rw [e]
        exact mul_mem (mul_mem (mul_mem (ih _).1 (ih _).2) (ih _).1)
          (mul_mem (mul_mem (ih _).1 (ih _).2) (ih _).1)
      constructor
      · have e : (⟨up y, hup y⟩ : M) = (⟨dg s hs0, hdg⟩ : M) * ⟨up (y / (s ^ 2 - 1)), hup _⟩ *
            (⟨dg s hs0, hdg⟩ : M)⁻¹ * (⟨up (y / (s ^ 2 - 1)), hup _⟩ : M)⁻¹ := by
          apply Subtype.ext
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]
          rw [comm_up, mul_div_cancel₀ _ hsq]
        rw [e]
        exact Subgroup.commutator_mem_commutator hd (ih _).1
      · have e : (⟨lo y, hlo y⟩ : M) = (⟨dg s hs0, hdg⟩ : M) * ⟨lo (y / (s⁻¹ ^ 2 - 1)), hlo _⟩ *
            (⟨dg s hs0, hdg⟩ : M)⁻¹ * (⟨lo (y / (s⁻¹ ^ 2 - 1)), hlo _⟩ : M)⁻¹ := by
          apply Subtype.ext
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]
          rw [comm_lo, mul_div_cancel₀ _ hsq']
        rw [e]
        exact Subgroup.commutator_mem_commutator hd (ih _).2
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := M)
  have h1 := (key n 1).1
  rw [hn, Subgroup.mem_bot] at h1
  have := congrArg
    (fun x : M => ((x : (Matrix (Fin 2) (Fin 2) F)ˣ) : Matrix (Fin 2) (Fin 2) F) 0 1) h1
  simp [up, upHom, bmat] at this

/-- The diagonal `B → 𝔾_m × 𝔾_m` on points. -/
def diagHom (R : Type) [CommRing R] : bSub R →* R × R where
  toFun x := ((x.1 : Matrix (Fin 2) (Fin 2) R) 0 0, (x.1 : Matrix (Fin 2) (Fin 2) R) 1 1)
  map_one' := by simp
  map_mul' x y := by
    have hx : (x.1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := x.2
    have hy : (y.1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := y.2
    ext <;> simp [Matrix.mul_apply, hx, hy]

/-- `B(F)` is solvable. -/
theorem isSolvable_bSub : Group.IsSolvable (bSub F) := by
  let f : Multiplicative F →* bSub F := (upHom F).codRestrict (bSub F) fun _ => rfl
  refine Group.isSolvable_of_ker_le_range f (diagHom F).toHomUnits ?_
  intro x hx
  have h1 := congrArg (fun u : (F × F)ˣ => (u : F × F)) (MonoidHom.mem_ker.mp hx)
  simp only [MonoidHom.coe_toHomUnits, Units.val_one] at h1
  have ha : (x.1 : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 := congrArg Prod.fst h1
  have hd : (x.1 : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := congrArg Prod.snd h1
  have hc : (x.1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := x.2
  refine ⟨Multiplicative.ofAdd ((x.1 : Matrix (Fin 2) (Fin 2) F) 0 1), ?_⟩
  apply Subtype.ext
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [f, upHom, bmat, ha, hd, hc]

end NonSolvable

section Borel

open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints TensorProduct

/-- The Borel subgroup `B ⊆ GL₂` over `𝔽₂`. -/
def borel : ClosedSubgroup (GL2 (ZMod 2)) where
  group := bFun (ZMod 2)
  ι := ιB (ZMod 2)
  isClosedEmbedding := isClosedEmbedding_ιB (ZMod 2)

/-- The unipotent radical `U ⊆ B` over `𝔽₂`. -/
def unipotent : ClosedSubgroup (GL2 (ZMod 2)) where
  group := uFun (ZMod 2)
  ι := ιU (ZMod 2)
  isClosedEmbedding := isClosedEmbedding_ιU (ZMod 2)

/-- `B` is a Borel subgroup of `GL₂` over `𝔽₂`. -/
theorem isBorel_borel : borel.IsBorel := by
  refine ⟨isSmooth_of_corep (bCorep (ZMod 2)), isConnected_of_corep (bCorep (ZMod 2)),
    isSolvable_bSub, ?_⟩
  intro H hHs _ hHsol hle R
  let Kb := AlgebraicClosure (ZMod 2)
  let res := CommAlgCat.restrictScalarsAlgebraMap (ZMod 2) Kb
  let Rb : CommAlgCat Kb := CommAlgCat.of Kb Kb
  let φH : H.group.obj Rb →* (Matrix (Fin 2) (Fin 2) Kb)ˣ :=
    (glMatEquiv (ZMod 2) 2 (res.obj Rb)).toMonoidHom.comp (H.ι.app Rb).hom
  have hsol : Group.IsSolvable φH.range :=
    Group.isSolvable_of_surjective φH.rangeRestrict_surjective
  have hBM : bSub Kb ≤ φH.range := by
    intro x hx
    obtain ⟨y, hy⟩ := hle Rb ⟨⟨x, hx⟩, rfl⟩
    exact ⟨y, by
      change glMatEquiv (ZMod 2) 2 (res.obj Rb) ((H.ι.app Rb).hom y) = x
      rw [hy]
      exact glMatEquiv_ιB (ZMod 2) (res.obj Rb) ⟨x, hx⟩⟩
  have step1 : ∀ h : H.group.obj Rb,
      ((glMatEquiv (ZMod 2) 2 (res.obj Rb) ((H.ι.app Rb).hom h) :
        (Matrix (Fin 2) (Fin 2) (res.obj Rb))ˣ) : Matrix (Fin 2) (Fin 2) (res.obj Rb)) 1 0 = 0 :=
    fun h => upper_of_isSolvable (F := Kb) φH.range hBM (φH h) ⟨h, rfl⟩
  let Fh := H.group ⋙ forget GrpCat
  let c := Fh.corepresentableBy
  let X := Fh.coreprX
  let u : H.group.obj X := c.homEquiv (𝟙 X)
  have hnat : ∀ {Y : CommAlgCat Kb} (φ : X ⟶ Y),
      (H.ι.app Y).hom (c.homEquiv φ) = ((res ⋙ GL2 (ZMod 2)).map φ).hom ((H.ι.app X).hom u) := by
    intro Y φ
    have : c.homEquiv φ = Fh.map φ u := by
      rw [← c.homEquiv_comp, Category.id_comp]
    rw [this]
    exact NatTrans.naturality_apply (Functor.whiskerRight H.ι (forget GrpCat)) φ u
  let z : X := ((glMatEquiv (ZMod 2) 2 (res.obj X) ((H.ι.app X).hom u) :
    (Matrix (Fin 2) (Fin 2) (res.obj X))ˣ) : Matrix (Fin 2) (Fin 2) (res.obj X)) 1 0
  have hmat : ∀ {Y : CommAlgCat Kb} (φ : X ⟶ Y),
      ((glMatEquiv (ZMod 2) 2 (res.obj Y) ((H.ι.app Y).hom (c.homEquiv φ)) :
        (Matrix (Fin 2) (Fin 2) (res.obj Y))ˣ) : Matrix (Fin 2) (Fin 2) (res.obj Y)) 1 0 =
        φ.hom z := by
    intro Y φ
    rw [hnat]
    have := glMatEquiv_map (ZMod 2) 2 ((res.map φ).hom) ((H.ι.app X).hom u)
    exact congrArg (fun g : (Matrix (Fin 2) (Fin 2) (res.obj Y))ˣ =>
      (g : Matrix (Fin 2) (Fin 2) (res.obj Y)) 1 0) this
  have hft : Algebra.FiniteType Kb X := hHs.1
  have hred : IsReduced X := by
    have h2 : IsReduced (AlgebraicClosure Kb ⊗[Kb] X) :=
      (Algebra.isGeometricallyReduced_field_iff _ _).mp hHs.2
    exact isReduced_of_injective (Algebra.TensorProduct.includeRight (R := Kb)
      (A := AlgebraicClosure Kb) (B := X))
      (Algebra.TensorProduct.includeRight_injective (algebraMap Kb _).injective)
  have : IsJacobsonRing X := isJacobsonRing_of_finiteType (A := Kb)
  have hmax : ∀ Mx : Ideal X, Mx.IsMaximal → z ∈ Mx := by
    intro Mx hM
    let L := X ⧸ Mx
    let _ : Field L := Ideal.Quotient.field Mx
    have : Module.Finite Kb L := finite_of_finite_type_of_isJacobsonRing _ _
    have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Kb) (K := L)
    let eL := AlgEquiv.ofBijective (Algebra.ofId Kb L) hbij
    let ψ : X →ₐ[Kb] Kb := eL.symm.toAlgHom.comp (Ideal.Quotient.mkₐ _ Mx)
    have h0 := step1 (c.homEquiv (CommAlgCat.ofHom ψ : X ⟶ Rb))
    have h0' : ψ z = 0 := (hmat (Y := Rb) (CommAlgCat.ofHom ψ)).symm.trans h0
    have h4 : Ideal.Quotient.mkₐ Kb Mx z = 0 := by
      have := congrArg eL h0'
      rw [map_zero] at this
      exact (eL.apply_symm_apply _).symm.trans this
    exact (Ideal.Quotient.eq_zero_iff_mem (I := Mx)).mp h4
  have hrad : (⊥ : Ideal X).IsRadical := fun x ⟨k, hk⟩ =>
    Ideal.mem_bot.mpr (IsReduced.eq_zero x ⟨k, Ideal.mem_bot.mp hk⟩)
  have hz : z ∈ (⊥ : Ideal X).jacobson := Ideal.mem_sInf.mpr fun M ⟨_, hM⟩ => hmax M hM
  rw [IsJacobsonRing.out this hrad, Ideal.mem_bot] at hz
  rintro _ ⟨y, rfl⟩
  have hy : y = c.homEquiv (c.homEquiv.symm y) := (Equiv.apply_symm_apply _ _).symm
  have h10 : ((glMatEquiv (ZMod 2) 2 (res.obj R) ((H.ι.app R).hom y) :
      (Matrix (Fin 2) (Fin 2) (res.obj R))ˣ) : Matrix (Fin 2) (Fin 2) (res.obj R)) 1 0 = 0 := by
    rw [hy, hmat, hz]
    exact map_zero _
  exact ⟨⟨glMatEquiv (ZMod 2) 2 (res.obj R) ((H.ι.app R).hom y), h10⟩,
    (glMatEquiv (ZMod 2) 2 (res.obj R)).symm_apply_apply _⟩

/-- The identity representation `GL₂ → GL_{𝔽₂²}` is faithful. -/
theorem isFaithful_id :
    Representation.IsFaithful
      (𝟙 (GL2 (ZMod 2)) : Representation (GL2 (ZMod 2)) (Fin 2 → ZMod 2)) := by
  refine isClosedEmbedding_of_corep (glCorep (ZMod 2) 2) (glCorep (ZMod 2) 2) _ ?_
  intro y
  refine ⟨y, ?_⟩
  simp

/-- In an algebra over `𝔽̄₂`, a unipotent element has `2`-power order. -/
theorem exists_pow_eq_one_of_isNilpotent {E : Type} [Ring E]
    [Algebra (AlgebraicClosure (ZMod 2)) E] {x : E} (hx : IsNilpotent (x - 1)) :
    ∃ m : ℕ, x ^ (2 ^ m) = 1 := by
  obtain ⟨N, hN⟩ := hx
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : CharP (AlgebraicClosure (ZMod 2)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) _).injective 2
  have : CharP E 2 :=
    charP_of_injective_algebraMap (algebraMap (AlgebraicClosure (ZMod 2)) E).injective 2
  refine ⟨N, ?_⟩
  have hle : N ≤ 2 ^ N := (Nat.lt_two_pow_self).le
  have h0 : (x - 1) ^ (2 ^ N) = 0 := pow_eq_zero_of_le hle hN
  rw [sub_pow_char_pow_of_commute 2 N (Commute.one_right x), one_pow, sub_eq_zero] at h0
  exact h0

end Borel

section Smooth

variable (K : Type) [Field K]

/-- The polynomial ring `K[x₀₀, x₀₁, x₁₀, x₁₁]` in the entries. -/
abbrev entPoly : Type := MvPolynomial (Fin 2 × Fin 2) K

/-- The determinant `x₀₀ x₁₁ - x₀₁ x₁₀`. -/
def detPoly : entPoly K :=
  Matrix.det (Matrix.of fun i j => (MvPolynomial.X (i, j) : entPoly K))

/-- The coordinate ring `K[x_{ij}][det⁻¹]` of `GL₂`. -/
abbrev locRing : Type := Localization.Away (detPoly K)

/-- The generic matrix over `K[x_{ij}][det⁻¹]`. -/
def locMat : Matrix (Fin 2) (Fin 2) (locRing K) :=
  Matrix.of fun i j => algebraMap (entPoly K) (locRing K) (MvPolynomial.X (i, j))

/-- An algebra map sends `det` to the determinant of the images. -/
theorem det_map_aeval {Y : Type} [CommRing Y] [Algebra K Y] (f : entPoly K →ₐ[K] Y) :
    f (detPoly K) = (Matrix.of fun i j => f (MvPolynomial.X (i, j))).det := by
  rw [detPoly, AlgHom.map_det]
  rfl

/-- The determinant of the generic matrix. -/
theorem locMat_det : (locMat K).det = algebraMap (entPoly K) (locRing K) (detPoly K) := by
  simp only [detPoly, RingHom.map_det]
  rfl

/-- The generic matrix is invertible. -/
theorem isUnit_det_locMat : IsUnit (locMat K).det := by
  rw [locMat_det]
  exact IsLocalization.Away.algebraMap_isUnit (detPoly K)

/-- Its image under an algebra map is invertible. -/
theorem isUnit_det_map {Y : Type} [CommRing Y] [Algebra K Y] (f : locRing K →ₐ[K] Y) :
    IsUnit (f.toRingHom.mapMatrix (locMat K)).det := by
  rw [← RingHom.map_det]
  exact (isUnit_det_locMat K).map _

/-- `Hom_K(K[x_{ij}][det⁻¹], Y) ≃ GL₂(Y)`. -/
def locPoints (Y : Type) [CommRing Y] [Algebra K Y] :
    (locRing K →ₐ[K] Y) ≃ (Matrix (Fin 2) (Fin 2) Y)ˣ where
  toFun f := ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_map K f)).unit
  invFun g := IsLocalization.Away.liftAlgHom (detPoly K)
    (f := MvPolynomial.aeval fun ij => (g : Matrix (Fin 2) (Fin 2) Y) ij.1 ij.2) (by
      rw [det_map_aeval]
      convert (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
      ext i j
      simp)
  left_inv f := by
    apply IsLocalization.algHom_ext (Submonoid.powers (detPoly K))
    apply MvPolynomial.algHom_ext
    intro ij
    change IsLocalization.lift _ (algebraMap _ _ _) = _
    rw [IsLocalization.lift_eq]
    simp [locMat]
    rfl
  right_inv g := by
    apply Units.ext
    ext i j
    change IsLocalization.lift _ (algebraMap (entPoly K) (locRing K) (MvPolynomial.X (i, j))) = _
    rw [IsLocalization.lift_eq]
    simp

/-- `det ≠ 0` (it is `1` at the identity). -/
theorem detPoly_ne_zero : detPoly K ≠ 0 := fun h => by
  have h1 := congrArg (MvPolynomial.aeval (R := K) fun ij : Fin 2 × Fin 2 =>
    (1 : Matrix (Fin 2) (Fin 2) K) ij.1 ij.2) h
  rw [det_map_aeval, map_zero] at h1
  simp [Matrix.det_fin_two] at h1

/-- `K[x_{ij}][det⁻¹]` is a domain. -/
instance : IsDomain (locRing K) :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (detPoly_ne_zero K))

/-- `K[x_{ij}][det⁻¹]` is of finite type. -/
instance : Algebra.FiniteType K (locRing K) :=
  Algebra.FiniteType.trans (S := entPoly K) inferInstance
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (detPoly K)) (locRing K))

/-- `K̄ ⊗ K[x_{ij}] → K̄ ⊗ K[x_{ij}][det⁻¹]`. -/
abbrev locBaseMap : AlgebraicClosure K ⊗[K] entPoly K →ₐ[AlgebraicClosure K]
    AlgebraicClosure K ⊗[K] locRing K :=
  Algebra.TensorProduct.map (AlgHom.id _ _) (IsScalarTower.toAlgHom K (entPoly K) (locRing K))

/-- `K̄ ⊗ K[x_{ij}][det⁻¹]` is reduced. -/
theorem isReduced_baseChange_locRing : IsReduced (AlgebraicClosure K ⊗[K] locRing K) := by
  let _ : Algebra (AlgebraicClosure K ⊗[K] entPoly K) (AlgebraicClosure K ⊗[K] locRing K) :=
    (locBaseMap K).toRingHom.toAlgebra
  have : IsScalarTower (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] entPoly K)
      (AlgebraicClosure K ⊗[K] locRing K) :=
    IsScalarTower.of_algebraMap_eq fun x => ((locBaseMap K).commutes x).symm
  have := IsLocalization.tensorProduct_tensorProduct_right K (AlgebraicClosure K)
    (Submonoid.powers (detPoly K)) (locRing K)
    (RingHom.ext fun x => Algebra.TensorProduct.map_tmul _ _ _ _)
  have : IsReduced (AlgebraicClosure K ⊗[K] entPoly K) :=
    isReduced_of_injective (MvPolynomial.algebraTensorAlgEquiv K (AlgebraicClosure K))
      (MvPolynomial.algebraTensorAlgEquiv K (AlgebraicClosure K)).injective
  exact isReduced_localizationPreserves
    ((Submonoid.powers (detPoly K)).map (Algebra.TensorProduct.includeRight (R := K)
      (A := AlgebraicClosure K))) (AlgebraicClosure K ⊗[K] locRing K) ‹_›

/-- `GL₂` is corepresented by `K[x_{ij}][det⁻¹]`. -/
def locCorep : (GL2 K ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K (locRing K)) where
  homEquiv {Y} :=
    { toFun := fun f => (glMatEquiv K 2 Y).symm (locPoints K Y f.hom)
      invFun := fun g => CommAlgCat.ofHom ((locPoints K Y).symm (glMatEquiv K 2 Y g))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        simp
      right_inv := fun g => by
        change (glMatEquiv K 2 Y).symm ((locPoints K Y) ((locPoints K Y).symm
          (glMatEquiv K 2 Y g))) = g
        rw [Equiv.apply_symm_apply]
        exact (glMatEquiv K 2 Y).symm_apply_apply (g : (Module.End Y (Y ⊗[K] (Fin 2 → K)))ˣ) }
  homEquiv_comp {Y Y'} f g := by
    apply (glMatEquiv K 2 Y').injective
    change glMatEquiv K 2 Y' ((glMatEquiv K 2 Y').symm _) =
      glMatEquiv K 2 Y' (Units.map (Module.End.baseChangeAlgHom f.hom)
        ((glMatEquiv K 2 Y).symm _))
    rw [glMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    apply Units.ext
    ext i j
    rfl

/-- `GL₂` is smooth: `K[x_{ij}][det⁻¹]` is of finite type and geometrically reduced. -/
theorem isSmooth_GL2 : IsSmooth (GL2 K) := by
  let e' := CommAlgCat.algEquivOfIso (locCorep K).isoCoreprX
  refine ⟨Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType K (locRing K))) e', ?_⟩
  have : Algebra.IsGeometricallyReduced K (locRing K) :=
    (Algebra.isGeometricallyReduced_field_iff _ _).mpr (isReduced_baseChange_locRing K)
  exact Algebra.IsGeometricallyReduced.of_injective e'.symm.toAlgHom e'.symm.injective

/-- `GL₂` is connected: `K[x_{ij}][det⁻¹]` is a domain. -/
theorem isConnected_GL2 : IsConnected (GL2 K) := by
  let e' := PrimeSpectrum.homeomorphOfRingEquiv
    (CommAlgCat.algEquivOfIso (locCorep K).isoCoreprX).toRingEquiv
  exact e'.connectedSpace_iff.mp inferInstance

end Smooth

section Reductive

local notation "F̄" => AlgebraicClosure (ZMod 2)

/-- `2 = 0` in `𝔽̄₂`. -/
theorem two_eq_zero_closure : (2 : F̄) = 0 := by
  have : CharP F̄ 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) _).injective 2
  exact CharTwo.two_eq_zero

/-- A normal subgroup of `GL₂(𝔽̄₂)` of matrices of trace `0` and determinant `1` is
trivial (a non-identity one gives, conjugated by `diag(s, s⁻¹)`, `u(1)`, `l(1)`, a product of
non-zero trace). -/
theorem eq_one_of_normal (S : Subgroup (Matrix (Fin 2) (Fin 2) F̄)ˣ) (hn : S.Normal)
    (ht : ∀ M ∈ S, (M : Matrix (Fin 2) (Fin 2) F̄).trace = 0 ∧
      (M : Matrix (Fin 2) (Fin 2) F̄).det = 1) (M : (Matrix (Fin 2) (Fin 2) F̄)ˣ)
    (hM : M ∈ S) : M = 1 := by
  classical
  have h2 := two_eq_zero_closure
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset F̄)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  have hs4 : s ^ 4 + 1 ≠ 0 := by
    have : s ^ 4 + 1 = (s + 1) ^ 4 := by linear_combination (-(2 * s ^ 3) - 3 * s ^ 2 - 2 * s) * h2
    rw [this]
    refine pow_ne_zero _ fun h => hs.2 ?_
    linear_combination h - h2
  have hbc : ∀ N ∈ S,
      (N : Matrix (Fin 2) (Fin 2) F̄) 0 1 * (N : Matrix (Fin 2) (Fin 2) F̄) 1 0 = 0 := by
    intro N hN
    have hP := (ht _ (S.mul_mem hN (hn.conj_mem N hN (dg s hs.1)))).1
    have hN1 := (ht N hN).1
    simp only [Units.val_mul, dg, bmat] at hP
    rw [Matrix.eta_fin_two (N : Matrix (Fin 2) (Fin 2) F̄)] at hP hN1
    simp [Matrix.mul_fin_two, Matrix.trace_fin_two] at hP hN1
    have hs0 := hs.1
    have : (N : Matrix (Fin 2) (Fin 2) F̄) 0 1 * (N : Matrix (Fin 2) (Fin 2) F̄) 1 0 *
        (s ^ 4 + 1) = 0 := by
      field_simp at hP
      linear_combination hP - s ^ 2 * ((N : Matrix (Fin 2) (Fin 2) F̄) 0 0 +
        (N : Matrix (Fin 2) (Fin 2) F̄) 1 1) * hN1 + (N : Matrix (Fin 2) (Fin 2) F̄) 0 0 *
        (N : Matrix (Fin 2) (Fin 2) F̄) 1 1 * s ^ 2 * h2
    exact (mul_eq_zero.mp this).resolve_right hs4
  have hE2 := hbc M hM
  have hL := hbc _ (hn.conj_mem M hM (lo 1))
  have hU := hbc _ (hn.conj_mem M hM (up 1))
  obtain ⟨hN1, hdet⟩ := ht M hM
  simp only [Units.val_mul] at hL hU
  rw [Matrix.eta_fin_two (M : Matrix (Fin 2) (Fin 2) F̄)] at hL hU hN1 hdet
  simp [lo, up, upHom, bmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
    Matrix.det_fin_two, -mul_eq_zero] at hL hU hN1 hdet
  set a := (M : Matrix (Fin 2) (Fin 2) F̄) 0 0
  set b := (M : Matrix (Fin 2) (Fin 2) F̄) 0 1
  set c := (M : Matrix (Fin 2) (Fin 2) F̄) 1 0
  set d := (M : Matrix (Fin 2) (Fin 2) F̄) 1 1
  have hb : b = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (by
    linear_combination (-1) * hL + hE2 + a * b * h2 - b * hN1)
  have hc : c = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (by
    linear_combination (-1) * hU + hE2 + c * hN1 - a * c * h2)
  have ha : a = 1 := by
    have : (a - 1) ^ 2 = 0 := by linear_combination a * hN1 - hdet - a * h2 - c * hb
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  have hd : d = 1 := by linear_combination hN1 - ha - h2
  apply Units.ext
  rw [Matrix.eta_fin_two (M : Matrix (Fin 2) (Fin 2) F̄)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha, hb, hc, hd] at *

/-- Helper (Nullstellensatz): for a smooth `H → GL₂` over `𝔽₂`, an entry that is constant on the
`𝔽̄₂`-points is constant on all points. -/
theorem entry_eq_of_points {H : CommAlgCat.{0} (ZMod 2) ⥤ GrpCat.{0}}
    [(H ⋙ forget GrpCat).IsCorepresentable] (hs : IsSmooth H) (ι : H ⟶ GL2 (ZMod 2))
    (i j : Fin 2) (e : ZMod 2)
    (h : ∀ x : H.obj (.of (ZMod 2) F̄), ((glMatEquiv (ZMod 2) 2 F̄ ((ι.app _).hom x) :
      (Matrix (Fin 2) (Fin 2) F̄)ˣ) : Matrix (Fin 2) (Fin 2) F̄) i j = algebraMap (ZMod 2) F̄ e)
    (R : CommAlgCat.{0} (ZMod 2)) (y : H.obj R) :
    ((glMatEquiv (ZMod 2) 2 R ((ι.app R).hom y) : (Matrix (Fin 2) (Fin 2) R)ˣ) :
      Matrix (Fin 2) (Fin 2) R) i j = algebraMap (ZMod 2) R e := by
  let Fh := H ⋙ forget GrpCat
  let cH := Fh.corepresentableBy
  let X := Fh.coreprX
  let u : H.obj X := cH.homEquiv (𝟙 X)
  have hnat : ∀ {Y : CommAlgCat.{0} (ZMod 2)} (φ : X ⟶ Y),
      (ι.app Y).hom (cH.homEquiv φ) = ((GL2 (ZMod 2)).map φ).hom ((ι.app X).hom u) := by
    intro Y φ
    have : cH.homEquiv φ = Fh.map φ u := by
      rw [← cH.homEquiv_comp, Category.id_comp]
    rw [this]
    exact NatTrans.naturality_apply (Functor.whiskerRight ι (forget GrpCat)) φ u
  let a : X := ((glMatEquiv (ZMod 2) 2 X ((ι.app X).hom u) : (Matrix (Fin 2) (Fin 2) X)ˣ) :
    Matrix (Fin 2) (Fin 2) X) i j
  have hmat : ∀ {Y : CommAlgCat.{0} (ZMod 2)} (φ : X ⟶ Y),
      ((glMatEquiv (ZMod 2) 2 Y ((ι.app Y).hom (cH.homEquiv φ)) :
        (Matrix (Fin 2) (Fin 2) Y)ˣ) : Matrix (Fin 2) (Fin 2) Y) i j = φ.hom a := by
    intro Y φ
    rw [hnat]
    have := glMatEquiv_map (ZMod 2) 2 φ.hom ((ι.app X).hom u)
    exact congrArg (fun g : (Matrix (Fin 2) (Fin 2) Y)ˣ =>
      (g : Matrix (Fin 2) (Fin 2) Y) i j) this
  have hft : Algebra.FiniteType (ZMod 2) X := hs.1
  have hred : IsReduced (F̄ ⊗[ZMod 2] X) :=
    (Algebra.isGeometricallyReduced_field_iff _ _).mp hs.2
  have ha : a - algebraMap (ZMod 2) X e = 0 := by
    let B := F̄ ⊗[ZMod 2] X
    have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := F̄)
    let z : B := Algebra.TensorProduct.includeRight (a - algebraMap (ZMod 2) X e)
    have hmax : ∀ M : Ideal B, M.IsMaximal → z ∈ M := by
      intro M hM
      let L := B ⧸ M
      let _ : Field L := Ideal.Quotient.field M
      have : Module.Finite F̄ L := finite_of_finite_type_of_isJacobsonRing _ _
      have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := F̄) (K := L)
      let eL := AlgEquiv.ofBijective (Algebra.ofId F̄ L) hbij
      let ψ : B →ₐ[F̄] F̄ := eL.symm.toAlgHom.comp (Ideal.Quotient.mkₐ _ M)
      let φ : X ⟶ CommAlgCat.of (ZMod 2) F̄ :=
        CommAlgCat.ofHom ((ψ.restrictScalars (ZMod 2)).comp Algebra.TensorProduct.includeRight)
      have h1 : φ.hom a = algebraMap (ZMod 2) F̄ e := (hmat φ).symm.trans (h _)
      have h3 : ψ z = 0 := by
        change φ.hom (a - algebraMap (ZMod 2) X e) = 0
        rw [map_sub, AlgHom.commutes, h1, sub_self]
      have h4 : Ideal.Quotient.mkₐ F̄ M z = 0 := by
        have := congrArg eL h3
        rw [map_zero] at this
        exact (eL.apply_symm_apply _).symm.trans this
      exact (Ideal.Quotient.eq_zero_iff_mem (I := M)).mp h4
    have hrad : (⊥ : Ideal B).IsRadical := by
      intro x hx
      obtain ⟨k, hk⟩ := hx
      exact Ideal.mem_bot.mpr (IsReduced.eq_zero x ⟨k, Ideal.mem_bot.mp hk⟩)
    have hz : z ∈ (⊥ : Ideal B).jacobson := Ideal.mem_sInf.mpr fun M hM => hmax M hM.2
    rw [IsJacobsonRing.out this hrad, Ideal.mem_bot] at hz
    have hinj := Algebra.TensorProduct.includeRight_injective (R := ZMod 2)
      (A := F̄) (B := X) (algebraMap (ZMod 2) _).injective
    exact hinj (hz.trans (map_zero _).symm)
  have hy : y = cH.homEquiv (cH.homEquiv.symm y) := (Equiv.apply_symm_apply _ _).symm
  rw [hy, hmat, sub_eq_zero.mp ha, AlgHom.commutes]

/-- In characteristic `2`, `x^(2^m) = 1` forces `x = 1` in `𝔽̄₂`. -/
theorem eq_one_of_pow_two_pow {x : F̄} {m : ℕ} (hx : x ^ 2 ^ m = 1) : x = 1 := by
  have : CharP F̄ 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) _).injective 2
  have h : (x - 1) ^ (2 ^ m) = 0 := by rw [sub_pow_char_pow, one_pow, hx, sub_self]
  exact sub_eq_zero.mp ((pow_eq_zero_iff (pow_ne_zero m two_ne_zero)).mp h)

/-- A matrix of `2`-power order in `GL₂(𝔽̄₂)` has trace `0` and determinant `1`. -/
theorem trace_det_of_pow {M : (Matrix (Fin 2) (Fin 2) F̄)ˣ} {m : ℕ} (hM : M ^ 2 ^ m = 1) :
    (M : Matrix (Fin 2) (Fin 2) F̄).trace = 0 ∧ (M : Matrix (Fin 2) (Fin 2) F̄).det = 1 := by
  have : CharP F̄ 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) _).injective 2
  have hv : (M : Matrix (Fin 2) (Fin 2) F̄) ^ 2 ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, hM, Units.val_one]
  refine ⟨?_, eq_one_of_pow_two_pow (by rw [← Matrix.det_pow, hv, Matrix.det_one])⟩
  have hn : IsNilpotent ((M : Matrix (Fin 2) (Fin 2) F̄) - 1) :=
    ⟨2 ^ m, by rw [sub_pow_char_pow_of_commute 2 m (Commute.one_right _), one_pow, hv, sub_self]⟩
  have ht := (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, sub_eq_zero] at ht
  rw [ht]
  exact_mod_cast two_eq_zero_closure

/-- `GL₂` is linear: the identity representation on `𝔽₂²` is faithful. -/
theorem isLinear_GL2 : IsLinear (GL2 (ZMod 2)) :=
  ⟨Fin 2 → ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    𝟙 _, isFaithful_id⟩

end Reductive

section Torus

variable (K : Type) [Field K]

/-- `(t₀, t₁) ↦ diag(t₀, t₁)`. -/
def diagT (R : Type) [CommRing R] : (Fin 2 → Rˣ) →* (Matrix (Fin 2) (Fin 2) R)ˣ where
  toFun t := bmat (t 0) (t 1) 0
  map_one' := Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [bmat])
  map_mul' x y := Units.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bmat, Matrix.mul_apply])

/-- The diagonal torus `𝔾_m² → GL₂`. -/
def ιT : splitTorus K 2 ⟶ GL2 K where
  app R := GrpCat.ofHom ((glMatEquiv K 2 R).symm.toMonoidHom.comp (diagT R))
  naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun x =>
    (glMatEquiv K 2 S).injective (by
      change glMatEquiv K 2 S ((glMatEquiv K 2 S).symm _) =
        glMatEquiv K 2 S (Units.map (Module.End.baseChangeAlgHom φ.hom)
          ((glMatEquiv K 2 R).symm _))
      rw [glMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagT, bmat] <;> rfl))

/-- The matrix of `ιT` is diagonal. -/
theorem glMatEquiv_ιT (R : CommAlgCat.{0} K) (x : (splitTorus K 2).obj R) :
    glMatEquiv K 2 R (((ιT K).app R).hom x) = diagT R x :=
  MulEquiv.apply_symm_apply _ _

/-- The diagonal torus is a closed subgroup of `GL₂`. -/
theorem isClosedEmbedding_ιT : IsClosedEmbedding (ιT K) := by
  refine isClosedEmbedding_of_corep (splitTorusCorepresentableBy K 2) (glCorep K 2) _ ?_
  set A := MonoidAlgebra K (Multiplicative (Fin 2 → ℤ))
  set c' := (glCorep K 2).homEquiv.symm (((ιT K).app _).hom
    ((splitTorusCorepresentableBy K 2).homEquiv (𝟙 _)))
  let u : Fin 2 → Aˣ := (splitTorusCorepresentableBy K 2).homEquiv (𝟙 _)
  let M := diagT A u
  have hx : glMatEquiv K 2 _ (((ιT K).app _).hom
      ((splitTorusCorepresentableBy K 2).homEquiv (𝟙 _))) = M := glMatEquiv_ιT K _ _
  have hc : ∀ b i j, c'.hom (Ideal.Quotient.mk _ (MvPolynomial.X (b, i, j))) =
      if b then ((M⁻¹ : (Matrix (Fin 2) (Fin 2) A)ˣ) : Matrix _ _ _) i j
      else (M : Matrix (Fin 2) (Fin 2) A) i j := fun b i j => by
    rw [glCorep_symm_apply K 2 _ _ b i j]
    erw [hx]
  have hu : ∀ i, ((u i : Aˣ) : A) ∈ c'.hom.range ∧ (((u i)⁻¹ : Aˣ) : A) ∈ c'.hom.range := by
    intro i
    fin_cases i
    · exact ⟨⟨_, (hc false 0 0).trans rfl⟩, ⟨_, (hc true 0 0).trans rfl⟩⟩
    · exact ⟨⟨_, (hc false 1 1).trans rfl⟩, ⟨_, (hc true 1 1).trans rfl⟩⟩
  have hz : ∀ (w : Aˣ), (w : A) ∈ c'.hom.range → ((w⁻¹ : Aˣ) : A) ∈ c'.hom.range →
      ∀ n : ℤ, ((w ^ n : Aˣ) : A) ∈ c'.hom.range := by
    intro w h1 h2 n
    cases n with
    | ofNat k => rw [Int.ofNat_eq_coe, zpow_natCast, Units.val_pow_eq_pow_val]; exact pow_mem h1 k
    | negSucc k => rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]; exact pow_mem h2 _
  have hS : ∀ m, MonoidAlgebra.of K _ m ∈ c'.hom.range := by
    intro m
    have hm : m = (Multiplicative.ofAdd (Pi.single 0 1)) ^ (m.toAdd 0) *
        (Multiplicative.ofAdd (Pi.single 1 1)) ^ (m.toAdd 1) := by
      apply Multiplicative.toAdd.injective
      ext i
      fin_cases i <;> simp
    have hv : MonoidAlgebra.of K _ m = (((u 0) ^ (m.toAdd 0) * (u 1) ^ (m.toAdd 1) : Aˣ) : A) := by
      have h1 : ∀ x, MonoidAlgebra.of K (Multiplicative (Fin 2 → ℤ)) x =
          (((MonoidAlgebra.of K (Multiplicative (Fin 2 → ℤ))).toHomUnits x : Aˣ) : A) :=
        fun _ => rfl
      rw [h1]
      conv_lhs => rw [hm]
      rw [map_mul, map_zpow, map_zpow]
      rfl
    rw [hv, Units.val_mul]
    exact mul_mem (hz _ (hu 0).1 (hu 0).2 _) (hz _ (hu 1).1 (hu 1).2 _)
  intro y
  have hy : y ∈ c'.hom.range := by
    induction y using MonoidAlgebra.induction_on with
    | of m => exact hS m
    | add x y hx hy => exact add_mem hx hy
    | smul r x hx => exact Subalgebra.smul_mem _ hx r
  exact (AlgHom.mem_range _).mp hy

end Torus

section Datum

local notation "F̄" => AlgebraicClosure (ZMod 2)
local notation "L̃" => SeparableClosure (AlgebraicClosure (ZMod 2))

variable (K : Type) [Field K]

/-- `U → B`, `x ↦ [[1, x], [0, 1]]`. -/
def ιUB : uFun K ⟶ bFun K where
  app R := GrpCat.ofHom ((upHom R).codRestrict (bSub R) fun _ => rfl)
  naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun x => Subtype.ext (Units.ext (by
    ext i j
    change ((upHom S (Multiplicative.ofAdd (φ.hom (Multiplicative.toAdd x))) :
      (Matrix (Fin 2) (Fin 2) S)ˣ) : Matrix (Fin 2) (Fin 2) S) i j =
        φ.hom (((upHom R x : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) i j)
    fin_cases i <;> fin_cases j <;> simp [upHom, bmat])))

/-- The matrix of `ιUB` is `[[1, x], [0, 1]]`. -/
theorem ιUB_val (R : CommAlgCat.{0} K) (x : (uFun K).obj R) :
    (((ιUB K).app R).hom x).1 = upHom R x :=
  rfl

/-- A point of `B` lies in `U` iff its diagonal is `1`. -/
theorem mem_range_ιUB {R : CommAlgCat.{0} K} (z : bSub R) :
    z ∈ ((ιUB K).app R).hom.range ↔ diagHom R z = 1 := by
  have hz : (z.1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := z.2
  constructor
  · rintro ⟨x, rfl⟩
    ext <;> simp [diagHom, ιUB_val, upHom, bmat]
  · intro h
    have ha : (z.1 : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := congrArg Prod.fst h
    have hd : (z.1 : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := congrArg Prod.snd h
    refine ⟨Multiplicative.ofAdd ((z.1 : Matrix (Fin 2) (Fin 2) R) 0 1), ?_⟩
    apply Subtype.ext
    apply Units.ext
    show ((upHom R (Multiplicative.ofAdd ((z.1 : Matrix (Fin 2) (Fin 2) R) 0 1)) :
      (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) = z.1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upHom, bmat, ha, hd, hz]

/-- `U → B` is a closed embedding. -/
theorem isClosedEmbedding_ιUB : IsClosedEmbedding (ιUB K) := by
  refine isClosedEmbedding_of_corep (uCorep K) (bCorep K) _ ?_
  set c' := (bCorep K).homEquiv.symm (((ιUB K).app _).hom ((uCorep K).homEquiv (𝟙 _)))
  have h1 : MonoidAlgebra.of K (Multiplicative ℕ) (Multiplicative.ofAdd 1) ∈ c'.hom.range :=
    ⟨MonoidAlgebra.of K BM (1, 1, Multiplicative.ofAdd 1), by
      show (MonoidAlgebra.lift K (uRing K) BM _) (MonoidAlgebra.of K BM _) = _
      rw [MonoidAlgebra.lift_of]
      simp [bChar, ιUB_val, upHom, bmat, uCorep]
      rfl⟩
  have hS : ∀ m, MonoidAlgebra.of K (Multiplicative ℕ) m ∈ c'.hom.range := fun m => by
    have : m = Multiplicative.ofAdd 1 ^ Multiplicative.toAdd m := by simp [← ofAdd_nsmul]
    rw [this, map_pow]
    exact pow_mem h1 _
  intro y
  have hy : y ∈ c'.hom.range := by
    induction y using MonoidAlgebra.induction_on with
    | of m => exact hS m
    | add x y hx hy => exact add_mem hx hy
    | smul r x hx => exact Subalgebra.smul_mem _ hx r
  exact (AlgHom.mem_range _).mp hy

/-- `[[a, b], [0, d]]` is upper triangular. -/
theorem bmat_mem {R : Type} [CommRing R] (a d : Rˣ) (b : R) : bmat a d b ∈ bSub R := by
  show ((bmat a d b : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0
  simp [bmat]

/-- `U(R)` is the kernel of the diagonal `B(R) → R × R`, so it is normal in `B(R)`. -/
theorem normal_range_ιUB (R : CommAlgCat.{0} K) : ((ιUB K).app R).hom.range.Normal := by
  have h : ((ιUB K).app R).hom.range = (diagHom R).ker := by
    ext z
    exact (mem_range_ιUB K z).trans MonoidHom.mem_ker.symm
  rw [h]
  exact (diagHom R).normal_ker

/-- The diagonal torus `A = 𝔾_m² ⊆ GL₂` over `𝔽₂`. -/
def torus : ClosedSubgroup (GL2 (ZMod 2)) where
  group := splitTorus (ZMod 2) 2
  ι := ιT (ZMod 2)
  isClosedEmbedding := isClosedEmbedding_ιT (ZMod 2)

/-- The upper unitriangular `N ≅ 𝔾_a`, a smooth connected normal subgroup of `B`. -/
def unipotentRadical : SmoothConnectedNormalSubgroup borel.group where
  group := uFun (ZMod 2)
  ι := ιUB (ZMod 2)
  isClosedEmbedding := isClosedEmbedding_ιUB (ZMod 2)
  isSmooth := isSmooth_of_corep (uCorep (ZMod 2))
  isConnected := isConnected_of_corep (uCorep (ZMod 2))
  normal R := normal_range_ιUB (ZMod 2) R

/-- An upper unitriangular point of `GL₂` has `(g - 1)² = 0`. -/
theorem isNilpotent_sub_one_of_upper (R : CommAlgCat.{0} (ZMod 2)) (g : (GL2 (ZMod 2)).obj R)
    (h00 : ((glMatEquiv (ZMod 2) 2 R g : (Matrix (Fin 2) (Fin 2) R)ˣ) :
      Matrix (Fin 2) (Fin 2) R) 0 0 = 1)
    (h11 : ((glMatEquiv (ZMod 2) 2 R g : (Matrix (Fin 2) (Fin 2) R)ˣ) :
      Matrix (Fin 2) (Fin 2) R) 1 1 = 1)
    (h10 : ((glMatEquiv (ZMod 2) 2 R g : (Matrix (Fin 2) (Fin 2) R)ˣ) :
      Matrix (Fin 2) (Fin 2) R) 1 0 = 0) :
    IsNilpotent (Units.val (α := Module.End R (R ⊗[ZMod 2] (Fin 2 → ZMod 2))) g - 1) := by
  refine ⟨2, ?_⟩
  let e : Module.End R (R ⊗[ZMod 2] (Fin 2 → ZMod 2)) ≃+* Matrix (Fin 2) (Fin 2) R :=
    ((stdEquiv (ZMod 2) 2 R).conjRingEquiv).trans
      (LinearMap.toMatrixAlgEquiv' (R := R) (n := Fin 2)).toRingEquiv
  let gu : (Module.End R (R ⊗[ZMod 2] (Fin 2 → ZMod 2)))ˣ := g
  have hg : e (gu : Module.End R (R ⊗[ZMod 2] (Fin 2 → ZMod 2))) =
      ((glMatEquiv (ZMod 2) 2 R g : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) := rfl
  apply e.injective
  change e (((gu : Module.End R (R ⊗[ZMod 2] (Fin 2 → ZMod 2))) - 1) ^ 2) = e 0
  rw [map_pow, map_zero]
  erw [map_sub e, map_one e, hg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two, h00, h11, h10]

/-- `B = A ⋉ N` on points: `A(R) ≤ B(R)`, and `A(R)`, `N(R)` are complements in `B(R)`
(`[[a, b], [0, d]] = diag(a, d) · [[1, a⁻¹ b], [0, 1]]`). -/
theorem decomposition_borel (R : CommAlgCat.{0} (ZMod 2)) :
    (torus.ι.app R).hom.range ≤ (borel.ι.app R).hom.range ∧
      ((torus.ι.app R).hom.range.comap (borel.ι.app R).hom).IsComplement'
        (unipotentRadical.ι.app R).hom.range := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨⟨diagT R t, bmat_mem _ _ _⟩, rfl⟩
  have hA : ∀ z : bSub R, z ∈ (torus.ι.app R).hom.range.comap (borel.ι.app R).hom ↔
      (z.1 : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by
    intro z
    have hz : (z.1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := z.2
    constructor
    · rintro ⟨t, ht⟩
      have h := congrArg (glMatEquiv (ZMod 2) 2 R) ht
      erw [glMatEquiv_ιT, glMatEquiv_ιB] at h
      rw [← h]
      simp [diagT, bmat]
    · intro h01
      obtain ⟨ha, hd⟩ := isUnit_diag z.1 hz
      refine ⟨![ha.unit, hd.unit], (glMatEquiv (ZMod 2) 2 R).injective ?_⟩
      erw [glMatEquiv_ιT, glMatEquiv_ιB]
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagT, bmat, h01, hz]
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [Subgroup.disjoint_def]
    intro z hzA hzN
    have h01 := (hA z).mp hzA
    have hd := (mem_range_ιUB (ZMod 2) z).mp hzN
    have hz : (z.1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := z.2
    have ha0 : (z.1 : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := congrArg Prod.fst hd
    have hd1 : (z.1 : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := congrArg Prod.snd hd
    refine Subtype.ext (Units.ext ?_)
    show (z.1 : Matrix (Fin 2) (Fin 2) R) = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha0, hd1, h01, hz]
  · ext z
    simp only [Set.mem_univ, iff_true]
    have hz : (z.1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := z.2
    obtain ⟨ha, hd⟩ := isUnit_diag z.1 hz
    let t : bSub R := ⟨bmat ha.unit hd.unit 0, bmat_mem _ _ _⟩
    let n : bSub R := ⟨bmat 1 1 (((ha.unit⁻¹ : Rˣ) : R) * (z.1 : Matrix (Fin 2) (Fin 2) R) 0 1),
      bmat_mem _ _ _⟩
    refine ⟨t, (hA t).mpr (by simp [t, bmat]), n,
      (mem_range_ιUB (ZMod 2) n).mpr (by ext <;> simp [n, diagHom, bmat]), ?_⟩
    refine Subtype.ext (Units.ext ?_)
    show ((bmat ha.unit hd.unit 0 : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) *
      ((bmat 1 1 (((ha.unit⁻¹ : Rˣ) : R) * (z.1 : Matrix (Fin 2) (Fin 2) R) 0 1) :
        (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) = z.1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bmat, Matrix.mul_apply, hz, ← mul_assoc]

/-- The points of a torus `T'` over `𝔽̄₂` commute: `T'(R)` injects into `T'(L ⊗ R)`,
`L` the separable closure, through a closed embedding into `GL₂`, and `T'_L ≅ 𝔾_m^n`. -/
theorem commute_of_isTorus
    (T' : ClosedSubgroup (CommAlgCat.restrictScalarsAlgebraMap (ZMod 2) F̄ ⋙ GL2 (ZMod 2)))
    (hT' : IsTorus T'.group) (R : CommAlgCat.{0} F̄) (y y' : T'.group.obj R) :
    Commute ((T'.ι.app R).hom y) ((T'.ι.app R).hom y') := by
  obtain ⟨n, ⟨e⟩⟩ := hT'
  let res := CommAlgCat.restrictScalarsAlgebraMap (ZMod 2) F̄
  let resL := CommAlgCat.restrictScalarsAlgebraMap F̄ L̃
  let S : CommAlgCat.{0} L̃ := CommAlgCat.of L̃ (L̃ ⊗[F̄] R)
  let f : R →ₐ[F̄] resL.obj S :=
    { toRingHom := (Algebra.TensorProduct.includeRight : R →ₐ[F̄] L̃ ⊗[F̄] R).toRingHom
      commutes' := fun r => (Algebra.TensorProduct.includeRight.commutes r).trans rfl }
  have hf : Function.Injective (Algebra.TensorProduct.includeRight : R →ₐ[F̄] L̃ ⊗[F̄] R) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap F̄ L̃).injective
  let φ : R ⟶ resL.obj S := ConcreteCategory.ofHom (C := CommAlgCat F̄) f
  have hG : Function.Injective ((res ⋙ GL2 (ZMod 2)).map φ).hom := by
    intro a b hab
    apply (glMatEquiv (ZMod 2) 2 (res.obj R)).injective
    have h2 := (glMatEquiv_map (ZMod 2) 2 ((res.map φ).hom) a).symm.trans
      ((congrArg (glMatEquiv (ZMod 2) 2 (res.obj (resL.obj S))) hab).trans
        (glMatEquiv_map (ZMod 2) 2 ((res.map φ).hom) b))
    apply Units.ext
    ext i j
    have h3 := congrArg (fun u : (Matrix (Fin 2) (Fin 2) (res.obj (resL.obj S)))ˣ =>
      (u : Matrix (Fin 2) (Fin 2) (res.obj (resL.obj S))) i j) h2
    exact hf h3
  have hnat : ∀ a : T'.group.obj R, (T'.ι.app _).hom ((T'.group.map φ).hom a) =
      ((res ⋙ GL2 (ZMod 2)).map φ).hom ((T'.ι.app R).hom a) := fun a =>
    NatTrans.naturality_apply (Functor.whiskerRight T'.ι (forget GrpCat)) φ a
  have hT : Function.Injective (T'.group.map φ).hom := by
    intro a b hab
    apply injective_app_of_isClosedEmbedding T'.isClosedEmbedding R
    apply hG
    rw [← hnat, ← hnat, hab]
  have hcomm0 : ∀ u v : Fin n → (S : Type)ˣ, u * v = v * u := fun u v =>
    funext fun i => Units.ext (mul_comm ((u i : (S : Type)ˣ) : (S : Type)) (v i))
  have hc : ∀ a b : T'.group.obj (resL.obj S), a * b = b * a := fun a b =>
    (e.app S).groupIsoToMulEquiv.injective (by
      rw [map_mul, map_mul]
      exact hcomm0 _ _)
  have hyy : y * y' = y' * y := hT (by rw [map_mul, map_mul, hc])
  exact (Commute.map (hyy : Commute y y') (T'.ι.app R).hom)

/-- `m x = m` with `x - 1` a unit forces `m = 0`. -/
theorem eq_zero_of_mul_eq_self {A : Type} [CommRing A] {m x : A} (hx : IsUnit (x - 1))
    (h : m * x = m) : m = 0 :=
  hx.mul_left_eq_zero.mp (by rw [mul_sub, mul_one, h, sub_self])

/-- `m = x m` with `x - 1` a unit forces `m = 0`. -/
theorem eq_zero_of_eq_mul_self {A : Type} [CommRing A] {m x : A} (hx : IsUnit (x - 1))
    (h : m = x * m) : m = 0 :=
  eq_zero_of_mul_eq_self hx (by rw [mul_comm]; exact h.symm)

/-- The diagonal torus is a maximal torus of `GL₂` over `𝔽₂`: a torus of `GL₂` over `𝔽̄₂`
containing it commutes with `diag(1, c)`, `c ≠ 0, 1`, so its points are diagonal. -/
theorem isMaximalTorus_torus : torus.IsMaximalTorus := by
  classical
  refine ⟨⟨2, TorusExample.isTorusOfRank_splitTorus (ZMod 2) 2⟩, ?_⟩
  intro T' hT' hle R
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset F̄)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  let res := CommAlgCat.restrictScalarsAlgebraMap (ZMod 2) F̄
  let cu : (res.obj R)ˣ := Units.map (algebraMap F̄ R : F̄ →* R) (Units.mk0 c hc.1)
  let t0 : (splitTorus (ZMod 2) 2).obj (res.obj R) := ![1, cu]
  obtain ⟨y', hy'⟩ := hle R ⟨t0, rfl⟩
  rintro _ ⟨y, rfl⟩
  have hcomm := (commute_of_isTorus T' hT' R y y').eq
  rw [hy'] at hcomm
  let g : (Module.End (res.obj R) (res.obj R ⊗[ZMod 2] (Fin 2 → ZMod 2)))ˣ :=
    (T'.ι.app R).hom y
  let d : (Module.End (res.obj R) (res.obj R ⊗[ZMod 2] (Fin 2 → ZMod 2)))ˣ :=
    (torus.ι.app (res.obj R)).hom t0
  have hcomm' : g * d = d * g := hcomm
  have hM' := congrArg (glMatEquiv (ZMod 2) 2 (res.obj R)) hcomm'
  rw [map_mul, map_mul] at hM'
  have hD : glMatEquiv (ZMod 2) 2 (res.obj R) d = diagT _ t0 :=
    glMatEquiv_ιT (ZMod 2) (res.obj R) t0
  rw [hD] at hM'
  have hM := congrArg Units.val hM'
  rw [Units.val_mul, Units.val_mul] at hM
  set M := ((glMatEquiv (ZMod 2) 2 (res.obj R) g :
    (Matrix (Fin 2) (Fin 2) (res.obj R))ˣ) : Matrix (Fin 2) (Fin 2) (res.obj R)) with hMdef
  have e01 := congrFun (congrFun hM 0) 1
  have e10 := congrFun (congrFun hM 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, diagT, bmat, t0, cu] at e01 e10
  have hu : IsUnit (algebraMap F̄ R (c - 1)) :=
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hc.2)).map _
  rw [map_sub, map_one] at hu
  have h01 : M 0 1 = 0 := eq_zero_of_mul_eq_self hu e01
  have h10 : M 1 0 = 0 := eq_zero_of_eq_mul_self hu e10
  obtain ⟨ha, hd⟩ := isUnit_diag _ h10
  refine ⟨![ha.unit, hd.unit], (glMatEquiv (ZMod 2) 2 (res.obj R)).injective
    ((glMatEquiv_ιT (ZMod 2) (res.obj R) _).trans ?_)⟩
  apply Units.ext
  show _ = M
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagT, bmat, h01, h10] <;> rfl

end Datum

end GL2Model

end NT.Witnesses.AlgebraicGeometry.Group.Reductive.Parabolic
