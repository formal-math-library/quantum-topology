import Canon.AlgebraicGeometry.Shimura.Siegel.Level
import Canon.AlgebraicGeometry.Shimura.Siegel.Level.Sanity
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Connected.Clopen

universe u

open CategoryTheory

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Shimura.Siegel.Level

section TrivialGroup

open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints TensorProduct

variable (k : Type u) [CommRing k]

/-- The trivial group functor `R ↦ 1` over `k`. -/
def trivialGroup : CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  (Functor.const _).obj (GrpCat.of PUnit.{u + 1})

/-- `Spec k` corepresents the trivial group: `Hom_k(k, R)` is a point. -/
def trivialGroupCorep :
    (trivialGroup k ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of k k) where
  homEquiv {Y} :=
    { toFun := fun _ => (PUnit.unit : PUnit.{u + 1})
      invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId k Y)
      left_inv := fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  homEquiv_comp _ _ := rfl

instance : (trivialGroup k ⋙ forget GrpCat).IsCorepresentable :=
  (trivialGroupCorep k).isCorepresentable

/-- The unit morphism `1 → G`. -/
def unitHom (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) : trivialGroup k ⟶ G where
  app R := GrpCat.ofHom 1
  naturality _ _ _ := by ext; simp [trivialGroup]

/-- Every `k`-algebra map into `O(1) ≅ k` is surjective. -/
theorem surjective_hom_ringOfFunctions_trivialGroup {A : CommAlgCat.{u} k}
    (f : A ⟶ ringOfFunctions (trivialGroup k ⋙ forget GrpCat)) : Function.Surjective f.hom := by
  intro b
  let e := (trivialGroupCorep k).isoCoreprX
  refine ⟨algebraMap k A (e.inv.hom b), ?_⟩
  rw [AlgHom.commutes]
  conv_rhs => rw [← CommAlgCat.hom_inv_apply e b]
  exact (e.hom.hom.commutes _).symm

/-- The unit `1 → G` of every affine group scheme is a closed embedding: `O(G) → O(1) = k` (the
counit) is surjective, although it is not injective (e.g. for `𝔾_a`), and `1(R) → G(R)` is not
surjective on points.
Catalogue: nt-def-closed-embedding-of-affine-group-schemes. -/
theorem isClosedEmbedding_unitHom (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : IsClosedEmbedding (unitHom k G) :=
  surjective_hom_ringOfFunctions_trivialGroup k _

variable (K : Type u) [Field K]

/-- The trivial group `Spec K` is an algebraic group.
Catalogue: nt-def-algebraic-group-2. -/
theorem isAlgebraicGroup_trivialGroup : IsAlgebraicGroup (trivialGroup K) :=
  Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType K K))
    (CommAlgCat.algEquivOfIso (trivialGroupCorep K).isoCoreprX)

/-- The trivial group over a field is smooth.
Catalogue: nt-def-smooth-algebraic-group. -/
theorem isSmooth_trivialGroup : IsSmooth (trivialGroup K) := by
  refine ⟨isAlgebraicGroup_trivialGroup K, ?_⟩
  have : Algebra.IsGeometricallyReduced K K := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective (Algebra.TensorProduct.rid K K (AlgebraicClosure K))
      (Algebra.TensorProduct.rid K K (AlgebraicClosure K)).injective
  let e := CommAlgCat.algEquivOfIso (trivialGroupCorep K).isoCoreprX
  exact Algebra.IsGeometricallyReduced.of_injective e.symm.toAlgHom e.symm.injective

/-- The trivial group over a field is connected (`Spec K` is a point).
Catalogue: nt-def-connected-group-scheme. -/
theorem isConnected_trivialGroup : IsConnected (trivialGroup K) := by
  let e := PrimeSpectrum.homeomorphOfRingEquiv
    (CommAlgCat.algEquivOfIso (trivialGroupCorep K).isoCoreprX).toRingEquiv
  have : ConnectedSpace (PrimeSpectrum K) := by
    rw [connectedSpace_iff_clopen]
    refine ⟨inferInstance, fun s _ => ?_⟩
    rcases s.eq_empty_or_nonempty with hs | ⟨x, hx⟩
    · exact Or.inl hs
    · exact Or.inr (Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)
  exact e.connectedSpace_iff.mp this

/-- The unit subgroup `1 → G` as a smooth connected normal subgroup. -/
def unitSubgroup (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable] :
    SmoothConnectedNormalSubgroup G where
  group := trivialGroup K
  ι := unitHom K G
  isClosedEmbedding := isClosedEmbedding_unitHom K G
  isSmooth := isSmooth_trivialGroup K
  isConnected := isConnected_trivialGroup K
  normal R := by
    have : ((unitHom K G).app R).hom.range = ⊥ := MonoidHom.range_one
    rw [this]
    infer_instance

variable {k} in
/-- A closed embedding is injective on `R`-points. -/
theorem injective_app_of_isClosedEmbedding {H G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    [(H ⋙ forget GrpCat).IsCorepresentable] [(G ⋙ forget GrpCat).IsCorepresentable]
    {f : H ⟶ G} (hf : IsClosedEmbedding f) (R : CommAlgCat.{u} k) :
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

end TrivialGroup

section TrivQ

open ShimuraDatum

/-- The trivial group over `ℚ`, `R ↦ 1`. -/
abbrev trivQ : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} := (Functor.const _).obj (GrpCat.of PUnit)

/-- The trivial group is corepresented by `ℚ`. -/
def trivQCorep : (trivQ ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of ℚ ℚ) where
  homEquiv {Y} :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId ℚ Y)
      left_inv := fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  homEquiv_comp _ _ := rfl

/-- The trivial group is affine, corepresented by `ℚ`. -/
theorem isCorepresentable_trivQ : (trivQ ⋙ forget GrpCat).IsCorepresentable :=
  trivQCorep.isCorepresentable

/-- An affine fppf quotient `H` of the trivial group is trivial: `H(R) → H(S)` is injective for
faithfully flat `R → S`. -/
theorem subsingleton_of_quotient_trivQ (H : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (π : trivQ ⟶ H)
    (hH : (H ⋙ forget GrpCat).IsCorepresentable)
    (hsurj : ∀ (R : CommAlgCat.{0} ℚ) (y : H.obj R), ∃ (S : CommAlgCat.{0} ℚ) (f : R ⟶ S),
      f.hom.toRingHom.FaithfullyFlat ∧ f.hom.toRingHom.FinitePresentation ∧
        ∃ g : trivQ.obj S, (π.app S).hom g = (H.map f).hom y)
    (R : CommAlgCat.{0} ℚ) : Subsingleton (H.obj R) := by
  obtain ⟨A, ⟨e⟩⟩ := hH.has_corepresentation
  have key : ∀ y : H.obj R, y = 1 := by
    intro y
    obtain ⟨S, f, hf, -, g, hg⟩ := hsurj R y
    have h1 : (H.map f).hom y = (H.map f).hom 1 := by
      rw [← hg, map_one, show g = 1 from rfl, map_one]
    have hinj : Function.Injective (H.map f).hom := by
      intro a b hab
      apply e.homEquiv.symm.injective
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro x
      apply hf.injective
      have ha := e.homEquiv_symm_comp a f
      have hb := e.homEquiv_symm_comp b f
      have : e.homEquiv.symm ((H ⋙ forget GrpCat).map f a) =
          e.homEquiv.symm ((H ⋙ forget GrpCat).map f b) := by
        simp only [Functor.comp_map]
        exact congrArg _ hab
      rw [← ha, ← hb] at this
      exact congrArg (fun k : A ⟶ S => k.hom x) this
    exact hinj h1
  exact ⟨fun y₁ y₂ => by rw [key y₁, key y₂]⟩

end TrivQ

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

section Weights

open AlgebraicGeometry.AffineGroupScheme TensorProduct

variable {K : Type} [Field K] {n : ℕ} {V : Type} [AddCommGroup V] [Module K V]

/-- `K[N] ⊗_K V ≃ (N →₀ V)`, coordinates in the basis of group elements. -/
def coeffEquiv (N : Type) [CommGroup N] [DecidableEq N] :
    MonoidAlgebra K N ⊗[K] V ≃ₗ[K] (N →₀ V) :=
  (MonoidAlgebra.coeffLinearEquiv K).rTensor V ≪≫ₗ finsuppScalarLeft K V N

theorem coeffEquiv_tmul_single {N : Type} [CommGroup N] [DecidableEq N] (χ : N) (w : V) :
    coeffEquiv (K := K) N (MonoidAlgebra.single χ 1 ⊗ₜ[K] w) = Finsupp.single χ w := by
  simp [coeffEquiv, MonoidAlgebra.coeff_single, finsuppScalarLeft_apply_tmul]

theorem coeffEquiv_symm_eq (N : Type) [CommGroup N] [DecidableEq N] (f : N →₀ V) :
    (coeffEquiv (K := K) N).symm f =
      f.sum fun χ w => MonoidAlgebra.single χ (1 : K) ⊗ₜ[K] w := by
  conv_lhs => rw [← f.sum_single]
  rw [map_finsuppSum]
  exact Finsupp.sum_congr fun χ _ =>
    (LinearEquiv.symm_apply_eq _).2 (coeffEquiv_tmul_single χ _).symm

/-- The weight components `v ↦ (P_χ v)_χ`: `ρ(t_univ)(1 ⊗ v) = Σ_χ χ ⊗ P_χ v` in
`K[ℤⁿ] ⊗ V`, `t_univ` the universal point of `𝔾_mⁿ`. -/
def weightCoeff (ρ : Representation (torusG K n) V) :
    V →ₗ[K] ((Fin n → Multiplicative ℤ) →₀ V) :=
  (coeffEquiv (K := K) (V := V) (Fin n → Multiplicative ℤ)).toLinearMap ∘ₗ
    (((ρ.app (.of K (torusRing K n))).hom ((torusCorep K n).homEquiv (𝟙 _))).val.restrictScalars
      K) ∘ₗ TensorProduct.mk K (torusRing K n) V 1

/-- `ρ(u)(1 ⊗ v) = Σ_χ χ(u) ⊗ P_χ v` for every point `u` of `𝔾_mⁿ`. -/
theorem rho_apply_tmul (ρ : Representation (torusG K n) V) (B : CommAlgCat.{0} K)
    (u : Fin n → (B : Type)ˣ) (v : V) :
    ((ρ.app B).hom u).val (1 ⊗ₜ v) =
      (weightCoeff ρ v).sum fun χ w => ((torusChar n u χ : (B : Type)ˣ) : B) ⊗ₜ[K] w := by
  let c := torusCorep K n
  let φ := c.homEquiv.symm u
  have hu : u = ((torusG K n).map φ).hom (c.homEquiv (𝟙 _)) := by
    have := c.homEquiv_comp φ (𝟙 _)
    rw [Category.id_comp] at this
    exact (Equiv.apply_symm_apply c.homEquiv u).symm.trans this
  have hnat := congrArg (fun f => f.hom (c.homEquiv (𝟙 _))) (ρ.naturality φ)
  simp only [GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply] at hnat
  rw [show (ρ.app B).hom u = _ from hu ▸ hnat]
  set M := (ρ.app (.of K (torusRing K n))).hom (c.homEquiv (𝟙 _))
  have hM : M.val (1 ⊗ₜ v) = (coeffEquiv (K := K) _).symm (weightCoeff ρ v) := by
    rw [LinearEquiv.eq_symm_apply]; rfl
  change LinearMap.liftBaseChange (B : Type)
    (φ.hom.toLinearMap.rTensor V ∘ₗ M.val.restrictScalars K ∘ₗ TensorProduct.mk K _ V 1)
    (1 ⊗ₜ v) = _
  rw [LinearMap.liftBaseChange_tmul, one_smul]
  simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply,
    LinearMap.coe_restrictScalars]
  rw [hM, coeffEquiv_symm_eq, map_finsuppSum]
  refine Finsupp.sum_congr fun χ _ => ?_
  rw [LinearMap.rTensor_tmul]
  congr 1
  change (MonoidAlgebra.lift K (B : Type) (Fin n → Multiplicative ℤ)
    ((Units.coeHom (B : Type)).comp (torusChar n u))) (MonoidAlgebra.single χ 1) = _
  rw [MonoidAlgebra.lift_single, one_smul]
  rfl

theorem coeffEquiv_tmul_single' {N : Type} [CommGroup N] [DecidableEq N] (χ : N) (r : K)
    (w : V) :
    coeffEquiv (K := K) N (MonoidAlgebra.single χ r ⊗ₜ[K] w) = Finsupp.single χ (r • w) := by
  simp [coeffEquiv, MonoidAlgebra.coeff_single, finsuppScalarLeft_apply_tmul]

/-- Multiplication by `a ∈ N` shifts coordinates. -/
theorem coeffEquiv_single_smul {N : Type} [CommGroup N] [DecidableEq N] (a : N)
    (z : MonoidAlgebra K N ⊗[K] V) :
    coeffEquiv (K := K) N ((MonoidAlgebra.single a (1 : K)) • z) =
      Finsupp.mapDomain (a * ·) (coeffEquiv N z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul p w =>
    rw [smul_tmul', smul_eq_mul]
    induction p using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => rw [mul_add, add_tmul, add_tmul, map_add, map_add, hp, hq,
        Finsupp.mapDomain_add]
    | single m r =>
      rw [MonoidAlgebra.single_mul_single, one_mul, coeffEquiv_tmul_single',
        coeffEquiv_tmul_single', Finsupp.mapDomain_single]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, Finsupp.mapDomain_add]

/-- The point `(e(εᵢ))ᵢ ∈ 𝔾_mⁿ(K[N])` of a homomorphism `e : ℤⁿ → N`. -/
def pt {N : Type} [CommGroup N] (e : (Fin n → Multiplicative ℤ) →* N) :
    Fin n → (MonoidAlgebra K N)ˣ :=
  fun i => (MonoidAlgebra.of K N).toHomUnits (e (Pi.mulSingle i (Multiplicative.ofAdd 1)))

theorem torusChar_pt {N : Type} [CommGroup N] (e : (Fin n → Multiplicative ℤ) →* N) :
    torusChar n (pt (K := K) e) = (MonoidAlgebra.of K N).toHomUnits.comp e :=
  torusChar_ext n fun i => by rw [torusChar_mulSingle]; rfl

theorem coeffEquiv_rho_pt (ρ : Representation (torusG K n) V) {N : Type} [CommGroup N]
    [DecidableEq N] (e : (Fin n → Multiplicative ℤ) →* N) (v : V) :
    coeffEquiv (K := K) N (((ρ.app (.of K (MonoidAlgebra K N))).hom (pt e)).val (1 ⊗ₜ v)) =
      Finsupp.mapDomain e (weightCoeff ρ v) := by
  rw [rho_apply_tmul, torusChar_pt, map_finsuppSum]
  exact Finsupp.sum_congr fun χ _ => coeffEquiv_tmul_single (e χ) _

/-- The coordinate ring `K[ℤⁿ × ℤⁿ]` of `𝔾_mⁿ × 𝔾_mⁿ`. -/
abbrev twoVarRing (K : Type) [Field K] (n : ℕ) : CommAlgCat.{0} K :=
  .of K (MonoidAlgebra K ((Fin n → Multiplicative ℤ) × (Fin n → Multiplicative ℤ)))

/-- The `P_χ` are orthogonal idempotents, `P_ψ P_χ = δ_{ψχ} P_χ` (compare `ρ(xy)` and
`ρ(x) ρ(y)` at the two independent points `x, y` of `𝔾_mⁿ(K[ℤⁿ × ℤⁿ])`). -/
theorem weightCoeff_weightCoeff (ρ : Representation (torusG K n) V) (v : V)
    (χ ψ : Fin n → Multiplicative ℤ) :
    weightCoeff ρ (weightCoeff ρ v χ) ψ = if ψ = χ then weightCoeff ρ v χ else 0 := by
  classical
  let e₁ := MonoidHom.inl (Fin n → Multiplicative ℤ) (Fin n → Multiplicative ℤ)
  let e₂ := MonoidHom.inr (Fin n → Multiplicative ℤ) (Fin n → Multiplicative ℤ)
  have hmul : (pt (K := K) (e₁ * e₂) : (torusG K n).obj (twoVarRing K n)) =
      (pt e₁ : (torusG K n).obj (twoVarRing K n)) * pt e₂ := by
    funext i
    show pt (K := K) (e₁ * e₂) i = pt e₁ i * pt e₂ i
    simp only [pt, MonoidHom.mul_apply, map_mul]
  have key : Finsupp.mapDomain (e₁ * e₂) (weightCoeff ρ v) = coeffEquiv (K := K) (V := V) _
      (((ρ.app (twoVarRing K n)).hom (pt e₁)).val
        (((ρ.app (twoVarRing K n)).hom (pt e₂)).val (1 ⊗ₜ v))) := by
    rw [← coeffEquiv_rho_pt]
    erw [hmul, map_mul]
    rfl
  rw [rho_apply_tmul ρ (twoVarRing K n) (pt e₂) v, map_finsuppSum, map_finsuppSum] at key
  have hterm : ∀ χ' w, coeffEquiv (K := K) _ (((ρ.app (twoVarRing K n)).hom (pt e₁)).val
      (((torusChar n (pt e₂) χ' : (twoVarRing K n : Type)ˣ) : twoVarRing K n) ⊗ₜ w)) =
        Finsupp.mapDomain (fun ψ' => (ψ', χ')) (weightCoeff ρ w) := by
    intro χ' w
    rw [torusChar_pt]
    change coeffEquiv (K := K) _ (((ρ.app (twoVarRing K n)).hom (pt e₁)).val
      (MonoidAlgebra.single (e₂ χ') (1 : K) ⊗ₜ w)) = _
    rw [show (MonoidAlgebra.single (e₂ χ') (1 : K) ⊗ₜ[K] w : twoVarRing K n ⊗[K] V) =
      (MonoidAlgebra.single (e₂ χ') (1 : K) : twoVarRing K n) • (1 ⊗ₜ w) by
        rw [smul_tmul', smul_eq_mul, mul_one],
      LinearMap.map_smul, coeffEquiv_single_smul, coeffEquiv_rho_pt, ← Finsupp.mapDomain_comp]
    congr 1
    funext ψ'
    simp [e₁, e₂]
  have := DFunLike.congr_fun key (ψ, χ)
  rw [Finsupp.sum_apply] at this
  simp only [hterm] at this
  have hsum : ((weightCoeff ρ v).sum fun a₁ b =>
      (Finsupp.mapDomain (fun ψ' => (ψ', a₁)) (weightCoeff ρ b)) (ψ, χ)) =
        weightCoeff ρ (weightCoeff ρ v χ) ψ := by
    refine (Finsupp.sum_eq_single χ ?_ ?_).trans ?_
    · intro χ' _ hne
      exact Finsupp.mapDomain_of_notMem_range _ _
        (by rintro ⟨_, h⟩; exact hne (congrArg Prod.snd h))
    · intro _
      simp
    · exact Finsupp.mapDomain_apply (fun a b h => congrArg Prod.fst h) _ _
  rw [hsum] at this
  rw [← this]
  have hd : ∀ a, (e₁ * e₂) a = (a, a) := fun a => by simp [e₁, e₂]
  split_ifs with h
  · subst h
    rw [← hd]
    exact Finsupp.mapDomain_apply (fun a b h => by
      rw [hd, hd] at h; exact congrArg Prod.fst h) _ _
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨a, ha⟩
      rw [hd] at ha
      exact h ((congrArg Prod.fst ha).symm.trans (congrArg Prod.snd ha)))

/-- `𝔾_mⁿ(K̄)` has no non-trivial unipotent elements: if `ρ(t) - 1` is nilpotent for a faithful
`ρ`, then `ρ(t)` fixes every `P_χ V` (it acts there by `χ(t)`), so `ρ(t) = 1` and `t = 1`. -/
theorem eq_one_of_isNilpotent (ρ : Representation (torusG K n) V)
    (hρ : Function.Injective (ρ.app (.of K (AlgebraicClosure K))).hom)
    (t : Fin n → (AlgebraicClosure K)ˣ)
    (hnil : IsNilpotent (Units.val (α := Module.End (AlgebraicClosure K)
      (AlgebraicClosure K ⊗[K] V)) ((ρ.app (.of K (AlgebraicClosure K))).hom t) - 1)) :
    t = 1 := by
  let R : CommAlgCat.{0} K := .of K (AlgebraicClosure K)
  have heig : ∀ v χ, Units.val (α := Module.End (AlgebraicClosure K)
      (AlgebraicClosure K ⊗[K] V)) ((ρ.app R).hom t) (1 ⊗ₜ weightCoeff ρ v χ) =
        ((torusChar n t χ : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) •
          (1 ⊗ₜ weightCoeff ρ v χ) := by
    intro v χ
    have hs : weightCoeff ρ (weightCoeff ρ v χ) = Finsupp.single χ (weightCoeff ρ v χ) := by
      ext ψ
      rw [weightCoeff_weightCoeff, Finsupp.single_apply]
      by_cases h : ψ = χ
      · simp [h]
      · simp [h, Ne.symm h]
    rw [rho_apply_tmul, hs, Finsupp.sum_single_index (by simp), smul_tmul', smul_eq_mul, mul_one]
  have hfix : ∀ v χ, ((torusChar n t χ : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) ⊗ₜ[K]
      weightCoeff ρ v χ = (1 : AlgebraicClosure K) ⊗ₜ weightCoeff ρ v χ := by
    intro v χ
    set c := ((torusChar n t χ : (AlgebraicClosure K)ˣ) : AlgebraicClosure K)
    set x : AlgebraicClosure K ⊗[K] V := 1 ⊗ₜ weightCoeff ρ v χ
    have h1 : (Units.val (α := Module.End (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] V))
        ((ρ.app R).hom t) - 1) x = (c - 1) • x := by
      rw [LinearMap.sub_apply, heig, Module.End.one_apply]
      change c • x - x = _
      exact ((sub_smul c 1 x).trans (congrArg (c • x - ·) (one_smul _ x))).symm
    have hpow : ∀ m : ℕ, ((Units.val (α := Module.End (AlgebraicClosure K)
        (AlgebraicClosure K ⊗[K] V)) ((ρ.app R).hom t) - 1) ^ m) x = (c - 1) ^ m • x := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, LinearMap.map_smul, h1, smul_smul,
          pow_succ]
    obtain ⟨m, hm⟩ := hnil
    have h0 : (c - 1) ^ m • x = 0 := by rw [← hpow, hm, LinearMap.zero_apply]
    have hx : c ⊗ₜ[K] weightCoeff ρ v χ = c • x := by rw [smul_tmul', smul_eq_mul, mul_one]
    rcases smul_eq_zero.1 h0 with h | h
    · rw [sub_eq_zero.1 (IsNilpotent.eq_zero ⟨m, h⟩)]
    · rw [hx, h, smul_zero]
  have hall : ∀ v : V, Units.val (α := Module.End (AlgebraicClosure K)
      (AlgebraicClosure K ⊗[K] V)) ((ρ.app R).hom t) (1 ⊗ₜ v) = 1 ⊗ₜ v := by
    intro v
    have h1 : (1 : AlgebraicClosure K) ⊗ₜ[K] v = (weightCoeff ρ v).sum fun χ w =>
        ((torusChar n (1 : Fin n → (AlgebraicClosure K)ˣ) χ : (AlgebraicClosure K)ˣ) :
          AlgebraicClosure K) ⊗ₜ[K] w := by
      have := rho_apply_tmul ρ R (1 : (torusG K n).obj R) v
      rw [map_one] at this
      exact this
    rw [rho_apply_tmul, Finsupp.sum_congr fun χ _ => hfix v χ, h1]
    refine Finsupp.sum_congr fun χ _ => ?_
    simp [torusChar]
  have hy : ∀ y, Units.val (α := Module.End (AlgebraicClosure K)
      (AlgebraicClosure K ⊗[K] V)) ((ρ.app R).hom t) y = y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a w =>
      rw [show (a ⊗ₜ[K] w : AlgebraicClosure K ⊗[K] V) = a • (1 ⊗ₜ w) by
        rw [smul_tmul', smul_eq_mul, mul_one], LinearMap.map_smul, hall]
    | add y z hy hz => rw [map_add, hy, hz]
  exact hρ ((Units.ext (LinearMap.ext hy)).trans (map_one _).symm)

end Weights

section Models

open AlgebraicGeometry.AffineGroupScheme ShimuraDatum TensorProduct

/-- `𝔾_m → 1`; `𝔾_m` is commutative, so this is its adjoint quotient. -/
def toTrivQ : torusG ℚ 1 ⟶ trivQ where
  app _ := GrpCat.ofHom 1
  naturality _ _ _ := rfl

/-- `𝔾_m → 1` is the quotient of `𝔾_m` by its (scheme-theoretic) centre, all of `𝔾_m`. -/
theorem isAdjointQuotient_toTrivQ : AlgebraicGroup.IsAdjointQuotient toTrivQ where
  corepresentable := isCorepresentable_trivQ
  ker_eq_center R := by
    ext g
    refine ⟨fun _ => ⟨Subgroup.mem_top _, fun S f h _ => ?_⟩, fun _ => rfl⟩
    have hc : ∀ a b : (torusG ℚ 1).obj S, a * b = b * a :=
      fun a b => funext fun i => mul_comm (a i) (b i)
    exact hc _ _
  locally_surjective R _ := ⟨R, 𝟙 R, RingHom.FaithfullyFlat.of_bijective Function.bijective_id,
    RingHom.FinitePresentation.id _, 1, rfl⟩

/-- `𝔾_m(A)` is commutative. -/
theorem mul_comm_gm {A : CommAlgCat.{0} ℚ} (a b : (torusG ℚ 1).obj A) : a * b = b * a :=
  funext fun i => mul_comm (a i) (b i)

/-- `G(ℝ)` fixes every `h : 𝕊 → 𝔾_{m,ℝ}` (conjugation in `𝔾_m` is trivial). -/
theorem smul_gm (g : (torusG ℚ 1).obj (.of ℚ ℝ)) (h : DeligneHom (torusG ℚ 1)) : g • h = h :=
  congrArg DeligneHom.mk (NatTrans.ext (funext fun _ => GrpCat.hom_ext (MonoidHom.ext fun _ =>
    mul_inv_eq_of_eq_mul (mul_comm_gm _ _))))

/-- The scalar action on `Lie(𝔾_m)_ℂ`. -/
theorem lie_smul_val (c : ℂ)
    (x : lieAlgebra (CommAlgCat.restrictScalarsAlgebraMap ℚ ℂ ⋙ torusG ℚ 1)) :
    (c • x).1 = ((CommAlgCat.restrictScalarsAlgebraMap ℚ ℂ ⋙ torusG ℚ 1).map
      (CommAlgCat.ofHom (TrivSqZeroExt.map (c • LinearMap.id (R := ℂ) (M := ℂ))))).hom x.1 :=
  rfl

/-- SV1 for every `h : 𝕊 → 𝔾_{m,ℝ}` (`Ad ∘ h` is trivial, `𝔾_m` being commutative: only
the weight `1`). -/
theorem sv1_gm (h : DeligneHom (torusG ℚ 1)) : h.SV1 := by
  intro x
  refine ⟨1, x, 1, fun t => ?_, fun t => ?_, fun t => ?_, by rw [mul_one, one_mul]⟩
  · rw [lie_smul_val]
    simp only [OneMemClass.coe_one, mul_one, mul_inv_cancel, map_one]
  · rw [lie_smul_val]
    refine (mul_inv_eq_of_eq_mul (mul_comm_gm _ _)).trans ?_
    rw [MonoidHom.one_apply, Units.val_one]
    funext i
    apply Units.ext
    show _ = TrivSqZeroExt.map (1 • LinearMap.id (R := ℂ) (M := ℂ)) (Units.val (x.1 i))
    ext <;> simp
  · rw [lie_smul_val]
    simp only [OneMemClass.coe_one, mul_one, mul_inv_cancel, map_one]

/-- SV2 for `h : 𝕊 → 𝔾_{m,ℝ}` (`G^ad = 1`). -/
theorem sv2_gm (h : DeligneHom (torusG ℚ 1)) : h.SV2 toTrivQ :=
  ⟨NatTrans.ext (funext fun _ => GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)),
    (Set.Subsingleton.image (fun _ _ _ _ => rfl) _).isCompact⟩

/-- SV3 for `h : 𝕊 → 𝔾_{m,ℝ}` (every fppf quotient of `G^ad = 1` is trivial). -/
theorem sv3_gm (h : DeligneHom (torusG ℚ 1)) : h.SV3 toTrivQ :=
  fun H π hH hsurj _ => subsingleton_of_quotient_trivQ H π hH hsurj

/-- Complex conjugation `σ = conj ⊗ id` on `ℂ ⊗_ℝ A`. -/
def conjTensor (A : Type) [CommRing A] [Algebra ℝ A] : ℂ ⊗[ℝ] A →ₐ[ℝ] ℂ ⊗[ℝ] A :=
  Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ A)

/-- The real part `ℂ ⊗_ℝ A → A`, `z ⊗ a ↦ re(z) a`. -/
def reTensor (A : Type) [CommRing A] [Algebra ℝ A] : ℂ ⊗[ℝ] A →ₗ[ℝ] A :=
  TensorProduct.lid ℝ A ∘ₗ Complex.reLm.rTensor A

theorem reTensor_one_tmul {A : Type} [CommRing A] [Algebra ℝ A] (a : A) :
    reTensor A ((1 : ℂ) ⊗ₜ a) = a := by
  simp [reTensor]

/-- `x σ(x) = 1 ⊗ (a² + b²)` for `x = 1 ⊗ a + i ⊗ b`, so `x σ(x) = 1 ⊗ re(x σ(x))`. -/
theorem mul_conjTensor {A : Type} [CommRing A] [Algebra ℝ A] (x : ℂ ⊗[ℝ] A) :
    x * conjTensor A x = (1 : ℂ) ⊗ₜ reTensor A (x * conjTensor A x) := by
  obtain ⟨a, b, rfl⟩ := ShimuraDatum.exists_eq_one_tmul_add_I_tmul x
  have hc : conjTensor A ((1 : ℂ) ⊗ₜ a + Complex.I ⊗ₜ b) = (1 : ℂ) ⊗ₜ a - Complex.I ⊗ₜ b := by
    simp only [conjTensor, map_add, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
      Complex.conjAe_coe, map_one, Complex.conj_I, AlgHom.id_apply, TensorProduct.neg_tmul,
      sub_eq_add_neg]
  have e : ((1 : ℂ) ⊗ₜ a + Complex.I ⊗ₜ b) * conjTensor A ((1 : ℂ) ⊗ₜ a + Complex.I ⊗ₜ b) =
      (1 : ℂ) ⊗ₜ (a * a + b * b) := by
    rw [hc, add_mul, mul_sub, mul_sub]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Complex.I_mul_I,
      TensorProduct.neg_tmul, mul_comm b a, TensorProduct.tmul_add]
    abel
  rw [e, reTensor_one_tmul]

/-- The norm `N : ℂ ⊗_ℝ A → A`, `x ↦ x σ(x)` (read in `A = 1 ⊗ A`). -/
def normTensor (A : Type) [CommRing A] [Algebra ℝ A] : ℂ ⊗[ℝ] A →* A where
  toFun x := reTensor A (x * conjTensor A x)
  map_one' := by rw [map_one, mul_one, Algebra.TensorProduct.one_def, reTensor_one_tmul]
  map_mul' x y := by
    have e : x * y * conjTensor A (x * y) = (x * conjTensor A x) * (y * conjTensor A y) := by
      rw [map_mul, mul_mul_mul_comm]
    rw [e, mul_conjTensor x, mul_conjTensor y, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      reTensor_one_tmul, ← mul_conjTensor x, ← mul_conjTensor y]

theorem normTensor_map {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    (f : A →ₐ[ℝ] B) (x : ℂ ⊗[ℝ] A) :
    normTensor B (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) f x) = f (normTensor A x) := by
  have hσ : ∀ z, conjTensor B (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) f z) =
      Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) f (conjTensor A z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul c a => simp only [conjTensor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    | add z w hz hw => rw [map_add, map_add, hz, hw, map_add, map_add]
  have hre : ∀ z, reTensor B (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) f z) =
      f (reTensor A z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c a => simp [reTensor, map_smul]
    | add z w hz hw => rw [map_add, map_add, hz, hw, map_add, map_add]
  change reTensor B (_ * conjTensor B _) = f (reTensor A _)
  rw [hσ, ← map_mul, hre]

/-- The norm `N : 𝕊 → 𝔾_{m,ℝ}`, `z ↦ z z̄`, on `A`-points `(ℂ ⊗_ℝ A)ˣ → Aˣ`. -/
def normHom : DeligneHom (torusG ℚ 1) where
  hom :=
    { app := fun A => GrpCat.ofHom
        { toFun := fun x _ => Units.map (normTensor A) x
          map_one' := funext fun _ => map_one _
          map_mul' := fun x y => funext fun _ => map_mul (Units.map (normTensor A)) x y }
      naturality := fun A _ f => GrpCat.hom_ext (MonoidHom.ext fun x => funext fun _ =>
        Units.ext (normTensor_map f.hom (Units.val (α := ℂ ⊗[ℝ] A) x))) }

/-- Inversion `t ↦ t⁻¹` of `𝔾_m` over `ℚ`, a morphism of algebraic groups (`𝔾_m` is
commutative). -/
def invGm : torusG ℚ 1 ⟶ torusG ℚ 1 where
  app A := GrpCat.ofHom (invMonoidHom : (Fin 1 → (A : Type)ˣ) →* _)
  naturality A B f := by
    ext t
    funext i
    exact (map_inv (Units.map (f.hom : (A : Type) →* (B : Type))) (t i)).symm

/-- `N⁻¹ = inv ∘ N : 𝕊 → 𝔾_{m,ℝ}`, `z ↦ (z z̄)⁻¹`. -/
def normInvHom : DeligneHom (torusG ℚ 1) :=
  ⟨normHom.hom ≫ Functor.whiskerLeft restrictScalarsReal invGm⟩

/-- Inversion of `𝔾_m` is not the identity: it sends `2 ∈ 𝔾_m(ℚ)` to `1/2`. -/
theorem invGm_ne_id : invGm ≠ 𝟙 (torusG ℚ 1) := by
  intro h
  have h2 := congrFun (congrArg (fun f : torusG ℚ 1 ⟶ torusG ℚ 1 =>
    ((f.app (.of ℚ ℚ)).hom (fun _ => Units.mk0 (2 : ℚ) two_ne_zero) : Fin 1 → ℚˣ)) h) 0
  have h3 : ((Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ : ℚˣ) = Units.mk0 (2 : ℚ) two_ne_zero := h2
  have h4 := congrArg (fun u : ℚˣ => (u : ℚ)) h3
  norm_num at h4

end Models

section Level

open TensorProduct
open LinearMap (BilinForm)

/-- The period pair `(1, i)` of `ℂ`. -/
def gaussPair : PeriodPair where
  ω₁ := 1
  ω₂ := Complex.I
  indep := by rw [← Complex.coe_basisOneI]; exact Complex.basisOneI.linearIndependent

/-- The Gaussian lattice `ℤ[i] = ℤ · 1 + ℤ i ⊂ ℂ`. -/
abbrev gaussLattice : Submodule ℤ ℂ := gaussPair.lattice

/-- The form `E(u, v) = Im(ū v) = Re u Im v - Im u Re v` on `ℂ`. -/
def gaussForm : BilinForm ℝ ℂ :=
  LinearMap.mk₂ ℝ (fun u v : ℂ => u.re * v.im - u.im * v.re)
    (fun u u' v => by simp only [Complex.add_re, Complex.add_im]; ring)
    (fun c u v => by
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, smul_eq_mul]; ring)
    (fun u v v' => by simp only [Complex.add_re, Complex.add_im]; ring)
    (fun c u v => by
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, smul_eq_mul]; ring)

lemma gaussForm_apply (u v : ℂ) : gaussForm u v = u.re * v.im - u.im * v.re := rfl

lemma mem_gaussLattice {u : ℂ} : u ∈ gaussLattice ↔ ∃ a b : ℤ, u.re = a ∧ u.im = b := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n, by simp [gaussPair], by simp [gaussPair]⟩
  · rintro ⟨a, b, ha, hb⟩
    exact ⟨a, b, Complex.ext (by simp [gaussPair, ha]) (by simp [gaussPair, hb])⟩

lemma I_smul_re (u : ℂ) :
    (((Complex.I • LinearMap.id : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ) u).re = -u.im := by
  simp

lemma I_smul_im (u : ℂ) :
    (((Complex.I • LinearMap.id : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ) u).im = u.re := by
  simp

/-- The Riemann form `Im(ū v)` of `ℂ/ℤ[i]`. -/
def gauss : RiemannForm gaussLattice where
  toBilin := gaussForm
  isAlt u := by rw [gaussForm_apply]; ring
  exists_intCast u hu v hv := by
    obtain ⟨a, b, ha, hb⟩ := mem_gaussLattice.mp hu
    obtain ⟨c, d, hc, hd⟩ := mem_gaussLattice.mp hv
    exact ⟨a * d - b * c, by rw [gaussForm_apply, ha, hb, hc, hd]; push_cast; ring⟩
  mem_posComplexStructures := by
    refine ⟨LinearMap.ext fun u => Complex.ext ?_ ?_, fun u v => ?_, fun u hu => ?_⟩
    · simp [Module.End.mul_apply]
    · simp [Module.End.mul_apply]
    · rw [gaussForm_apply, gaussForm_apply, I_smul_re, I_smul_im, I_smul_re, I_smul_im]; ring
    · rw [gaussForm_apply, I_smul_re, I_smul_im]
      have := Complex.normSq_pos.mpr hu
      rw [Complex.normSq_apply] at this
      linarith

/-- Characterisation: `Im(ū v)` is a principal Riemann form on `ℂ/ℤ[i]` (`ℤ[i]` is self-dual). -/
theorem gauss_isPrincipal : gauss.IsPrincipal := by
  intro v hv
  obtain ⟨a, ha⟩ := hv 1 (mem_gaussLattice.mpr ⟨1, 0, by simp, by simp⟩)
  obtain ⟨b, hb⟩ := hv Complex.I (mem_gaussLattice.mpr ⟨0, 1, by simp, by simp⟩)
  change gaussForm _ _ = _ at ha hb
  rw [gaussForm_apply] at ha hb
  norm_num at ha hb
  exact mem_gaussLattice.mpr ⟨-b, a, by push_cast; linarith, by linarith⟩

/-- A chosen representative of `w + ℤ[i]` differs from `w` by a lattice vector. -/
lemma out_sub_mem (w : ℂ) :
    -(((w : ℂ) : ℂ ⧸ gaussLattice.toAddSubgroup).out) + w ∈ gaussLattice :=
  QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' (w : ℂ ⧸ gaussLattice.toAddSubgroup))

variable (N : ℕ) [NeZero N]

/-- The `N`-torsion subgroup `(ℂ/ℤ[i])_N`. -/
abbrev gaussTorsion : AddSubgroup (ℂ ⧸ gaussLattice.toAddSubgroup) :=
  (nsmulAddMonoidHom N : ℂ ⧸ gaussLattice.toAddSubgroup →+ _).ker

/-- The lift `(a + b i)/N ∈ ℂ` of `η(a, b)`, `a, b` read in `{0, …, N - 1}`. -/
def torsionLift (v : Fin 2 → ZMod N) : ℂ :=
  (((v 0).val : ℂ) + ((v 1).val : ℂ) * Complex.I) / (N : ℂ)

omit [NeZero N] in
lemma torsionLift_re (v : Fin 2 → ZMod N) : (torsionLift N v).re = (v 0).val / N := by
  rw [torsionLift, Complex.div_natCast_re]
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.I_re, Complex.I_im]
  ring

omit [NeZero N] in
lemma torsionLift_im (v : Fin 2 → ZMod N) : (torsionLift N v).im = (v 1).val / N := by
  rw [torsionLift, Complex.div_natCast_im]
  simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    Complex.I_re, Complex.I_im]
  ring

omit [NeZero N] in
lemma mk_mem_gaussTorsion {z : ℂ} (h : ∃ a b : ℤ, N * z.re = a ∧ N * z.im = b) :
    (z : ℂ ⧸ gaussLattice.toAddSubgroup) ∈ gaussTorsion N := by
  obtain ⟨a, b, ha, hb⟩ := h
  rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, ← QuotientAddGroup.mk_nsmul,
    QuotientAddGroup.eq_zero_iff]
  exact mem_gaussLattice.mpr ⟨a, b, by simpa [nsmul_eq_mul] using ha,
    by simpa [nsmul_eq_mul] using hb⟩

/-- `(x + y) / N` for naturals, `x + y = (x + y) % N + N ((x + y) / N)`. -/
lemma val_add_div (x y : ZMod N) :
    (((x.val + y.val) / N : ℕ) : ℝ) * N = x.val + y.val - (x + y).val := by
  rw [ZMod.val_add]
  have := Nat.mod_add_div (x.val + y.val) N
  have h' : (((x.val + y.val) % N : ℕ) : ℝ) + (N : ℝ) * (((x.val + y.val) / N : ℕ) : ℝ) =
      x.val + y.val := by exact_mod_cast this
  linarith

/-- `(a, b) ↦ (a + b i)/N`, `(ℤ/N)² → (ℂ/ℤ[i])_N`, additive. -/
def torsionHom : (Fin 2 → ZMod N) →+ gaussTorsion N where
  toFun v := ⟨(torsionLift N v : ℂ ⧸ gaussLattice.toAddSubgroup), mk_mem_gaussTorsion N
    ⟨(v 0).val, (v 1).val, by
      rw [torsionLift_re]; field_simp [Nat.cast_ne_zero.2 (NeZero.ne N)]; push_cast; ring,
      by rw [torsionLift_im]; field_simp [Nat.cast_ne_zero.2 (NeZero.ne N)]; push_cast; ring⟩⟩
  map_zero' := Subtype.ext (by
    change ((torsionLift N 0 : ℂ) : ℂ ⧸ gaussLattice.toAddSubgroup) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact mem_gaussLattice.mpr ⟨0, 0, by simp [torsionLift_re], by simp [torsionLift_im]⟩)
  map_add' v w := Subtype.ext (by
    change ((torsionLift N (v + w) : ℂ) : ℂ ⧸ gaussLattice.toAddSubgroup) =
      (torsionLift N v : ℂ ⧸ gaussLattice.toAddSubgroup) + (torsionLift N w : ℂ)
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    refine mem_gaussLattice.mpr ⟨(((v 0).val + (w 0).val) / N : ℕ),
      (((v 1).val + (w 1).val) / N : ℕ), ?_, ?_⟩
    · simp only [Complex.add_re, Complex.neg_re, torsionLift_re, Int.cast_natCast]
      rw [eq_div_of_mul_eq hN (val_add_div N (v 0) (w 0))]
      simp only [Pi.add_apply]
      field_simp
      ring
    · simp only [Complex.add_im, Complex.neg_im, torsionLift_im, Int.cast_natCast]
      rw [eq_div_of_mul_eq hN (val_add_div N (v 1) (w 1))]
      simp only [Pi.add_apply]
      field_simp
      ring)

lemma torsionHom_apply_coe (v : Fin 2 → ZMod N) :
    (torsionHom N v : ℂ ⧸ gaussLattice.toAddSubgroup) = (torsionLift N v : ℂ) := rfl

/-- `(a, b) ↦ (a + b i)/N` is injective: `a/N ∈ ℤ` with `0 ≤ a < N` forces `a = 0`. -/
theorem torsionHom_injective : Function.Injective (torsionHom N) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h0 : ((torsionLift N v : ℂ) : ℂ ⧸ gaussLattice.toAddSubgroup) = 0 :=
    congrArg Subtype.val hv
  rw [QuotientAddGroup.eq_zero_iff] at h0
  obtain ⟨a, b, ha, hb⟩ := mem_gaussLattice.mp h0
  rw [torsionLift_re] at ha
  rw [torsionLift_im] at hb
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have key : ∀ (x : ZMod N) (c : ℤ), ((x.val : ℝ) / N = c) → x = 0 := fun x c hc => by
    have hx : (x.val : ℝ) = c * N := by rw [← hc]; field_simp
    have hlt : (x.val : ℝ) < N := by exact_mod_cast ZMod.val_lt x
    have hc0 : c = 0 := by
      have h1 : (0 : ℝ) ≤ c * N := hx ▸ Nat.cast_nonneg _
      have h2 : (c : ℝ) * N < 1 * N := by linarith
      have h3 : (0 : ℝ) ≤ c := nonneg_of_mul_nonneg_left h1 hN
      have h4 : (c : ℝ) < 1 := lt_of_mul_lt_mul_right h2 hN.le
      have : (0 : ℤ) ≤ c := by exact_mod_cast h3
      have : c < 1 := by exact_mod_cast h4
      omega
    rw [hc0, Int.cast_zero, zero_mul, Nat.cast_eq_zero] at hx
    exact (ZMod.val_eq_zero x).1 hx
  funext i
  fin_cases i
  · exact key _ a ha
  · exact key _ b hb

/-- `(a, b) ↦ (a + b i)/N` is onto `(ℂ/ℤ[i])_N`: `N z = p + q i` gives `z ≡ (p + q i)/N`. -/
theorem torsionHom_surjective : Function.Surjective (torsionHom N) := by
  rintro ⟨x, hx⟩
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, ← QuotientAddGroup.mk_nsmul,
    QuotientAddGroup.eq_zero_iff] at hx
  obtain ⟨p, q, hp, hq⟩ := mem_gaussLattice.mp hx
  simp only [nsmul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero, add_zero] at hp hq
  refine ⟨![(p : ZMod N), (q : ZMod N)], Subtype.ext ?_⟩
  change ((torsionLift N _ : ℂ) : ℂ ⧸ gaussLattice.toAddSubgroup) = (z : ℂ)
  rw [QuotientAddGroup.eq]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have key : ∀ c : ℤ, (((c : ZMod N).val : ℕ) : ℝ) = c - N * (c / (N : ℤ) : ℤ) := fun c => by
    have hv : (((c : ZMod N).val : ℕ) : ℤ) = c % (N : ℤ) := ZMod.val_intCast c
    have := Int.emod_add_mul_ediv c N
    have h' : ((c % (N : ℤ) : ℤ) : ℝ) + ((N : ℤ) : ℝ) * ((c / (N : ℤ) : ℤ) : ℝ) = c := by
      exact_mod_cast this
    have hv' : ((((c : ZMod N).val : ℕ) : ℤ) : ℝ) = ((c % (N : ℤ) : ℤ) : ℝ) := by rw [hv]
    push_cast at h' hv' ⊢
    linarith
  refine mem_gaussLattice.mpr ⟨p / (N : ℤ), q / (N : ℤ), ?_, ?_⟩
  · simp only [Complex.add_re, Complex.neg_re, torsionLift_re, Matrix.cons_val_zero]
    rw [key p, ← hp]
    field_simp
    ring
  · simp only [Complex.add_im, Complex.neg_im, torsionLift_im, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [key q, ← hq]
    field_simp
    ring

/-- `η_N : V(ℤ/N) = ℤ/N ⊗ ℤ² ≅ (ℤ/N)² → (ℂ/ℤ[i])_N`, `(a, b) ↦ (a + b i)/N`. -/
def gaussEta : ZMod N ⊗[ℤ] (Fin 2 → ℤ) ≃+ gaussTorsion N :=
  (TensorProduct.piScalarRight ℤ ℤ (ZMod N) (Fin 2)).toAddEquiv.trans
    (AddEquiv.ofBijective (torsionHom N) ⟨torsionHom_injective N, torsionHom_surjective N⟩)

/-- The Weil pairing of `ℂ/ℤ[i]` on the points `(a + b i)/N`: `e_N = ad - bc`. -/
theorem weilPairing_torsionHom (v w : Fin 2 → ZMod N) :
    gauss.weilPairing N (torsionHom N v) (torsionHom N w) = v 0 * w 1 - v 1 * w 0 := by
  obtain ⟨a, b, ha, hb⟩ := mem_gaussLattice.mp (out_sub_mem (torsionLift N v))
  obtain ⟨c, d, hc, hd⟩ := mem_gaussLattice.mp (out_sub_mem (torsionLift N w))
  simp only [Complex.add_re, Complex.neg_re, Complex.add_im, Complex.neg_im, torsionLift_re,
    torsionLift_im] at ha hb hc hd
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have key : (N : ℝ) ^ 2 * gauss.toBilin (torsionHom N v).1.out (torsionHom N w).1.out =
      ((((v 0).val - N * a) * ((w 1).val - N * d) - ((v 1).val - N * b) * ((w 0).val - N * c) :
        ℤ) : ℝ) := by
    change _ * gaussForm _ _ = _
    rw [gaussForm_apply]
    have e1 : ((torsionHom N v).1.out).re = (v 0).val / N - a := by
      rw [torsionHom_apply_coe]; linarith
    have e2 : ((torsionHom N v).1.out).im = (v 1).val / N - b := by
      rw [torsionHom_apply_coe]; linarith
    have e3 : ((torsionHom N w).1.out).re = (w 0).val / N - c := by
      rw [torsionHom_apply_coe]; linarith
    have e4 : ((torsionHom N w).1.out).im = (w 1).val / N - d := by
      rw [torsionHom_apply_coe]; linarith
    rw [e1, e2, e3, e4]
    push_cast
    field_simp
  rw [RiemannForm.weilPairing, key, round_intCast]
  push_cast
  simp only [ZMod.natCast_val, ZMod.cast_id', id, ZMod.natCast_self, zero_mul, sub_zero]

omit [NeZero N] in
/-- `ψ_N(x, y) = x₀y₁ - x₁y₀` on `ℤ/N ⊗ ℤ² = (ℤ/N)²` for the standard `ψ` on `ℤ²`. -/
theorem baseChange_stdForm_eq (x y : ZMod N ⊗[ℤ] (Fin 2 → ℤ)) :
    (SiegelLevelSanity.stdForm ℤ).baseChange (ZMod N) x y =
      TensorProduct.piScalarRight ℤ ℤ (ZMod N) (Fin 2) x 0 *
          TensorProduct.piScalarRight ℤ ℤ (ZMod N) (Fin 2) y 1 -
        TensorProduct.piScalarRight ℤ ℤ (ZMod N) (Fin 2) x 1 *
          TensorProduct.piScalarRight ℤ ℤ (ZMod N) (Fin 2) y 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', Pi.add_apply]; ring
  | tmul a u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy', Pi.add_apply]; ring
    | tmul b w =>
      rw [LinearMap.BilinForm.baseChange_tmul, SiegelLevelSanity.stdForm_apply]
      simp only [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
        zsmul_eq_mul]
      push_cast
      ring

/-- The level-`N` structure `η(a, b) = (a + b i)/N` on `ℂ/ℤ[i]` with `E = Im(ū v)`,
relative to `(ℤ², u₀v₁ - u₁v₀)`, for every `N ≥ 1`: `e_N(η x, η y) = ψ_N(x, y)`. -/
def gaussLevelStructure : gauss.LevelStructure (SiegelLevelSanity.stdForm ℤ) N where
  toAddEquiv := gaussEta N
  exists_unit := ⟨1, fun x y => by
    rw [Units.val_one, one_mul, baseChange_stdForm_eq]
    exact weilPairing_torsionHom N _ _⟩

/-- A level-`3` structure (Milne takes `N ≥ 3`) on the elliptic curve `E = ℂ/ℤ[i]` with
its principal Riemann form `Im(ū v)` (`gauss_isPrincipal`), relative to `V(ℤ) = ℤ²` with
`ψ(u, v) = u₀v₁ - u₁v₀`: `η_3 : (ℤ/3)² → E[3]`, `(a, b) ↦ (a + b i)/3`, with `e_3 ∘ η = ψ_3`. -/
def gaussLevelStructureThree : gauss.LevelStructure (SiegelLevelSanity.stdForm ℤ) 3 :=
  gaussLevelStructure 3

/-- **Model.** Milne's `η_3`: the level-`3` structure `gaussLevelStructureThree` on `ℂ/ℤ[i]` with
the principal Riemann form `Im(ū v)`, relative to `(ℤ², u₀v₁ - u₁v₀)`, `(a, b) ↦ (a + b i)/3`. -/
def eta3 : gauss.LevelStructure (SiegelLevelSanity.stdForm ℤ) 3 :=
  gaussLevelStructureThree

end Level

end NT.Witnesses.AlgebraicGeometry.Shimura.Siegel.Level
