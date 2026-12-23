import Canon.NumberTheory.RationalPoints.EtaleObstruction
import Mathlib.Data.Matrix.Basis
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Matrix
open scoped MonObj

noncomputable section

namespace NT.Witnesses.NumberTheory.RationalPoints.EtaleObstruction

section Frame

variable {n : ℕ} {B : Type} [CommRing B]

/-- `M ↦ ∑_{a b} M_ab • P a b`, the linear map sending `E_ab` to `P a b`. -/
def frameMap (P : Fin n → Fin n → Matrix (Fin n) (Fin n) B) (M : Matrix (Fin n) (Fin n) B) :
    Matrix (Fin n) (Fin n) B :=
  ∑ a, ∑ b, M a b • P a b

theorem frameMap_add (P : Fin n → Fin n → Matrix (Fin n) (Fin n) B)
    (M N : Matrix (Fin n) (Fin n) B) : frameMap P (M + N) = frameMap P M + frameMap P N := by
  simp only [frameMap, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem frameMap_smul (P : Fin n → Fin n → Matrix (Fin n) (Fin n) B) (c : B)
    (M : Matrix (Fin n) (Fin n) B) : frameMap P (c • M) = c • frameMap P M := by
  simp only [frameMap, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem frameMap_single (P : Fin n → Fin n → Matrix (Fin n) (Fin n) B) (i j : Fin n) (c : B) :
    frameMap P (single i j c) = c • P i j := by
  simp only [frameMap, single_apply, ite_smul, zero_smul]
  rw [Finset.sum_eq_single i (fun x _ hx => by simp [Ne.symm hx]) (by simp),
    Finset.sum_eq_single j (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp

theorem frameMap_one (P : Fin n → Fin n → Matrix (Fin n) (Fin n) B) :
    frameMap P 1 = ∑ i, P i i := by
  simp only [frameMap, one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq]
  simp

/-- A linear map on `M_n(B)` is `frameMap` of its values on the matrix units. -/
theorem frameMap_eq (f : Matrix (Fin n) (Fin n) B →ₗ[B] Matrix (Fin n) (Fin n) B)
    (M : Matrix (Fin n) (Fin n) B) : frameMap (fun a b => f (single a b 1)) M = f M := by
  conv_rhs => rw [matrix_eq_sum_single M]
  simp only [frameMap, map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← LinearMap.map_smul, smul_single, smul_eq_mul, mul_one]

/-- The relations on `(P, Q)` making `frameMap P` an algebra automorphism with inverse
`frameMap Q`. -/
structure IsFrame (P Q : Fin n → Fin n → Matrix (Fin n) (Fin n) B) : Prop where
  mul : ∀ i j k l, P i j * P k l = if j = k then P i l else 0
  one : ∑ i, P i i = 1
  left : ∀ i j, frameMap Q (P i j) = single i j 1
  right : ∀ i j, frameMap P (Q i j) = single i j 1

/-- `frameMap P` as a `B`-linear map. -/
def frameLin (P : Fin n → Fin n → Matrix (Fin n) (Fin n) B) :
    Matrix (Fin n) (Fin n) B →ₗ[B] Matrix (Fin n) (Fin n) B where
  toFun := frameMap P
  map_add' := frameMap_add P
  map_smul' := frameMap_smul P

theorem frameLin_apply (P : Fin n → Fin n → Matrix (Fin n) (Fin n) B)
    (M : Matrix (Fin n) (Fin n) B) : frameLin P M = frameMap P M := rfl

theorem frameMap_zero (P : Fin n → Fin n → Matrix (Fin n) (Fin n) B) : frameMap P 0 = 0 :=
  (frameLin P).map_zero

theorem frameMap_map {B' : Type} [CommRing B'] (f : B →+* B')
    (P : Fin n → Fin n → Matrix (Fin n) (Fin n) B) (M : Matrix (Fin n) (Fin n) B) :
    f.mapMatrix (frameMap P M) = frameMap (fun a b => f.mapMatrix (P a b)) (f.mapMatrix M) := by
  ext i j
  simp [frameMap, Matrix.sum_apply, map_sum]

theorem mapMatrix_single {B' : Type} [CommRing B'] (f : B →+* B') (i j : Fin n) :
    f.mapMatrix (single i j (1 : B)) = single i j 1 := by
  ext a b
  simp only [RingHom.mapMatrix_apply, map_apply, single_apply]
  split_ifs <;> simp

variable {P Q : Fin n → Fin n → Matrix (Fin n) (Fin n) B}

theorem IsFrame.frameMap_frameMap_left (h : IsFrame P Q) (M : Matrix (Fin n) (Fin n) B) :
    frameMap Q (frameMap P M) = M := by
  show frameLin Q (∑ a, ∑ b, M a b • P a b) = M
  simp only [map_sum, map_smul, frameLin_apply, h.left, smul_single, smul_eq_mul, mul_one]
  exact (matrix_eq_sum_single M).symm

theorem IsFrame.frameMap_frameMap_right (h : IsFrame P Q) (M : Matrix (Fin n) (Fin n) B) :
    frameMap P (frameMap Q M) = M := by
  show frameLin P (∑ a, ∑ b, M a b • Q a b) = M
  simp only [map_sum, map_smul, frameLin_apply, h.right, smul_single, smul_eq_mul, mul_one]
  exact (matrix_eq_sum_single M).symm

theorem IsFrame.frameMap_mul_single (h : IsFrame P Q) (a b c d : Fin n) (x y : B) :
    frameMap P (single a b x * single c d y) =
      frameMap P (single a b x) * frameMap P (single c d y) := by
  rw [frameMap_single, frameMap_single, smul_mul_smul_comm, h.mul]
  by_cases hbc : b = c
  · subst hbc
    rw [single_mul_single_same, frameMap_single, if_pos rfl]
  · rw [single_mul_single_of_ne (h := hbc), if_neg hbc, smul_zero, frameMap_zero]

theorem IsFrame.frameMap_mul (h : IsFrame P Q) (M N : Matrix (Fin n) (Fin n) B) :
    frameMap P (M * N) = frameMap P M * frameMap P N := by
  rw [matrix_eq_sum_single M, matrix_eq_sum_single N]
  simp only [Finset.sum_mul, Finset.mul_sum, ← frameLin_apply, map_sum]
  simp only [frameLin_apply, h.frameMap_mul_single]

/-- The automorphism `frameMap P` of `M_n(B)`, with inverse `frameMap Q`. -/
def IsFrame.toAlgEquiv (h : IsFrame P Q) :
    Matrix (Fin n) (Fin n) B ≃ₐ[B] Matrix (Fin n) (Fin n) B where
  toFun := frameMap P
  invFun := frameMap Q
  left_inv := h.frameMap_frameMap_left
  right_inv := h.frameMap_frameMap_right
  map_mul' := h.frameMap_mul
  map_add' := frameMap_add P
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, frameMap_smul, frameMap_one, h.one]

theorem IsFrame.toAlgEquiv_apply (h : IsFrame P Q) (M : Matrix (Fin n) (Fin n) B) :
    h.toAlgEquiv M = frameMap P M := rfl

theorem IsFrame.toAlgEquiv_symm_apply (h : IsFrame P Q) (M : Matrix (Fin n) (Fin n) B) :
    h.toAlgEquiv.symm M = frameMap Q M := rfl

/-- The images of the matrix units under an automorphism and its inverse form a frame. -/
theorem isFrame_of (e : Matrix (Fin n) (Fin n) B ≃ₐ[B] Matrix (Fin n) (Fin n) B) :
    IsFrame (fun a b => e (single a b 1)) (fun a b => e.symm (single a b 1)) where
  mul i j k l := by
    rw [← map_mul]
    by_cases hjk : j = k
    · subst hjk; rw [single_mul_single_same, mul_one, if_pos rfl]
    · rw [single_mul_single_of_ne (h := hjk), if_neg hjk, map_zero]
  one := by rw [← map_sum, sum_single_one, map_one]
  left i j := (frameMap_eq e.symm.toLinearMap _).trans (e.symm_apply_apply _)
  right i j := (frameMap_eq e.toLinearMap _).trans (e.apply_symm_apply _)

theorem toAlgEquiv_isFrame_of (e : Matrix (Fin n) (Fin n) B ≃ₐ[B] Matrix (Fin n) (Fin n) B) :
    (isFrame_of e).toAlgEquiv = e :=
  AlgEquiv.ext fun M => frameMap_eq e.toLinearMap M

end Frame

section Ring

variable (K : Type) [Field K] (n : ℕ)

/-- Coordinates: `(false, i, j, a, b)` is entry `(a, b)` of the image of `E_ij`, `(true, …)` the
same for the inverse automorphism. -/
abbrev PGLIdx : Type := Bool × Fin n × Fin n × Fin n × Fin n

/-- The generic matrices: `gen false i j` is the image of `E_ij`, `gen true i j` its preimage. -/
def gen (t : Bool) (i j : Fin n) : Matrix (Fin n) (Fin n) (MvPolynomial (PGLIdx n) K) :=
  Matrix.of fun a b => MvPolynomial.X (t, i, j, a, b)

/-- The frame relations on the generic matrices. -/
def relMats : Set (Matrix (Fin n) (Fin n) (MvPolynomial (PGLIdx n) K)) :=
  Set.range (fun x : Fin n × Fin n × Fin n × Fin n => gen K n false x.1 x.2.1 *
      gen K n false x.2.2.1 x.2.2.2 - if x.2.1 = x.2.2.1 then gen K n false x.1 x.2.2.2 else 0) ∪
    {∑ i, gen K n false i i - 1} ∪
    Set.range (fun x : Fin n × Fin n =>
      frameMap (gen K n true) (gen K n false x.1 x.2) - single x.1 x.2 1) ∪
    Set.range (fun x : Fin n × Fin n =>
      frameMap (gen K n false) (gen K n true x.1 x.2) - single x.1 x.2 1)

/-- The entries of the frame relations. -/
def rels : Set (MvPolynomial (PGLIdx n) K) :=
  {p | ∃ M ∈ relMats K n, ∃ a b, M a b = p}

/-- The coordinate ring of `PGL_n = Aut(M_n)` over `K`. -/
abbrev pglRing : Type :=
  MvPolynomial (PGLIdx n) K ⧸ Ideal.span (rels K n)

variable {K n} {B : Type} [CommRing B]

theorem isFrame_iff (f : MvPolynomial (PGLIdx n) K →+* B) :
    IsFrame (fun i j => f.mapMatrix (gen K n false i j)) (fun i j => f.mapMatrix (gen K n true i j))
      ↔ ∀ p ∈ rels K n, f p = 0 := by
  constructor
  · rintro h _ ⟨M, hM, a, b, rfl⟩
    suffices f.mapMatrix M = 0 from congrFun (congrFun this a) b
    rcases hM with ((⟨⟨i, j, k, l⟩, rfl⟩ | hM) | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩
    · rw [map_sub, map_mul, apply_ite f.mapMatrix, map_zero, sub_eq_zero]
      exact h.mul i j k l
    · rw [Set.mem_singleton_iff.1 hM, map_sub, map_sum, map_one, sub_eq_zero]
      exact h.one
    · rw [map_sub, frameMap_map, mapMatrix_single, sub_eq_zero]
      exact h.left i j
    · rw [map_sub, frameMap_map, mapMatrix_single, sub_eq_zero]
      exact h.right i j
  · intro h
    have key : ∀ M ∈ relMats K n, f.mapMatrix M = 0 := fun M hM => by
      ext a b
      exact h _ ⟨M, hM, a, b, rfl⟩
    refine ⟨fun i j k l => ?_, ?_, fun i j => ?_, fun i j => ?_⟩
    · have := key _ (Or.inl (Or.inl (Or.inl ⟨(i, j, k, l), rfl⟩)))
      rwa [map_sub, map_mul, apply_ite f.mapMatrix, map_zero, sub_eq_zero] at this
    · have := key _ (Or.inl (Or.inl (Or.inr rfl)))
      rwa [map_sub, map_sum, map_one, sub_eq_zero] at this
    · have := key _ (Or.inl (Or.inr ⟨(i, j), rfl⟩))
      rwa [map_sub, frameMap_map, mapMatrix_single, sub_eq_zero] at this
    · have := key _ (Or.inr ⟨(i, j), rfl⟩)
      rwa [map_sub, frameMap_map, mapMatrix_single, sub_eq_zero] at this

variable [Algebra K B]

/-- The frame of a point `φ : A → B` of `PGL_n`. -/
def pointFrame (φ : pglRing K n →ₐ[K] B) (t : Bool) (i j : Fin n) : Matrix (Fin n) (Fin n) B :=
  ((φ : pglRing K n →+* B).comp (Ideal.Quotient.mk _)).mapMatrix (gen K n t i j)

theorem isFrame_pointFrame (φ : pglRing K n →ₐ[K] B) :
    IsFrame (pointFrame φ false) (pointFrame φ true) :=
  (isFrame_iff _).2 fun p hp => by
    simp [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hp)]

/-- The coordinates of an automorphism. -/
def coordHom (e : Matrix (Fin n) (Fin n) B ≃ₐ[B] Matrix (Fin n) (Fin n) B) :
    MvPolynomial (PGLIdx n) K →ₐ[K] B :=
  MvPolynomial.aeval fun x => if x.1 then e.symm (single x.2.1 x.2.2.1 1) x.2.2.2.1 x.2.2.2.2
    else e (single x.2.1 x.2.2.1 1) x.2.2.2.1 x.2.2.2.2

theorem coordHom_gen (e : Matrix (Fin n) (Fin n) B ≃ₐ[B] Matrix (Fin n) (Fin n) B)
    (i j : Fin n) :
    (coordHom (K := K) e : MvPolynomial (PGLIdx n) K →+* B).mapMatrix (gen K n false i j) =
        e (single i j 1) ∧
      (coordHom (K := K) e : MvPolynomial (PGLIdx n) K →+* B).mapMatrix (gen K n true i j) =
        e.symm (single i j 1) := by
  constructor <;> ext a b <;> simp [coordHom, gen]

/-- The point of `PGL_n` with given coordinates. -/
def coordPoint (e : Matrix (Fin n) (Fin n) B ≃ₐ[B] Matrix (Fin n) (Fin n) B) :
    pglRing K n →ₐ[K] B :=
  Ideal.Quotient.liftₐ _ (coordHom e) fun a ha => by
    refine (Ideal.span_le (I := RingHom.ker (coordHom (K := K) e : _ →+* B)).2 ?_ ha)
    intro p hp
    refine (isFrame_iff (coordHom (K := K) e : MvPolynomial (PGLIdx n) K →+* B)).1 ?_ p hp
    have h := isFrame_of e
    simp only [fun i j => (coordHom_gen (K := K) e i j).1,
      fun i j => (coordHom_gen (K := K) e i j).2]
    exact h

/-- `PGL_n(B) ≃ Aut_B(M_n(B))`: the points of `Spec (pglRing K n)` are the automorphisms. -/
def autEquiv : (pglRing K n →ₐ[K] B) ≃ (Matrix (Fin n) (Fin n) B ≃ₐ[B] Matrix (Fin n) (Fin n) B)
    where
  toFun φ := (isFrame_pointFrame φ).toAlgEquiv
  invFun e := coordPoint e
  left_inv φ := by
    apply Ideal.Quotient.algHom_ext
    refine MvPolynomial.algHom_ext fun x => ?_
    obtain ⟨t, i, j, a, b⟩ := x
    cases t <;> simp [coordPoint, coordHom, Ideal.Quotient.liftₐ_apply, IsFrame.toAlgEquiv_apply,
      IsFrame.toAlgEquiv_symm_apply, frameMap_single, pointFrame, gen] <;>
    exact (Ideal.Quotient.lift_mk _ _ _).trans (by simp)
  right_inv e := by
    refine AlgEquiv.ext fun M => Eq.trans ?_ (frameMap_eq e.toLinearMap M)
    rw [IsFrame.toAlgEquiv_apply]
    congr 1
    funext i j
    ext a b
    show (coordPoint (K := K) e) (Ideal.Quotient.mk _ (MvPolynomial.X (false, i, j, a, b))) =
      e (single i j 1) a b
    exact (Ideal.Quotient.lift_mk _ _ _).trans (by simp [coordHom])

/-- Two automorphisms of `M_n(B)` agreeing on the matrix units are equal. -/
theorem algEquiv_ext_single {e₁ e₂ : Matrix (Fin n) (Fin n) B ≃ₐ[B] Matrix (Fin n) (Fin n) B}
    (h : ∀ a b, e₁ (single a b 1) = e₂ (single a b 1)) : e₁ = e₂ :=
  AlgEquiv.ext fun M => (frameMap_eq e₁.toLinearMap M).symm.trans
    ((congrArg₂ frameMap (funext fun a => funext fun b => h a b) rfl).trans
      (frameMap_eq e₂.toLinearMap M))

variable {B' : Type} [CommRing B'] [Algebra K B']

/-- Base change: `autEquiv (ψ ∘ φ)` is `autEquiv φ` on `M_n(B) ⊆ M_n(B')`. -/
theorem autEquiv_comp (ψ : B →ₐ[K] B') (φ : pglRing K n →ₐ[K] B)
    (M : Matrix (Fin n) (Fin n) B) :
    autEquiv (ψ.comp φ) ((ψ : B →+* B').mapMatrix M) =
      (ψ : B →+* B').mapMatrix (autEquiv φ M) := by
  change frameMap _ _ = _
  rw [autEquiv, Equiv.coe_fn_mk, IsFrame.toAlgEquiv_apply, frameMap_map]
  rfl

/-- The group law transported along `autEquiv` is natural. -/
theorem autEquiv_comp_mul (ψ : B →ₐ[K] B') (φ₁ φ₂ : pglRing K n →ₐ[K] B) :
    autEquiv (ψ.comp (autEquiv.symm (autEquiv φ₁ * autEquiv φ₂))) =
      autEquiv (ψ.comp φ₁) * autEquiv (ψ.comp φ₂) := by
  refine algEquiv_ext_single fun a b => ?_
  have h := fun φ => autEquiv_comp (K := K) (n := n) ψ φ (single a b 1)
  rw [mapMatrix_single] at h
  rw [h, Equiv.apply_symm_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, h, ← autEquiv_comp]

end Ring

section Scheme

open AlgebraicGeometry

/-- `Spec A` as an object of `Over (Spec R)`. -/
local notation "𝒮[" R ", " A "]" => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))

variable (K : Type) [Field K] (n : ℕ)

/-- `Γ(T, 𝒪_T)` for `T` over `Spec K`, as a `K`-algebra. -/
abbrev GammaT (T : Over (Spec (.of K))) : Type := Γ(T.left, ⊤)

instance (T : Over (Spec (.of K))) : Algebra K (GammaT K T) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ T.hom.appTop).hom.toAlgebra

variable {K}

theorem algebraMap_gammaT (T : Over (Spec (.of K))) :
    CommRingCat.ofHom (algebraMap K (GammaT K T)) = (Scheme.ΓSpecIso (.of K)).inv ≫ T.hom.appTop :=
  rfl

/-- `g^* : Γ(T) → Γ(T')` for `g : T' ⟶ T`. -/
def gammaMap {T T' : Over (Spec (.of K))} (g : T' ⟶ T) : GammaT K T →ₐ[K] GammaT K T' where
  toRingHom := g.left.appTop.hom
  commutes' r := by
    change (((Scheme.ΓSpecIso (.of K)).inv ≫ T.hom.appTop) ≫ g.left.appTop).hom r =
      ((Scheme.ΓSpecIso (.of K)).inv ≫ T'.hom.appTop).hom r
    rw [← Over.w g, Scheme.Hom.comp_appTop, Category.assoc]

variable (K)

/-- The scheme `PGL_n = Spec (pglRing K n)` over `Spec K`. -/
abbrev pglObj : Over (Spec (.of K)) := 𝒮[K, pglRing K n]

variable {K n}

theorem appTop_algebraMap {T : Over (Spec (.of K))} (p : T ⟶ pglObj K n) :
    CommRingCat.ofHom (algebraMap K (pglRing K n)) ≫
        (Scheme.ΓSpecIso (.of (pglRing K n))).inv ≫ p.left.appTop =
      (Scheme.ΓSpecIso (.of K)).inv ≫ T.hom.appTop := by
  rw [← Over.w p, Scheme.Hom.comp_appTop, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality,
    Category.assoc]
  rfl

/-- `T`-points of `PGL_n` are `K`-algebra maps `pglRing K n → Γ(T)`. -/
def pointsAlg (T : Over (Spec (.of K))) : (T ⟶ pglObj K n) ≃ (pglRing K n →ₐ[K] GammaT K T) where
  toFun p :=
    { toRingHom := ((Scheme.ΓSpecIso (.of (pglRing K n))).inv ≫ p.left.appTop).hom
      commutes' r := congrArg (fun f => CommRingCat.Hom.hom f r) (appTop_algebraMap p) }
  invFun φ := Over.homMk (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ : _ →+* GammaT K T)))
    (by
      change (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ : _ →+* GammaT K T))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (pglRing K n))) = T.hom
      rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap,
        algebraMap_gammaT, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
        Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id])
  left_inv p := by
    refine Over.OverMorphism.ext ?_
    change T.left.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of (pglRing K n))).inv ≫
      p.left.appTop) = p.left
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc]
    exact (congrArg (p.left ≫ ·) (toSpecΓ_SpecMap_ΓSpecIso_inv _)).trans (Category.comp_id _)
  right_inv φ := by
    refine AlgHom.coe_ringHom_injective ?_
    change ((Scheme.ΓSpecIso (.of (pglRing K n))).inv ≫ (T.left.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (φ : _ →+* GammaT K T))).appTop).hom = _
    rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl

theorem pointsAlg_comp {T T' : Over (Spec (.of K))} (g : T' ⟶ T) (p : T ⟶ pglObj K n) :
    pointsAlg T' (g ≫ p) = (gammaMap g).comp (pointsAlg T p) :=
  AlgHom.coe_ringHom_injective rfl

/-- The group `Aut(M_n(Γ(T)))` transported to `T`-points. -/
abbrev homGroup (T : Over (Spec (.of K))) : Group (T ⟶ pglObj K n) :=
  Equiv.group ((pointsAlg T).trans autEquiv)

/-- Precomposition is a group homomorphism for `homGroup`. -/
def precompHom {T T' : Over (Spec (.of K))} (g : T' ⟶ T) :
    letI := homGroup (n := n) T; letI := homGroup (n := n) T'
    (T ⟶ pglObj K n) →* (T' ⟶ pglObj K n) :=
  letI := homGroup (n := n) T; letI := homGroup (n := n) T'
  MonoidHom.mk' (fun p => g ≫ p) fun p q => by
    apply ((pointsAlg T').trans autEquiv).injective
    change autEquiv (pointsAlg T' (g ≫ (pointsAlg T).symm (autEquiv.symm
      (autEquiv (pointsAlg T p) * autEquiv (pointsAlg T q))))) =
      ((pointsAlg T').trans autEquiv) (((pointsAlg T').trans autEquiv).symm
        (autEquiv (pointsAlg T' (g ≫ p)) * autEquiv (pointsAlg T' (g ≫ q))))
    rw [Equiv.apply_symm_apply, pointsAlg_comp, pointsAlg_comp, pointsAlg_comp,
      Equiv.apply_symm_apply, autEquiv_comp_mul]

variable (K n)

/-- The functor `T ↦ Aut(M_n(Γ(T)))`, carried on `T`-points of `Spec (pglRing K n)`. -/
def pglFunctor : (Over (Spec (.of K)))ᵒᵖ ⥤ GrpCat.{0} where
  obj T := letI := homGroup (n := n) T.unop; GrpCat.of (T.unop ⟶ pglObj K n)
  map {T T'} g := letI := homGroup (n := n) T.unop; letI := homGroup (n := n) T'.unop
    GrpCat.ofHom (precompHom g.unop)
  map_id _ := GrpCat.ext fun p => Category.id_comp p
  map_comp _ _ := GrpCat.ext fun p => (Category.assoc _ _ p).symm

/-- `Spec (pglRing K n)` represents `pglFunctor`. -/
def pglRepr : (pglFunctor K n ⋙ forget _).RepresentableBy (pglObj K n) where
  homEquiv := Equiv.refl _
  homEquiv_comp _ _ := rfl

/-- `PGL_n` over `K`: `Spec (pglRing K n)` with the group law of `Aut(M_n)`. -/
def pglGroup : Grp (Over (Spec (.of K))) :=
  letI := GrpObj.ofRepresentableBy (pglObj K n) (pglFunctor K n) (pglRepr K n)
  ⟨pglObj K n⟩

variable {K n}

/-- The group law of `pglGroup` on `Y`-points is composition of automorphisms. -/
theorem pglGroup_mul (Y : Over (Spec (.of K))) (p q : Y ⟶ (pglGroup K n).X) :
    p * q = (pointsAlg Y).symm
      (autEquiv.symm (autEquiv (pointsAlg Y p) * autEquiv (pointsAlg Y q))) :=
  ((yonedaGrpObjIsoOfRepresentableBy (pglObj K n) (pglFunctor K n) (pglRepr K n)).hom.app
    (op Y)).hom.map_mul p q

/-- `Γ(Spec R) ≃ R` as `K`-algebras. -/
def gammaSpecEquiv (R : Type) [CommRing R] [Algebra K R] : GammaT K 𝒮[K, R] ≃ₐ[K] R :=
  AlgEquiv.ofRingEquiv (f := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv) fun r => by
    change (((Scheme.ΓSpecIso (.of K)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap K R))).appTop) ≫
        (Scheme.ΓSpecIso (.of R)).hom).hom r = algebraMap K R r
    rw [← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl

set_option quotPrecheck false in
/-- `Spec φ : Spec B ⟶ Spec A` over `Spec R`, for `φ : A →ₐ[R] B`. -/
local notation "σ[" R ", " A ", " B ", " φ "]" => Over.homMk (U := 𝒮[R, B]) (V := 𝒮[R, A])
  (Spec.map (CommRingCat.ofHom (φ : A →+* B)))
  (by simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])

theorem gammaSpecEquiv_natural {R R' : Type} [CommRing R] [Algebra K R] [CommRing R']
    [Algebra K R'] (φ : R →ₐ[K] R') :
    (gammaSpecEquiv R').toAlgHom.comp (gammaMap σ[K, R, R', φ]) =
      φ.comp (gammaSpecEquiv R).toAlgHom :=
  AlgHom.ext fun x =>
    congrArg (fun f => CommRingCat.Hom.hom f x) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom
      (φ : R →+* R')))

/-- `Spec R`-points of `PGL_n` are `Aut_R(M_n(R))`. -/
def pointsEquivFun (R : Type) [CommRing R] [Algebra K R] :
    (𝒮[K, R] ⟶ (pglGroup K n).X) ≃ (Matrix (Fin n) (Fin n) R ≃ₐ[R] Matrix (Fin n) (Fin n) R) :=
  (pointsAlg _).trans ((AlgEquiv.arrowCongr AlgEquiv.refl (gammaSpecEquiv R)).trans autEquiv)

theorem pointsEquivFun_apply (R : Type) [CommRing R] [Algebra K R]
    (p : 𝒮[K, R] ⟶ (pglGroup K n).X) :
    pointsEquivFun R p = autEquiv ((gammaSpecEquiv R).toAlgHom.comp (pointsAlg _ p)) :=
  rfl

variable (K n)

/-- `PGL_n = Aut(M_n)` over `K`: the group scheme `pglGroup K n` with its `PGL_n`-structure. -/
def pglStructure : AlgebraicGeometry.Scheme.PGLStructure n (pglGroup K n) where
  pointsEquiv R _ _ := MulEquiv.mk' (pointsEquivFun R) fun p q => by
    rw [pointsEquivFun_apply, pointsEquivFun_apply, pointsEquivFun_apply, pglGroup_mul,
      Equiv.apply_symm_apply]
    exact autEquiv_comp_mul _ _ _
  pointsEquiv_natural φ p M := by
    change pointsEquivFun _ _ _ = (pointsEquivFun _ p M).map φ
    rw [pointsEquivFun_apply, pointsEquivFun_apply]
    erw [pointsAlg_comp]
    rw [← AlgHom.comp_assoc,
      gammaSpecEquiv_natural, AlgHom.comp_assoc]
    exact autEquiv_comp φ _ M

/-- `PGL_2 = Aut(M_2)` over `ℚ`: the affine group scheme `Spec (pglRing ℚ 2)` with
`PGL_2(R) ≃* Aut_R(M_2(R))`, natural in the `ℚ`-algebra `R` (Poonen §8.4.7, pdf p. 259). Catalogue: nt-def-the-pgl-obstruction-set-x-a-pgl -/
def pglStructureTwoRat : AlgebraicGeometry.Scheme.PGLStructure 2 (pglGroup ℚ 2) :=
  pglStructure ℚ 2

end Scheme

section ProjectiveLine

open AlgebraicGeometry HomogeneousLocalization MvPolynomial

/-- `Spec A` as an object of `Over (Spec R)`. -/
local notation "𝒮[" R ", " A "]" => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))

/-- The grading of `ℚ[X₀, X₁]` by total degree. -/
abbrev lineGrading : ℕ → Submodule ℚ (MvPolynomial (Fin 2) ℚ) := homogeneousSubmodule (Fin 2) ℚ

/-- `ℚ[X₀, X₁]` graded by total degree. -/
instance lineGradedAlgebra : GradedAlgebra lineGrading := MvPolynomial.gradedAlgebra

theorem X_mem_lineGrading (i : Fin 2) : (X i : MvPolynomial (Fin 2) ℚ) ∈ lineGrading 1 :=
  isHomogeneous_X ℚ i

theorem eq_C_of_mem_lineGrading_zero (r : lineGrading 0) :
    (r : MvPolynomial (Fin 2) ℚ) = C (coeff 0 (r : MvPolynomial (Fin 2) ℚ)) :=
  totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (IsHomogeneous.totalDegree_le r.2))

instance : Nontrivial (lineGrading 0) :=
  ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩

/-- `X₀, X₁` generate `ℚ[X₀, X₁]` over its degree-zero part. -/
theorem adjoin_X_lineGrading :
    Algebra.adjoin (lineGrading 0) (Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℚ)) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun x => ?_
  induction x using MvPolynomial.induction_on with
  | C a => exact Subalgebra.algebraMap_mem _ (⟨C a, isHomogeneous_C _ a⟩ : lineGrading 0)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

instance : Algebra.FiniteType (lineGrading 0) (MvPolynomial (Fin 2) ℚ) := by
  classical
  exact ⟨⟨Finset.univ.image X, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact adjoin_X_lineGrading⟩⟩

/-- The degree-zero part of `ℚ[X₀, X₁]` is `ℚ`. -/
theorem algebraMap_lineGrading_zero_bijective :
    Function.Bijective (algebraMap ℚ (lineGrading 0)) :=
  ⟨(algebraMap ℚ (lineGrading 0)).injective, fun r =>
    ⟨coeff 0 (r : MvPolynomial (Fin 2) ℚ), Subtype.ext (eq_C_of_mem_lineGrading_zero r).symm⟩⟩

/-- `X_j / X_i`, the coordinate of the chart `D₊(X_i)`. -/
def chartCoord (i j : Fin 2) : Away lineGrading (X i : MvPolynomial (Fin 2) ℚ) :=
  Away.mk lineGrading (X_mem_lineGrading i) 1 (X j) (by simpa using X_mem_lineGrading j)

/-- `ℚ → Γ(D₊(X_i))`. -/
def chartBase (i : Fin 2) : ℚ →+* Away lineGrading (X i : MvPolynomial (Fin 2) ℚ) :=
  (fromZeroRingHom lineGrading _).comp (algebraMap ℚ (lineGrading 0))

/-- `ℚ[t] → Γ(D₊(X_i))`, `t ↦ X_j / X_i`. -/
def chartHom (i j : Fin 2) : Polynomial ℚ →+* Away lineGrading (X i : MvPolynomial (Fin 2) ℚ) :=
  Polynomial.eval₂RingHom (chartBase i) (chartCoord i j)

/-- Dehomogenisation `X_i ↦ 1`, `X_j ↦ t`. -/
def dehom (i : Fin 2) : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
  (aeval fun k => if k = i then 1 else Polynomial.X : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ)

theorem dehom_X_self (i : Fin 2) : dehom i (X i) = 1 := by simp [dehom]

theorem dehom_X_ne {i j : Fin 2} (hij : i ≠ j) : dehom i (X j) = Polynomial.X := by
  simp [dehom, Ne.symm hij]

/-- `Γ(D₊(X_i)) → ℚ[t]`: dehomogenise. -/
def chartInv (i : Fin 2) : Away lineGrading (X i : MvPolynomial (Fin 2) ℚ) →+* Polynomial ℚ :=
  (IsLocalization.Away.lift (S := Localization.Away (X i : MvPolynomial (Fin 2) ℚ)) (X i)
    (g := dehom i) (by rw [dehom_X_self]; exact isUnit_one)).comp
    (algebraMap (Away lineGrading (X i : MvPolynomial (Fin 2) ℚ))
      (Localization.Away (X i : MvPolynomial (Fin 2) ℚ)))

theorem chartInv_chartCoord {i j : Fin 2} (hij : i ≠ j) :
    chartInv i (chartCoord i j) = Polynomial.X := by
  rw [chartInv, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, chartCoord,
    Away.val_mk,
    Localization.mk_eq_mk']
  simp only [IsLocalization.Away.lift]
  rw [IsLocalization.lift_mk'_spec]
  simp [dehom_X_self, dehom_X_ne hij]

theorem chartInv_comp_chartHom {i j : Fin 2} (hij : i ≠ j) :
    (chartInv i).comp (chartHom i j) = RingHom.id _ := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · exact RingHom.congr_fun (Subsingleton.elim ((chartInv i).comp ((chartHom i j).comp
      Polynomial.C)) Polynomial.C) a
  · simp [chartHom, chartInv_chartCoord hij]

theorem chartHom_surjective {i j : Fin 2} (hij : i ≠ j) : Function.Surjective (chartHom i j) := by
  have key := Away.adjoin_mk_prod_pow_eq_top (X_mem_lineGrading i) (Fin 2) X
    adjoin_X_lineGrading (fun _ => 1) X_mem_lineGrading
  let T : Subalgebra (lineGrading 0) (Away lineGrading (X i : MvPolynomial (Fin 2) ℚ)) :=
    { (chartHom i j).range with
      algebraMap_mem' := fun r => by
        obtain ⟨c, rfl⟩ := algebraMap_lineGrading_zero_bijective.2 r
        exact ⟨Polynomial.C c, by
          simp only [chartHom, chartBase, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
            RingHom.comp_apply]
          rfl⟩ }
  have hle : ⊤ ≤ T := by
    rw [← key, Algebra.adjoin_le_iff]
    rintro _ ⟨a, ai, hai, -, rfl⟩
    refine ⟨Polynomial.X ^ ai j, ?_⟩
    apply val_injective
    rw [show chartHom i j (Polynomial.X ^ ai j) = chartCoord i j ^ ai j by simp [chartHom],
      val_pow, chartCoord, Away.val_mk, Away.val_mk, Localization.mk_pow,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [Fin.sum_univ_two, smul_eq_mul, mul_one] at hai
    subst hai
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> ring
  exact fun z => ⟨_, (hle (Algebra.mem_top (x := z))).choose_spec⟩

/-- `Γ(D₊(X_i)) ≅ ℚ[t]`. -/
def chartEquiv {i j : Fin 2} (hij : i ≠ j) :
    Polynomial ℚ ≃+* Away lineGrading (X i : MvPolynomial (Fin 2) ℚ) :=
  RingEquiv.ofBijective (chartHom i j)
    ⟨Function.LeftInverse.injective (g := chartInv i) (RingHom.congr_fun
      (chartInv_comp_chartHom hij)), chartHom_surjective hij⟩

theorem chartBase_smooth (i : Fin 2) : (chartBase i).Smooth := by
  have h : chartBase i = ((chartEquiv (i := i) (j := i.rev) (by fin_cases i <;> decide)).toRingHom
      ).comp (algebraMap ℚ (Polynomial ℚ)) := Subsingleton.elim _ _
  rw [h]
  exact RingHom.Smooth.comp (RingHom.smooth_algebraMap.2
    ((Algebra.smooth_iff _ _).2 ⟨inferInstance, inferInstance⟩))
    (RingHom.Smooth.of_bijective (RingEquiv.bijective _))

/-- `ℙ¹_ℚ = Proj ℚ[X₀, X₁]` over `Spec ℚ`. -/
def projectiveLine : Over (Spec (.of ℚ)) :=
  Over.mk (Proj.toSpecZero lineGrading ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (lineGrading 0))))

theorem iSup_basicOpen_X_eq_top :
    ⨆ i : Fin 2, Proj.basicOpen lineGrading (X i : MvPolynomial (Fin 2) ℚ) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' lineGrading X (fun i => ⟨1, X_mem_lineGrading i⟩)
    adjoin_X_lineGrading

theorem projectiveLine_smooth : Smooth projectiveLine.hom := by
  have hloc : IsZariskiLocalAtSource @Smooth.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{0}) (Q := RingHom.Smooth)
  change Smooth (Proj.toSpecZero lineGrading ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (lineGrading 0))))
  refine (@IsZariskiLocalAtSource.iff_of_iSup_eq_top _ hloc _ _ _ _ _
    iSup_basicOpen_X_eq_top).2 fun i => ?_
  have e : (Proj.basicOpen lineGrading (X i)).ι =
      (Proj.basicOpenIsoSpec lineGrading _ (X_mem_lineGrading i) one_pos).hom ≫
        Proj.awayι lineGrading (X i) (X_mem_lineGrading i) one_pos := by
    rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
  rw [e, Category.assoc]
  have key : Smooth (Proj.awayι lineGrading (X i) (X_mem_lineGrading i) one_pos ≫
      Proj.toSpecZero lineGrading ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℚ (lineGrading 0)))) := by
    rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
    exact (@HasRingHomProperty.Spec_iff _ _ instHasRingHomPropertySmoothSmooth _ _ _).2
      (chartBase_smooth i)
  let := hloc
  exact IsZariskiLocalAtSource.comp key _

theorem projectiveLine_isProper : IsProper projectiveLine.hom := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap ℚ (lineGrading 0)))) :=
    IsClosedImmersion.spec_of_surjective _ algebraMap_lineGrading_zero_bijective.2
  change IsProper (Proj.toSpecZero lineGrading ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (lineGrading 0))))
  infer_instance

/-- The generic point `(0)` of `ℙ¹_ℚ`. -/
def genericPointLine : ProjectiveSpectrum lineGrading where
  asHomogeneousIdeal := ⊥
  isPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.isPrime_bot
  not_irrelevant_le h := by
    have h0 : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ HomogeneousIdeal.irrelevant lineGrading := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne lineGrading (X_mem_lineGrading 0) one_ne_zero]
    have h1 : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ (⊥ : HomogeneousIdeal lineGrading).toIdeal := h h0
    rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h1
    exact X_ne_zero (R := ℚ) 0 h1

theorem awayι_X_isDominant (i : Fin 2) :
    IsDominant (Proj.awayι lineGrading (X i) (X_mem_lineGrading i) one_pos) := by
  refine ⟨fun y => closure_mono (s := {genericPointLine}) ?_
    ((ProjectiveSpectrum.le_iff_mem_closure lineGrading genericPointLine y).1
      ((ProjectiveSpectrum.as_ideal_le_as_ideal lineGrading genericPointLine y).1 bot_le))⟩
  rintro _ rfl
  have h : genericPointLine ∈
      (Proj.awayι lineGrading (X i) (X_mem_lineGrading i) one_pos).opensRange := by
    rw [Proj.opensRange_awayι]
    intro hX
    have h1 : (X i : MvPolynomial (Fin 2) ℚ) ∈ (⊥ : HomogeneousIdeal lineGrading).toIdeal := hX
    rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h1
    exact X_ne_zero (R := ℚ) i h1
  exact h

instance : IsIso (CommRingCat.ofHom (chartEquiv (i := 0) (j := 1) (by decide)).symm.toRingHom) :=
  (chartEquiv (i := 0) (j := 1) (by decide)).symm.toCommRingCatIso.isIso_hom

/-- The open immersion `𝔸¹_ℚ = Spec ℚ[t] ≅ D₊(X₀) ⊆ ℙ¹_ℚ`. -/
def affineLineIncl : 𝒮[ℚ, Polynomial ℚ] ⟶ projectiveLine :=
  Over.homMk (Spec.map (CommRingCat.ofHom
      (chartEquiv (i := 0) (j := 1) (by decide)).symm.toRingHom) ≫
    Proj.awayι lineGrading (X 0) (X_mem_lineGrading 0) one_pos) (by
    change (_ ≫ _) ≫ Proj.toSpecZero lineGrading ≫ _ = _
    rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (Subsingleton.elim _ _)))

/-- `ℙ¹_ℚ ⊇ 𝔸¹_ℚ`: the projective line `Proj ℚ[X₀, X₁]` is a smooth completion of the affine
line `Spec ℚ[t] ≅ D₊(X₀)` (Poonen §8.3.1: the nice curve containing a smooth affine curve). Catalogue: nt-con-the-genus-2-curve-x-compactifying-u-y-2-x-2-1-x-4-1 -/
def projectiveLineCompletion :
    AlgebraicGeometry.Scheme.SmoothCompletion ℚ 𝒮[ℚ, Polynomial ℚ] where
  obj := projectiveLine
  incl := affineLineIncl
  isOpenImmersion := by
    have : IsIso (Spec.map (CommRingCat.ofHom
      (chartEquiv (i := 0) (j := 1) (by decide)).symm.toRingHom)) := inferInstance
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (chartEquiv (i := 0) (j := 1) (by decide)).symm.toRingHom)) := inferInstance
    have h2 := Proj.instIsOpenImmersionAwayι lineGrading (X 0) (X_mem_lineGrading 0) one_pos
    change IsOpenImmersion (_ ≫ _)
    exact @IsOpenImmersion.comp _ _ _ _ _ this h2
  isDominant := by
    have : IsIso (Spec.map (CommRingCat.ofHom
      (chartEquiv (i := 0) (j := 1) (by decide)).symm.toRingHom)) := inferInstance
    have : IsDominant (Spec.map (CommRingCat.ofHom
      (chartEquiv (i := 0) (j := 1) (by decide)).symm.toRingHom)) := inferInstance
    change IsDominant (_ ≫ _)
    exact @instIsDominantCompScheme _ _ _ _ _ this (awayι_X_isDominant 0)
  isProper := projectiveLine_isProper
  smooth := projectiveLine_smooth

end ProjectiveLine

section GradedQuotient

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
  [GradedAlgebra 𝒜] (I : Ideal A)

/-- The grading `(A ⧸ I)_n = image of A_n`. -/
def quotGrading (n : ℕ) : Submodule R (A ⧸ I) :=
  (𝒜 n).map (Ideal.Quotient.mkₐ R I).toLinearMap

theorem mk_mem_quotGrading {n : ℕ} {a : A} (ha : a ∈ 𝒜 n) :
    Ideal.Quotient.mk I a ∈ quotGrading 𝒜 I n :=
  ⟨a, ha, rfl⟩

instance quotGrading_gradedMonoid : SetLike.GradedMonoid (quotGrading 𝒜 I) where
  one_mem := ⟨1, SetLike.GradedOne.one_mem, by simp⟩
  mul_mem := by
    rintro i j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, SetLike.GradedMul.mul_mem ha hb, by simp⟩

/-- `A → ⨁ (A ⧸ I)_n`: decompose, then reduce each component. -/
def quotDecompLin : A →ₗ[R] DirectSum ℕ fun n => quotGrading 𝒜 I n :=
  (DirectSum.lmap fun n => (Ideal.Quotient.mkₐ R I).toLinearMap.submoduleMap (𝒜 n)).comp
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

theorem quotDecompLin_of_mem {n : ℕ} {a : A} (ha : a ∈ 𝒜 n) :
    quotDecompLin 𝒜 I a = DirectSum.of (fun n => quotGrading 𝒜 I n) n
      ⟨Ideal.Quotient.mk I a, mk_mem_quotGrading 𝒜 I ha⟩ := by
  change DirectSum.lmap _ (DirectSum.decompose 𝒜 a) = _
  rw [DirectSum.decompose_of_mem 𝒜 ha, DirectSum.lmap_of]
  rfl

theorem coe_quotDecompLin (a : A) :
    DirectSum.coeLinearMap (quotGrading 𝒜 I) (quotDecompLin 𝒜 I a) = Ideal.Quotient.mk I a := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous a => rw [quotDecompLin_of_mem 𝒜 I a.2, DirectSum.coeLinearMap_of]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]

variable {𝒜 I} in
theorem quotDecompLin_eq_zero (hI : I.IsHomogeneous 𝒜) {a : A} (ha : a ∈ I) :
    quotDecompLin 𝒜 I a = 0 := by
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 a, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [quotDecompLin_of_mem 𝒜 I (SetLike.coe_mem _)]
  rw [show (⟨Ideal.Quotient.mk I _, mk_mem_quotGrading 𝒜 I (SetLike.coe_mem _)⟩ :
      quotGrading 𝒜 I n) = 0 from Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.2 (hI n ha)),
    map_zero]

variable {𝒜 I} in
/-- The grading of `A ⧸ I` for a homogeneous ideal `I`. -/
@[instance_reducible]
def quotGradedAlgebra (hI : I.IsHomogeneous 𝒜) : GradedAlgebra (quotGrading 𝒜 I) where
  decompose' z := quotDecompLin 𝒜 I (Ideal.Quotient.mk_surjective z).choose
  left_inv z := by
    change DirectSum.coeLinearMap (quotGrading 𝒜 I) _ = z
    rw [coe_quotDecompLin]
    exact (Ideal.Quotient.mk_surjective z).choose_spec
  right_inv w := by
    have key (a : A) : quotDecompLin 𝒜 I (Ideal.Quotient.mk_surjective
        (Ideal.Quotient.mk I a)).choose = quotDecompLin 𝒜 I a := by
      set b := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk I a)).choose with hb
      rw [show b = a + (b - a) by abel, map_add, quotDecompLin_eq_zero hI
        (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk I a)).choose_spec),
        add_zero]
    induction w using DirectSum.induction_on with
    | zero =>
      change quotDecompLin 𝒜 I _ = 0
      rw [map_zero, ← map_zero (Ideal.Quotient.mk I), key, map_zero]
    | of n z =>
      obtain ⟨_, ⟨a, ha, rfl⟩⟩ := z
      change quotDecompLin 𝒜 I _ = _
      rw [DirectSum.coeAddMonoidHom_of]
      exact (key a).trans (quotDecompLin_of_mem 𝒜 I ha)
    | add v w hv hw =>
      change quotDecompLin 𝒜 I _ = _ at hv hw ⊢
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (DirectSum.coeAddMonoidHom _ v)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (DirectSum.coeAddMonoidHom _ w)
      rw [← ha, key] at hv
      rw [← hb, key] at hw
      rw [map_add, ← ha, ← hb, ← map_add, key, map_add, hv, hw]

end GradedQuotient

section GenusTwo

open AlgebraicGeometry MvPolynomial

/-- The weights `(1, 1, 3)` of `X₀, X₁, Y`. -/
def gtWeight : Fin 3 → ℕ := ![1, 1, 3]

/-- `ℚ[X₀, X₁, Y]` graded by the weights `(1, 1, 3)`. -/
abbrev gtPolyGrading : ℕ → Submodule ℚ (MvPolynomial (Fin 3) ℚ) :=
  weightedHomogeneousSubmodule ℚ gtWeight

instance gtPolyGradedAlgebra : GradedAlgebra gtPolyGrading := weightedGradedAlgebra ℚ gtWeight

theorem X_mem_gtPolyGrading (i : Fin 3) :
    (X i : MvPolynomial (Fin 3) ℚ) ∈ gtPolyGrading (gtWeight i) :=
  (mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_X ℚ gtWeight i)

theorem mem_gtPolyGrading_of_eq {m n : ℕ} {p : MvPolynomial (Fin 3) ℚ} (h : p ∈ gtPolyGrading m)
    (e : m = n) : p ∈ gtPolyGrading n := e ▸ h

/-- The sextic `F = (X₀² + X₁²)(X₀⁴ + X₁⁴)`. -/
def gtSextic : MvPolynomial (Fin 3) ℚ := (X 0 ^ 2 + X 1 ^ 2) * (X 0 ^ 4 + X 1 ^ 4)

/-- The relation `Y² − F`. -/
def gtRel : MvPolynomial (Fin 3) ℚ := X 2 ^ 2 - gtSextic

theorem gtRel_mem : gtRel ∈ gtPolyGrading 6 := by
  have h (i : Fin 3) (k : ℕ) : (X i : MvPolynomial (Fin 3) ℚ) ^ k ∈
      gtPolyGrading (k • gtWeight i) := SetLike.pow_mem_graded k (X_mem_gtPolyGrading i)
  refine sub_mem (mem_gtPolyGrading_of_eq (h 2 2) rfl) ?_
  exact mem_gtPolyGrading_of_eq (SetLike.mul_mem_graded
    (add_mem (mem_gtPolyGrading_of_eq (h 0 2) rfl) (mem_gtPolyGrading_of_eq (h 1 2) rfl))
    (add_mem (mem_gtPolyGrading_of_eq (h 0 4) rfl) (mem_gtPolyGrading_of_eq (h 1 4) rfl))) rfl

/-- The ideal `(Y² − F)`. -/
def gtIdeal : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span {gtRel}

theorem gtIdeal_isHomogeneous : gtIdeal.IsHomogeneous gtPolyGrading :=
  Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨6, gtRel_mem⟩)

/-- `ℚ[X₀, X₁, Y]/(Y² − F)`. -/
abbrev gtRing : Type := MvPolynomial (Fin 3) ℚ ⧸ gtIdeal

/-- The grading of `gtRing` with weights `(1, 1, 3)`. -/
abbrev gtGrading : ℕ → Submodule ℚ gtRing := quotGrading gtPolyGrading gtIdeal

instance gtGradedAlgebra : GradedAlgebra gtGrading := quotGradedAlgebra gtIdeal_isHomogeneous

/-- The degree-zero part of `gtRing` is `ℚ`. -/
theorem algebraMap_gtGrading_zero_surjective :
    Function.Surjective (algebraMap ℚ (gtGrading 0)) := by
  rintro ⟨_, p, hp, rfl⟩
  refine ⟨coeff 0 p, Subtype.ext ?_⟩
  have hp' : IsWeightedHomogeneous gtWeight p 0 := (mem_weightedHomogeneousSubmodule _ _ _ _).1 hp
  have e : p = C (coeff 0 p) := by
    conv_lhs => rw [← hp'.weightedHomogeneousComponent_same]
    exact weightedHomogeneousComponent_zero _ (fun i => by fin_cases i <;> simp [gtWeight])
  change algebraMap ℚ gtRing (coeff 0 p) = Ideal.Quotient.mkₐ ℚ gtIdeal p
  conv_rhs => rw [e]
  exact ((Ideal.Quotient.mkₐ ℚ gtIdeal).commutes _).symm

instance : IsScalarTower ℚ (gtGrading 0) gtRing :=
  IsScalarTower.of_algebraMap_eq (R := ℚ) (S := gtGrading 0) (A := gtRing) fun _ => rfl

instance : Algebra.FiniteType (gtGrading 0) gtRing :=
  Algebra.FiniteType.of_restrictScalars_finiteType ℚ (gtGrading 0) gtRing

/-- The weighted projective curve `Proj gtRing` over `Spec ℚ`. -/
def gtCurve : Over (Spec (.of ℚ)) :=
  Over.mk (Proj.toSpecZero gtGrading ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (gtGrading 0))))

theorem gtCurve_isProper : IsProper gtCurve.hom := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap ℚ (gtGrading 0)))) :=
    IsClosedImmersion.spec_of_surjective _ algebraMap_gtGrading_zero_surjective
  change IsProper (Proj.toSpecZero gtGrading ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (gtGrading 0))))
  infer_instance

open HomogeneousLocalization AlgebraicGeometry.Scheme.PoonenGenusTwoExample

/-- `X₀, X₁, Y` in `gtRing`. -/
abbrev gtGen (k : Fin 3) : gtRing := Ideal.Quotient.mk gtIdeal (X k)

theorem gtGen_mem (k : Fin 3) : gtGen k ∈ gtGrading (gtWeight k) :=
  mk_mem_quotGrading _ _ (X_mem_gtPolyGrading k)

/-- `(i, j)` is `(0, 1)` or `(1, 0)`: the chart `D₊(X_i)` with coordinate `X_j / X_i`. -/
def IsChartPair (i j : Fin 3) : Prop := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)

variable {i j : Fin 3} (h : IsChartPair i j)

include h in
theorem IsChartPair.gen_fst_mem : gtGen i ∈ gtGrading 1 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact gtGen_mem 0
  · exact gtGen_mem 1

include h in
theorem IsChartPair.gen_snd_mem : gtGen j ∈ gtGrading 1 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact gtGen_mem 1
  · exact gtGen_mem 0

include h in
theorem IsChartPair.rel :
    gtGen 2 ^ 2 = (gtGen j ^ 2 + gtGen i ^ 2) * (gtGen j ^ 4 + gtGen i ^ 4) := by
  have h0 : Ideal.Quotient.mk gtIdeal gtRel = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  simp only [gtRel, gtSextic, map_sub, map_mul, map_add, map_pow] at h0
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linear_combination h0

/-- `X_j / X_i`. -/
def chartX : Away gtGrading (gtGen i) :=
  Away.mk gtGrading h.gen_fst_mem 1 (gtGen j) (by simpa using h.gen_snd_mem)

/-- `Y / X_i³`. -/
def chartY : Away gtGrading (gtGen i) :=
  Away.mk gtGrading h.gen_fst_mem 3 (gtGen 2) (by simpa [gtWeight] using gtGen_mem 2)

theorem chart_rel : chartY h ^ 2 = (chartX h ^ 2 + 1) * (chartX h ^ 4 + 1) := by
  apply val_injective
  have hu : IsUnit (algebraMap gtRing (Localization.Away (gtGen i)) (gtGen i)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have hx : (chartX h).val * algebraMap _ (Localization.Away (gtGen i)) (gtGen i) =
      algebraMap _ _ (gtGen j) := by
    rw [chartX, Away.val_mk, Localization.mk_eq_mk']
    simpa using IsLocalization.mk'_spec (Localization.Away (gtGen i)) (gtGen j)
      (⟨gtGen i ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (gtGen i))
  have hy : (chartY h).val * algebraMap _ (Localization.Away (gtGen i)) (gtGen i) ^ 3 =
      algebraMap _ _ (gtGen 2) := by
    rw [chartY, Away.val_mk, Localization.mk_eq_mk']
    have := IsLocalization.mk'_spec (Localization.Away (gtGen i)) (gtGen 2)
      (⟨gtGen i ^ 3, ⟨3, rfl⟩⟩ : Submonoid.powers (gtGen i))
    rw [map_pow] at this
    exact this
  rw [val_pow, val_mul, val_add, val_add, val_pow, val_pow, val_one]
  apply (hu.pow 6).mul_left_cancel
  have e := congrArg (algebraMap gtRing (Localization.Away (gtGen i))) h.rel
  simp only [map_pow, map_mul, map_add] at e
  rw [← hx, ← hy] at e
  linear_combination e

/-- `ℚ → Γ(D₊(X_i))`. -/
def gtChartBase (i : Fin 3) : ℚ →+* Away gtGrading (gtGen i) :=
  (fromZeroRingHom gtGrading _).comp (algebraMap ℚ (gtGrading 0))

/-- `CoordRingU → Γ(D₊(X_i))`, `x ↦ X_j / X_i`, `y ↦ Y / X_i³`. -/
def gtChartHom : CoordRingU →+* Away gtGrading (gtGen i) :=
  Ideal.Quotient.lift _ (eval₂Hom (gtChartBase i) ![chartX h, chartY h]) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul]
    convert mul_zero _
    simp [chart_rel h]

/-- The values `X_i ↦ 1`, `X_j ↦ x`, `Y ↦ y` of the dehomogenisation. -/
def dehomVals (i j : Fin 3) : Fin 3 → CoordRingU := fun k =>
  if k = i then 1 else if k = j then Ideal.Quotient.mk _ (X 0) else Ideal.Quotient.mk _ (X 1)

theorem coordRingU_rel : (Ideal.Quotient.mk _ (X 1) : CoordRingU) ^ 2 =
    (Ideal.Quotient.mk _ (X 0) ^ 2 + 1) * (Ideal.Quotient.mk _ (X 0) ^ 4 + 1) := by
  have h0 : (Ideal.Quotient.mk _ (X 1 ^ 2 - (X 0 ^ 2 + 1) * (X 0 ^ 4 + 1)) : CoordRingU) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  simp only [map_sub, map_mul, map_add, map_pow, map_one] at h0
  linear_combination h0

/-- Dehomogenisation `gtRing → CoordRingU` at `X_i = 1`. -/
def gtDehom : gtRing →+* CoordRingU :=
  Ideal.Quotient.lift _ (eval₂Hom (algebraMap ℚ CoordRingU) (dehomVals i j)) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul]
    convert mul_zero _
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [gtRel, gtSextic, dehomVals] <;> linear_combination coordRingU_rel

theorem gtDehom_gen (k : Fin 3) : gtDehom h (gtGen k) = dehomVals i j k := by
  simp [gtDehom]

/-- `Γ(D₊(X_i)) → CoordRingU`: dehomogenise. -/
def gtChartInv : Away gtGrading (gtGen i) →+* CoordRingU :=
  (IsLocalization.Away.lift (S := Localization.Away (gtGen i)) (gtGen i) (g := gtDehom h)
    (by rw [gtDehom_gen, dehomVals, if_pos rfl]; exact isUnit_one)).comp
    (algebraMap (Away gtGrading (gtGen i)) (Localization.Away (gtGen i)))

theorem gtChartInv_mk {n : ℕ} {x : gtRing} (hx : x ∈ gtGrading (n • 1)) :
    gtChartInv h (Away.mk gtGrading h.gen_fst_mem n x hx) = gtDehom h x := by
  rw [gtChartInv, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    Localization.mk_eq_mk']
  simp only [IsLocalization.Away.lift]
  rw [IsLocalization.lift_mk'_spec]
  simp [gtDehom_gen, dehomVals]

theorem gtChartInv_comp_gtChartHom : (gtChartInv h).comp (gtChartHom h) = RingHom.id _ := by
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun r => ?_) (fun k => ?_))
  · exact RingHom.congr_fun (Subsingleton.elim (((gtChartInv h).comp (gtChartHom h)).comp
      ((Ideal.Quotient.mk _).comp C)) ((Ideal.Quotient.mk _).comp C)) r
  · have hij : i ≠ j ∧ (2 : Fin 3) ≠ i ∧ (2 : Fin 3) ≠ j := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    fin_cases k
    · simp [gtChartHom, chartX, gtChartInv_mk, gtDehom_gen, dehomVals, hij.1.symm]
    · simp [gtChartHom, chartY, gtChartInv_mk, gtDehom_gen, dehomVals, hij.2.1, hij.2.2]

omit h in
/-- `X₀, X₁, Y` generate `gtRing` over its degree-zero part. -/
theorem adjoin_gtGen : Algebra.adjoin (gtGrading 0) (Set.range gtGen) = ⊤ := by
  have h1 : Algebra.adjoin ℚ (Set.range gtGen) = ⊤ := by
    have := congrArg (Subalgebra.map (Ideal.Quotient.mkₐ ℚ gtIdeal))
      (MvPolynomial.adjoin_range_X (R := ℚ) (σ := Fin 3))
    rw [AlgHom.map_adjoin, Algebra.map_top,
      (AlgHom.range_eq_top _).2 (Ideal.Quotient.mkₐ_surjective ℚ _), ← Set.range_comp] at this
    exact this
  refine eq_top_iff.2 fun z _ => ?_
  have hz : z ∈ Algebra.adjoin ℚ (Set.range gtGen) := by rw [h1]; exact Algebra.mem_top
  have hle : Algebra.adjoin ℚ (Set.range gtGen) ≤
      (Algebra.adjoin (gtGrading 0) (Set.range gtGen)).restrictScalars ℚ :=
    Algebra.adjoin_le Algebra.subset_adjoin
  exact hle hz

theorem gtChartHom_surjective : Function.Surjective (gtChartHom h) := by
  have key := Away.adjoin_mk_prod_pow_eq_top h.gen_fst_mem (Fin 3) gtGen adjoin_gtGen gtWeight
    gtGen_mem
  let T : Subalgebra (gtGrading 0) (Away gtGrading (gtGen i)) :=
    { (gtChartHom h).range with
      algebraMap_mem' := fun r => by
        obtain ⟨c, rfl⟩ := algebraMap_gtGrading_zero_surjective r
        exact ⟨Ideal.Quotient.mk _ (C c), by
          simp only [gtChartHom, Ideal.Quotient.lift_mk, coe_eval₂Hom, eval₂_C, gtChartBase,
            RingHom.comp_apply]
          rfl⟩ }
  have hle : ⊤ ≤ T := by
    rw [← key, Algebra.adjoin_le_iff]
    rintro _ ⟨a, ai, hai, -, rfl⟩
    refine ⟨Ideal.Quotient.mk _ (X 0 ^ ai j * X 1 ^ ai 2), ?_⟩
    apply val_injective
    rw [show gtChartHom h (Ideal.Quotient.mk _ (X 0 ^ ai j * X 1 ^ ai 2)) =
      chartX h ^ ai j * chartY h ^ ai 2 by simp [gtChartHom]]
    rw [val_mul, val_pow, val_pow, chartX, chartY, Away.val_mk, Away.val_mk, Away.val_mk,
      Localization.mk_pow, Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    have ha : a = ai 0 + ai 1 + 3 * ai 2 := by
      simp [Fin.sum_univ_three, gtWeight] at hai; omega
    subst ha
    simp only [Fin.prod_univ_three]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> ring
  exact fun z => ⟨_, (hle (Algebra.mem_top (x := z))).choose_spec⟩

/-- `CoordRingU ≅ Γ(D₊(X_i))`. -/
def gtChartEquiv : CoordRingU ≃+* Away gtGrading (gtGen i) :=
  RingEquiv.ofBijective (gtChartHom h)
    ⟨Function.LeftInverse.injective (g := gtChartInv h)
      (RingHom.congr_fun (gtChartInv_comp_gtChartHom h)), gtChartHom_surjective h⟩

/-- `Spec A` as an object of `Over (Spec R)`. -/
local notation "𝒮[" R ", " A "]" => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))

theorem isChartPair_one_zero : IsChartPair 1 0 := Or.inr ⟨rfl, rfl⟩

theorem isChartPair_zero_one : IsChartPair 0 1 := Or.inl ⟨rfl, rfl⟩

theorem gtChartBase_eq :
    gtChartBase i = (gtChartEquiv h).toRingHom.comp (algebraMap ℚ CoordRingU) :=
  Subsingleton.elim _ _

/-- `D₊(X₀) ∪ D₊(X₁) = Proj gtRing`: `Y² = F(X₀, X₁)`, so `Y ∉ 𝔭` forces `X₀ ∉ 𝔭` or `X₁ ∉ 𝔭`. -/
theorem iSup_basicOpen_gtGen_eq_top :
    ⨆ k : Fin 2, Proj.basicOpen gtGrading (gtGen k.castSucc) = ⊤ := by
  have h3 := Proj.iSup_basicOpen_eq_top' gtGrading gtGen (fun k => ⟨_, gtGen_mem k⟩) adjoin_gtGen
  refine top_le_iff.1 fun x _ => ?_
  have hx := (top_le_iff.2 h3) (Set.mem_univ x)
  rw [TopologicalSpace.Opens.mem_iSup] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  fin_cases k
  · exact ⟨0, hk⟩
  · exact ⟨1, hk⟩
  · by_contra hne
    simp only [not_exists] at hne
    have h0 : gtGen 0 ∈ x.asHomogeneousIdeal := by by_contra hc; exact hne 0 hc
    have h1 : gtGen 1 ∈ x.asHomogeneousIdeal := by by_contra hc; exact hne 1 hc
    apply hk
    change gtGen 2 ∈ x.asHomogeneousIdeal
    refine x.isPrime.mem_of_pow_mem 2 ?_
    rw [isChartPair_zero_one.rel]
    exact Ideal.mul_mem_right _ _ (add_mem (Ideal.pow_mem_of_mem _ h1 2 two_pos)
      (Ideal.pow_mem_of_mem _ h0 2 two_pos))

instance : IsIso (CommRingCat.ofHom (gtChartEquiv isChartPair_one_zero).symm.toRingHom) :=
  (gtChartEquiv isChartPair_one_zero).symm.toCommRingCatIso.isIso_hom

/-- `U = Spec CoordRingU ≅ D₊(X₁) ⊆ Proj gtRing`, `x = X₀ / X₁`, `y = Y / X₁³`. -/
def gtCurveIncl : 𝒮[ℚ, CoordRingU] ⟶ gtCurve :=
  Over.homMk (Spec.map (CommRingCat.ofHom (gtChartEquiv isChartPair_one_zero).symm.toRingHom) ≫
    Proj.awayι gtGrading (gtGen 1) isChartPair_one_zero.gen_fst_mem one_pos) (by
    change (_ ≫ _) ≫ Proj.toSpecZero gtGrading ≫ _ = _
    rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (Subsingleton.elim _ _)))

theorem gtCurveIncl_isOpenImmersion : IsOpenImmersion gtCurveIncl.left := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (gtChartEquiv isChartPair_one_zero).symm.toRingHom)) := inferInstance
  have h2 := Proj.instIsOpenImmersionAwayι gtGrading (gtGen 1)
    isChartPair_one_zero.gen_fst_mem one_pos
  change IsOpenImmersion (_ ≫ _)
  exact @IsOpenImmersion.comp _ _ _ _ _ this h2

/-- `Proj gtRing` is smooth over `ℚ` once `CoordRingU` is (both charts are `≅ CoordRingU`). -/
theorem gtCurve_smooth_of (hU : (algebraMap ℚ CoordRingU).Smooth) : Smooth gtCurve.hom := by
  have hloc : IsZariskiLocalAtSource @Smooth.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{0}) (Q := RingHom.Smooth)
  change Smooth (Proj.toSpecZero gtGrading ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (gtGrading 0))))
  refine (@IsZariskiLocalAtSource.iff_of_iSup_eq_top _ hloc _ _ _ _ _
    iSup_basicOpen_gtGen_eq_top).2 fun k => ?_
  have hk : IsChartPair k.castSucc k.rev.castSucc := by
    fin_cases k
    · exact isChartPair_zero_one
    · exact isChartPair_one_zero
  have e : (Proj.basicOpen gtGrading (gtGen k.castSucc)).ι =
      (Proj.basicOpenIsoSpec gtGrading _ hk.gen_fst_mem one_pos).hom ≫
        Proj.awayι gtGrading (gtGen k.castSucc) hk.gen_fst_mem one_pos := by
    rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
  rw [e, Category.assoc]
  have key : Smooth (Proj.awayι gtGrading (gtGen k.castSucc) hk.gen_fst_mem one_pos ≫
      Proj.toSpecZero gtGrading ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℚ (gtGrading 0)))) := by
    rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
    refine (@HasRingHomProperty.Spec_iff _ _ instHasRingHomPropertySmoothSmooth _ _ _).2 ?_
    change (gtChartBase k.castSucc).Smooth
    rw [gtChartBase_eq hk]
    exact RingHom.Smooth.comp hU (RingHom.Smooth.of_bijective (RingEquiv.bijective _))
  let := hloc
  exact IsZariskiLocalAtSource.comp key _

/-- `Y² − (X² + 1)(X⁴ + 1)` in `ℚ[X][Y]`. -/
def sexticBivariate : Polynomial (Polynomial ℚ) :=
  Polynomial.X ^ 2 - Polynomial.C ((Polynomial.X ^ 2 + 1) * (Polynomial.X ^ 4 + 1))

theorem sexticBivariate_monic : sexticBivariate.Monic :=
  Polynomial.monic_X_pow_sub_C _ two_ne_zero

/-- `Y² − (X² + 1)(X⁴ + 1)` is irreducible: a root `b ∈ ℚ[X]` would give `b(2)² = 85`. -/
theorem sexticBivariate_irreducible : Irreducible sexticBivariate := by
  have hd : sexticBivariate.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
  rw [sexticBivariate_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hd])
    (by rw [hd]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun b hb => ?_
  rw [Polynomial.mem_roots sexticBivariate_monic.ne_zero, Polynomial.IsRoot, sexticBivariate,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at hb
  have h85 : Polynomial.eval 2 b ^ 2 = 85 := by
    have := congrArg (Polynomial.eval (2 : ℚ)) hb
    simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one] at this
    rw [this]; norm_num
  have hsq : IsSquare ((85 : ℕ) : ℚ) := ⟨Polynomial.eval 2 b, by push_cast; rw [← h85]; ring⟩
  obtain ⟨r, hr⟩ := Rat.isSquare_natCast_iff.1 hsq
  have : r ≤ 9 := by nlinarith
  interval_cases r <;> omega

theorem equivMvPolynomial_sexticBivariate :
    Polynomial.Bivariate.equivMvPolynomial ℚ sexticBivariate =
      X 1 ^ 2 - (X 0 ^ 2 + 1) * (X 0 ^ 4 + 1) := by
  simp [sexticBivariate, Polynomial.Bivariate.equivMvPolynomial_X,
    Polynomial.Bivariate.equivMvPolynomial_C_X]

instance coordRingU_isDomain : IsDomain CoordRingU := by
  have hp : Prime (X 1 ^ 2 - (X 0 ^ 2 + 1) * (X 0 ^ 4 + 1) : MvPolynomial (Fin 2) ℚ) := by
    rw [← equivMvPolynomial_sexticBivariate,
      MulEquiv.prime_iff (Polynomial.Bivariate.equivMvPolynomial ℚ)]
    exact UniqueFactorizationMonoid.irreducible_iff_prime.1 sexticBivariate_irreducible
  rw [Ideal.Quotient.isDomain_iff_prime, Ideal.span_singleton_prime hp.ne_zero]
  exact hp

/-- The point `(x, y) = (1, 2)` of `U`. -/
def coordRingUEval : CoordRingU →+* ℚ :=
  Ideal.Quotient.lift _ (eval₂Hom (RingHom.id ℚ) ![1, 2]) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul]
    convert mul_zero _
    simp
    norm_num

theorem coordRingU_x_ne_zero : (Ideal.Quotient.mk _ (X 0) : CoordRingU) ≠ 0 := by
  intro h0
  have := congrArg coordRingUEval h0
  simp [coordRingUEval] at this

theorem gtChartInv_isLocalizationElem :
    gtChartInv isChartPair_one_zero (Away.isLocalizationElem isChartPair_one_zero.gen_fst_mem
      isChartPair_zero_one.gen_fst_mem) = Ideal.Quotient.mk _ (X 0) :=
  (gtChartInv_mk isChartPair_one_zero _).trans (by simp [gtDehom_gen, dehomVals])

/-- `D₊(X₁) ≅ U` is dense: `D₊(X₀) ≅ Spec CoordRingU` is irreducible and meets `D₊(X₁)` (in the
generic point of `D₊(X₁)`, where `X₀ / X₁ = x ≠ 0`), and `D₊(X₀) ∪ D₊(X₁)` is everything. -/
theorem gtCurveIncl_isDominant : IsDominant gtCurveIncl.left := by
  have h10 := isChartPair_one_zero
  have h01 := isChartPair_zero_one
  haveI : IsDomain (Away gtGrading (gtGen 0)) := Function.Injective.isDomain
    (gtChartEquiv h01).symm.toRingHom (gtChartEquiv h01).symm.injective
  haveI : IsDomain (Away gtGrading (gtGen 1)) := Function.Injective.isDomain
    (gtChartEquiv h10).symm.toRingHom (gtChartEquiv h10).symm.injective
  set ι0 := Proj.awayι gtGrading (gtGen 0) h01.gen_fst_mem one_pos
  set ι1 := Proj.awayι gtGrading (gtGen 1) h10.gen_fst_mem one_pos
  have r0 : Set.range ι0.base = (Proj.basicOpen gtGrading (gtGen 0) : Set _) := by
    rw [← Proj.opensRange_awayι gtGrading (gtGen 0) h01.gen_fst_mem one_pos]
    rfl
  have r1 : Set.range ι1.base = (Proj.basicOpen gtGrading (gtGen 1) : Set _) := by
    rw [← Proj.opensRange_awayι gtGrading (gtGen 1) h10.gen_fst_mem one_pos]
    rfl
  have hirr : IsIrreducible (Set.range ι0.base) := by
    haveI : IrreducibleSpace (PrimeSpectrum (Away gtGrading (gtGen 0))) := inferInstance
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (PrimeSpectrum (Away gtGrading (gtGen 0)))).image _
      ι0.base.hom.continuous.continuousOn
  let gp : PrimeSpectrum (Away gtGrading (gtGen 1)) := ⟨⊥, Ideal.isPrime_bot⟩
  have hgp : ι1.base gp ∈ Proj.basicOpen gtGrading (gtGen 0) := by
    have e := Proj.awayι_preimage_basicOpen gtGrading h10.gen_fst_mem one_pos
      h01.gen_fst_mem one_pos
    change gp ∈ ι1 ⁻¹ᵁ Proj.basicOpen gtGrading (gtGen 0)
    rw [e]
    change _ ∉ (⊥ : Ideal _)
    rw [Ideal.mem_bot]
    intro h0
    apply coordRingU_x_ne_zero
    rw [← gtChartInv_isLocalizationElem, h0, map_zero]
  have hdense : Dense (Set.range ι1.base) := by
    rw [dense_iff_inter_open]
    rintro U hU ⟨z, hz⟩
    have hcov := (top_le_iff.2 iSup_basicOpen_gtGen_eq_top) (Set.mem_univ z)
    rw [TopologicalSpace.Opens.mem_iSup] at hcov
    obtain ⟨k, hk⟩ := hcov
    fin_cases k
    · change z ∈ Proj.basicOpen gtGrading (gtGen 0) at hk
      have hz0 : z ∈ Set.range ι0.base := by rw [r0]; exact hk
      have hgp0 : ι1.base gp ∈ Set.range ι0.base := by rw [r0]; exact hgp
      have hgp1 : ι1.base gp ∈ (Proj.basicOpen gtGrading (gtGen 1) : Set _) := by
        rw [← r1]; exact ⟨gp, rfl⟩
      obtain ⟨w, -, hwU, hw1⟩ := hirr.2 U _ hU (Proj.basicOpen gtGrading (gtGen 1)).isOpen
        ⟨z, hz0, hz⟩ ⟨_, hgp0, hgp1⟩
      exact ⟨w, hwU, by rw [r1]; exact hw1⟩
    · change z ∈ Proj.basicOpen gtGrading (gtGen 1) at hk
      exact ⟨z, hz, by rw [r1]; exact hk⟩
  have : IsDominant ι1 := ⟨hdense⟩
  have hiso : IsDominant (Spec.map (CommRingCat.ofHom
    (gtChartEquiv isChartPair_one_zero).symm.toRingHom)) := inferInstance
  change IsDominant (_ ≫ _)
  exact @instIsDominantCompScheme _ _ _ _ _ hiso this

/-- The relation `y² − (x² + 1)(x⁴ + 1)`, indexed by `Unit`. -/
def relU : Unit → MvPolynomial (Fin 2) ℚ := fun _ => X 1 ^ 2 - (X 0 ^ 2 + 1) * (X 0 ^ 4 + 1)

/-- `CoordRingU` with its ideal written as `span (range relU)`. -/
abbrev RingU' : Type := MvPolynomial (Fin 2) ℚ ⧸ Ideal.span (Set.range relU)

/-- The naive presentation of `RingU'`, the relation differentiated in the variable `k`. -/
noncomputable def presU (k : Fin 2) : Algebra.PreSubmersivePresentation ℚ RingU' (Fin 2) Unit where
  __ := Algebra.Presentation.naive (v := relU)
  map _ := k
  map_inj _ _ _ := rfl

theorem presU_jacobian (k : Fin 2) :
    (presU k).jacobian = Ideal.Quotient.mk _ (pderiv k (relU ())) := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_unique,
    Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  rfl

/-- `RingU'` localized at a Jacobian `∂ relU / ∂ X_k` is standard smooth over `ℚ`. -/
theorem smooth_away_presU_jacobian (k : Fin 2) :
    Algebra.Smooth ℚ (Localization.Away (presU k).jacobian) := by
  let Q := Algebra.PreSubmersivePresentation.localizationAway
    (Localization.Away (presU k).jacobian) (presU k).jacobian
  let P := Q.comp (presU k)
  have hP : IsUnit P.jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    exact (IsLocalization.Away.algebraMap_isUnit _).mul (IsLocalization.Away.algebraMap_isUnit _)
  have : Algebra.IsStandardSmooth ℚ (Localization.Away (presU k).jacobian) :=
    ⟨⟨_, _, inferInstance, inferInstance, ⟨⟨P, hP⟩⟩⟩⟩
  infer_instance

theorem ringU'_rel : (Ideal.Quotient.mk _ (X 1) : RingU') ^ 2 =
    (Ideal.Quotient.mk _ (X 0) ^ 2 + 1) * (Ideal.Quotient.mk _ (X 0) ^ 4 + 1) := by
  have h0 : (Ideal.Quotient.mk _ (relU ()) : RingU') = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨(), rfl⟩)
  simp only [relU, map_sub, map_mul, map_add, map_pow, map_one] at h0
  linear_combination h0

/-- The Jacobians generate the unit ideal: `(8 − 6x²) f + (x³ − x) f' = 8` and `f = y²`. -/
theorem presU_jacobian_span :
    (Ideal.Quotient.mk _ (X 0) - Ideal.Quotient.mk _ (X 0) ^ 3 : RingU') * (presU 0).jacobian +
      ((4 - 3 * Ideal.Quotient.mk _ (X 0) ^ 2) * Ideal.Quotient.mk _ (X 1)) * (presU 1).jacobian =
      8 := by
  rw [presU_jacobian, presU_jacobian]
  simp [relU, map_ofNat]
  linear_combination (8 - 6 * (Ideal.Quotient.mk _ (X 0) : RingU') ^ 2) * ringU'_rel

instance : Algebra.FinitePresentation ℚ RingU' :=
  Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range _))

instance ringU'_smooth : Algebra.Smooth ℚ RingU' := by
  refine (Algebra.smooth_iff _ _).2 ⟨?_, inferInstance⟩
  refine (Algebra.smoothLocus_eq_univ_iff).1 (Set.eq_univ_of_forall fun p => ?_)
  by_cases h0 : (presU 0).jacobian ∈ p.asIdeal
  · by_cases h1 : (presU 1).jacobian ∈ p.asIdeal
    · have h8 : (8 : RingU') ∈ p.asIdeal := presU_jacobian_span ▸
        add_mem (p.asIdeal.mul_mem_left _ h0) (p.asIdeal.mul_mem_left _ h1)
      have hu : IsUnit (8 : RingU') := by
        have := (isUnit_iff_ne_zero.2 (by norm_num : (8 : ℚ) ≠ 0)).map (algebraMap ℚ RingU')
        rwa [map_ofNat] at this
      exact absurd (p.asIdeal.eq_top_of_isUnit_mem h8 hu) p.isPrime.ne_top
    · exact (Algebra.basicOpen_subset_smoothLocus_iff_smooth.2 (smooth_away_presU_jacobian 1)) h1
  · exact (Algebra.basicOpen_subset_smoothLocus_iff_smooth.2 (smooth_away_presU_jacobian 0)) h0

theorem coordRingU_smooth : (algebraMap ℚ CoordRingU).Smooth := by
  have e : RingU' ≃ₐ[ℚ] CoordRingU := Ideal.quotientEquivAlgOfEq ℚ (by
    change Ideal.span (Set.range fun _ : Unit => X 1 ^ 2 - (X 0 ^ 2 + 1) * (X 0 ^ 4 + 1)) = _
    rw [Set.range_const])
  have : Algebra.Smooth ℚ CoordRingU := Algebra.Smooth.of_equiv e
  exact RingHom.smooth_algebraMap.2 this

/-- The genus 2 curve `X ⊇ U` of Poonen §8.3.1, `y² = (x² + 1)(x⁴ + 1)`: the weighted projective
curve `Proj ℚ[X₀, X₁, Y]/(Y² − (X₀² + X₁²)(X₀⁴ + X₁⁴))` (weights `1, 1, 3`) is proper over `ℚ`,
smooth (both charts `D₊(X₀)`, `D₊(X₁)` are `≅ Spec CoordRingU`, smooth by the Jacobian criterion),
and contains `U = Spec CoordRingU ≅ D₊(X₁)` (`x = X₀ / X₁`, `y = Y / X₁³`) as a dense open. -/
def genusTwoCompletion : AlgebraicGeometry.Scheme.PoonenGenusTwoExample.CurveX where
  obj := gtCurve
  incl := gtCurveIncl
  isOpenImmersion := gtCurveIncl_isOpenImmersion
  isDominant := gtCurveIncl_isDominant
  isProper := gtCurve_isProper
  smooth := gtCurve_smooth_of coordRingU_smooth

end GenusTwo

end NT.Witnesses.NumberTheory.RationalPoints.EtaleObstruction
