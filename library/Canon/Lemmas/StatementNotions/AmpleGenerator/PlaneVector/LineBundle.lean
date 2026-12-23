import Canon.Lemmas.StatementNotions.AmpleGenerator.AffineSpace
import Canon.Lemmas.StatementNotions.AmpleGenerator.PlaneVector.Basic
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# Line bundles on the stack of vectors in the plane

Every line bundle on the stack is given by a power of the determinants. It has a generator on affine
space, from which all families come. The two generators on the product with the group of invertible
matrices differ by a unit there, which is a multiple of a power of the determinant.

## Main definitions

* `StatementNotions.PlaneVector.universal k ι`: the coordinates of affine space.
* `StatementNotions.PlaneVector.matrixPair k ι`: these on the product with the group of matrices.

## Main results

* `StatementNotions.PlaneVector.exists_hasCocycle`: the line bundles on the stack.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry StackModule Matrix

noncomputable section

namespace StatementNotions

open Scheme.Modules hiding pullback

namespace PlaneVector

/-- The determinant of a matrix of four variables is a prime element. -/
theorem prime_det {k σ : Type*} [Field k] (x : Fin 2 × Fin 2 ↪ σ) :
    Prime (Matrix.of fun i j => (MvPolynomial.X (x (i, j)) : MvPolynomial σ k)).det := by
  have h : (Matrix.of fun i j => (MvPolynomial.X (x (i, j)) : MvPolynomial σ k)).det =
      MvPolynomial.X (x (1, 1)) * MvPolynomial.X (x (0, 0)) +
        -(MvPolynomial.X (x (0, 1)) * MvPolynomial.X (x (1, 0))) := by
    rw [det_fin_two]
    simp [sub_eq_add_neg, mul_comm]
  rw [h]
  refine (MvPolynomial.irreducible_mul_X_add _ _ _ (MvPolynomial.X_ne_zero _) ?_ ?_ ?_).prime
  · simp
  · classical
    rw [MvPolynomial.vars_neg]
    exact fun h => by simpa using MvPolynomial.vars_mul _ _ h
  · rw [(MvPolynomial.X_prime (R := k)).irreducible.isRelPrime_iff_not_dvd, dvd_neg]
    exact fun h => by simpa using (MvPolynomial.X_prime (R := k)).dvd_or_dvd h

variable {k ι : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] {a : PlaneVector k ι}

/-- Elements of a ring, as functions on its spectrum. -/
abbrev ofRing (x : ι → R) (v : Fin 2 → R) : PlaneVector k ι :=
  ⟨ScaledFunction.ofRing x, fun i => (Scheme.ΓSpecIso (CommRingCat.of R)).inv (v i)⟩

/-- A map to a spectrum is given by a map of rings. -/
theorem exists_toOfRing {x : ι → R} {v : Fin 2 → R} (ρ : R →+* Γ(a.base.left, ⊤))
    (hρ : ρ.comp (algebraMap k R) = ScaledFunction.scalarHom a.base)
    (g : GL (Fin 2) Γ(a.base.left, ⊤)) (hx : ∀ i, ρ (x i) = g.det * a.val i)
    (hv : ∀ i, ρ (v i) = (g.val *ᵥ a.vec) i) :
    ∃ f : a ⟶ ofRing x v, f.mat = g ∧
      ∀ r, pullFunction f.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) = ρ r := by
  obtain ⟨f, -, hf⟩ := ScaledFunction.exists_toOfRing (a := a.toScaledFunction) ρ hρ g.det hx
  exact ⟨⟨f.map, g, fun i => (hf _).trans (hx i), fun i => (hf _).trans (hv i)⟩, rfl, hf⟩

/-- Maps to a spectrum are determined by the inverse images of the elements. -/
theorem hom_ofRing_ext {x : ι → R} {v : Fin 2 → R} {f g : a ⟶ ofRing x v} (hm : f.mat = g.mat)
    (h : ∀ r, pullFunction f.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) =
      pullFunction g.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) : f = g :=
  Hom.ext (congrArg ScaledFunction.Hom.map (ScaledFunction.hom_ofRing_ext (f := toScaled.map f)
    (g := toScaled.map g) (congrArg GeneralLinearGroup.det hm) h)) hm

variable (k ι) in
/-- The coordinates of affine space. -/
def universal : PlaneVector k ι :=
  ofRing (R := MvPolynomial (ι ⊕ Fin 2) k) (fun i => .X (.inl i)) fun i => .X (.inr i)

variable (a) in
/-- For every invertible matrix there is one map to affine space. -/
theorem existsUnique_toUniversal (g : GL (Fin 2) Γ(a.base.left, ⊤)) :
    ∃! f : a ⟶ universal k ι, f.mat = g := by
  obtain ⟨ρ, hX, hC⟩ : ∃ ρ : MvPolynomial (ι ⊕ Fin 2) k →+* Γ(a.base.left, ⊤),
      (∀ j, ρ (.X j) = Sum.elim (fun i => g.det * a.val i) (g.val *ᵥ a.vec) j) ∧
        ρ.comp (algebraMap k _) = ScaledFunction.scalarHom a.base :=
    ⟨MvPolynomial.eval₂Hom (ScaledFunction.scalarHom a.base) _,
      fun _ => MvPolynomial.eval₂Hom_X' _ _ _, RingHom.ext fun _ => MvPolynomial.eval₂Hom_C _ _ _⟩
  obtain ⟨f, hf, -⟩ := exists_toOfRing (a := a) ρ hC g (fun i => hX (.inl i)) fun i => hX (.inr i)
  have key (f : a ⟶ universal k ι) (hf : f.mat = g) (r : MvPolynomial (ι ⊕ Fin 2) k) :
      pullFunction f.map ((Scheme.ΓSpecIso (CommRingCat.of _)).inv r) = ρ r := by
    have h : (pullFunction f.map).comp (Scheme.ΓSpecIso (CommRingCat.of _)).inv.hom = ρ := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) ?_
      · refine Eq.trans ?_ congr($(hC) c).symm
        exact (congrArg _ (ScaledFunction.scalarHom_ofRing (fun _ : PEmpty => 0) c).symm).trans
          (ScaledFunction.pullFunction_scalarHom f.map c)
      · subst hf
        rintro (i | i)
        · exact (f.pull_val i).trans (hX (.inl i)).symm
        · exact (f.pull_vec i).trans (hX (.inr i)).symm
    exact congr($h r)
  exact ⟨f, hf, fun f' hf' => hom_ofRing_ext (hf'.trans hf.symm) fun r =>
    (key f' hf' r).trans (key f hf r).symm⟩

section MatrixPair

variable (k ι) in
/-- The polynomials in the coordinates of affine space and the entries of a matrix. -/
abbrev PairPolynomial : Type u := MvPolynomial ((ι ⊕ Fin 2) ⊕ Fin 2 × Fin 2) k

variable (k ι) in
/-- The matrix of variables. -/
def genericMatrix : Matrix (Fin 2) (Fin 2) (PairPolynomial k ι) :=
  .of fun i j => .X (.inr (i, j))

variable (k ι) in
/-- The functions on the product of affine space with the group of invertible matrices. -/
abbrev PairRing : Type u := Localization.Away (genericMatrix k ι).det

variable (k ι) in
/-- The coordinates of affine space, on its product with the group of invertible matrices. -/
def matrixPair : PlaneVector k ι :=
  ofRing (fun i => algebraMap (PairPolynomial k ι) (PairRing k ι) (.X (.inl (.inl i))))
    fun i => algebraMap (PairPolynomial k ι) (PairRing k ι) (.X (.inl (.inr i)))

theorem isUnit_det_map_genericMatrix :
    IsUnit ((genericMatrix k ι).map (algebraMap (PairPolynomial k ι) (PairRing k ι))).det :=
  ((algebraMap (PairPolynomial k ι) (PairRing k ι)).map_det (genericMatrix k ι)) ▸
    IsLocalization.Away.algebraMap_isUnit _

variable (k ι) in
/-- The matrix of variables is invertible there. -/
def genericUnit : GL (Fin 2) (PairRing k ι) :=
  .mk'' _ isUnit_det_map_genericMatrix

variable (a) in
/-- A family and an invertible matrix come from the universal ones. -/
theorem exists_toMatrixPair (g : GL (Fin 2) Γ(a.base.left, ⊤)) : ∃ (r : a ⟶ matrixPair k ι)
    (ρ : PairRing k ι →+* Γ(a.base.left, ⊤)), r.mat = 1 ∧
      (∀ x : PairRing k ι, pullFunction r.map ((Scheme.ΓSpecIso (CommRingCat.of _)).inv x) = ρ x) ∧
      GeneralLinearGroup.map ρ (genericUnit k ι) = g := by
  obtain ⟨ρ, hX, hC⟩ : ∃ ρ : PairPolynomial k ι →+* Γ(a.base.left, ⊤),
      (∀ j, ρ (.X j) = Sum.elim (Sum.elim a.val a.vec) (fun p => g.val p.1 p.2) j) ∧
        ρ.comp (algebraMap k _) = ScaledFunction.scalarHom a.base :=
    ⟨MvPolynomial.eval₂Hom (ScaledFunction.scalarHom a.base) _,
      fun _ => MvPolynomial.eval₂Hom_X' _ _ _, RingHom.ext fun _ => MvPolynomial.eval₂Hom_C _ _ _⟩
  have hg : (genericMatrix k ι).map ρ = g.val := Matrix.ext fun i j => hX (.inr (i, j))
  have hd : IsUnit (ρ (genericMatrix k ι).det) :=
    ((ρ.map_det _).trans (congrArg Matrix.det hg)) ▸ g.det.isUnit
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : PairRing k ι →+* Γ(a.base.left, ⊤), ρ'.comp (algebraMap _ _) = ρ :=
    ⟨IsLocalization.Away.lift _ hd, IsLocalization.Away.lift_comp _ hd⟩
  subst hρ'
  obtain ⟨r, hr, hr'⟩ := exists_toOfRing (a := a) ρ'
    (x := fun i => algebraMap (PairPolynomial k ι) (PairRing k ι) (.X (.inl (.inl i))))
    (v := fun i => algebraMap (PairPolynomial k ι) (PairRing k ι) (.X (.inl (.inr i)))) hC 1
    (fun i => by simpa using hX (.inl (.inl i))) fun i => by simpa using hX (.inl (.inr i))
  exact ⟨r, ρ', hr, hr', Units.ext hg⟩

/-- The units are the multiples of the powers of the determinant by constants. -/
theorem exists_eq_mul_zpow_det (γ : (PairRing k ι)ˣ) : ∃ (c : k) (n : ℤ),
    γ.val = algebraMap k _ c * (GeneralLinearGroup.det (genericUnit k ι) ^ n).val := by
  obtain ⟨c, n, rfl⟩ :=
    ScaledFunction.exists_unit_eq_mul_zpow (prime_det (k := k) (.inr (α := ι ⊕ Fin 2))) γ
  obtain ⟨c₀, -, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 c.isUnit
  have hd : (IsLocalization.Away.algebraMap_isUnit (S := PairRing k ι) _).unit =
      GeneralLinearGroup.det (genericUnit k ι) :=
    Units.ext ((algebraMap (PairPolynomial k ι) (PairRing k ι)).map_det (genericMatrix k ι))
  exact ⟨c₀, n, congrArg₂ (· * ·) ((congrArg _ hc).trans
    (IsScalarTower.algebraMap_apply k (PairPolynomial k ι) (PairRing k ι) c₀).symm)
    (congrArg (fun u => (u ^ n).val) hd)⟩

end MatrixPair

section Bundles

variable {L : StackModule (toBase (k := k) (ι := ι))} (hL : L.IsLineBundle)

include hL in
/-- **Every line bundle on the stack is given by a power of the determinants.** -/
theorem exists_hasCocycle : ∃ n : ℤ, HasCocycle L fun f => (f.mat.det ^ n).val := by
  obtain ⟨e, he⟩ : ∃ e : Γ(L.obj (universal k ι), ⊤), IsGenerator (L.obj (universal k ι)) e :=
    exists_isGenerator_of_factorial (R := MvPolynomial (ι ⊕ Fin 2) k)
      (isInvertible_of_rank_one (hL.isLocallyFree _))
  choose T hT using fun a : PlaneVector k ι => (existsUnique_toUniversal a 1).exists
  let ψ : PairRing k ι ≃+* Γ((toBase.obj (matrixPair k ι)).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (PairRing k ι))).symm.commRingCatIsoToRingEquiv
  obtain ⟨g, hg, -⟩ := existsUnique_toUniversal (matrixPair k ι)
    (GeneralLinearGroup.map ψ.toRingHom (genericUnit k ι))
  obtain ⟨γ, hγ, h1⟩ := (isGenerator_restrictSection hL (T (matrixPair k ι)) he).exists_isUnit_smul
    (isGenerator_restrictSection hL g he)
  obtain ⟨c, n, hc⟩ := exists_eq_mul_zpow_det (Units.map ψ.symm.toRingHom.toMonoidHom hγ.unit)
  have key {a b : PlaneVector k ι} (f : a ⟶ b) : ∃ s : Γ((toBase.obj a).left, ⊤),
      s = ScaledFunction.scalarHom a.base c * (f.mat.det ^ n).val ∧
        restrictSection L f (restrictSection L (T b) e) = s • restrictSection L (T a) e := by
    obtain ⟨r, ρ, hr, hρ, hf⟩ := exists_toMatrixPair a f.mat
    have h2 : T a = r ≫ T (matrixPair k ι) := (existsUnique_toUniversal a 1).unique (hT a) <|
      (congrArg₂ (fun x y => GeneralLinearGroup.map (pullFunction r.map) x * y) (hT _) hr).trans
        ((mul_one _).trans (map_one _))
    have h3 : f ≫ T b = r ≫ g := (existsUnique_toUniversal a f.mat).unique
      ((congrArg (GeneralLinearGroup.map (pullFunction f.map) · * f.mat) (hT b)).trans
        ((congrArg (· * _) (map_one _)).trans (one_mul _)))
      ((congrArg₂ (fun x y => GeneralLinearGroup.map (pullFunction r.map) x * y) hg hr).trans
        ((mul_one _).trans (Eq.trans (Units.ext (Matrix.ext fun i j => hρ _)) hf)))
    refine ⟨(toBase.map r).left.appTop γ, ?_, ?_⟩
    · have h4 : γ = ψ (algebraMap k _ c * (GeneralLinearGroup.det (genericUnit k ι) ^ n).val) :=
        (ψ.apply_symm_apply γ).symm.trans (congrArg ψ hc)
      refine (congrArg (pullFunction r.map) h4).trans ((hρ _).trans ((map_mul ρ _ _).trans ?_))
      refine congrArg₂ (· * ·) ?_ ?_
      · exact (hρ _).symm.trans ((congrArg (pullFunction r.map)
          (ScaledFunction.scalarHom_ofRing (fun _ : PEmpty => 0) c).symm).trans
            (ScaledFunction.pullFunction_scalarHom r.map c))
      · exact congrArg Units.val ((map_zpow (Units.map ρ.toMonoidHom) _ n).trans
          (congrArg (· ^ n) ((GeneralLinearGroup.map_det ρ _).symm.trans (congrArg _ hf))))
    · rw [← restrictSection_comp f hL, h2, h3, restrictSection_comp r hL, restrictSection_comp r hL,
        ← h1, restrictSection_smul]
  refine ⟨n, fun a => restrictSection L (T a) e, fun a => isGenerator_restrictSection hL _ he,
    fun {a b} f => ?_⟩
  obtain ⟨s, rfl, h⟩ := key f
  obtain ⟨t, ht, h'⟩ := key (𝟙 a)
  have h1 : t = 1 := (isGenerator_restrictSection hL (T a) he ⊤ le_rfl).1 <| by
    dsimp only
    rw [res_self, one_smul, ← h', restrictSection_id hL]
  have h2 : ((𝟙 a : a ⟶ a).mat.det ^ n).val = 1 :=
    congrArg Units.val ((congrArg (· ^ n) (map_one _)).trans (one_zpow n))
  rw [h2, mul_one] at ht
  rw [← ht, h1] at h
  exact h.trans (congrArg (· • _) (one_mul _))

end Bundles

end PlaneVector

end StatementNotions
