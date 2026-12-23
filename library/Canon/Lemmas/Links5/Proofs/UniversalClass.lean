import Canon.Lemmas.GarsideBaxter.FiniteGeneration.GeneralLinear.Classes
import Canon.Lemmas.Links5.Proofs.FriedlanderSuslin.Coefficient
import Canon.Lemmas.Links5.Proofs.FriedlanderSuslin.FrobeniusKernel
import Canon.Lemmas.Links5.Proofs.FriedlanderSuslin.MemberNonzero

/-!
# The universal classes of Friedlander and Suslin

`GarsideBaxter.FiniteGeneration.universalClass` gives classes in the cohomology of the algebras that
act through a matrix `g` with `g ^ (p ^ (r + 1)) = 1` entry by entry, and
`GarsideBaxter.FiniteGeneration.GeneralLinear.levelClass` is the case of the Frobenius kernel of
level `r + 1` of the general linear group.  They are the matrix coefficients of one class in the
rational cohomology of `GL_n`, which for `n ≥ 2` is a universal class in the sense of
`Published5.IsUniversalClass`.

## Main definitions

* `Published5.ActsThrough c ψ`: the action `ψ` of an algebra on the representations of `GL_n` is
  given by the matrix of `c`.
* `Published5.HasUniversalCoefficients p r e`: the classes of `GarsideBaxter` are the matrix
  coefficients of `e`.

## Main statements

* `Published5.exists_hasUniversalCoefficients`: there is such a class of degree `2 p ^ r`.
* `Published5.HasUniversalCoefficients.comapHom_frobeniusKernelHom`: its coefficients on the
  Frobenius kernel of level `r + 1`.
* `Published5.HasUniversalCoefficients.isUniversalClass`: for `n ≥ 2` it is a universal class.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits TensorProduct GarsideBaxter.FiniteGeneration HopfAlgebra
  HopfAlgebra.GeneralLinearQuotient Module.GeneralLinearBasis
open scoped ModuleCat

namespace Published5

open FriedlanderSuslin

variable {k : Type u} [Field k] {n : ℕ} (p r : ℕ) [Fact p.Prime] [CharP k p]

section Twist

variable {O : Type u} [CommRing O] [HopfAlgebra k O] {g : Fin n → Fin n → O}
  (hg : FDComod.IsComatrix (k := k) g)

/-- The standard basis of a twisted representation. -/
def twistBasis : Module.Basis (Fin n) k (frobeniusTwist p r hg).carrier :=
  Pi.basisFun k (Fin n)

/-- The coaction on the standard basis. -/
theorem coact_twistBasis (j : Fin n) : (frobeniusTwist p r hg).coact (twistBasis p r hg j) =
    ∑ i, twistBasis p r hg i ⊗ₜ[k] (g i j ^ p ^ r) := by
  have h := FDComod.ofMatrix_coact_single _ (isComatrix_pow p r hg) j
  simp only [← Pi.basisFun_apply] at h
  exact h

end Twist

section Action

variable {H B : Type u} [Ring H] [HopfAlgebra k H] [CommRing B] [Bialgebra k B]
  (c : MatrixCoaction k H B (Fin n)) (hc : c.IsUnital)
  (hpow : ∀ i j, c.matrix i j ^ p ^ r = (1 : Matrix (Fin n) (Fin n) B) i j)

include hpow in
/-- The matrix is a homomorphism to the general linear group. -/
theorem exists_bialgHom_entry_eq_matrix :
    ∃ φ : CoordRing k n →ₐc[k] B, ∀ i j, φ (entry k n i j) = c.matrix i j := by
  have hc : c.matrix.map (· ^ p ^ r) = 1 := Matrix.ext hpow
  let f := GeneralLinear.Coordinate.lift (k := k) c.matrix hc
  have hf : (GeneralLinear.Coordinate.entry k (Fin n) p r).map f = c.matrix :=
    Matrix.ext fun i j => GeneralLinear.Coordinate.lift_entry _ hc i j
  let M : (Matrix (Fin n) (Fin n) B)ˣ :=
    { val := c.matrix
      inv := (GeneralLinear.Coordinate.inverseEntry k (Fin n) p r).map f
      val_inv := by
        rw [← hf, ← Matrix.map_mul, GeneralLinear.Coordinate.mul_inverseEntry]
        exact Matrix.map_one f (map_zero f) (map_one f)
      inv_val := by
        rw [← hf, ← Matrix.map_mul, GeneralLinear.Coordinate.inverseEntry_mul]
        exact Matrix.map_one f (map_zero f) (map_one f) }
  exact ⟨comatrixHom M ⟨c.comul_matrix, fun i j => (c.counit_matrix i j).trans Matrix.one_apply⟩,
    comatrixHom_entry _ _⟩

/-- The action `ψ` of an algebra on the representations of the general linear group is given by the
matrix of `c`. -/
def ActsThrough (ψ : H →ₐ[k] Hopf.Dual k (CoordRing k n)) : Prop :=
  ∃ φ : CoordRing k n →ₐ[k] B, (∀ i j, φ (entry k n i j) = c.matrix i j) ∧
    ∀ h a, ψ h a = c.functional h (φ a)

include hpow in
/-- There is an action given by the matrix. -/
theorem exists_actsThrough : ∃ ψ : H →ₐ[k] Hopf.Dual k (CoordRing k n), ActsThrough c ψ := by
  obtain ⟨φ, hφ⟩ := exists_bialgHom_entry_eq_matrix p r c hpow
  exact ⟨(dualMap φ.toCoalgHom).comp c.functional, φ, hφ, fun _ _ => rfl⟩

include hc hpow in
variable {c} in
/-- The action on the twisted representation is trivial. -/
theorem ActsThrough.isTrivialOn {ψ : H →ₐ[k] Hopf.Dual k (CoordRing k n)} (hψ : ActsThrough c ψ) :
    IsTrivialOn ψ (frobeniusTwist p r (isComatrix_entry k n)) := fun h m => by
  obtain ⟨φ, hφ, hψ⟩ := hψ
  have hval : ∀ i j, ψ h (entry k n i j ^ p ^ r) =
      if i = j then Coalgebra.counit (R := k) h else 0 := fun i j => by
    rw [hψ, map_pow, hφ, hpow, Matrix.one_apply, apply_ite (c.functional h), hc, map_zero]
  suffices H : dualAction (frobeniusTwist p r (isComatrix_entry k n)) (ψ h) =
      Coalgebra.counit (R := k) h • LinearMap.id from LinearMap.congr_fun H m
  refine (twistBasis p r (isComatrix_entry k n)).ext fun j => ?_
  show contract (ψ h) _ ((frobeniusTwist p r (isComatrix_entry k n)).coact _) = _
  simp only [coact_twistBasis, map_sum, contract_tmul, hval, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

end Action

section Naturality

variable {O H H' : Type u} [AddCommMonoid O] [Module k O] [Coalgebra k O] [Ring H] [HopfAlgebra k H]
  [Ring H'] [HopfAlgebra k H'] {ψ : H →ₐ[k] Hopf.Dual k O} {M : Comod.{u, u, u} k O}
  (hM : IsTrivialOn ψ M) (χ : H' →ₐc[k] H)

/-- A coefficient vanishes where its class does. -/
theorem matrixCoefficient_eq_zero (v : M) (l : M →ₗ[k] k) {d : ℕ} {e : Ext M M d}
    (he : e.mapExactFunctor (restrictRep ψ) = 0) : matrixCoefficient hM v l e = 0 := by
  rw [matrixCoefficient, he, Ext.zero_comp, Ext.comp_zero]

include hM in
/-- A trivial representation restricts to a trivial representation. -/
theorem IsTrivialOn.comp : IsTrivialOn (ψ.comp (χ : H' →ₐ[k] H)) M := fun h m =>
  (hM (χ h) m).trans (congrArg (· • m) (CoalgHomClass.counit_comp_apply χ h))

/-- **Coefficients restrict to coefficients.** -/
theorem comapHom_matrixCoefficient (v : M) (l : M →ₗ[k] k) {d : ℕ} (e : Ext M M d) :
    comapHom χ (ExtAlgebra.of d (matrixCoefficient hM v l e)) =
      ExtAlgebra.of d (matrixCoefficient (hM.comp χ) v l e) := by
  let F := ModuleCat.restrictScalars.{u} (ringHomOf χ)
  have he : e.mapExactFunctor (restrictRep (ψ.comp (χ : H' →ₐ[k] H))) =
      (e.mapExactFunctor (restrictRep ψ)).mapExactFunctor F :=
    mapExactFunctor_restrictRep ψ (χ : H' →ₐ[k] H) e
  have h : matrixCoefficient (hM.comp χ) v l e =
      (Ext.mk₀ ((comapTrivialIso χ).inv ≫ F.map (vectorHom hM v))).comp
        (((e.mapExactFunctor (restrictRep ψ)).mapExactFunctor F).comp
          (Ext.mk₀ (F.map (formHom hM l) ≫ (comapTrivialIso χ).hom)) (add_zero d)) (zero_add d) :=
    congrArg (fun x => (Ext.mk₀ ((comapTrivialIso χ).inv ≫ F.map (vectorHom hM v))).comp
      (Ext.comp x (Ext.mk₀ (F.map (formHom hM l) ≫ (comapTrivialIso χ).hom)) (add_zero d))
        (zero_add d)) he
  rw [comapHom, ExtAlgebra.mapTo_of, h, matrixCoefficient, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
    ← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]
  rfl

end Naturality

/-- The matrix coefficients of the class `e` of the twisted representation of `GL_n` are the classes
of `GarsideBaxter.FiniteGeneration.universalClass`, for every algebra that acts through a matrix. -/
def HasUniversalCoefficients {d : ℕ} (e : Ext (frobeniusTwist p (r + 1) (isComatrix_entry k n))
    (frobeniusTwist p (r + 1) (isComatrix_entry k n)) d) : Prop :=
  ∀ ⦃H B : Type u⦄ [Ring H] [HopfAlgebra k H] [CommRing B] [Bialgebra k B]
    (c : MatrixCoaction k H B (Fin n)) (hc : c.IsUnital)
    (hpow : ∀ i j, c.matrix i j ^ p ^ (r + 1) = (1 : Matrix (Fin n) (Fin n) B) i j)
    ⦃ψ : H →ₐ[k] Hopf.Dual k (CoordRing k n)⦄ (_ : ActsThrough c ψ)
    (hM : IsTrivialOn ψ (frobeniusTwist p (r + 1) (isComatrix_entry k n))) (v l : Fin n),
    ExtAlgebra.of d (matrixCoefficient hM (Pi.single v 1) (LinearMap.proj l) e) =
      (universalClass c p (r + 1) hc hpow r.succ_pos v l).element

variable (k n) in
/-- **The classes are the coefficients of one class** of degree `2 p ^ r`. -/
theorem exists_hasUniversalCoefficients :
    ∃ e : Ext (frobeniusTwist p (r + 1) (isComatrix_entry k n))
      (frobeniusTwist p (r + 1) (isComatrix_entry k n)) (2 * p ^ r),
      HasUniversalCoefficients p r e := by
  have hg := isComatrix_entry k n
  have hε : ∀ i j, Coalgebra.counit (R := k) (entry k n i j) = (1 : Matrix (Fin n) (Fin n) k) i j :=
    fun i j => (hg.2 i j).trans Matrix.one_apply.symm
  obtain ⟨e, he⟩ := exists_universalClass (.of (entry k n)) hg.1 hε p (r + 1)
    (twistBasis p (r + 1) hg) (coact_twistBasis p (r + 1) hg) r.succ_pos
  have main : ∃ e : Ext (frobeniusTwist p (r + 1) (isComatrix_entry k n))
      (frobeniusTwist p (r + 1) (isComatrix_entry k n)) (2 * (p ^ (r + 1 - 1) * 1)),
      HasUniversalCoefficients p r e := ⟨e, fun H B _ _ _ _ c hc hpow ψ ⟨φ, hφ, hψ⟩ hM v l => by
    have h := matrixCoefficient_eq (.of (entry k n)) hg.1 hε p (r + 1) (twistBasis p (r + 1) hg)
      (coact_twistBasis p (r + 1) hg) r.succ_pos c hc hpow φ (Matrix.ext hφ) ψ hψ he hM v l
    rw [show twistBasis p (r + 1) hg v = Pi.single v 1 from Pi.basisFun_apply k (Fin n) v,
      show (twistBasis p (r + 1) hg).coord l = LinearMap.proj l from rfl] at h
    exact congrArg (ExtAlgebra.of _) h⟩
  rwa [show 2 * (p ^ (r + 1 - 1) * 1) = 2 * p ^ r by simp] at main

namespace HasUniversalCoefficients

variable {p r} {d : ℕ} {e : Ext (frobeniusTwist p (r + 1) (isComatrix_entry k n))
  (frobeniusTwist p (r + 1) (isComatrix_entry k n)) d} (he : HasUniversalCoefficients p r e)

include he

/-- **The coefficients on the Frobenius kernel** of level `r + 1`. -/
theorem comapHom_frobeniusKernelHom (v l : Fin n)
    (hM : IsTrivialOn (frobeniusKernelHom k (CoordRing k n) p (r + 1))
      (frobeniusTwist p (r + 1) (isComatrix_entry k n))) :
    comapHom (GarsideBaxter.FiniteGeneration.dualMap (kernelEquiv k n p (r + 1) : _ →ₐc[k] _))
        (ExtAlgebra.of d (matrixCoefficient hM (Pi.single v 1) (LinearMap.proj l) e)) =
      (GeneralLinear.levelClass k (Fin n) p r v l).element := by
  refine (comapHom_matrixCoefficient hM _ _ _ e).trans ?_
  exact he _ _ _ ⟨(kernelHom k n p (r + 1) :), kernelHom_entry, fun _ _ => rfl⟩ _ v l

/-- The class does not vanish on the first Frobenius kernel. -/
theorem mapExactFunctor_ne_zero (hn : 2 ≤ n) :
    e.mapExactFunctor (restrictRep (frobeniusKernelHom k (CoordRing k n) p 1)) ≠ 0 := fun h0 => by
  let c := GeneralLinear.coaction k (Fin n) p (r + 1)
  let χ := GeneralLinear.Distribution.inclusion k (Fin n) p r.succ_pos
  let v : Fin n := ⟨0, by omega⟩
  let l : Fin n := ⟨1, by omega⟩
  let ψ : GeneralLinear.Distribution k (Fin n) p (r + 1) →ₐ[k] Hopf.Dual k (CoordRing k n) :=
    dualMap (kernelHom k n p (r + 1)).toCoalgHom
  have hψ : ActsThrough c ψ := ⟨(kernelHom k n p (r + 1) :), kernelHom_entry, fun _ _ => rfl⟩
  have hM := hψ.isTrivialOn p (r + 1) (GeneralLinear.isUnital_coaction k (Fin n) p _)
    (GeneralLinear.coaction_matrix_pow k (Fin n) p _)
  have hχ : ψ.comp (χ : GeneralLinear.Distribution k (Fin n) p 1 →ₐ[k] _) =
      (frobeniusKernelHom k (CoordRing k n) p 1).comp
        (dualMap (kernelEquiv k n p 1 : _ →ₐc[k] _).toCoalgHom) :=
    AlgHom.ext fun f => congrArg WithConv.toConv (LinearMap.ext fun a =>
      congrArg f (restrict_kernelHom r.succ_pos a))
  have h1 : e.mapExactFunctor (restrictRep
      (ψ.comp (χ : GeneralLinear.Distribution k (Fin n) p 1 →ₐ[k] _))) = 0 := by
    rw [hχ, mapExactFunctor_restrictRep, h0]
    exact Ext.mapExactFunctor_zero _ _ _ _
  refine glMemberClass_pow_ne_zero (GeneralLinear.isQuotientBy_envelopingToDistribution (k := k)
    (ι := Fin n) (p := p)) (v := (l, v)) (by simp [l, v])
    (GeneralLinear.counit_envelopingToDistribution_ι _) (p ^ (r + 1 - 1) * 1)
    ((GeneralLinear.glMemberClass_pow_eq_comap_universalClass r v l).trans ?_)
  rw [EvenClass.element_comap, ← he c _ _ hψ hM]
  exact (comapHom_matrixCoefficient hM χ _ _ e).trans
    ((congrArg (ExtAlgebra.of d) (matrixCoefficient_eq_zero _ _ _ h1)).trans (map_zero _))

end HasUniversalCoefficients

variable (k n) in
/-- The functions `entry k n` are the coordinates of the general linear group. -/
theorem isGeneralLinear_coordRing : IsGeneralLinear k (entry k n) :=
  ⟨isComatrix_entry k n, fun A _ _ x => by
    refine ⟨(points k n A).symm x, fun i j => ?_, fun f hf => (points k n A).injective ?_⟩
    · exact congrArg (fun U : (Matrix (Fin n) (Fin n) A)ˣ => U.val i j)
        ((points k n A).apply_symm_apply x)
    · rw [(points k n A).apply_symm_apply]
      exact Units.ext (Matrix.ext hf)⟩

variable {p r} in
/-- **For `n ≥ 2` the class of degree `2 p ^ r` is a universal class.** -/
theorem HasUniversalCoefficients.isUniversalClass
    {e : Ext (frobeniusTwist p (r + 1) (isComatrix_entry k n))
      (frobeniusTwist p (r + 1) (isComatrix_entry k n)) (2 * p ^ r)}
    (he : HasUniversalCoefficients p r e) (hn : 2 ≤ n) :
    IsUniversalClass p r (isGeneralLinear_coordRing k n) e :=
  he.mapExactFunctor_ne_zero hn

end Published5
