/-
Generic bases of the vertices.
-/
import Canon.Lemmas.ShortProofs.QuiverStability.Destabilisation
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Generic bases

The coordinate ring of `GL_d` times an affine space, with its generic bases and its points.

## Main definitions

* `ShortProofs.QuiverStability.BasisRing`: the ring.
* `ShortProofs.QuiverStability.genericBasis`: the generic bases.
* `ShortProofs.QuiverStability.freeVariable`: the coordinates of the affine space.

## Main results

* `ShortProofs.QuiverStability.exists_evaluation`: the point of given bases and coordinates.
-/

noncomputable section

universe u v w

namespace ShortProofs.QuiverStability

open QuantumGroup SourceTargetQuiver Matrix MvPolynomial

variable (Q : SourceTargetQuiver.{u, v}) (d : Q.I₀ → ℕ) (τ : Type w)

/-- The entries of square matrices at the vertices. -/
abbrev BasisEntry : Type u := (v : Q.I₀) × (Fin (d v) × Fin (d v))

/-- The product of the determinants of generic square matrices at the vertices. -/
def genericDet [Fintype Q.I₀] : MvPolynomial (BasisEntry Q d ⊕ τ) ℂ :=
  ∏ v, (Matrix.of fun i j : Fin (d v) => (X (Sum.inl ⟨v, (i, j)⟩) :
    MvPolynomial (BasisEntry Q d ⊕ τ) ℂ)).det

/-- The coordinate ring of `GL_d` times the affine space with coordinates `τ`. -/
abbrev BasisRing [Fintype Q.I₀] := Localization.Away (genericDet Q d τ)

variable {Q d τ} [Fintype Q.I₀]

theorem isUnit_det_genericMatrix (v : Q.I₀) :
    IsUnit ((Matrix.of fun i j : Fin (d v) =>
      algebraMap (MvPolynomial (BasisEntry Q d ⊕ τ) ℂ) (BasisRing Q d τ)
        (X (Sum.inl ⟨v, (i, j)⟩))).det) := by
  classical
  have h : IsUnit (algebraMap (MvPolynomial (BasisEntry Q d ⊕ τ) ℂ) (BasisRing Q d τ)
      (∏ v, (Matrix.of fun i j : Fin (d v) => (X (Sum.inl ⟨v, (i, j)⟩) :
        MvPolynomial (BasisEntry Q d ⊕ τ) ℂ)).det)) :=
    IsLocalization.Away.algebraMap_isUnit (genericDet Q d τ)
  rw [map_prod] at h
  have := IsUnit.prod_iff.1 h v (Finset.mem_univ v)
  rw [RingHom.map_det] at this
  exact this

variable (τ) in
/-- The generic basis at a vertex. -/
def genericBasis (v : Q.I₀) : (Matrix (Fin (d v)) (Fin (d v)) (BasisRing Q d τ))ˣ :=
  ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_det_genericMatrix (τ := τ) v)).unit

/-- A coordinate of the affine space. -/
def freeVariable (t : τ) : BasisRing Q d τ :=
  algebraMap (MvPolynomial (BasisEntry Q d ⊕ τ) ℂ) _ (X (Sum.inr t))

theorem isUnit_aeval_genericDet (k : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ) (b : τ → ℂ) :
    IsUnit (aeval (Sum.elim (fun p : BasisEntry Q d => (k p.1 : Matrix _ _ ℂ) p.2.1 p.2.2) b)
      (genericDet Q d τ) : ℂ) := by
  rw [genericDet, map_prod]
  refine IsUnit.prod_iff.2 fun v _ => ?_
  rw [AlgHom.map_det]
  rw [show (aeval (Sum.elim (fun p : BasisEntry Q d => (k p.1 : Matrix _ _ ℂ) p.2.1 p.2.2)
      b)).mapMatrix (Matrix.of fun i j : Fin (d v) => (X (Sum.inl ⟨v, (i, j)⟩) :
        MvPolynomial (BasisEntry Q d ⊕ τ) ℂ)) = (k v : Matrix (Fin (d v)) (Fin (d v)) ℂ) by
    ext i j; simp]
  exact (Matrix.isUnit_iff_isUnit_det _).1 (k v).isUnit

/-- The evaluation at given bases and coordinates. -/
theorem exists_evaluation (k : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ) (b : τ → ℂ) :
    ∃ ε : BasisRing Q d τ →ₐ[ℂ] ℂ,
      (∀ v, Units.map (ε.toRingHom.mapMatrix : Matrix (Fin (d v)) (Fin (d v)) _ →+* _).toMonoidHom
        (genericBasis τ v) = k v) ∧ ∀ t, ε (freeVariable t) = b t := by
  let f : MvPolynomial (BasisEntry Q d ⊕ τ) ℂ →ₐ[ℂ] ℂ :=
    aeval (Sum.elim (fun p => (k p.1 : Matrix _ _ ℂ) p.2.1 p.2.2) b)
  have hunit : IsUnit (f (genericDet Q d τ)) := isUnit_aeval_genericDet k b
  refine ⟨IsLocalization.liftAlgHom (M := Submonoid.powers (genericDet Q d τ)) (f := f)
      (fun y => by
        obtain ⟨n, hn⟩ := y.2
        rw [← hn, map_pow]
        exact hunit.pow n), fun v => Units.ext (Matrix.ext fun i j => ?_), fun t => ?_⟩
  · change IsLocalization.liftAlgHom _ (algebraMap (MvPolynomial (BasisEntry Q d ⊕ τ) ℂ)
      (BasisRing Q d τ) (X (Sum.inl ⟨v, (i, j)⟩))) = _
    rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    simp [f]
  · rw [freeVariable, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    simp [f]

theorem genericDet_ne_zero : genericDet Q d τ ≠ 0 := by
  intro h
  have := isUnit_aeval_genericDet (τ := τ) (Q := Q) (d := d) (fun _ => 1) fun _ => 0
  rw [h, map_zero] at this
  exact not_isUnit_zero this

instance isDomain_basisRing : IsDomain (BasisRing Q d τ) :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors genericDet_ne_zero)

end ShortProofs.QuiverStability
