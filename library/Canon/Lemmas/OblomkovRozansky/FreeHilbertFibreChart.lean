import Canon.Lemmas.OblomkovRozansky.FreeHilbertFibreRing
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# The first rows over a chart as polynomials over the homogeneous coordinates

Over a chart of the free flag Hilbert scheme of rank one less, the polynomials in the entries of
the first row are the polynomials in the translation coordinates over the polynomial ring in the
homogeneous coordinates (`chartEquiv`).  The derivations of translation become the partial
derivatives (`chartEquiv_pderiv`), and the minor of an extended word is a unit times the
homogeneous coordinate (`det_wordMatrix_universalRow`), so the extended charts are the opens where
a homogeneous coordinate is invertible.
-/

open Matrix MvPolynomial

namespace OblomkovRozansky

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
  {Z : ι → Matrix (Fin m) (Fin m) R} {v : Fin m → R} {z : ι → R} {w : Fin m → List ι}
  [DecidablePred (· ∈ Set.range w)]

/-- First-row polynomials in translation coordinates over the homogeneous coordinates. -/
noncomputable def chartEquiv (z : ι → R) (hw : IsUnit (wordMatrix Z v w).det)
    (hsuf : IsSuffixClosed w) :
    MvPolynomial (Fin m) (MvPolynomial (FreeWord w) R) ≃ₐ[R]
      MvPolynomial (Option (ι × Fin m)) R :=
  (sumAlgEquiv R (Fin m) (FreeWord w)).symm.trans (fibreAlgEquiv z hw hsuf)

/-- A partial derivative in a translation coordinate commutes with regrouping the variables. -/
theorem pderiv_sumAlgEquiv {σ τ : Type*} (i : σ) (p : MvPolynomial (σ ⊕ τ) R) :
    sumAlgEquiv R σ τ (pderiv (Sum.inl i) p) = pderiv i (sumAlgEquiv R σ τ p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p t hp =>
    rw [Derivation.leibniz, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hp]
    congr 2
    rcases t with s | s
    · rcases eq_or_ne s i with rfl | hsi
      · simp
      · simp [hsi]
    · simp

/-- The translations are the partial derivatives. -/
theorem chartEquiv_pderiv (hw : IsUnit (wordMatrix Z v w).det) (hsuf : IsSuffixClosed w)
    (j : Fin m) (q : MvPolynomial (Fin m) (MvPolynomial (FreeWord w) R)) :
    mkDerivation R (fun o => C (rowEquiv.symm (translate Z v z (Pi.single j 1) 0) o))
        (chartEquiv z hw hsuf q) =
      chartEquiv z hw hsuf (pderiv j q) := by
  rw [chartEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply, fibreAlgEquiv_pderiv]
  refine congrArg _ ?_
  rw [AlgEquiv.eq_symm_apply, pderiv_sumAlgEquiv, AlgEquiv.apply_symm_apply]

/-- The minor of an extended word on the universal first row is the minor of the chart times the
homogeneous coordinate. -/
theorem det_wordMatrix_universalRow (hw : IsUnit (wordMatrix Z v w).det) (hsuf : IsSuffixClosed w)
    (p : FreeWord w) :
    (wordMatrix
        (extendFamily (fun a => (Z a).map (C (σ := Option (ι × Fin m)))) (C ∘ z) (universalRow R ι m))
        (extendVec (C ∘ v) (universalRow R ι m)) (Fin.cons (p.1.1 :: w p.1.2) w)).det =
      C (wordMatrix Z v w).det * chartEquiv z hw hsuf (C (X p)) := by
  have e : wordMatrix (fun a => (Z a).map (C (σ := Option (ι × Fin m)))) (C ∘ v) w =
      (wordMatrix Z v w).map C := wordMatrix_map C w
  have hw' : IsUnit (wordMatrix (fun a => (Z a).map (C (σ := Option (ι × Fin m)))) (C ∘ v) w).det :=
    by
      rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact hw.map _
  rw [det_wordMatrix_extend hw', e, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    ← fibreAlgEquiv_X_inr hw hsuf, chartEquiv, AlgEquiv.trans_apply]
  congr 2
  simp

end OblomkovRozansky
