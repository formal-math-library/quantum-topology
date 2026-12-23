import Canon.Lemmas.Soergel.Yified.CochainMap
import Canon.Lemmas.Soergel.Yified.LastVariable
import Canon.Lemmas.Soergel.StabilisationCone
import Canon.Lemmas.Soergel.HochschildOperators

/-!
# Evaluation of an added variable at the last variable

For a complex `M` of graded bimodules over `m + 1` variables, the evaluation of the variable `y`
of `M.extend` at the left multiplication by the last variable `x` of `M`, the constant
polynomials, and the divided difference, with the rules by which they commute with the operators
of `M.extend`.

## Main definitions

* `Soergel.BimoduleComplex.evalLast`, `Soergel.BimoduleComplex.constExtend`,
  `Soergel.BimoduleComplex.divDiffLast`.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {m : ℕ} (M : BimoduleComplex k (m + 1))

/-- The value at the last variable of a polynomial in the added variable. -/
def evalLast : M.extend.carrier →ₗ[k] M.carrier :=
  evalVar (M.xl (Fin.last m))

/-- The constant polynomials in the added variable. -/
def constExtend : M.carrier →ₗ[k] M.extend.carrier :=
  Finsupp.lsingle 0

/-- The divided difference at the last variable. -/
def divDiffLast : M.extend.carrier →ₗ[k] M.extend.carrier :=
  divDiff (M.xl (Fin.last m))

private theorem theta_extend_castSucc (q : Fin (m + 1)) :
    M.extend.theta q.castSucc = Finsupp.mapRange.linearMap (M.theta q) := by
  rw [theta, extend_xl_castSucc, extend_xr_castSucc, theta]
  exact LinearMap.ext fun _ => Finsupp.ext fun _ => rfl

theorem evalLast_xl (q : Fin (m + 1)) (u : M.extend.carrier) :
    M.evalLast (M.extend.xl q.castSucc u) = M.xl q (M.evalLast u) :=
  evalVar_extend_xl M (Fin.last m) q u

theorem evalLast_xr (q : Fin (m + 1)) (u : M.extend.carrier) :
    M.evalLast (M.extend.xr q.castSucc u) = M.xr q (M.evalLast u) :=
  evalVar_extend_xr M (Fin.last m) q u

theorem evalLast_xl_last (u : M.extend.carrier) :
    M.evalLast (M.extend.xl (Fin.last (m + 1)) u) = M.xl (Fin.last m) (M.evalLast u) := by
  rw [extend_xl_last]
  exact evalVar_mulVar _ u

theorem evalLast_theta (q : Fin (m + 1)) (u : M.extend.carrier) :
    M.evalLast (M.extend.theta q.castSucc u) = M.theta q (M.evalLast u) := by
  rw [theta_apply, map_sub, evalLast_xl, evalLast_xr, theta_apply]

theorem evalLast_mapRange {f : Module.End k M.carrier} (hf : f ∈ M.biCentralizer)
    (u : M.extend.carrier) :
    M.evalLast (Finsupp.mapRange.linearMap f u) = f (M.evalLast u) :=
  evalVar_mapRange (fun v => (mem_biHom_of_mem_biCentralizer hf).1 (Fin.last m) v) u

theorem evalLast_d (u : M.extend.carrier) : M.evalLast (M.extend.d u) = M.d (M.evalLast u) :=
  M.evalLast_mapRange (TwistedAction.d_mem_biCentralizer M) u

theorem evalLast_constExtend (c : M.carrier) : M.evalLast (M.constExtend c) = c :=
  evalVar_single_zero _ c

theorem mapRange_constExtend (f : Module.End k M.carrier) (c : M.carrier) :
    (show M.extend.carrier from Finsupp.mapRange.linearMap f (M.constExtend c)) =
      M.constExtend (f c) := by
  refine Eq.trans ?_ (Finsupp.mapRange_single (f := f) (hf := map_zero f) (a := 0) (b := c))
  rfl

theorem constExtend_d (c : M.carrier) : M.extend.d (M.constExtend c) = M.constExtend (M.d c) :=
  M.mapRange_constExtend M.d c

theorem constExtend_theta (q : Fin (m + 1)) (c : M.carrier) :
    M.constExtend (M.theta q c) = M.extend.theta q.castSucc (M.constExtend c) := by
  rw [theta_extend_castSucc]
  exact (M.mapRange_constExtend (M.theta q) c).symm

theorem divDiffLast_mapRange {f : Module.End k M.carrier} (hf : f ∈ M.biCentralizer)
    (u : M.extend.carrier) :
    M.divDiffLast (Finsupp.mapRange.linearMap f u) =
      Finsupp.mapRange.linearMap f (M.divDiffLast u) :=
  divDiff_mapRange (fun v => (mem_biHom_of_mem_biCentralizer hf).1 (Fin.last m) v) u

theorem divDiffLast_d (u : M.extend.carrier) :
    M.divDiffLast (M.extend.d u) = M.extend.d (M.divDiffLast u) :=
  M.divDiffLast_mapRange (TwistedAction.d_mem_biCentralizer M) u

theorem divDiffLast_theta (q : Fin (m + 1)) (u : M.extend.carrier) :
    M.divDiffLast (M.extend.theta q.castSucc u) =
      M.extend.theta q.castSucc (M.divDiffLast u) := by
  rw [theta_extend_castSucc]
  exact M.divDiffLast_mapRange (M.theta_mem_biCentralizer q) u

/-- The divided difference is a left inverse of the multiplication by `y - x`. -/
theorem divDiffLast_xl_last (u : M.extend.carrier) :
    M.divDiffLast (M.extend.xl (Fin.last (m + 1)) u) =
      M.divDiffLast (M.extend.xl (Fin.last m).castSucc u) + u := by
  rw [extend_xl_last, extend_xl_castSucc]
  exact eq_add_of_sub_eq' (divDiff_mulVar_sub (M.xl (Fin.last m)) u)

/-- The multiplication by `y - x` of the divided difference is the polynomial less its value. -/
theorem xl_last_divDiffLast (u : M.extend.carrier) :
    M.extend.xl (Fin.last (m + 1)) (M.divDiffLast u) =
      M.extend.xl (Fin.last m).castSucc (M.divDiffLast u) +
        (u - M.constExtend (M.evalLast u)) := by
  rw [extend_xl_last, extend_xl_castSucc]
  exact eq_add_of_sub_eq' (mulVar_divDiff_sub (M.xl (Fin.last m)) u)

theorem extend_xl_last_theta (q : Fin (m + 1)) (u : M.extend.carrier) :
    M.extend.theta q.castSucc (M.extend.xl (Fin.last (m + 1)) u) =
      M.extend.xl (Fin.last (m + 1)) (M.extend.theta q.castSucc u) :=
  LinearMap.congr_fun (theta_commute_xl q.castSucc (Fin.last (m + 1)) M.extend).eq u

theorem evalLast_mem {a b : ℤ} {u : M.extend.carrier} (hu : u ∈ M.extend.piece a b) :
    M.evalLast u ∈ M.piece a b :=
  M.evalVar_mem_piece (M.xl_mem (Fin.last m)) hu

theorem constExtend_mem {a b : ℤ} {c : M.carrier} (hc : c ∈ M.piece a b) :
    M.constExtend c ∈ M.extend.piece a b := by
  have h := M.single_mem_extendPiece 0 hc
  rwa [Nat.cast_zero, mul_zero, add_zero] at h

/-- The left multiplication of a variable acts on Hochschild cohomology as the right one. -/
theorem hochschildX_eq_hochschildEnd_xr {n : ℕ} (N : BimoduleComplex k n) (i : Fin n) :
    TwistedAction.hochschildX N Finset.univ i = N.hochschildEnd Finset.univ
      ⟨N.xr i, TwistedAction.xr_mem_biCentralizer N i⟩ := by
  have : (⟨N.xr i, TwistedAction.xr_mem_biCentralizer N i⟩ : N.biCentralizer) =
      ⟨N.xl i, TwistedAction.xl_mem_biCentralizer N i⟩ -
        ⟨N.theta i, N.theta_mem_biCentralizer i⟩ :=
    Subtype.ext (sub_sub_cancel (N.xl i) (N.xr i)).symm
  rw [this, map_sub, N.hochschildEnd_theta Finset.univ (Finset.mem_univ i), sub_zero]
  rfl

end BimoduleComplex

end Soergel
