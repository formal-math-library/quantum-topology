import Canon.Lemmas.NilHecke.AugmentationHomotopy
import Canon.Lemmas.PDG.Homotopy

/-!
# Constants and invariant polynomials as `p`-complexes

In characteristic `p`, for the derivation that squares every variable and a group of permutations
of invertible order, there is a homotopy commuting with the group between the identity and the
constant term (`MvPolynomial.exists_invariant_contraction`). So the constants are homotopy
equivalent to the invariant polynomials, in particular to the symmetric ones in fewer than `p`
variables.
-/

open Finset

namespace MvPolynomial

variable {R σ : Type*} [CommRing R] [Fintype σ] [LinearOrder σ]

/-- A homotopy of degree `-(p - 1)`, commuting with `G`, from the constant term to the identity. -/
theorem exists_invariant_contraction {p : ℕ} (hp : p.Prime) (hpR : (p : R) = 0)
    {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)} (hD : ∀ i, D (X i) = X i ^ 2)
    (G : Subgroup (Equiv.Perm σ)) [Fintype G] (hG : IsUnit (Fintype.card G : R)) :
    ∃ h : MvPolynomial σ R →ₗ[R] MvPolynomial σ R,
      (∀ P, ∑ i ∈ range p, (D.toLinearMap ^ (p - 1 - i)) (h ((D.toLinearMap ^ i) P)) =
        P - C (constantCoeff P)) ∧
      (∀ d, ∀ P ∈ homogeneousSubmodule σ R d, h P ∈ homogeneousSubmodule σ R (d - (p - 1))) ∧
        ∀ g ∈ G, ∀ P, h (rename g P) = rename g (h P) := by
  obtain ⟨L, hL, -, hLd, hLg⟩ := exists_invariant_commutator_eq_sub_constantCoeff hD G hG
  let e : Module.End R (MvPolynomial σ R) :=
    1 - (Algebra.linearMap R (MvPolynomial σ R)).comp (lcoeff R 0)
  have he_apply : ∀ P, e P = P - C (constantCoeff P) := fun P => by
    simp [e, constantCoeff_eq, algebraMap_eq]
  have he : e * e = e := LinearMap.ext fun P => by simp [he_apply]
  have hDc : ∀ P, constantCoeff (D P) = 0 := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hD, hp]
  have hde : D.toLinearMap * e = e * D.toLinearMap := LinearMap.ext fun P => by
    simp [he_apply, hDc]
  have hLe : D.toLinearMap * L - L * D.toLinearMap = e := LinearMap.ext fun P => by
    simpa [he_apply] using hL P
  refine ⟨-((e * L * e) ^ (p - 1) * e), fun P => ?_, fun d P hP => ?_, fun g hg P => ?_⟩
  · have h := LinearMap.congr_fun
      (PComplex.sum_homotopy_of_commutator_eq_proj hp hpR D.toLinearMap he hde hLe) P
    simpa [he_apply] using h
  · have hed : ∀ d, ∀ P ∈ homogeneousSubmodule σ R d, e P ∈ homogeneousSubmodule σ R d := by
      intro d P hP
      rw [he_apply]
      rcases eq_or_ne d 0 with rfl | hd0
      · exact sub_mem hP (isHomogeneous_C σ _)
      · rw [show constantCoeff P = 0 from IsHomogeneous.coeff_eq_zero hP (d := 0) (by simpa using
          hd0.symm)]
        simpa using hP
    have hpow : ∀ m d, ∀ P ∈ homogeneousSubmodule σ R d,
        ((e * L * e) ^ m) P ∈ homogeneousSubmodule σ R (d - m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro d P hP
        rw [pow_succ', Module.End.mul_apply, Nat.sub_add_eq]
        exact hed _ _ (hLd _ _ (hed _ _ (ih d P hP)))
    rw [LinearMap.neg_apply, Module.End.mul_apply]
    exact neg_mem (hpow _ _ _ (hed _ _ hP))
  · let r : Module.End R (MvPolynomial σ R) := (rename g).toLinearMap
    have hre : Commute e r := LinearMap.ext fun P => by
      simp [r, he_apply, constantCoeff_rename]
    have hrL : Commute L r := LinearMap.ext fun P => hLg g hg P
    exact LinearMap.congr_fun
      (((((hre.mul_left hrL).mul_left hre).pow_left (p - 1)).mul_left hre).neg_left).eq P

end MvPolynomial
