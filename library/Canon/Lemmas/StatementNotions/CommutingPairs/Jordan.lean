/-
The Jordan decomposition of a point of an affine group with values in a finite algebra.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Jordan.SemisimplePart
import Canon.Lemmas.StatementNotions.CommutingPairs.PointMatrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.JordanChevalley

/-!
# The Jordan decomposition of a point

A point `x` of an affine group over a finite algebra is a product of a semisimple and a unipotent
point, which commute with all that commutes with `x`.  Indeed the values of a function at the powers
of `x` are a sum of generalised eigenvectors of the shift of sequences, and the semisimple part of
the shift is multiplicative.

## Main results

* `StatementNotions.CommutingPairs.exists_jordan`: the Jordan decomposition of a point.
-/

noncomputable section

open AffineGroup HopfAlgebra Module End

namespace StatementNotions.CommutingPairs

section Multiplicative

variable {W : Type*} [CommRing W] [Algebra ℂ W] (T : W →ₐ[ℂ] W)

/-- A product of generalised eigenvectors of an algebra map is one for the product of the
eigenvalues. -/
theorem mul_mem_maxGenEigenspace {a b : ℂ} {f g : W}
    (hf : f ∈ maxGenEigenspace T.toLinearMap a) (hg : g ∈ maxGenEigenspace T.toLinearMap b) :
    f * g ∈ maxGenEigenspace T.toLinearMap (a * b) := by
  rw [mem_maxGenEigenspace] at hf hg ⊢
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine ⟨p + q, ?_⟩
  have key : ∀ (m : ℕ) (f g : W) (p q : ℕ), p + q ≤ m →
      ((T.toLinearMap - a • 1) ^ p) f = 0 → ((T.toLinearMap - b • 1) ^ q) g = 0 →
      ((T.toLinearMap - (a * b) • 1) ^ m) (f * g) = 0 := by
    intro m
    induction m with
    | zero =>
      intro f g p q hpq hf _
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      simp_all
    | succ m ih =>
      intro f g p q hpq hf hg
      rcases p with _ | p
      · simp_all
      rcases q with _ | q
      · simp_all
      have e : (T.toLinearMap - (a * b) • 1) (f * g) =
          (T.toLinearMap - a • 1) f * (T.toLinearMap - b • 1) g +
            b • ((T.toLinearMap - a • 1) f * g) + a • (f * (T.toLinearMap - b • 1) g) := by
        simp [sub_mul, mul_sub, mul_smul, smul_sub, smul_comm b a]
      have hf' := hf
      have hg' := hg
      rw [pow_succ, Module.End.mul_apply] at hf' hg'
      rw [pow_succ, Module.End.mul_apply, e, map_add, map_add, map_smul, map_smul,
        ih _ _ p q (by omega) hf' hg', ih _ _ p (q + 1) (by omega) hf' hg,
        ih _ _ (p + 1) q (by omega) hf hg', smul_zero, smul_zero, add_zero, add_zero]
  exact key _ f g p q le_rfl hp hq

/-- The semisimple part of an algebra map is multiplicative on sums of generalised eigenvectors. -/
theorem exists_semisimplePart :
    ∃ S : End ℂ W, (∀ a, ∀ f ∈ maxGenEigenspace T.toLinearMap a, S f = a • f) ∧
      ∀ f ∈ ⨆ a, maxGenEigenspace T.toLinearMap a, ∀ g ∈ ⨆ a, maxGenEigenspace T.toLinearMap a,
        f * g ∈ ⨆ a, maxGenEigenspace T.toLinearMap a ∧ S (f * g) = S f * S g := by
  classical
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
    (DFinsupp.lsum ℂ fun a ↦ (maxGenEigenspace T.toLinearMap a).subtype)
    (LinearMap.ker_eq_bot.2 (independent_maxGenEigenspace T.toLinearMap).dfinsupp_lsum_injective)
  let S : End ℂ W := DFinsupp.lsum ℂ (fun a ↦ a • (maxGenEigenspace T.toLinearMap a).subtype) ∘ₗ L
  have hS : ∀ a, ∀ f ∈ maxGenEigenspace T.toLinearMap a, S f = a • f := fun a f hf ↦ by
    have h := LinearMap.congr_fun hL (DFinsupp.single a ⟨f, hf⟩)
    simp only [LinearMap.comp_apply, DFinsupp.lsum_single, Submodule.subtype_apply,
      LinearMap.id_apply] at h
    simp only [S, LinearMap.comp_apply, h, DFinsupp.lsum_single, LinearMap.smul_apply,
      Submodule.subtype_apply]
  refine ⟨S, hS, fun f hf g hg ↦ ?_⟩
  induction hf using Submodule.iSup_induction' with
  | zero => simp
  | add f f' _ _ h h' =>
    exact ⟨by rw [add_mul]; exact add_mem h.1 h'.1,
      by rw [add_mul, map_add, map_add, h.2, h'.2, add_mul]⟩
  | mem a f hf =>
    induction hg using Submodule.iSup_induction' with
    | zero => simp
    | add g g' _ _ h h' =>
      exact ⟨by rw [mul_add]; exact add_mem h.1 h'.1,
        by rw [mul_add, map_add, map_add, h.2, h'.2, mul_add]⟩
    | mem b g hg =>
      have h := mul_mem_maxGenEigenspace T hf hg
      exact ⟨Submodule.mem_iSup_of_mem _ h,
        by rw [hS _ _ h, hS _ _ hf, hS _ _ hg, smul_mul_smul_comm]⟩

end Multiplicative

/-- A linear map of a finite space that intertwines also intertwines the semisimple parts. -/
theorem apply_semisimplePart {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] {A B : End ℂ V} {T S : End ℂ W}
    (hB : ∀ a, ∀ v ∈ maxGenEigenspace A a, B v = a • v)
    (hS : ∀ a, ∀ f ∈ maxGenEigenspace T a, S f = a • f) {φ : V →ₗ[ℂ] W}
    (h : ∀ v, φ (A v) = T (φ v)) (v : V) :
    φ v ∈ ⨆ a, maxGenEigenspace T a ∧ S (φ v) = φ (B v) := by
  have hv : v ∈ ⨆ a, maxGenEigenspace A a := by
    rw [iSup_maxGenEigenspace_eq_top]
    trivial
  induction hv using Submodule.iSup_induction' with
  | zero => simp
  | add v w _ _ hv hw =>
    exact ⟨by rw [map_add]; exact add_mem hv.1 hw.1, by simp only [map_add, hv.2, hw.2]⟩
  | mem a v hv =>
    have h1 := intertwine_mem_maxGenEigenspace h hv
    exact ⟨Submodule.mem_iSup_of_mem a h1, by rw [hS a _ h1, hB a v hv, map_smul]⟩

variable {N : ℕ} {H R : Type*} [CommRing H] [HopfAlgebra ℂ H] {c : Fin N → Fin N → H}
  [CommRing R] [Algebra ℂ R] [Module.Finite ℂ R]

/-- The semisimple part of the matrix of a point is the matrix of a point. -/
theorem exists_pointMatrix_eq (hc : FDComod.IsComatrix (k := ℂ) c)
    (hgen : Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) = ⊤)
    (x : Points ℂ H R) {M : Matrix (Fin N) (Fin N) R}
    (hM : ∀ a, ∀ v ∈ maxGenEigenspace (matrixEnd (pointMatrix c x)) a, matrixEnd M v = a • v) :
    ∃ s : Points ℂ H R, pointMatrix c s = M := by
  have hpow (k : ℕ) : pointMatrix c (x ^ k) = pointMatrix c x ^ k := by
    induction k with
    | zero => rw [pow_zero, pow_zero, pointMatrix_one hc]
    | succ k ih => rw [pow_succ, pow_succ, pointMatrix_mul hc, ih]
  let T : (ℕ → R) →ₐ[ℂ] ℕ → R := AlgHom.pi fun k ↦ Pi.evalAlgHom ℂ _ (k + 1)
  let F : H →ₐ[ℂ] ℕ → R := AlgHom.pi fun k ↦ (x ^ k).hom
  let φ (i : Fin N) : (Fin N → R) →ₗ[ℂ] ℕ → R := LinearMap.pi fun k ↦
    LinearMap.proj i ∘ₗ matrixEnd (pointMatrix c (x ^ k))
  have hφ (i v) : φ i (matrixEnd (pointMatrix c x) v) = T.toLinearMap (φ i v) := by
    ext k
    simp [φ, T, hpow, pow_succ]
  have hφ1 (i j) : F (c i j) = φ i (Pi.single j 1) := by
    ext k
    change pointMatrix c (x ^ k) i j = (pointMatrix c (x ^ k)).mulVec (Pi.single j 1) i
    simp
  obtain ⟨S, hS, hmul⟩ := exists_semisimplePart T
  have h1 : (1 : ℕ → R) ∈ maxGenEigenspace T.toLinearMap 1 :=
    (mem_maxGenEigenspace _ _ _).2 ⟨1, by simp⟩
  have hF (f : H) : F f ∈ ⨆ a, maxGenEigenspace T.toLinearMap a := by
    have hf : f ∈ Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) := hgen ▸ trivial
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨⟨i, j⟩, rfl⟩ := hf
      rw [hφ1]
      exact (apply_semisimplePart hM hS (hφ i) _).1
    | algebraMap z =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ z (Submodule.mem_iSup_of_mem 1 h1)
    | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
    | mul f g _ _ hf hg => rw [map_mul]; exact (hmul _ hf _ hg).1
  refine ⟨.of (AlgHom.ofLinearMap (LinearMap.proj 0 ∘ₗ S ∘ₗ F.toLinearMap) ?_ fun f g ↦ ?_), ?_⟩
  · simp [hS 1 1 h1]
  · simp [hmul _ (hF f) _ (hF g)]
  · ext i j
    change S (F (c i j)) 0 = _
    rw [hφ1, (apply_semisimplePart hM hS (hφ i) _).2]
    change (pointMatrix c (x ^ 0)).mulVec (M.mulVec (Pi.single j 1)) i = _
    simp [pointMatrix_one hc]

/-- **The Jordan decomposition of a point** with values in a finite algebra. -/
theorem exists_jordan (hc : FDComod.IsComatrix (k := ℂ) c)
    (hgen : Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) = ⊤)
    (x : Points ℂ H R) :
    ∃ s u : Points ℂ H R, x = s * u ∧ IsSemisimpleMatrix (pointMatrix c s) ∧
      IsNilpotent (pointMatrix c u - 1) ∧
      ∀ y : Points ℂ H R, Commute y x → Commute y s ∧ Commute y u := by
  have hmat {y z : Points ℂ H R} (h : Commute y z) :
      Commute (pointMatrix c y) (pointMatrix c z) := by
    rw [Commute, SemiconjBy, ← pointMatrix_mul hc, h.eq, pointMatrix_mul hc]
  obtain ⟨n, -, S, hS, hn, hss, h⟩ :=
    exists_isNilpotent_isSemisimple (f := matrixEnd (pointMatrix c x))
  rw [← AlgHom.map_adjoin_singleton] at hS
  obtain ⟨M, hM, rfl : matrixEnd M = S⟩ := hS
  have hcomm {Y} (hY : Commute Y (pointMatrix c x)) : Commute Y M :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute hM hY
  have hnil : IsNilpotent (matrixEnd (pointMatrix c x) - matrixEnd M) := by
    rwa [h, add_sub_cancel_right]
  obtain ⟨s, rfl⟩ := exists_pointMatrix_eq hc hgen x fun a v hv ↦
    apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hv
      ((hcomm (Commute.refl _)).map matrixEnd) hss.isFinitelySemisimple hnil
  have hs {y : Points ℂ H R} (hy : Commute y x) : Commute y s := pointMatrix_injective hgen <| by
    rw [pointMatrix_mul hc, pointMatrix_mul hc]
    exact hcomm (hmat hy)
  refine ⟨s, s⁻¹ * x, (mul_inv_cancel_left s x).symm, hss, ?_, fun y hy ↦
    ⟨hs hy, (hs hy).inv_right.mul_right hy⟩⟩
  rw [← map_sub, IsNilpotent.map_iff matrixEnd_injective] at hnil
  have h1 : pointMatrix c (s⁻¹ * x) - 1 =
      pointMatrix c s⁻¹ * (pointMatrix c x - pointMatrix c s) := by
    rw [mul_sub, ← pointMatrix_mul hc, ← pointMatrix_mul hc, inv_mul_cancel, pointMatrix_one hc]
  rw [h1]
  exact ((hmat (hs (Commute.refl x)).symm.inv_left).sub_right
    (hmat (Commute.refl s).inv_left)).isNilpotent_mul_left hnil

end StatementNotions.CommutingPairs

end
