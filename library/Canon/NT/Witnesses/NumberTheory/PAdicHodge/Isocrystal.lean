import Canon.NumberTheory.PAdicHodge.Isocrystal
import Canon.NumberTheory.PAdicHodge.Isocrystal.Sanity

open Module WittVector IsocrystalSanity
open scoped Isocrystal

noncomputable section

namespace NT.Witnesses.NumberTheory.PAdicHodge.Isocrystal

section General

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

/-- The monodromy `N(x₀, x₁) = (x₁, 0)` of the Tate `φ`-isocrystal: `N e₂ = e₁`, `N e₁ = 0`. -/
def tateMonodromy : Diag p k (Fin 2) ![0, 1] →ₗ[K(p, k)] Diag p k (Fin 2) ![0, 1] where
  toFun x := ![x 1, 0]
  map_add' x y := by
    funext i
    fin_cases i
    exacts [rfl, (add_zero (0 : K(p, k))).symm]
  map_smul' c x := by
    funext i
    fin_cases i
    exacts [rfl, (mul_zero c).symm]

/-- The Tate `φ`-isocrystal over `K₀ = K(p, k)`: `K₀²` with `φ e₁ = e₁`, `φ e₂ = p e₂` (slopes
`0, 1`) and monodromy `N e₂ = e₁`, so that `N φ = p φ N`. -/
def tatePhiIsocrystal : PhiIsocrystal p k (Diag p k (Fin 2) ![0, 1]) where
  finiteDimensional := inferInstance
  monodromy := tateMonodromy p k
  monodromy_frobenius d := by
    funext i
    change (![(p : K(p, k)) ^ (![0, 1] : Fin 2 → ℤ) 1 * φ(p, k) (d 1), 0] : Fin 2 → K(p, k)) i =
      (p : K(p, k)) * ((p : K(p, k)) ^ (![0, 1] : Fin 2 → ℤ) i *
        φ(p, k) ((![d 1, 0] : Fin 2 → K(p, k)) i))
    fin_cases i <;> simp

/-- The monodromy of the Tate `φ`-isocrystal is non-zero: `N e₂ = e₁ ≠ 0`. -/
theorem tatePhiIsocrystal_monodromy_ne_zero : (tatePhiIsocrystal p k).monodromy ≠ 0 := by
  intro h
  have h1 := congrFun (LinearMap.congr_fun h (Pi.single 1 1 : Fin 2 → K(p, k))) 0
  change (![(Pi.single 1 1 : Fin 2 → K(p, k)) 1, 0] : Fin 2 → K(p, k)) 0 = 0 at h1
  simp at h1

end General

/-- The Tate `φ`-isocrystal at `p = 2`, `k = 𝔽_2`: `K(2, 𝔽_2)²` with slopes `0, 1` and monodromy
`N e₂ = e₁ ≠ 0` (`tateTwo_monodromy_ne_zero`).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Remark 6.47, p. 137.
Catalogue: nt-def-isocrystal-2. -/
def tateTwo : PhiIsocrystal 2 (ZMod 2) (Diag 2 (ZMod 2) (Fin 2) ![0, 1]) :=
  tatePhiIsocrystal 2 (ZMod 2)

/-- The labelled model is not the `N = 0` case. -/
theorem tateTwo_monodromy_ne_zero : tateTwo.monodromy ≠ 0 :=
  tatePhiIsocrystal_monodromy_ne_zero 2 (ZMod 2)

/-- The labelled model is two-dimensional over `K(2, 𝔽_2)`, not the zero space. -/
theorem tateTwo_finrank :
    finrank K(2, ZMod 2) (Diag 2 (ZMod 2) (Fin 2) ![0, 1]) = 2 :=
  (finrank_fin_fun K(2, ZMod 2)).trans rfl

/-- The labelled model has Newton number `t_N = v_2(det φ) = v_2(1 · 2) = 1`, the sum of its
slopes `0, 1`. -/
theorem tateTwo_newtonNumber :
    Isocrystal.newtonNumber 2 (ZMod 2) (Diag 2 (ZMod 2) (Fin 2) ![0, 1]) = 1 := by
  let b : Basis (Fin 2) K(2, ZMod 2) (Diag 2 (ZMod 2) (Fin 2) ![0, 1]) :=
    Pi.basisFun K(2, ZMod 2) (Fin 2)
  have hM : LinearMap.toMatrix b b (frobLin 2 (Diag 2 (ZMod 2) (Fin 2) ![0, 1])) =
      Matrix.diagonal fun i => ((2 : ℕ) : K(2, ZMod 2)) ^ (![0, 1] : Fin 2 → ℤ) i := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change ((2 : ℕ) : K(2, ZMod 2)) ^ (![0, 1] : Fin 2 → ℤ) i *
      φ(2, ZMod 2) (Finsupp.single j (1 : K(2, ZMod 2)) i) = _
    rw [frob_zmod]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Ne.symm hij, Matrix.diagonal_apply_ne _ hij]
  rw [newtonNumber_eq_det, ← LinearMap.det_toMatrix b, hM, Matrix.det_diagonal, Fin.prod_univ_two,
    ← zpow_add₀ (FractionRing.p_nonzero 2 (ZMod 2)), val_p_zpow, WithZero.log_exp]
  simp

end NT.Witnesses.NumberTheory.PAdicHodge.Isocrystal

