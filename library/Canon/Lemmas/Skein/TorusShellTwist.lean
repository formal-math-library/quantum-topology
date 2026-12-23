/-
The twist formula for threadings along the curves of a torus shell.
-/
import Canon.Lemmas.Algebra.ThreeTermRecurrence
import Canon.Lemmas.Skein.ThreadIsotopy
import Canon.Lemmas.Skein.TorusCrossing
import Canon.Lemmas.Skein.TorusDoubleCrossing
import Canon.Lemmas.Skein.TorusSlopeBand
import Canon.Lemmas.Skein.TorusThreaded
import Canon.Lemmas.Skein.TwicePuncturedDiscAlgebra
import Canon.Lemmas.Torus.SlopeParam

/-!
# The twist formula on a torus shell

Let `j` embed the thickened torus `(Circle × Circle) × ℝ` in an oriented three-manifold `M`,
as a shell around a solid torus: the curve of slope `(0, 1)` is a meridian, which bounds a disc
on the lower side of the shell.  In the skein module this says that multiplying an element of
the skein algebra of the torus on the right by the class of the meridian, and then applying
`j`, multiplies by `-(A² + A⁻²)`.

The curves of slope `(1, k)` of the shell are then the core of the solid torus with `k` full
twists of its framing, and the threadings of the Chebyshev polynomial `T_N` along them are the
images `y k` of the elements `(N, N k)_T`.  By the product-to-sum formula of Frohman and Gelca
the images of the elements `(N, k)_T` satisfy a three-term recurrence,
`A ^ N y (k + 1) + A⁻¹ ^ N y (k - 1) = -(A² + A⁻²) y k`.  Its characteristic roots
`-A ^ (-N - 2)` and `-A ^ (-N + 2)` have the same `N`-th power when `A ^ (4 N) = 1`, and so one
full twist of the framing multiplies the threading of `T_N` by the scalar
`(-1) ^ N A ^ (∓(N² + 2 N))`.

## Main definitions and results

* `Skein.torusSlopeBand p q`: the vertical band of heights `[-1, 1]` over the curve of slope
  `(p, q)` of the torus.
* `Skein.thread_torusSlopeBand`: threading `T_n` along it gives `(n p, n q)_T`.
* `Skein.torusThreaded_mul_meridian`: the product of `(N, k)_T` and the meridian.
* `Skein.thread_comp_torusSlopeBand_one_one`, `Skein.thread_comp_torusSlopeBand_one_neg_one`:
  the twist formula.
-/

open scoped Manifold ContDiff Real
open Set Polynomial

noncomputable section

namespace Skein

/-- The vertical band of heights `[-1, 1]` over the curve of slope `(p, q)` of the torus: the
point `(s, t)` is sent to the point of height `t` over `(exp (2π i p s), exp (2π i q s))`. -/
def torusSlopeBand (p q : ℤ) (x : ℝ × ℝ) : (Circle × Circle) × ℝ :=
  ((Circle.exp (2 * π * p * x.1), Circle.exp (2 * π * q * x.1)), x.2)

/-- The band over a slope curve is the vertical band of height `0` and half-height `1` over its
parametrisation. -/
theorem torusSlopeBand_eq_verticalBand (p q : ℤ) :
    torusSlopeBand p q = verticalBand (Torus.slopeParam p q) (fun _ => 0) 1 := by
  funext x
  simp [torusSlopeBand, verticalBand, Torus.slopeParam]

/-- For coprime `p` and `q` the band over the curve of slope `(p, q)` is a band of the thickened
torus. -/
theorem isBandFamily_torusSlopeBand {p q : ℤ} (h : IsCoprime p q) :
    IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => torusSlopeBand p q := by
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [hcon.1, hcon.2] at h
    exact not_isCoprime_zero_zero h
  rw [torusSlopeBand_eq_verticalBand]
  exact isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => Torus.slopeParam p q)
    (m := fun _ => 0) (r := fun _ => 1) (fun _ => one_pos)
    (fun _ => Torus.contMDiff_slopeParam p q) (fun _ => Torus.periodic_slopeParam p q)
    (fun _ t => Torus.mfderiv_slopeParam_ne_zero hne t)
    (fun _ t t' e => (Torus.slopeParam_eq_iff h).1 e)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ _ => BoundarylessManifold.isInteriorPoint)

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- Threading the Chebyshev polynomial `T_n` along the band over the curve of coprime slope
`(p, q)` of the torus gives the threaded element `(n p, n q)_T`. -/
theorem thread_torusSlopeBand {p q : ℤ} (h : IsCoprime p q) (n : ℕ) :
    threadFamily (thickenedOrientation Surface.torusOrientation) A
        (fun _ : Fin 1 => Chebyshev.C R n) (fun _ => torusSlopeBand p q) =
      torusThreaded R A (n * p, n * q) := by
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [hcon.1, hcon.2] at h
    exact not_isCoprime_zero_zero h
  rw [torusSlopeBand_eq_verticalBand]
  rw [thread_verticalBand_const Surface.torusOrientation A (Torus.contMDiff_slopeParam p q)
    (Torus.periodic_slopeParam p q) (fun t => Torus.mfderiv_slopeParam_ne_zero hne t)
    (fun t t' e => (Torus.slopeParam_eq_iff h).1 e)
    (fun _ => BoundarylessManifold.isInteriorPoint) 0 one_pos, range_slopeParam_eq_torusCurve]
  have key := torusThreaded_zsmul R A (u := (p, q)) h n
  simpa using key.symm

/-- The product-to-sum formula of Frohman and Gelca for the product with the curve of slope
`(0, 1)`: `(N, k)_T (0, 1)_T = A ^ N (N, k + 1)_T + A⁻¹ ^ N (N, k - 1)_T`. -/
theorem torusThreaded_mul_meridian (N : ℕ) (k : ℤ) :
    torusThreaded R A ((N : ℤ), k) * torusThreaded R A (0, 1) =
      (A : R) ^ N • torusThreaded R A ((N : ℤ), k + 1) +
        ((A⁻¹ : Rˣ) : R) ^ N • torusThreaded R A ((N : ℤ), k - 1) := by
  have key := torusThreaded_mul_torusThreaded_of_basis R A
    (fun _ _ _ _ h => curveClass_torusCurve_mul_of_det_eq_one R A h)
    (fun _ _ _ _ h => curveClass_torusCurve_add_mul_sub_of_det_eq_one R A h) (N : ℤ) k 0 1
  have e : (N : ℤ) * 1 - k * 0 = N := by ring
  rw [e, add_zero, sub_zero, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at key
  exact key

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] (o : Manifold.Orientation I M)

/-- The image under an embedding `j` of the thickened torus of the threaded element `(N, k)_T`
satisfies the recurrence of the twist, when the meridian is killed on the right. -/
theorem map_torusThreaded_recurrence {j : (Circle × Circle) × ℝ → M}
    (hmer : ∀ x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A,
      SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A j
          (x * torusThreaded R A (0, 1)) =
        (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
          SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A j x)
    (N : ℕ) (k : ℤ) :
    (A : R) ^ N • SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A j
          (torusThreaded R A ((N : ℤ), k + 1)) +
        ((A⁻¹ : Rˣ) : R) ^ N • SkeinModule.map (thickenedOrientation Surface.torusOrientation)
          o R A j (torusThreaded R A ((N : ℤ), k - 1)) =
      (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
        SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A j
          (torusThreaded R A ((N : ℤ), k)) := by
  rw [← hmer, torusThreaded_mul_meridian, map_add, map_smul, map_smul]

/-- **The twist formula, positive twist.**  Let `j` be a smooth injective orientation-preserving
map of the thickened torus into `M` for which the meridian of slope `(0, 1)` is killed on the
right, and let `A ^ (4 N) = 1` while `A⁴ - 1` acts injectively on the skein module of `M`.  Then
threading `T_N` along the image of the curve of slope `(1, 1)` is `(-1) ^ N A⁻¹ ^ (N² + 2 N)`
times threading `T_N` along the image of the curve of slope `(1, 0)`. -/
theorem thread_comp_torusSlopeBand_one_one {j : (Circle × Circle) × ℝ → M}
    (hj : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) I ∞ j) (hinj : Function.Injective j)
    (ho : (thickenedOrientation Surface.torusOrientation).Preserves o j)
    (hmer : ∀ x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A,
      SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A j
          (x * torusThreaded R A (0, 1)) =
        (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
          SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A j x)
    {N : ℕ} (hN : (A : R) ^ (4 * N) = 1)
    (hreg : ∀ y : SkeinModule o R A, ((A : R) ^ 4 - 1) • y = 0 → y = 0) :
    threadFamily o A (fun _ : Fin 1 => Chebyshev.C R N) (fun _ p => j (torusSlopeBand 1 1 p)) =
      ((-1) ^ N * ((A⁻¹ : Rˣ) : R) ^ (N ^ 2 + 2 * N)) •
        threadFamily o A (fun _ : Fin 1 => Chebyshev.C R N) (fun _ p => j (torusSlopeBand 1 0 p)) := by
  have h11 : IsCoprime (1 : ℤ) 1 := isCoprime_one_left
  have h10 : IsCoprime (1 : ℤ) 0 := isCoprime_one_left
  rw [← SkeinModule.map_thread_comp hj hinj ho _ (isBandFamily_torusSlopeBand h11),
    ← SkeinModule.map_thread_comp hj hinj ho _ (isBandFamily_torusSlopeBand h10),
    thread_torusSlopeBand A h11, thread_torusSlopeBand A h10, mul_one, mul_zero]
  have key := Canon.ThreeTerm.twist_eq (A : R) ((A⁻¹ : Rˣ) : R) (Units.mul_inv A)
    (fun k : ℤ => SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A j
      (torusThreaded R A ((N : ℤ), k))) N (map_torusThreaded_recurrence A o hmer N) hN hreg
  exact key

/-- **The twist formula, negative twist.**  Under the hypotheses of
`Skein.thread_comp_torusSlopeBand_one_one`, threading `T_N` along the image of the curve of
slope `(1, -1)` is `(-1) ^ N A ^ (N² + 2 N)` times threading `T_N` along the image of the curve
of slope `(1, 0)`. -/
theorem thread_comp_torusSlopeBand_one_neg_one {j : (Circle × Circle) × ℝ → M}
    (hj : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) I ∞ j) (hinj : Function.Injective j)
    (ho : (thickenedOrientation Surface.torusOrientation).Preserves o j)
    (hmer : ∀ x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A,
      SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A j
          (x * torusThreaded R A (0, 1)) =
        (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
          SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A j x)
    {N : ℕ} (hN : (A : R) ^ (4 * N) = 1)
    (hreg : ∀ y : SkeinModule o R A, ((A : R) ^ 4 - 1) • y = 0 → y = 0) :
    threadFamily o A (fun _ : Fin 1 => Chebyshev.C R N) (fun _ p => j (torusSlopeBand 1 (-1) p)) =
      ((-1) ^ N * (A : R) ^ (N ^ 2 + 2 * N)) •
        threadFamily o A (fun _ : Fin 1 => Chebyshev.C R N) (fun _ p => j (torusSlopeBand 1 0 p)) := by
  have h11 : IsCoprime (1 : ℤ) (-1) := isCoprime_one_left
  have h10 : IsCoprime (1 : ℤ) 0 := isCoprime_one_left
  rw [← SkeinModule.map_thread_comp hj hinj ho _ (isBandFamily_torusSlopeBand h11),
    ← SkeinModule.map_thread_comp hj hinj ho _ (isBandFamily_torusSlopeBand h10),
    thread_torusSlopeBand A h11, thread_torusSlopeBand A h10, mul_one, mul_zero]
  have hab : ((A⁻¹ : Rˣ) : R) * (A : R) = 1 := Units.inv_mul A
  have hN' : ((A⁻¹ : Rˣ) : R) ^ (4 * N) = 1 := by
    have e : ((A⁻¹ : Rˣ) : R) ^ (4 * N) * (A : R) ^ (4 * N) = 1 := by
      rw [← mul_pow, hab, one_pow]
    rwa [hN, mul_one] at e
  have hreg' : ∀ y : SkeinModule o R A, (((A⁻¹ : Rˣ) : R) ^ 4 - 1) • y = 0 → y = 0 := by
    intro y hy
    refine hreg y ?_
    have hy' := congrArg (fun z => (-(A : R) ^ 4) • z) hy
    simp only [smul_smul, smul_zero] at hy'
    have c : -(A : R) ^ 4 * (((A⁻¹ : Rˣ) : R) ^ 4 - 1) = (A : R) ^ 4 - 1 := by
      have e4 : ((A⁻¹ : Rˣ) : R) ^ 4 * (A : R) ^ 4 = 1 := by rw [← mul_pow, hab, one_pow]
      linear_combination -e4
    rwa [c] at hy'
  have key := Canon.ThreeTerm.twist_eq ((A⁻¹ : Rˣ) : R) (A : R) hab
    (fun k : ℤ => SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A j
      (torusThreaded R A ((N : ℤ), -k))) N (fun k => by
        have h := map_torusThreaded_recurrence A o hmer N (-k)
        have e1 : -(k + 1) = -k - 1 := by ring
        have e2 : -(k - 1) = -k + 1 := by ring
        simp only [e1, e2]
        rw [add_comm, h]
        congr 1
        ring) hN' hreg'
  simpa using key

end Skein
