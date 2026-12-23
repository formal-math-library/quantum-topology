/-
The algebra of the gauge that carries one path of connections near another.
-/
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear

/-!
# Gauge fixing by a quaternion function

Connections `B` and `Z` couple quaternion functions by `∇ G = dG + B G - G Z`, with Laplacian
`Δ G = ∇^* ∇ G`.  For a path `G` in time the pair `(im (conj G G'), im (conj G ∇ G))` is, up to the
square of the length, the pair of the gauge transformation `G / |G|` carrying `B` near `Z`, and it
satisfies the gauge condition `γ' = d_Z^* b` exactly when `conj G (G'' - Δ G)` is real.  For
`G = 1 + ξ` with imaginary `ξ` this is a semilinear equation for `ξ`, quadratic, whose coefficients
are the difference `w = B - Z` and `d_Z^* w`.

* `FarTopology.InstantonClosed.gauge_row_eq`: the gauge condition of the pair.
* `FarTopology.InstantonClosed.twistedLaplacian_one_add`: the Laplacian at `1 + ξ`.
* `FarTopology.InstantonClosed.gauge_row_eq_zero`: the semilinear equation gives the gauge
  condition.
* `FarTopology.InstantonClosed.im_star_mul_twistedDeriv`, `im_star_mul_deriv`: the pair of the
  gauge transformation `G / |G|`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- Taking the imaginary part is a continuous linear map. -/
theorem exists_clm_eq_im : ∃ L : ℍ[ℝ] →L[ℝ] ℍ[ℝ], ∀ q, L q = q.im :=
  ⟨LinearMap.toContinuousLinearMap (IsLinearMap.mk' (fun q : ℍ[ℝ] => q.im)
    ⟨fun p q => Quaternion.im_add p q, fun r q => Quaternion.im_smul q r⟩), fun _ => rfl⟩

/-- The imaginary part of a derivative. -/
theorem hasDerivAt_im {f : ℝ → ℍ[ℝ]} {f' : ℍ[ℝ]} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).im) f'.im t := by
  obtain ⟨L, hL⟩ := exists_clm_eq_im
  simp only [← hL]
  exact L.hasFDerivAt.comp_hasDerivAt t h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The derivative along the frame commutes with the imaginary part. -/
theorem deriv_im (a : Fin 3) {p : M → ℍ[ℝ]} {x : M}
    (hp : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) p x) :
    e.deriv a (fun y => (p y).im) x = (e.deriv a p x).im := by
  obtain ⟨L, hL⟩ := exists_clm_eq_im
  simp only [← hL]
  exact Manifold.frameDeriv_clm_apply e.toFun a L hp

/-- The derivative `dG + B G - G Z` of a quaternion function between two connections. -/
def twistedDeriv (B Z : Form M) (G : M → ℍ[ℝ]) : Form M :=
  fun a x => e.deriv a G x + B a x * G x - G x * Z a x

/-- The Laplacian of quaternion functions between two connections. -/
def twistedLaplacian (B Z : Form M) (G : M → ℍ[ℝ]) (x : M) : ℍ[ℝ] :=
  -∑ a, (e.deriv a (twistedDeriv e B Z G a) x +
    Manifold.frameDivergence e.isFrame a x • twistedDeriv e B Z G a x +
    B a x * twistedDeriv e B Z G a x - twistedDeriv e B Z G a x * Z a x)

variable {B Z : Form M} {G : M → ℍ[ℝ]}

/-- The derivative between two connections of a smooth function is smooth. -/
theorem contMDiff_twistedDeriv (hB : IsConnection B) (hZ : IsConnection Z)
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ G) (a : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (twistedDeriv e B Z G a) :=
  ((e.contMDiff_deriv a hG).add (contDiff_mul.comp_contMDiff ((hB a).1.prodMk_space hG))).sub
    (contDiff_mul.comp_contMDiff (hG.prodMk_space (hZ a).1))

/-- The adjoint derivative of `im (conj G ∇ G)` is the imaginary part of `conj G Δ G`. -/
theorem covAdjoint_im_star_mul (hB : IsConnection B) (hZ : IsConnection Z)
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ G) (x : M) :
    covAdjoint e Z (fun a y => (star (G y) * twistedDeriv e B Z G a y).im) x =
      (star (G x) * twistedLaplacian e B Z G x).im := by
  have hterm : ∀ a, e.deriv a (fun y => (star (G y) * twistedDeriv e B Z G a y).im) x +
      Manifold.frameDivergence e.isFrame a x • (star (G x) * twistedDeriv e B Z G a x).im +
      ⁅Z a x, (star (G x) * twistedDeriv e B Z G a x).im⁆ =
      (star (G x) * (e.deriv a (twistedDeriv e B Z G a) x +
        Manifold.frameDivergence e.isFrame a x • twistedDeriv e B Z G a x +
        B a x * twistedDeriv e B Z G a x - twistedDeriv e B Z G a x * Z a x)).im := fun a => by
    obtain ⟨L, hL⟩ := exists_clm_eq_star
    have hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => star (G y)) x := by
      simp only [← hL]
      exact (L.contMDiff.comp hG).mdifferentiableAt (by simp)
    have hd := (contMDiff_twistedDeriv e hB hZ hG a).mdifferentiableAt (x := x)
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    set N := twistedDeriv e B Z G a x with hN
    have hBs : star (B a x) = -B a x := Quaternion.star_eq_neg.2 ((hB a).2 x)
    have hZs : star (Z a x) = -Z a x := Quaternion.star_eq_neg.2 ((hZ a).2 x)
    have hds : e.deriv a (fun y => star (G y)) x =
        star N + star (G x) * B a x - Z a x * star (G x) := by
      rw [e.deriv_star a (hG.mdifferentiableAt (by simp)),
        show e.deriv a G x = N - B a x * G x + G x * Z a x by
          simp only [hN, twistedDeriv]; abel]
      simp only [star_add, star_sub, star_mul, hBs, hZs, mul_neg, neg_mul]
      abel
    have hlie : ⁅Z a x, (star (G x) * N).im⁆ =
        (Z a x * (star (G x) * N) - star (G x) * N * Z a x).im := by
      ext <;> simp [Ring.lie_def, (hZ a).2 x] <;> ring
    have hNN : (star N * N).im = 0 := by
      rw [Quaternion.star_mul_self]; rfl
    have hsd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ])
        (fun y => star (G y) * twistedDeriv e B Z G a y) x := hs.mul hd
    rw [deriv_im e a hsd, e.deriv_fun_mul a hs hd, hds, hlie]
    have hsplit : star (G x) * e.deriv a (twistedDeriv e B Z G a) x +
        (star N + star (G x) * B a x - Z a x * star (G x)) * N +
        Manifold.frameDivergence e.isFrame a x • (star (G x) * N) +
        (Z a x * (star (G x) * N) - star (G x) * N * Z a x) =
        star (G x) * (e.deriv a (twistedDeriv e B Z G a) x +
          Manifold.frameDivergence e.isFrame a x • N + B a x * N - N * Z a x) + star N * N := by
      simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, mul_assoc]
      abel
    rw [← Quaternion.im_smul, ← Quaternion.im_add, ← Quaternion.im_add, hsplit, Quaternion.im_add,
      hNN, add_zero]
  obtain ⟨L, hL⟩ := exists_clm_eq_im
  simp only [covAdjoint, twistedLaplacian, hterm]
  simp only [← hL, ← map_sum, ← map_neg, ← mul_neg, ← Finset.mul_sum]

/-- **The gauge condition of the pair of a quaternion path** is the imaginary part of
`conj G (G'' - Δ G)`. -/
theorem gauge_row_eq {G : ℝ → M → ℍ[ℝ]} {G' : ℝ → ℍ[ℝ]} {G'' : ℍ[ℝ]} {t : ℝ} {x : M}
    (hB : IsConnection B) (hZ : IsConnection Z) (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (G t))
    (h1 : HasDerivAt (fun s => G s x) (G' t) t) (h2 : HasDerivAt G' G'' t) :
    deriv (fun s => (star (G s x) * G' s).im) t -
        covAdjoint e Z (fun a y => (star (G t y) * twistedDeriv e B Z (G t) a y).im) x =
      (star (G t x) * (G'' - twistedLaplacian e B Z (G t) x)).im := by
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  have hs : HasDerivAt (fun s => star (G s x)) (star (G' t)) t := by
    simp only [← hL]
    exact L.hasFDerivAt.comp_hasDerivAt t h1
  have hs' : HasDerivAt (fun s => star (G s x) * G' s)
      (star (G' t) * G' t + star (G t x) * G'') t := hs.mul h2
  rw [(hasDerivAt_im hs').deriv, covAdjoint_im_star_mul e hB hZ hG, mul_sub,
    Quaternion.im_sub, Quaternion.im_add, Quaternion.star_mul_self]
  exact congrArg (· - _) (zero_add _)

/-- The difference between the imaginary parts of the Laplacians of `Z` and between `B` and `Z`. -/
theorem twistedLaplacian_one_add (hB : IsConnection B) (hZ : IsConnection Z) {ξ : M → ℍ[ℝ]}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) (x : M) :
    twistedLaplacian e B Z (fun y => 1 + ξ y) x =
      covAdjoint e Z (covDeriv e Z ξ) x +
        (covAdjoint e Z (B - Z) x + ((∑ a, ‖(B - Z) a x‖ ^ 2 : ℝ) : ℍ[ℝ])) * (1 + ξ x) -
        2 * ∑ a, (B - Z) a x * covDeriv e Z ξ a x := by
  set w := B - Z with hw
  have hB' : ∀ a y, B a y = Z a y + w a y := fun a y => by simp [hw]
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => 1 + ξ y := contMDiff_const.add hξ
  have hdG : ∀ a y, e.deriv a (fun z => 1 + ξ z) y = e.deriv a ξ y := fun a y => by
    rw [e.deriv_fun_add a mdifferentiableAt_const (hξ.mdifferentiableAt (by simp)),
      show e.deriv a (fun _ => (1 : ℍ[ℝ])) y = 0 from
        Manifold.frameDeriv_fun_const e.toFun a (1 : ℍ[ℝ]) y, zero_add]
  have htw : ∀ a, twistedDeriv e B Z (fun z => 1 + ξ z) a =
      fun y => covDeriv e Z ξ a y + w a y * (1 + ξ y) := fun a => funext fun y => by
    simp only [twistedDeriv, covDeriv, hdG, hB', Ring.lie_def, add_mul, mul_add, mul_one, one_mul]
    abel
  have hcd : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (covDeriv e Z ξ a) := fun a =>
    (e.contMDiff_deriv a hξ).add
      ((contDiff_mul.comp_contMDiff ((hZ a).1.prodMk_space hξ)).sub
        (contDiff_mul.comp_contMDiff (hξ.prodMk_space (hZ a).1)))
  have hwd : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w a) := fun a => (hB a).1.sub (hZ a).1
  have hsq : ∀ a, w a x * w a x = -((‖w a x‖ ^ 2 : ℝ) : ℍ[ℝ]) := fun a => by
    have hs : star (w a x) = -w a x :=
      Quaternion.star_eq_neg.2 (by simp [hw, (hB a).2 x, (hZ a).2 x])
    have h := Quaternion.star_mul_self (w a x)
    rw [hs, neg_mul, Quaternion.normSq_eq_norm_mul_self, ← sq ‖w a x‖] at h
    exact neg_eq_iff_eq_neg.1 h
  have hterm : ∀ a, e.deriv a (twistedDeriv e B Z (fun z => 1 + ξ z) a) x +
      Manifold.frameDivergence e.isFrame a x • twistedDeriv e B Z (fun z => 1 + ξ z) a x +
      B a x * twistedDeriv e B Z (fun z => 1 + ξ z) a x -
        twistedDeriv e B Z (fun z => 1 + ξ z) a x * Z a x =
      (e.deriv a (covDeriv e Z ξ a) x +
        Manifold.frameDivergence e.isFrame a x • covDeriv e Z ξ a x +
          ⁅Z a x, covDeriv e Z ξ a x⁆) +
      ((e.deriv a (w a) x + Manifold.frameDivergence e.isFrame a x • w a x +
        ⁅Z a x, w a x⁆) * (1 + ξ x) + -((‖w a x‖ ^ 2 : ℝ) : ℍ[ℝ]) * (1 + ξ x) +
        2 * (w a x * covDeriv e Z ξ a x)) := fun a => by
    have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => w a y * (1 + ξ y) :=
      contDiff_mul.comp_contMDiff ((hwd a).prodMk_space hG)
    rw [htw a, e.deriv_fun_add a ((hcd a).mdifferentiableAt (by simp))
        (h1.mdifferentiableAt (by simp)),
      e.deriv_fun_mul a ((hwd a).mdifferentiableAt (by simp)) (hG.mdifferentiableAt (by simp)),
      hdG, ← hsq]
    simp only [hB', covDeriv, Ring.lie_def, smul_add, two_mul, add_mul, mul_add, sub_mul, mul_sub,
      smul_mul_assoc, mul_one, mul_assoc]
    abel
  have hc : ((∑ a, ‖w a x‖ ^ 2 : ℝ) : ℍ[ℝ]) = ∑ a, ((‖w a x‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    simp only [← Quaternion.algebraMap_def, map_sum]
  rw [hc]
  simp only [twistedLaplacian, covAdjoint, hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_neg_distrib, add_mul, neg_mul]
  abel

/-- **The semilinear equation gives the gauge condition**: if `ξ'' - Δ_Z ξ` has the value displayed
in terms of `w = B - Z`, then `conj G (G'' - Δ G)` is real at `G = 1 + ξ`. -/
theorem gauge_row_eq_zero (hB : IsConnection B) (hZ : IsConnection Z) {ξ : M → ℍ[ℝ]}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) {x : M} (hre : (ξ x).re = 0) {ξ'' : ℍ[ℝ]}
    (hφ : (covAdjoint e Z (B - Z) x).re = 0) (hη : ∀ a, (covDeriv e Z ξ a x).re = 0)
    (heq : ξ'' - covAdjoint e Z (covDeriv e Z ξ) x =
      covAdjoint e Z (B - Z) x + (1 / 2 : ℝ) • ⁅covAdjoint e Z (B - Z) x, ξ x⁆ -
        ∑ a, ⁅(B - Z) a x, covDeriv e Z ξ a x⁆ +
        (⟪covAdjoint e Z (B - Z) x, ξ x⟫ - 2 * ∑ a, ⟪(B - Z) a x, covDeriv e Z ξ a x⟫) • ξ x) :
    (star (1 + ξ x) * (ξ'' - twistedLaplacian e B Z (fun y => 1 + ξ y) x)).im = 0 := by
  set φ := covAdjoint e Z (B - Z) x
  set η := covDeriv e Z ξ
  set w := B - Z with hw
  set W : ℝ := ∑ a, ‖w a x‖ ^ 2
  set s : ℝ := -W + ⟪φ, ξ x⟫ - 2 * ∑ a, ⟪w a x, η a x⟫
  have hwre : ∀ a, (w a x).re = 0 := fun a => by simp [hw, (hB a).2 x, (hZ a).2 x]
  have hprod : ∀ p q : ℍ[ℝ], p.re = 0 → q.re = 0 →
      p * q = ((-⟪p, q⟫ : ℝ) : ℍ[ℝ]) + (1 / 2 : ℝ) • ⁅p, q⁆ := fun p q hp hq => by
    ext <;> simp [Ring.lie_def, Quaternion.inner_def, hp, hq] <;> ring
  have hsum : 2 * ∑ a, w a x * η a x =
      ((-(2 * ∑ a, ⟪w a x, η a x⟫) : ℝ) : ℍ[ℝ]) + ∑ a, ⁅w a x, η a x⁆ := by
    simp only [two_mul, Fin.sum_univ_three, hprod _ _ (hwre _) (hη _)]
    ext <;> simp <;> ring
  have hR : ξ'' - twistedLaplacian e B Z (fun y => 1 + ξ y) x = s • (1 + ξ x) := by
    rw [twistedLaplacian_one_add e hB hZ hξ, ← hw, hsum, add_mul, mul_add φ, mul_one,
      hprod φ (ξ x) hφ hre, eq_add_of_sub_eq heq, Quaternion.coe_mul_eq_smul]
    simp only [s, W]
    simp only [Fin.sum_univ_three]
    ext <;> simp [hre, hφ] <;> ring
  rw [hR, mul_smul_comm, Quaternion.star_mul_self, Quaternion.im_smul]
  exact smul_zero _

/-- The form of a multiple of a gauge transformation is that multiple, squared, of the transformed
connection less the reference. -/
theorem im_star_mul_twistedDeriv (hB : IsConnection B) (hZ : IsConnection Z) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) {ρ : M → ℝ} (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ) (a : Fin 3) (x : M) :
    (star (ρ x • g x) * twistedDeriv e B Z (fun y => ρ y • g y) a x).im =
      ρ x ^ 2 • (gaugeTransform e g B - Z) a x := by
  have hd : e.deriv a (fun y => ρ y • g y) x =
      Manifold.frameDeriv e.toFun a ρ x • g x + ρ x • e.deriv a g x :=
    Manifold.frameDeriv_fun_bilin e.toFun a (ContinuousLinearMap.lsmul ℝ ℝ (E := ℍ[ℝ]))
      (hρ.mdifferentiableAt (by simp)) (mdifferentiableAt_of_mem_gaugeGroup hg x)
  have hre := (isConnection_gaugeTransform e hg hB a).2 x
  have key : star (ρ x • g x) * twistedDeriv e B Z (fun y => ρ y • g y) a x =
      ((ρ x * Manifold.frameDeriv e.toFun a ρ x : ℝ) : ℍ[ℝ]) +
        ρ x ^ 2 • (gaugeTransform e g B - Z) a x := by
    rw [← Quaternion.algebraMap_def, Algebra.algebraMap_eq_smul_one,
      ← star_mul_of_mem_gaugeGroup hg x]
    simp only [twistedDeriv, gaugeTransform, hd, inv_eq_star_of_mem_gaugeGroup hg, Pi.sub_apply,
      Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, mul_add, mul_sub, smul_add, smul_sub,
      smul_smul, sq, mul_assoc]
    rw [← mul_assoc (star (g x)) (g x), star_mul_of_mem_gaugeGroup hg x, one_mul,
      mul_comm (Manifold.frameDeriv e.toFun a ρ x) (ρ x)]
    abel
  rw [key, Quaternion.im_add, Quaternion.im_coe, zero_add, Quaternion.im_smul]
  ext <;> simp [hre, (hZ a).2 x]

/-- The time part of a multiple of a path of unit quaternions is that multiple, squared, of its
logarithmic derivative. -/
theorem im_star_mul_deriv {ρ : ℝ → ℝ} {g : ℝ → ℍ[ℝ]} {t : ℝ} (hρ : DifferentiableAt ℝ ρ t)
    (hg : DifferentiableAt ℝ g t) (hunit : ∀ s, ‖g s‖ = 1) :
    (star (ρ t • g t) * deriv (fun s => ρ s • g s) t).im =
      ρ t ^ 2 • (star (g t) * deriv g t).im := by
  rw [deriv_fun_smul hρ hg]
  have h1 : star (g t) * g t = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hunit t]
    simp
  simp only [Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, mul_add, h1,
    smul_smul, Quaternion.im_add, Quaternion.im_smul, sq]
  simp

end FarTopology.InstantonClosed

end
