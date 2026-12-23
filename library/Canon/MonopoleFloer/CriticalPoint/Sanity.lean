/-
Tests for critical points on the blow-up, their non-degeneracy and their three kinds.
-/
import Canon.MonopoleFloer.CriticalPoint
import Canon.Lemmas.MonopoleFloer.CriticalEigenvectors
import Canon.Lemmas.MonopoleFloer.CriticalKinds
import Canon.Lemmas.MonopoleFloer.FlatTorusIrreducible
import Canon.Lemmas.MonopoleFloer.FlatTorusWaves
import Canon.Lemmas.MonopoleFloer.QuotientZeros
import Canon.MonopoleFloer.Perturbation.Sanity
import Canon.MonopoleFloer.Witnesses.FlatTorusHessian
import Canon.Lemmas.MonopoleFloer.FlatTorusReducible

/-!
# Tests for critical points of monopole Floer theory

* A reducible critical point is a zero of the connection equation with an eigenspinor of the
  perturbed Dirac operator, and `Λ` is the eigenvalue.
* On a closed manifold with a field without zeros and a tame perturbation a class is one gauge
  orbit, `Λ` and the kind can be read off from any representative, and the irreducible classes are
  the solutions of the perturbed equations up to gauge.  If all critical points are non-degenerate,
  every class is of exactly one of the three kinds.
* Under the same assumptions the classes are the zeros of the vector field on the space of gauge
  orbits `B^σ(Y, s)`, as in the source.  There the vector field vanishes where it is tangent to the
  orbits upstairs, and this is so only where it vanishes.
* On the flat three-torus the waves `exp (2π n x₂ k)` are eigenspinors of the Dirac operator with
  the eigenvalues `2π n`.  They give infinitely many boundary stable and unstable classes over one
  flat connection, and a gauge transformation with winding makes them constant.
* On the flat three-torus with the perturbation `torusPerturbation μ` the constant spinors `1`
  and `j` give reducible critical points with `Λ = -μ` and `Λ = μ`.  For `0 < |μ| < π` they are
  non-degenerate, although the tangents of their gauge orbits are killed by the derivative; for
  `μ = 0` the first is degenerate, because `j` has the same eigenvalue.
* With the part of that perturbation on the spinor alone, the first is never isolated: the harmonic
  form `dx₀` moves it through critical points, whatever `μ` is.  So it is degenerate.
* With `μ` times the spinor added, the first has `Λ = 0` and is degenerate: the derivative kills the
  normal to the boundary.
* The classes of critical points on the torus are exactly the gauge orbits; for `0 < μ` the class
  of `j` is boundary stable and not unstable, that of `1` is boundary unstable and not stable;
  for `μ = 0` the class of `1` is of none of the three kinds.
* An irreducible critical point of a constant perturbation, which is non-degenerate; without the
  perturbation it is neither critical nor non-degenerate.
-/

namespace MonopoleFloer

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten

noncomputable section

section General

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y)

/-- A reducible point is critical exactly when the connection part of the gradient vanishes and
the spinor is an eigenvector of the perturbed Dirac operator. -/
theorem isCriticalPoint_iff_of_radius_eq_zero {c : BlownUp Y} (hc : IsConfiguration e c)
    (h0 : c.radius = 0) :
    IsCriticalPoint he u q c ↔ (gradient he u q c.blowDown).1 = 0 ∧
      ∀ y, spinorGradient he u q c y = rate he u q c • c.spinor y := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h.2,
      fun y => sub_eq_zero.1 (congrFun (congrArg (fun v => v.2.2) h.2) y)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hc, Prod.ext h1 (Prod.ext ?_ (funext fun y => sub_eq_zero.2 (h2 y)))⟩
    simp [blownGradient, h0]

/-- An irreducible critical point has `Λ = 0` and zero spinor equation. -/
theorem IsCriticalPoint.spinorGradient_eq_zero {c : BlownUp Y} (h : IsCriticalPoint he u q c)
    (hr : 0 < c.radius) : rate he u q c = 0 ∧ spinorGradient he u q c = 0 := by
  have h1 : rate he u q c * c.radius = 0 := congrArg (fun v => v.2.1) h.2
  have h2 : rate he u q c = 0 := (mul_eq_zero.1 h1).resolve_right hr.ne'
  refine ⟨h2, funext fun y => ?_⟩
  have h3 := sub_eq_zero.1 (congrFun (congrArg (fun v => v.2.2) h.2) y)
  rwa [h2, zero_smul] at h3

/-- The radius of a class of critical points. -/
def classRadius (a : CriticalClass he u q) : ℝ :=
  Quot.lift (fun c => c.1.radius) (fun c c' ⟨_, _, hgc⟩ => by
    simp [hgc, BlownUp.gauge]) a

/-- Irreducible classes are neither boundary stable nor boundary unstable. -/
theorem irreducibleClasses_disjoint :
    Disjoint (irreducibleClasses he u q) (stableClasses he u q ∪ unstableClasses he u q) := by
  rw [Set.disjoint_left]
  rintro a ⟨c, ⟨hc, rfl⟩, hr⟩ (⟨c', ⟨hc', he'⟩, hr', -⟩ | ⟨c', ⟨hc', he'⟩, hr', -⟩) <;>
  · have h := congrArg (classRadius he u q) he'
    simp only [classRadius] at h
    linarith

end General

section Tame

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- **The irreducible classes are the solutions up to gauge** of the perturbed equations with a
spinor that is not zero: below their representatives lie exactly these solutions, and each lies
below one class only. -/
theorem existsUnique_irreducibleClass {x : Field Y} (hx : IsSmoothField x) (h0 : x.2 ≠ 0) :
    gradient he u q x = 0 ↔ ∃! a : CriticalClass he u q, a ∈ irreducibleClasses he u q ∧
      ∃ c, a.IsRepresentedBy he u q c ∧ c.blowDown = x :=
  gradient_eq_zero_iff_existsUnique_class hx h0

variable [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
  (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q) {a : CriticalClass he u q} {c c' : BlownUp Y}

include hu hu0 hq

/-- **A class of critical points is one gauge orbit**, for a closed manifold, a field without zeros
and a tame perturbation. -/
theorem isRepresentedBy_iff (hc : a.IsRepresentedBy he u q c) :
    a.IsRepresentedBy he u q c' ↔ ∃ g ∈ gaugeGroup Y, c' = c.gauge (e := e) he u g := by
  refine ⟨a.areGaugeEquivalent hu0 hc, ?_⟩
  rintro ⟨g, hg, rfl⟩
  obtain ⟨h, rfl⟩ := hc
  exact ⟨h.gauge hu hu0 hq hg, (Quot.sound ⟨g, hg, rfl⟩).symm⟩

/-- **The kind of a class can be read off from any representative.** -/
theorem mem_kinds_iff (hc : a.IsRepresentedBy he u q c) :
    (a ∈ irreducibleClasses he u q ↔ 0 < c.radius) ∧
      (a ∈ stableClasses he u q ↔ c.radius = 0 ∧ 0 < rate he u q c) ∧
        (a ∈ unstableClasses he u q ↔ c.radius = 0 ∧ rate he u q c < 0) :=
  ⟨mem_irreducibleClasses_iff hu0 hc, mem_stableClasses_iff hu hu0 hq hc,
    mem_unstableClasses_iff hu hu0 hq hc⟩

/-- **The three kinds**: if all critical points are non-degenerate, every class is of exactly one
of them. -/
theorem kinds_partition (h : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) :
    irreducibleClasses he u q ∪ stableClasses he u q ∪ unstableClasses he u q = univ ∧
      Disjoint (irreducibleClasses he u q) (stableClasses he u q) ∧
        Disjoint (irreducibleClasses he u q) (unstableClasses he u q) ∧
          Disjoint (stableClasses he u q) (unstableClasses he u q) :=
  ⟨union_classes_eq_univ hu hu0 hq h, disjoint_classes hu hu0 hq⟩

end Tame

section Waves

/-- The smooth field `∂/∂x₂` has no zeros. -/
theorem torusFrame_two_smooth_ne_zero :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, torusFrame 2 x⟩ : TangentBundle (𝓡 3) (FlatTorus 3))) ∧
      ∀ x : FlatTorus 3, torusFrame 2 x ≠ 0 :=
  ⟨contMDiff_totalSpace_of_isLocalFrameOn isLocalFrameOn_torusFrame 2,
    fun x => (isLocalFrameOn_torusFrame.linearIndependent (mem_univ x)).ne_zero 2⟩

/-- The perturbation that adds `r` to the Dirac operator is tame. -/
theorem isTame_massPerturbation (r : ℝ) :
    IsTame (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) (massPerturbation r) :=
  isTame_scale r

/-- The waves are critical points. -/
theorem isCriticalPoint_wavePoint (r : ℝ) (n : ℤ) :
    IsCriticalPoint (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) (massPerturbation r)
      (wavePoint n) :=
  ⟨isConfiguration_wavePoint n, blownGradient_wavePoint r n⟩

variable {r : ℝ} {n m : ℤ}
  {a : CriticalClass isLocalFrameOn_torusFrame (torusFrame 2) (massPerturbation r)}

/-- **Infinitely many classes of both kinds over one flat connection**: the class of a wave is
boundary stable or unstable by the sign of the eigenvalue of the perturbed Dirac operator. -/
theorem mem_kinds_wavePoint (ha : a.IsRepresentedBy _ _ _ (wavePoint n)) :
    (a ∈ stableClasses isLocalFrameOn_torusFrame (torusFrame 2) (massPerturbation r) ↔
        0 < 2 * Real.pi * n + r) ∧
      (a ∈ unstableClasses isLocalFrameOn_torusFrame (torusFrame 2) (massPerturbation r) ↔
        2 * Real.pi * n + r < 0) := by
  have h := mem_kinds_iff torusFrame_two_smooth_ne_zero.1 torusFrame_two_smooth_ne_zero.2
    (isTame_massPerturbation r) ha
  rw [rate_wavePoint] at h
  exact ⟨h.2.1.trans (and_iff_right rfl), h.2.2.trans (and_iff_right rfl)⟩

/-- Waves with different eigenvalues lie in different classes, although they lie over the same
configuration. -/
theorem wavePoint_injective (hn : a.IsRepresentedBy _ _ _ (wavePoint n))
    (hm : a.IsRepresentedBy _ _ _ (wavePoint m)) : n = m := by
  obtain ⟨g, hg, h⟩ := a.areGaugeEquivalent torusFrame_two_smooth_ne_zero.2 hn hm
  have h1 := rate_gauge_of_isTame torusFrame_two_smooth_ne_zero.2 (contMDiff_direction
    isLocalFrameOn_torusFrame _ torusFrame_two_smooth_ne_zero.1 torusFrame_two_smooth_ne_zero.2) hg
      (isTame_massPerturbation r) hn.choose.1.1
  rw [← h, rate_wavePoint, rate_wavePoint] at h1
  exact_mod_cast (mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    (add_right_cancel h1)).symm

/-- **Gauge transformations with winding count**: the class of a wave is also that of the constant
spinor `1` over the flat connection of `-4π n dx₂`. -/
theorem isRepresentedBy_wavePoint (ha : a.IsRepresentedBy _ _ _ (wavePoint n)) :
    a.IsRepresentedBy _ _ _ ⟨fun _ => Pi.single 2 (-4 * Real.pi * n), 0, fun _ => 1⟩ :=
  (isRepresentedBy_iff torusFrame_two_smooth_ne_zero.1 torusFrame_two_smooth_ne_zero.2
    (isTame_massPerturbation r) ha).2 ⟨_, (gauge_wavePoint n).1, (gauge_wavePoint n).2.symm⟩

end Waves

section Torus

/-- The critical points of the perturbation `torusPerturbation μ` on the flat torus. -/
abbrev torusCritical (μ : ℝ) : Type :=
  {c : BlownUp (FlatTorus 3) //
    IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ) c}

/-- `i 1 i = -1`. -/
theorem unitI_conj_one : unitI * 1 * unitI = (-1 : ℝ) • (1 : ℍ[ℝ]) := by
  simp [unitI_mul_unitI]

/-- `i j i = j`. -/
theorem unitI_conj_unitJ : unitI * unitJ * unitI = (1 : ℝ) • unitJ := by
  rw [one_smul, unitI_mul_unitJ_mul_unitI]

/-- The constant spinor `1` gives a critical point. -/
theorem isCriticalPoint_one (μ : ℝ) :
    IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ) (constantPoint 1) :=
  isCriticalPoint_constantPoint μ (-1) norm_one unitI_conj_one

/-- The constant spinor `j` gives a critical point. -/
theorem isCriticalPoint_unitJ (μ : ℝ) :
    IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
      (constantPoint unitJ) :=
  isCriticalPoint_constantPoint μ 1 norm_unitJ unitI_conj_unitJ

/-- The value of `Λ` at `1` is `-μ`. -/
theorem rate_one (μ : ℝ) :
    rate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ) (constantPoint 1) = -μ := by
  rw [rate_constantPoint μ (-1) norm_one unitI_conj_one]
  ring

/-- The value of `Λ` at `j` is `μ`. -/
theorem rate_unitJ (μ : ℝ) :
    rate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ) (constantPoint unitJ) = μ := by
  rw [rate_constantPoint μ 1 norm_unitJ unitI_conj_unitJ, mul_one]

/-- The zero triple has vanishing vector field but is no critical point: it is no configuration. -/
theorem not_isCriticalPoint_zero :
    blownGradient isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 0) (constantPoint 0) =
        0 ∧
      ¬ IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 0)
        (constantPoint 0) := by
  refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), fun h => ?_⟩
  · funext y k
    simp [blownGradient, gradient, starCurvature_torus, constantPoint, BlownUp.blowDown,
      quadratic, spinorInner, clifford, torusPerturbation, frameDeriv_fun_const]
  · simp [blownGradient, constantPoint]
  · funext y
    show spinorGradient _ _ _ (constantPoint 0) y - rate _ _ _ (constantPoint 0) • (0 : ℍ[ℝ]) = 0
    simp [spinorGradient_constantPoint]
  · simpa [constantPoint] using h.1.2.2

/-- The spinor `(0, 1, 1)` is not critical without the constant perturbation. -/
theorem not_isCriticalPoint_irreduciblePoint :
    ¬ IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 0)
      ⟨0, 1, fun _ => 1⟩ := by
  intro h
  have h0 := congrFun (congrFun (congrArg Prod.fst h.2) 0) 0
  simp [blownGradient, gradient, starCurvature_torus, BlownUp.blowDown,
    quadratic, spinorInner, clifford, spinorSMul, torusPerturbation, frameDeriv_fun_const,
    direction_torus, imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h0

/-- An irreducible critical point. -/
theorem isCriticalPoint_irreduciblePoint :
    IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) constantPerturbation
      irreduciblePoint :=
  ⟨isConfiguration_irreduciblePoint, blownGradient_irreduciblePoint⟩

/-- The class of that point is irreducible. -/
theorem mem_irreducibleClasses_irreduciblePoint
    (h : IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) constantPerturbation
      irreduciblePoint) :
    Quot.mk _ ⟨irreduciblePoint, h⟩ ∈
      irreducibleClasses isLocalFrameOn_torus (torusFrame 0) constantPerturbation :=
  ⟨irreduciblePoint, ⟨h, rfl⟩, zero_lt_one⟩

/-- The class of a reducible point is not irreducible. -/
theorem not_mem_irreducibleClasses_one (μ : ℝ)
    (h : IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
      (constantPoint 1)) :
    Quot.mk _ ⟨constantPoint 1, h⟩ ∉
      irreducibleClasses isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ) := by
  rintro ⟨c, ⟨hc, hce⟩, hr⟩
  have h := congrArg (classRadius _ _ _) hce
  simp only [classRadius, constantPoint, BlownUp.radius_mk] at h
  linarith

/-- **Non-degenerate examples.** -/
theorem isNondegenerate_one {μ : ℝ} (hμ0 : μ ≠ 0) (hμ : |μ| < Real.pi) :
    IsNondegenerate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
      (constantPoint 1) := by
  refine isNondegenerate_constantPoint hμ0 hμ (by norm_num) norm_one unitI_conj_one
    fun m hm => ⟨m.re, -m.imI, ?_⟩
  have hJ := congrArg (fun x : ℍ[ℝ] => x.imJ) hm
  have hK := congrArg (fun x : ℍ[ℝ] => x.imK) hm
  simp [unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK] at hJ hK
  ext <;> simp [unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> linarith

/-- The constant spinor `j` is non-degenerate too. -/
theorem isNondegenerate_unitJ {μ : ℝ} (hμ0 : μ ≠ 0) (hμ : |μ| < Real.pi) :
    IsNondegenerate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
      (constantPoint unitJ) := by
  refine isNondegenerate_constantPoint hμ0 hμ (by norm_num) norm_unitJ unitI_conj_unitJ
    fun m hm => ⟨m.imJ, m.imK, ?_⟩
  have hR := congrArg (fun x : ℍ[ℝ] => x.re) hm
  have hI := congrArg (fun x : ℍ[ℝ] => x.imI) hm
  simp [unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK] at hR hI
  ext <;> simp [unitI, unitJ, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> linarith

/-- The variation by the constant multiple `-i` of the spinor `1` spans the orbit of the constant
gauge transformations. -/
def phaseVariation : Tangent (FlatTorus 3) :=
  (0, 0, fun _ => -unitI)

/-- The derivative at a non-degenerate point kills a non-zero variation: the tangent of the
gauge orbit.  So non-degeneracy is injectivity modulo gauge. -/
theorem hessian_phaseVariation (μ : ℝ) :
    IsTangent (torusFrame (d := 3)) (constantPoint 1) phaseVariation ∧ phaseVariation ≠ 0 ∧
      hessian isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ) (constantPoint 1)
        phaseVariation = 0 := by
  have hv : IsSmoothField (phaseVariation.1, phaseVariation.2.2) :=
    ⟨contMDiff_const, contMDiff_const⟩
  have hperp : ⟪(1 : ℍ[ℝ]), -unitI⟫ = (0 : ℝ) := by
    simp [Quaternion.inner_def, unitI, imQ_re]
  have ho : ∫ y, ⟪(1 : ℍ[ℝ]), phaseVariation.2.2 y⟫ ∂haar 3 = 0 := by
    simp [phaseVariation, hperp]
  have hsl : ∀ y, spinorLinearisation μ 1 phaseVariation y = μ • unitI := fun y => by
    have h0 : imQ (0 : Fin 3 → ℝ) = 0 := by ext <;> simp [imQ]
    simp [spinorLinearisation, phaseVariation, frameDeriv_fun_const, h0, unitI_mul_unitI]
  refine ⟨⟨hv, by rw [frameVolume_torusFrame_eq_haar]; exact ho⟩, fun h => ?_, ?_⟩
  · have h0 := congrArg (fun x : ℍ[ℝ] => x.imI) (congrFun (congrArg (fun v => v.2.2) h) 0)
    simp [phaseVariation, unitI, imQ_imI] at h0
  · refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
    · rw [hessian_constantPoint, lineDerivative_fst hv μ 1 y k]
      simp [phaseVariation, frameDeriv_fun_const]
    · rw [hessian_constantPoint, lineDerivative_radius hv μ (-1) norm_one unitI_conj_one ho]
      simp [phaseVariation]
    · rw [hessian_constantPoint, lineDerivative_spinor hv μ (-1) norm_one unitI_conj_one ho]
      simp only [hsl]
      have h1 : ⟪(1 : ℍ[ℝ]), μ • unitI⟫ = (0 : ℝ) := by
        simp [Quaternion.inner_def, unitI, imQ_re]
      simp [h1, phaseVariation]

/-- **An irreducible non-degenerate example**: the flat connection with the constant spinor `1`,
when a constant one-form is added to the curvature equation. -/
theorem isNondegenerate_irreduciblePoint :
    IsNondegenerate isLocalFrameOn_torus (torusFrame 0) constantPerturbation irreduciblePoint := by
  refine ⟨⟨isConfiguration_irreduciblePoint, blownGradient_irreduciblePoint⟩, ?_⟩
  rintro v ⟨hv, ho⟩ ⟨f, -, hf⟩
  rw [frameVolume_torusFrame_eq_haar] at ho
  exact exists_eq_gaugeDirection_of_irreducibleDerivative hv ho hf

/-- **Only critical points are non-degenerate**: without the constant one-form the vector field has
the same derivative at that point, but it does not vanish there. -/
theorem not_isNondegenerate_irreduciblePoint :
    ¬ IsNondegenerate isLocalFrameOn_torus (torusFrame 0) 0 irreduciblePoint := by
  intro h
  have h0 := congrFun (congrFun (congrArg Prod.fst h.1.2) 0) 0
  simp [blownGradient, gradient, starCurvature_torus, irreduciblePoint, BlownUp.blowDown, quadratic,
    spinorInner, clifford, spinorSMul, frameDeriv_fun_const, direction_torus, imQ_re, imQ_imI,
    imQ_imJ, imQ_imK] at h0

/-- The variation of the spinor `1` towards `j`. -/
def crossVariation : Tangent (FlatTorus 3) :=
  (0, 0, fun _ => unitJ)

/-- **A degenerate example.**  Without perturbation of the spinor equation the point of `1` is
degenerate: the two constant spinors have the same eigenvalue. -/
theorem not_isNondegenerate_one :
    ¬ IsNondegenerate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 0)
      (constantPoint 1) := by
  intro h
  have hv : IsSmoothField (crossVariation.1, crossVariation.2.2) :=
    ⟨contMDiff_const, contMDiff_const⟩
  have ho : ∫ y, ⟪(1 : ℍ[ℝ]), crossVariation.2.2 y⟫ ∂haar 3 = 0 := by
    simp [crossVariation, Quaternion.inner_def, unitJ, imQ_re]
  have hsl : ∀ y, spinorLinearisation 0 1 crossVariation y = 0 := fun y => by
    have h0 : imQ (0 : Fin 3 → ℝ) = 0 := by ext <;> simp [imQ]
    simp [spinorLinearisation, crossVariation, frameDeriv_fun_const, h0]
  have hH : hessian isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 0) (constantPoint 1)
      crossVariation = 0 := by
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
    · rw [hessian_constantPoint, lineDerivative_fst hv 0 1 y k]
      simp [crossVariation, frameDeriv_fun_const]
    · rw [hessian_constantPoint, lineDerivative_radius hv 0 (-1) norm_one unitI_conj_one ho]
      simp
    · rw [hessian_constantPoint, lineDerivative_spinor hv 0 (-1) norm_one unitI_conj_one ho]
      simp [hsl]
  have hT : IsTangent (torusFrame (d := 3)) (constantPoint 1) crossVariation :=
    ⟨hv, by rw [frameVolume_torusFrame_eq_haar]; exact ho⟩
  obtain ⟨f, -, hf⟩ := h.2 crossVariation hT (hH ▸ ⟨0, contMDiff_const, by
    rw [gaugeDirection_constantPoint]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · funext y k
      simp [Pi.zero_def, frameDeriv_fun_const]
    · funext y
      simp⟩)
  rw [gaugeDirection_constantPoint] at hf
  have h0 := congrArg (fun x : ℍ[ℝ] => x.imJ) (congrFun (congrArg (fun v => v.2.2) hf) 0)
  simp [crossVariation, unitI, unitJ, imQ_imJ] at h0

/-- **Reducible critical points are never isolated when the first Betti number is positive**, if the
perturbation only acts on the spinor: with a flat connection all its translates by the harmonic form
`dx₀` are critical. -/
theorem isCriticalPoint_harmonic (μ a : ℝ) :
    IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) (fun x => (0, (torusPerturbation μ x).2))
      ⟨fun _ => Pi.single 0 a, 0, fun _ => 1⟩ := by
  have hs (y : FlatTorus 3) : spinorGradient isLocalFrameOn_torus (torusFrame 0)
      (fun x => (0, (torusPerturbation μ x).2)) ⟨fun _ => Pi.single 0 a, 0, fun _ => 1⟩ y =
      (-μ - a / 2) • (1 : ℍ[ℝ]) := by
    show _ + blownPerturbation (torusPerturbation μ) _ y = _
    rw [blownPerturbation_torus, diracOperator_torus]
    ext <;> simp [frameDeriv_fun_const, unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  refine ⟨⟨⟨contMDiff_const, contMDiff_const⟩, le_rfl, by simp [frameVolume_torusFrame_eq_haar]⟩,
    Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext (mul_zero _) (funext fun y => ?_))⟩
  · simp [blownGradient, gradient, starCurvature_torus, BlownUp.blowDown, quadratic, spinorInner,
      clifford, frameDeriv_fun_const]
  · show spinorGradient _ _ _ _ y - rate _ _ _ _ • _ = _
    simp only [rate, hs, real_inner_smul_right]
    simp [frameVolume_torusFrame_eq_haar]

/-- So these critical points are degenerate, also when the perturbed Dirac operator has no other
eigenvectors of the same eigenvalue. -/
theorem not_isNondegenerate_harmonic (μ : ℝ) :
    ¬ IsNondegenerate isLocalFrameOn_torus (torusFrame 0) (fun x => (0, (torusPerturbation μ x).2))
      (constantPoint 1) := by
  intro h
  have hm (s : ℝ) : (constantPoint 1).move s (fun _ => Pi.single 0 1, 0, 0) =
      ⟨fun _ => Pi.single 0 s, 0, fun _ => 1⟩ :=
    BlownUp.ext (funext fun _ => by simp [BlownUp.move, constantPoint, ← Pi.single_smul'])
      (by simp [BlownUp.move, constantPoint]) (by simp [BlownUp.move, constantPoint])
  have hH : hessian isLocalFrameOn_torus (torusFrame 0) (fun x => (0, (torusPerturbation μ x).2))
      (constantPoint 1) (fun _ => Pi.single 0 1, 0, 0) = 0 := by
    simp only [hessian, hm, (isCriticalPoint_harmonic μ _).2]
    exact Prod.ext (funext fun _ => funext fun _ => deriv_const _ _)
      (Prod.ext (deriv_const _ _) (funext fun _ => deriv_const _ _))
  obtain ⟨f, -, hf⟩ := h.2 (fun _ => Pi.single 0 1, 0, 0)
    ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩ (hH ▸ ⟨0, contMDiff_const, by
      rw [gaugeDirection_constantPoint]
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · funext y k
        simp [Pi.zero_def, frameDeriv_fun_const]
      · funext y
        simp⟩)
  rw [gaugeDirection_constantPoint] at hf
  have h0 : f = fun _ => 0 := funext fun y => by
    simpa [unitI, imQ_imI] using
      congrArg (fun x : ℍ[ℝ] => x.imI) (congrFun (congrArg (fun v => v.2.2) hf) y)
  simpa [h0, frameDeriv_fun_const] using congrFun (congrFun (congrArg Prod.fst hf) 0) 0

/-- **The normal direction counts.**  With `μ` added to the Dirac operator the spinor `1` lies in
its kernel.  The derivative then kills the normal to the boundary, so the point is degenerate. -/
theorem not_isNondegenerate_normal (μ : ℝ) :
    IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) (normalPerturbation μ) (constantPoint 1) ∧
      ¬ IsNondegenerate isLocalFrameOn_torus (torusFrame 0) (normalPerturbation μ)
        (constantPoint 1) := by
  refine ⟨⟨isConfiguration_constantPoint norm_one,
    (blownGradient_normalPerturbation_one μ 0).trans (by simp; rfl)⟩, fun h => ?_⟩
  have hm (s : ℝ) : (constantPoint 1).move s (0, 1, 0) = ⟨0, s, fun _ => 1⟩ :=
    BlownUp.ext (by simp [BlownUp.move, constantPoint]) (by simp [BlownUp.move, constantPoint])
      (by simp [BlownUp.move, constantPoint])
  have hH : hessian isLocalFrameOn_torus (torusFrame 0) (normalPerturbation μ) (constantPoint 1)
      (0, 1, 0) = 0 := by
    simp only [hessian, hm, blownGradient_normalPerturbation_one]
    refine Prod.ext (funext fun _ => funext fun k => ?_)
      (Prod.ext (deriv_const _ _) (funext fun _ => deriv_const _ _))
    fin_cases k <;> simp
  obtain ⟨f, -, hf⟩ := h.2 (0, 1, 0) ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩
    (hH ▸ ⟨0, contMDiff_const, by
      rw [gaugeDirection_constantPoint]
      exact Prod.ext (by simp [Pi.zero_def, frameDeriv_fun_const]) (Prod.ext rfl (by simp; rfl))⟩)
  exact one_ne_zero (congrArg (fun v => v.2.1) hf)

/-- The quaternion by which the gauge transformation `g` multiplies spinors on the torus. -/
def gaugeFactor (g : FlatTorus 3 → ℂ) (y : FlatTorus 3) : ℍ[ℝ] :=
  ((g y).re : ℍ[ℝ]) - (g y).im • unitI

/-- The factor has square norm one. -/
theorem gaugeFactor_mul_star {g : FlatTorus 3 → ℂ} (hg : g ∈ gaugeGroup (FlatTorus 3))
    (y : FlatTorus 3) : gaugeFactor g y * star (gaugeFactor g y) = 1 := by
  have h : Quaternion.normSq (gaugeFactor g y) = 1 := by
    rw [Quaternion.normSq_def']
    have h2 : Complex.normSq (g y) = 1 := by rw [Complex.normSq_eq_norm_sq, hg.2 y, one_pow]
    rw [Complex.normSq_apply] at h2
    simp [gaugeFactor, unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    linarith
  rw [Quaternion.self_mul_star, h, Quaternion.coe_one]

/-- The gauge transform of a point on the torus in coordinates. -/
theorem gauge_torus (g : FlatTorus 3 → ℂ) (c : BlownUp (FlatTorus 3)) :
    c.gauge (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) g =
      ⟨fun y k => c.form y k - 2 * ((g y)⁻¹ * frameDeriv torusFrame k g y).im, c.radius,
        fun y => c.spinor y * gaugeFactor g y⟩ := by
  refine BlownUp.ext rfl rfl (funext fun y => ?_)
  simp [BlownUp.gauge, gaugeField, spinorSMul, direction_torus, gaugeFactor, unitI]

/-- The derivative of the gauge factor. -/
theorem frameDeriv_gaugeFactor {g : FlatTorus 3 → ℂ} (hg : g ∈ gaugeGroup (FlatTorus 3))
    (k : Fin 3) (y : FlatTorus 3) :
    frameDeriv torusFrame k (gaugeFactor g) y =
      -(((g y)⁻¹ * frameDeriv torusFrame k g y).im • (gaugeFactor g y * unitI)) := by
  set θ : ℝ := ((g y)⁻¹ * frameDeriv torusFrame k g y).im with hθ
  have hne : g y ≠ 0 := fun h => by
    have := hg.2 y
    simp [h] at this
  have hinv : (g y)⁻¹ = (starRingEnd ℂ) (g y) := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hg.2 y]
    simp
  have hd : frameDeriv torusFrame k g y = Complex.I * (θ : ℂ) * g y := by
    rw [hθ, hinv]
    exact frameDeriv_eq_I_mul_im_mul hg.1 hg.2 k y
  show frameDeriv torusFrame k (fun z => ((g z).re : ℍ[ℝ]) - (g z).im • unitI) y = _
  rw [frameDeriv_re_sub_im_smul (hg.1.mdifferentiableAt (by simp)) mdifferentiableAt_const k,
    frameDeriv_fun_const, hd]
  ext <;> simp [gaugeFactor, unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- Gauge transformations preserve `Λ`. -/
theorem rate_gauge_torus (μ : ℝ) {g : FlatTorus 3 → ℂ} (hg : g ∈ gaugeGroup (FlatTorus 3))
    {c : BlownUp (FlatTorus 3)} (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c.spinor) :
    rate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
        (c.gauge (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) g) =
      rate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ) c := by
  rw [gauge_torus]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hw : gaugeFactor g y * unitI = unitI * gaugeFactor g y := by
    simp [gaugeFactor, mul_sub, sub_mul, Quaternion.coe_commutes]
  have hwd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (gaugeFactor g) y := by
    have e : gaugeFactor g = fun z => ((g z).re • (1 : ℍ[ℝ])) - (g z).im • unitI := by
      funext z
      simp [gaugeFactor, ← Quaternion.coe_mul_eq_smul]
    rw [e]
    exact ((((Complex.reCLM.contMDiff.comp hg.1).smul contMDiff_const).sub
      ((Complex.imCLM.contMDiff.comp hg.1).smul contMDiff_const)).mdifferentiableAt (n := ∞)
        (by simp))
  have hd : ∀ k, frameDeriv torusFrame k (fun z => c.spinor z * gaugeFactor g z) y =
      frameDeriv torusFrame k c.spinor y * gaugeFactor g y -
        ((g y)⁻¹ * frameDeriv torusFrame k g y).im •
          (c.spinor y * (gaugeFactor g y * unitI)) := fun k => by
    rw [frameDeriv_fun_mul torusFrame k (hc.mdifferentiableAt (by simp)) hwd,
      frameDeriv_gaugeFactor hg, mul_neg, mul_smul_comm]
    abel
  have e : spinorGradient isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
      ⟨fun y k => c.form y k - 2 * ((g y)⁻¹ * frameDeriv torusFrame k g y).im, c.radius,
        fun y => c.spinor y * gaugeFactor g y⟩ y =
      spinorGradient isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ) c y *
        gaugeFactor g y := by
    have hs : ∀ a : Fin 3 → ℝ, imQ a = ∑ i, a i • imQ (Pi.single i 1) := fun a => by
      ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    simp only [spinorGradient, blownPerturbation_torus, diracOperator_torus, BlownUp.form_mk,
      BlownUp.spinor_mk, hd]
    rw [hs (fun k => c.form y k - 2 * ((g y)⁻¹ * frameDeriv torusFrame k g y).im),
      hs (c.form y)]
    simp only [Fin.sum_univ_three, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc,
      hw, neg_mul]
    module
  show ⟪c.spinor y * gaugeFactor g y, _⟫ = ⟪c.spinor y, _⟫
  rw [e, Quaternion.inner_def, Quaternion.inner_def, star_mul, ← mul_assoc, mul_assoc (c.spinor y),
    gaugeFactor_mul_star hg, mul_one]

/-- The product of gauge transformations acts as the composite on the torus. -/
theorem gauge_gauge_torus {g h : FlatTorus 3 → ℂ} (hg : g ∈ gaugeGroup (FlatTorus 3))
    (hh : h ∈ gaugeGroup (FlatTorus 3)) (c : BlownUp (FlatTorus 3)) :
    (c.gauge (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) g).gauge
        (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) h =
      c.gauge (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) (g * h) := by
  simp only [gauge_torus]
  refine BlownUp.ext (funext fun y => funext fun k => ?_) rfl (funext fun y => ?_) <;>
    simp only [BlownUp.form_mk, BlownUp.spinor_mk]
  · have hgn : g y ≠ 0 := fun h0 => by
      have := hg.2 y
      simp [h0] at this
    have hhn : h y ≠ 0 := fun h0 => by
      have := hh.2 y
      simp [h0] at this
    have e : frameDeriv torusFrame k (g * h) y =
        g y * frameDeriv torusFrame k h y + frameDeriv torusFrame k g y * h y :=
      frameDeriv_fun_mul torusFrame k (hg.1.mdifferentiableAt (by simp))
        (hh.1.mdifferentiableAt (by simp))
    have e2 : ((g * h) y)⁻¹ * frameDeriv torusFrame k (g * h) y =
        (g y)⁻¹ * frameDeriv torusFrame k g y + (h y)⁻¹ * frameDeriv torusFrame k h y := by
      rw [e, Pi.mul_apply]
      field_simp
      ring
    simp only [e2, Complex.add_im]
    ring
  · show c.spinor y * gaugeFactor g y * gaugeFactor h y = c.spinor y * gaugeFactor (g * h) y
    rw [mul_assoc]
    congr 1
    ext <;> simp [gaugeFactor, unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- **The classes are the gauge orbits.** -/
theorem mk_eq_mk_iff (μ : ℝ) (c c' : torusCritical μ) :
    (Quot.mk _ c : CriticalClass isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)) =
        Quot.mk _ c' ↔
      AreGaugeEquivalent (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
        c.1 c'.1 := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  have hone : (1 : FlatTorus 3 → ℂ) ∈ gaugeGroup (FlatTorus 3) :=
    ⟨contMDiff_const, fun _ => norm_one⟩
  have hunit : ∀ d : BlownUp (FlatTorus 3),
      d.gauge (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) 1 = d := fun d => by
    rw [gauge_torus]
    refine BlownUp.ext (funext fun y => funext fun k => ?_) rfl (funext fun y => ?_)
    · simp [Pi.one_def, frameDeriv_fun_const]
    · simp [gaugeFactor]
  have heq : Equivalence fun d d' : torusCritical μ =>
      AreGaugeEquivalent (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
        d.1 d'.1 := by
    refine ⟨fun d => ⟨1, hone, (hunit d.1).symm⟩, ?_, ?_⟩
    · rintro d d' ⟨g, hg, hd⟩
      have hconj : (fun y => (starRingEnd ℂ) (g y)) ∈ gaugeGroup (FlatTorus 3) :=
        ⟨Complex.conjCLE.toContinuousLinearMap.contMDiff.comp hg.1, fun y => by
          simpa using hg.2 y⟩
      refine ⟨_, hconj, ?_⟩
      have hprod : (g * fun y => (starRingEnd ℂ) (g y)) = 1 := by
        funext y
        simp [Complex.mul_conj', hg.2 y]
      rw [hd, gauge_gauge_torus hg hconj, hprod, hunit]
    · rintro d d' d'' ⟨g, hg, hd⟩ ⟨g', hg', hd'⟩
      refine ⟨g * g', ⟨contMDiff_iff_contDiff_comp_proj _ |>.2
        (((contMDiff_iff_contDiff_comp_proj g).1 hg.1).mul
          ((contMDiff_iff_contDiff_comp_proj g').1 hg'.1)),
        fun y => by simp [hg.2 y, hg'.2 y]⟩, ?_⟩
      rw [hd', hd, gauge_gauge_torus hg hg']
  exact heq.eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- The class of the point of `1` is also represented by the point of `-i`, its gauge transform
by the constant `i`. -/
theorem isRepresentedBy_constant_gauge (μ : ℝ)
    (a : CriticalClass isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ))
    (ha : a.IsRepresentedBy isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
      (constantPoint 1)) (hc : IsCriticalPoint isLocalFrameOn_torus (torusFrame 0)
    (torusPerturbation μ) (constantPoint (-unitI))) :
    a.IsRepresentedBy isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
      (constantPoint (-unitI)) := by
  obtain ⟨h, rfl⟩ := ha
  refine ⟨hc, (Quot.sound ⟨fun _ => Complex.I, ⟨contMDiff_const, fun _ => by simp⟩, ?_⟩).symm⟩
  rw [gauge_torus]
  refine BlownUp.ext (funext fun y => funext fun k => ?_) rfl (funext fun y => ?_)
  · simp [constantPoint, frameDeriv_fun_const]
  · simp [constantPoint, gaugeFactor]

/-- The number `Λ` of a class. -/
def classRate (μ : ℝ) (a : CriticalClass isLocalFrameOn_torus (torusFrame 0)
    (torusPerturbation μ)) : ℝ :=
  Quot.lift (fun c : torusCritical μ =>
      rate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ) c.1)
    (fun c c' ⟨g, hg, hgc⟩ => by rw [hgc, rate_gauge_torus μ hg c.2.1.1.2]) a

/-- The class of `j` is boundary stable and not unstable for `0 < μ`. -/
theorem mem_stableClasses_unitJ {μ : ℝ} (hμ : 0 < μ)
    (h : IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
      (constantPoint unitJ)) :
    Quot.mk _ ⟨constantPoint unitJ, h⟩ ∈
        stableClasses isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ) ∧
      Quot.mk _ ⟨constantPoint unitJ, h⟩ ∉
        unstableClasses isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ) := by
  refine ⟨⟨constantPoint unitJ, ⟨h, rfl⟩, rfl, by rwa [rate_unitJ]⟩, ?_⟩
  rintro ⟨c, ⟨hc, hce⟩, -, hr⟩
  have h := congrArg (classRate μ) hce
  simp only [classRate, rate_unitJ] at h
  linarith

/-- The class of `1` is boundary unstable and not stable for `0 < μ`. -/
theorem mem_unstableClasses_one {μ : ℝ} (hμ : 0 < μ)
    (h : IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
      (constantPoint 1)) :
    Quot.mk _ ⟨constantPoint 1, h⟩ ∈
        unstableClasses isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ) ∧
      Quot.mk _ ⟨constantPoint 1, h⟩ ∉
        stableClasses isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ) := by
  refine ⟨⟨constantPoint 1, ⟨h, rfl⟩, rfl, by
    rw [rate_one]; linarith⟩, ?_⟩
  rintro ⟨c, ⟨hc, hce⟩, -, hr⟩
  have h := congrArg (classRate μ) hce
  simp only [classRate, rate_one] at h
  linarith

/-- Without perturbation the class of `1` is of none of the three kinds. -/
theorem not_mem_kinds_one_zero
    (h : IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 0)
      (constantPoint 1)) :
    Quot.mk _ ⟨constantPoint 1, h⟩ ∉
      irreducibleClasses isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 0) ∪
        stableClasses isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 0) ∪
          unstableClasses isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 0) := by
  rintro ((h' | ⟨c, ⟨hc, hce⟩, -, hr⟩) | ⟨c, ⟨hc, hce⟩, -, hr⟩)
  · exact not_mem_irreducibleClasses_one 0 h h'
  all_goals
    have h := congrArg (classRate 0) hce
    simp only [classRate, rate_one] at h
    linarith

end Torus

end

end MonopoleFloer

namespace Supplements.Monopole

open scoped Manifold ContDiff Quaternion
open Set Manifold MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

variable (he u) in
/-- The blown-up configuration space `B^σ(Y, s)`: the gauge orbits of the points of the blow-up. -/
def GaugeOrbits : Type _ :=
  Quot fun c c' : {c : BlownUp Y // IsConfiguration e c} => AreGaugeEquivalent he u c.1 c'.1

variable (he u) in
/-- The gauge orbit of a point of the blow-up. -/
def gaugeOrbit (c : {c : BlownUp Y // IsConfiguration e c}) : GaugeOrbits he u :=
  Quot.mk _ c

/-- **The classes of critical points are the zeros on the quotient by gauge**: for a tame `q` the
classes correspond to the gauge orbits in `B^σ(Y, s)` on which `V^σ + q^σ` vanishes, and the points of
the orbit are the representatives of the class. -/
theorem exists_criticalClass_equiv_zeros
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
    (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q) :
    ∃ E : CriticalClass he u q ≃
        {x : GaugeOrbits he u // ∀ c, gaugeOrbit he u c = x → blownGradient he u q c.1 = 0},
      ∀ a c, a.IsRepresentedBy he u q c.1 ↔ gaugeOrbit he u c = (E a).1 := by
  refine ⟨criticalClassEquiv hu0 hu hq, fun a c => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨hc, rfl⟩
    rfl
  · have hc : IsCriticalPoint he u q c.1 := ⟨c.2, (criticalClassEquiv hu0 hu hq a).2 c h⟩
    exact ⟨hc, (criticalClassEquiv hu0 hu hq).injective (Subtype.ext h)⟩

/-- **A zero on the quotient by gauge is a zero upstairs**: for a tame `q` the vector field
`V^σ + q^σ` is tangent to the gauge orbit at a point of the blow-up only if it vanishes there. -/
theorem isCriticalPoint_iff_isOrbitTangent
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
    (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q) {c : BlownUp Y} (hc : IsConfiguration e c) :
    IsCriticalPoint he u q c ↔ IsOrbitTangent he u c (blownGradient he u q c) :=
  (isCriticalPoint_iff_tangentToOrbit hu hu0 hq).trans (and_iff_right hc)

section Torus

open Manifold.FlatTorus MeasureTheory SeibergWitten

variable {q : MonopoleFloer.Field (FlatTorus 3) → MonopoleFloer.Field (FlatTorus 3)}

section Reducible

private theorem eq_unitJ : (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) = unitJ := by
  ext <;> simp [unitJ, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

variable {μ : ℝ} (h0 : 0 < μ)
  (hq : ∀ x, q x = (fun _ k => Real.sin ((∫ y, x.1 y k ∂frameVolume (torusFrame (d := 3))) / 2),
    fun y => μ • (⟨0, 1, 0, 0⟩ * x.2 y * ⟨0, 1, 0, 0⟩)))
include hq

private theorem eq_torusPerturbation : q = torusPerturbation μ := funext fun x => by
  have hi : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) = unitI := by
    ext <;> simp [unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [hq, hi]
  rfl

include h0

/-- **The reducible example in coordinates:** on the flat torus, perturbed by the sine of half the mean
of the form and by the map `φ ↦ μ i φ i`, the constant spinors `1` and `j` are critical points, the
first boundary unstable and the second boundary stable. -/
theorem exists_boundaryClasses_torus :
    (∃ a ∈ unstableClasses isLocalFrameOn_torusFrame (torusFrame 0) q,
      a.IsRepresentedBy _ _ _ ⟨0, 0, fun _ => 1⟩) ∧
    ∃ a ∈ stableClasses isLocalFrameOn_torusFrame (torusFrame 0) q,
      a.IsRepresentedBy _ _ _ ⟨0, 0, fun _ => ⟨0, 0, 1, 0⟩⟩ := by
  obtain rfl := eq_torusPerturbation hq
  rw [eq_unitJ]
  exact ⟨⟨_, (mem_unstableClasses_one h0 (isCriticalPoint_one μ)).1, isCriticalPoint_one μ, rfl⟩,
    _, (mem_stableClasses_unitJ h0 (isCriticalPoint_unitJ μ)).1, isCriticalPoint_unitJ μ, rfl⟩

/-- If `μ` is smaller than `π`, both are non-degenerate. -/
theorem isNondegenerate_torus (hμ : μ < Real.pi) :
    IsNondegenerate isLocalFrameOn_torusFrame (torusFrame 0) q ⟨0, 0, fun _ => 1⟩ ∧
      IsNondegenerate isLocalFrameOn_torusFrame (torusFrame 0) q
        ⟨0, 0, fun _ => ⟨0, 0, 1, 0⟩⟩ := by
  obtain rfl := eq_torusPerturbation hq
  rw [eq_unitJ]
  have h := (abs_of_pos h0).trans_lt hμ
  exact ⟨isNondegenerate_one h0.ne' h, isNondegenerate_unitJ h0.ne' h⟩

end Reducible

/-- **The irreducible example in coordinates:** on the flat torus, perturbed by the constant form along
the first field, the zero form and the spinor `1` are a non-degenerate critical point. -/
theorem exists_irreducibleClass_torus
    (hq : ∀ x, q x = (fun _ k => if k = 0 then 1 else 0, 0)) :
    IsNondegenerate isLocalFrameOn_torusFrame (torusFrame 0) q ⟨0, 1, fun _ => 1⟩ ∧
      ∃ a ∈ irreducibleClasses isLocalFrameOn_torusFrame (torusFrame 0) q,
        a.IsRepresentedBy _ _ _ ⟨0, 1, fun _ => 1⟩ := by
  obtain rfl : q = constantPerturbation := funext hq
  exact ⟨isNondegenerate_irreduciblePoint, _, mem_irreducibleClasses_irreduciblePoint
    isCriticalPoint_irreduciblePoint, isCriticalPoint_irreduciblePoint, rfl⟩

end Torus

end Supplements.Monopole
