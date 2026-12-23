/-
Triangular charts of `ℝ³` over a map of the plane.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.ShearChart
import Canon.Lemmas.IsotopyExtension.Ambient

/-!
# Triangular charts over a map of the plane

The cells of one-strand moves in the standard cube are images of the cube under charts of `ℝ³`
of the form `(x, y, z) ↦ (R (x, y), G (x, y, z))`: a plan `R`, which is an injective orientation
preserving immersion of the plane, and a height `G` which increases in `z`.  Such a chart is an
oriented coordinate ball of `ℝ³`.  The floor and the ceiling of a cell are graphs of smooth
functions on the plane.

## Main definitions and statements

* `Skein.KCF.triangularChart`: the chart `(x, y, z) ↦ (R (x, y), G (x, y, z))`.
* `Skein.KCF.isOrientedBall_triangular`: a triangular chart over an injective orientation
  preserving immersion of the plane, increasing in the height, is an oriented coordinate ball of
  `ℝ³` and is injective.
* `Skein.KCF.mem_triangularChart_image`: the image of the standard ball under a triangular chart.
* `Skein.KCF.betweenHeight`, `Skein.KCF.isOrientedBall_slab`: the triangular chart whose image of
  the standard ball is the slab between a floor and a ceiling over the image of the square.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

/-! ### Triangular charts -/

/-- The triangular chart of `ℝ³` over the plan `R` with the height `G`: the point `(x, y, z)` is
sent to the point over `R (x, y)` at the height `G (x, y, z)`. -/
def triangularChart (R : ℝ × ℝ → ℝ × ℝ) (G : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(R (p 0, p 1)).1, (R (p 0, p 1)).2, G p]

variable {R : ℝ × ℝ → ℝ × ℝ} {G : EuclideanSpace ℝ (Fin 3) → ℝ}

@[simp]
theorem triangularChart_apply_zero (R : ℝ × ℝ → ℝ × ℝ) (G : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : triangularChart R G p 0 = (R (p 0, p 1)).1 := rfl

@[simp]
theorem triangularChart_apply_one (R : ℝ × ℝ → ℝ × ℝ) (G : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : triangularChart R G p 1 = (R (p 0, p 1)).2 := rfl

@[simp]
theorem triangularChart_apply_two (R : ℝ × ℝ → ℝ × ℝ) (G : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : triangularChart R G p 2 = G p := rfl

/-- The projection of `ℝ³` onto the plane of its first two coordinates. -/
def planProj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)

@[simp]
theorem planProj_apply (p : EuclideanSpace ℝ (Fin 3)) : planProj p = (p 0, p 1) := rfl

/-- A triangular chart over a smooth plan with a smooth height is smooth. -/
theorem contDiff_triangularChart (hR : ContDiff ℝ ∞ R) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (triangularChart R G) := by
  have hπ : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => R (p 0, p 1) :=
    hR.comp planProj.contDiff
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hπ.fst
  · exact hπ.snd
  · exact hG

/-- The derivative of a triangular chart, in coordinates. -/
theorem fderiv_triangularChart_apply (hR : ContDiff ℝ ∞ R) (hG : ContDiff ℝ ∞ G)
    (x v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ (triangularChart R G) x v i =
      ![(fderiv ℝ R (x 0, x 1) (v 0, v 1)).1, (fderiv ℝ R (x 0, x 1) (v 0, v 1)).2,
        fderiv ℝ G x v] i := by
  have hd : DifferentiableAt ℝ (triangularChart R G) x :=
    (contDiff_triangularChart hR hG).differentiable (by simp) x
  have h1 := ((hasFDerivWithinAt_euclidean (t := univ)).1
    hd.hasFDerivAt.hasFDerivWithinAt i).hasFDerivAt Filter.univ_mem
  have hRx : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => R (p 0, p 1))
      ((fderiv ℝ R (x 0, x 1)).comp planProj) x :=
    ((hR.differentiable (by simp) (x 0, x 1)).hasFDerivAt).comp x planProj.hasFDerivAt
  fin_cases i
  · have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v)
      (h1.unique hRx.fst)
    simpa using h3
  · have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v)
      (h1.unique hRx.snd)
    simpa using h3
  · have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v)
      (h1.unique (hG.differentiable (by simp) x).hasFDerivAt)
    simpa using h3

/-- A smooth height which increases along the third axis is strictly increasing on every
vertical line. -/
theorem strictMono_height (hG : ContDiff ℝ ∞ G)
    (hGz : ∀ p, 0 < fderiv ℝ G p (EuclideanSpace.single 2 1)) (x y : ℝ) :
    StrictMono fun t : ℝ => G !₂[x, y, t] := by
  set line : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    (!₂[x, y, 0] : EuclideanSpace ℝ (Fin 3)) + t • EuclideanSpace.single 2 (1 : ℝ) with hline
  have hder : ∀ t, HasDerivAt (fun τ => G (line τ))
      (fderiv ℝ G (line t) (EuclideanSpace.single 2 1)) t := by
    intro t
    have hl : HasDerivAt line (EuclideanSpace.single 2 (1 : ℝ)) t := by
      have h := ((hasDerivAt_id t).smul_const (EuclideanSpace.single 2 (1 : ℝ))).const_add
        (!₂[x, y, 0] : EuclideanSpace ℝ (Fin 3))
      rw [one_smul] at h
      exact h
    exact (hG.differentiable (by simp) (line t)).hasFDerivAt.comp_hasDerivAt t hl
  have hmono : StrictMono fun τ => G (line τ) :=
    strictMono_of_deriv_pos fun t => by rw [(hder t).deriv]; exact hGz _
  have hl : ∀ t, line t = !₂[x, y, t] := by
    intro t
    ext i
    fin_cases i <;> simp [hline]
  intro s t hst
  have h := hmono hst
  simp only [hl] at h
  exact h

/-- A triangular chart over an injective plan, with a height which increases along the third
axis, is injective. -/
theorem injective_triangularChart (hG : ContDiff ℝ ∞ G) (hRinj : Function.Injective R)
    (hGz : ∀ p, 0 < fderiv ℝ G p (EuclideanSpace.single 2 1)) :
    Function.Injective (triangularChart R G) := by
  intro p q hpq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hpq
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hpq
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hpq
  simp only [triangularChart_apply_zero, triangularChart_apply_one,
    triangularChart_apply_two] at h0 h1 h2
  have hplan : (p 0, p 1) = (q 0, q 1) := hRinj (Prod.ext h0 h1)
  have e0 : p 0 = q 0 := congrArg Prod.fst hplan
  have e1 : p 1 = q 1 := congrArg Prod.snd hplan
  have hp : (!₂[p 0, p 1, p 2] : EuclideanSpace ℝ (Fin 3)) = p := by
    ext i
    fin_cases i <;> rfl
  have hq : (!₂[p 0, p 1, q 2] : EuclideanSpace ℝ (Fin 3)) = q := by
    ext i
    fin_cases i <;> simp [e0, e1]
  have e2 : p 2 = q 2 :=
    (strictMono_height hG hGz (p 0) (p 1)).injective (by simp only [hp, hq]; exact h2)
  ext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

/-- The determinant of a matrix with the last column `(0, 0, g)`. -/
theorem det_triangular (a b c d g₀ g₁ g : ℝ) :
    Matrix.det !![a, b, 0; c, d, 0; g₀, g₁, g] = (a * d - c * b) * g := by
  rw [Matrix.det_fin_three]
  simp
  ring

/-- **Triangular charts.**  A chart `(x, y, z) ↦ (R (x, y), G (x, y, z))` of `ℝ³`, with `R` an
injective smooth map of the plane whose derivative has positive determinant everywhere and `G` a
smooth function which increases along the third axis, parametrises an oriented coordinate ball
of `ℝ³`, and is injective on all of `ℝ³`. -/
theorem isOrientedBall_triangular {R : ℝ × ℝ → ℝ × ℝ} {G : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : ContDiff ℝ ∞ R) (hG : ContDiff ℝ ∞ G) (hRinj : Function.Injective R)
    (hRdet : ∀ q, 0 < (fderiv ℝ R q (1, 0)).1 * (fderiv ℝ R q (0, 1)).2 -
      (fderiv ℝ R q (1, 0)).2 * (fderiv ℝ R q (0, 1)).1)
    (hGz : ∀ p, 0 < fderiv ℝ G p (EuclideanSpace.single 2 1)) :
    IsOrientedBall (Manifold.Orientation.euclidean 3)
      (fun p : EuclideanSpace ℝ (Fin 3) =>
        (!₂[(R (p 0, p 1)).1, (R (p 0, p 1)).2, G p] : EuclideanSpace ℝ (Fin 3))) ∧
    Function.Injective (fun p : EuclideanSpace ℝ (Fin 3) =>
      (!₂[(R (p 0, p 1)).1, (R (p 0, p 1)).2, G p] : EuclideanSpace ℝ (Fin 3))) := by
  have hinj := injective_triangularChart hG hRinj hGz
  refine ⟨⟨(contDiff_triangularChart hR hG).contMDiff, fun x => ?_, hinj.injOn⟩, hinj⟩
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hM : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      fun j => fderiv ℝ (triangularChart R G) x (EuclideanSpace.single j (1 : ℝ))) =
      !![(fderiv ℝ R (x 0, x 1) (1, 0)).1, (fderiv ℝ R (x 0, x 1) (0, 1)).1, 0;
        (fderiv ℝ R (x 0, x 1) (1, 0)).2, (fderiv ℝ R (x 0, x 1) (0, 1)).2, 0;
        fderiv ℝ G x (EuclideanSpace.single 0 1), fderiv ℝ G x (EuclideanSpace.single 1 1),
          fderiv ℝ G x (EuclideanSpace.single 2 1)] := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [fderiv_triangularChart_apply hR hG]
    have h00 : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
    fin_cases i <;> fin_cases j <;> simp [h00]
  exact (show 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun j =>
      fderiv ℝ (triangularChart R G) x (EuclideanSpace.single j (1 : ℝ)) by
    rw [Module.Basis.det_apply, hM, det_triangular]
    exact mul_pos (hRdet (x 0, x 1)) (hGz x))

/-! ### The image of the standard ball -/

/-- **The image of the standard ball under a triangular chart.**  It consists of the points
over the image of the square `[-3, 3]²` under the plan whose height lies between the heights of
the bottom and of the top of the cube over the same point of the square. -/
theorem mem_triangularChart_image (hG : ContDiff ℝ ∞ G)
    (hGz : ∀ p, 0 < fderiv ℝ G p (EuclideanSpace.single 2 1))
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ triangularChart R G '' standardBall ↔
      ∃ q : ℝ × ℝ, |q.1| ≤ 3 ∧ |q.2| ≤ 3 ∧ R q = (x 0, x 1) ∧
        G !₂[q.1, q.2, -3] ≤ x 2 ∧ x 2 ≤ G !₂[q.1, q.2, 3] := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp3 : (!₂[p 0, p 1, p 2] : EuclideanSpace ℝ (Fin 3)) = p := by
      ext i
      fin_cases i <;> rfl
    have hm := (strictMono_height hG hGz (p 0) (p 1)).monotone
    have h2 := abs_le.1 (hp 2)
    refine ⟨(p 0, p 1), hp 0, hp 1, rfl, ?_, ?_⟩
    · have h := hm h2.1
      simp only [hp3] at h
      exact h
    · have h := hm h2.2
      simp only [hp3] at h
      exact h
  · rintro ⟨q, h1, h2, hR, hlo, hhi⟩
    have hc : ContinuousOn (fun t : ℝ => G !₂[q.1, q.2, t]) (Icc (-3 : ℝ) 3) := by
      refine (hG.continuous.comp ?_).continuousOn
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_const
      · exact continuous_const
      · exact continuous_id
    obtain ⟨t, ht, hGt⟩ := intermediate_value_Icc (by norm_num : (-3 : ℝ) ≤ 3) hc ⟨hlo, hhi⟩
    refine ⟨!₂[q.1, q.2, t], fun i => ?_, ?_⟩
    · fin_cases i
      · exact h1
      · exact h2
      · exact abs_le.2 ⟨ht.1, ht.2⟩
    · have hR1 := congrArg Prod.fst hR
      have hR2 := congrArg Prod.snd hR
      ext i
      fin_cases i
      · exact hR1
      · exact hR2
      · exact hGt

/-! ### Slabs -/

/-- The height of a slab between the floor `f` and the ceiling `g`: over every point of the
plane the interval `[-3, 3]` of the third coordinate is sent affinely onto the interval from
the floor to the ceiling. -/
def betweenHeight (f g : ℝ × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  f (p 0, p 1) + (g (p 0, p 1) - f (p 0, p 1)) * ((p 2 + 3) / 6)

variable {f g : ℝ × ℝ → ℝ}

theorem betweenHeight_bottom (f g : ℝ × ℝ → ℝ) (x y : ℝ) :
    betweenHeight f g !₂[x, y, -3] = f (x, y) := by
  simp [betweenHeight]

theorem betweenHeight_top (f g : ℝ × ℝ → ℝ) (x y : ℝ) :
    betweenHeight f g !₂[x, y, 3] = g (x, y) := by
  simp [betweenHeight]
  ring

/-- The middle layer of a slab lies half-way between the floor and the ceiling. -/
theorem betweenHeight_middle (f g : ℝ × ℝ → ℝ) (x y : ℝ) :
    betweenHeight f g !₂[x, y, 0] = (f (x, y) + g (x, y)) / 2 := by
  simp [betweenHeight]
  ring

theorem contDiff_betweenHeight (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (betweenHeight f g) := by
  have hf' : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => f (p 0, p 1) :=
    hf.comp planProj.contDiff
  have hg' : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => g (p 0, p 1) :=
    hg.comp planProj.contDiff
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact hf'.add ((hg'.sub hf').mul ((h2.add contDiff_const).div_const _))

/-- The height of a slab increases along the third axis at the rate `(g - f) / 6`. -/
theorem fderiv_betweenHeight_single (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (betweenHeight f g) p (EuclideanSpace.single 2 1) =
      (g (p 0, p 1) - f (p 0, p 1)) / 6 := by
  have hl : HasDerivAt (fun t : ℝ => p + t • EuclideanSpace.single 2 (1 : ℝ))
      (EuclideanSpace.single 2 (1 : ℝ)) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 2 (1 : ℝ))).const_add p
    rw [one_smul] at h
    exact h
  have hd : HasFDerivAt (betweenHeight f g) (fderiv ℝ (betweenHeight f g) p)
      (p + (0 : ℝ) • EuclideanSpace.single 2 (1 : ℝ)) := by
    rw [zero_smul, add_zero]
    exact ((contDiff_betweenHeight hf hg).differentiable (by simp) p).hasFDerivAt
  have h1 := hd.comp_hasDerivAt (0 : ℝ) hl
  have h2 : HasDerivAt (fun t : ℝ => betweenHeight f g (p + t • EuclideanSpace.single 2 (1 : ℝ)))
      ((g (p 0, p 1) - f (p 0, p 1)) / 6) 0 := by
    have e : (fun t : ℝ => betweenHeight f g (p + t • EuclideanSpace.single 2 (1 : ℝ))) =
        fun t : ℝ => f (p 0, p 1) + (g (p 0, p 1) - f (p 0, p 1)) * ((p 2 + t + 3) / 6) := by
      funext t
      simp [betweenHeight]
    rw [e]
    have h := ((((hasDerivAt_id' (0 : ℝ)).const_add (p 2)).add_const 3).div_const 6).const_mul
      (g (p 0, p 1) - f (p 0, p 1))
    have h' := h.const_add (f (p 0, p 1))
    rw [mul_one_div] at h'
    exact h'
  exact h1.unique h2

/-- **Slab cells.**  The triangular chart over the plan `R` whose height runs from the floor
`f` to the ceiling `g`, two smooth functions of the point of the plane in the picture with
`f < g`, is an oriented coordinate ball of `ℝ³`, injective, and the image of the standard ball
is the slab between the graphs of `f` and of `g` over the image of the square `[-3, 3]²`. -/
theorem isOrientedBall_slab (hR : ContDiff ℝ ∞ R) (hRinj : Function.Injective R)
    (hRdet : ∀ q, 0 < (fderiv ℝ R q (1, 0)).1 * (fderiv ℝ R q (0, 1)).2 -
      (fderiv ℝ R q (1, 0)).2 * (fderiv ℝ R q (0, 1)).1)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfg : ∀ q, f q < g q) :
    IsOrientedBall (Manifold.Orientation.euclidean 3)
        (triangularChart R (betweenHeight (f ∘ R) (g ∘ R))) ∧
      Function.Injective (triangularChart R (betweenHeight (f ∘ R) (g ∘ R))) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        x ∈ triangularChart R (betweenHeight (f ∘ R) (g ∘ R)) '' standardBall ↔
          (x 0, x 1) ∈ R '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3) ∧
            f (x 0, x 1) ≤ x 2 ∧ x 2 ≤ g (x 0, x 1) := by
  have hG := contDiff_betweenHeight (hf.comp hR) (hg.comp hR)
  have hGz : ∀ p, 0 < fderiv ℝ (betweenHeight (f ∘ R) (g ∘ R)) p (EuclideanSpace.single 2 1) := by
    intro p
    rw [fderiv_betweenHeight_single (hf.comp hR) (hg.comp hR)]
    have := hfg (R (p 0, p 1))
    simp only [Function.comp_apply]
    linarith
  obtain ⟨h1, h2⟩ := isOrientedBall_triangular hR hG hRinj hRdet hGz
  refine ⟨h1, h2, fun x => ?_⟩
  rw [mem_triangularChart_image hG hGz]
  constructor
  · rintro ⟨q, hq1, hq2, hRq, hlo, hhi⟩
    rw [betweenHeight_bottom, Function.comp_apply, hRq] at hlo
    rw [betweenHeight_top, Function.comp_apply, hRq] at hhi
    exact ⟨⟨q, ⟨abs_le.1 hq1, abs_le.1 hq2⟩, hRq⟩, hlo, hhi⟩
  · rintro ⟨⟨q, ⟨hq1, hq2⟩, hRq⟩, hlo, hhi⟩
    refine ⟨q, abs_le.2 hq1, abs_le.2 hq2, hRq, ?_, ?_⟩
    · rw [betweenHeight_bottom, Function.comp_apply, hRq]
      exact hlo
    · rw [betweenHeight_top, Function.comp_apply, hRq]
      exact hhi

/-- The middle layer of a slab cell: the point `(x, y, 0)` is sent over `R (x, y)` to the height
half-way between the floor and the ceiling. -/
theorem triangularChart_betweenHeight_middle (R : ℝ × ℝ → ℝ × ℝ) (f g : ℝ × ℝ → ℝ) (x y : ℝ) :
    triangularChart R (betweenHeight (f ∘ R) (g ∘ R)) !₂[x, y, 0] =
      !₂[(R (x, y)).1, (R (x, y)).2, (f (R (x, y)) + g (R (x, y))) / 2] := by
  ext i
  fin_cases i
  · simp [triangularChart]
  · simp [triangularChart]
  · simp [triangularChart, betweenHeight_middle]

end Skein.KCF
