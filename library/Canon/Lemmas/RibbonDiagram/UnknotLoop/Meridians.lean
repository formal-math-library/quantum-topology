/-
Small circles around the closure of a vertical strand, carried to meridians of the round circle.
-/
import Canon.Lemmas.RibbonDiagram.UnknotLoop.Course
import Canon.Lemmas.RibbonGraph.SmallMeridians

/-!
# Small circles around the closure of a vertical strand

The closure of a vertical strand with small horizontal circles around the strand, framed by the
vertical, is deformable to the round annulus with meridian circles at prescribed angles of the
same cyclic order, framed by the unit tangent of the round circle.

## Main definitions

* `RibbonGraphB.roundRadial`, `RibbonGraphB.roundStrandTangent`: the unit vectors at a point of the
  round circle.
* `RibbonGraphB.roundMeridians`, `RibbonGraphB.roundMeridianNormals`: the round circle with its
  meridian circles, and the framings.

## Main results

* `RibbonDiagramB.UnknotLoop.exists_isDeformableTo_roundMeridians`: the deformation.
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

noncomputable section

namespace RibbonGraphB

/-- The outward unit vector at the point of parameter `x` of the round circle. -/
def roundRadial (x : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos (2 * Real.pi * x), Real.sin (2 * Real.pi * x), 0)

/-- The unit tangent at the point of parameter `x` of the round circle. -/
def roundStrandTangent (x : ℝ) : ℝ × ℝ × ℝ :=
  (-Real.sin (2 * Real.pi * x), Real.cos (2 * Real.pi * x), 0)

/-- The round circle followed by its meridian circles of radius `δ` at the parameters `θ j`,
turned as the signs `σ j` say. -/
def roundMeridians {n : ℕ} (θ σ : Fin n → ℝ) (δ : ℝ) : Fin (n + 1) → ℝ → ℝ × ℝ × ℝ :=
  withMeridians roundStrand θ (fun _ => (0, 0, 1)) (fun j => σ j • roundRadial (θ j)) δ

/-- The vertical along the round circle and multiples `μ j` of its unit tangents along the meridian
circles. -/
def roundMeridianNormals {n : ℕ} (θ μ : Fin n → ℝ) : Fin (n + 1) → ℝ → ℝ × ℝ × ℝ :=
  withNormals (fun _ => (0, 0, 1)) fun j => μ j • roundStrandTangent (θ j)

theorem deriv_roundStrand_eq_smul_roundStrandTangent (x : ℝ) :
    deriv roundStrand x = (Real.pi / 2) • roundStrandTangent x := by
  rw [deriv_roundStrand]
  simp [roundStrandTangent]

/-- The round circle framed by the vertical is a system of one framed closed curve. -/
theorem isLoopSystem_roundStrand :
    IsLoopSystem (fun _ : Fin 1 => roundStrand) fun _ _ => ((0, 0, 1) : ℝ × ℝ × ℝ) where
  strand_contDiff _ := contDiff_roundStrand
  framing_contDiff _ := contDiff_const
  periodic _ := ⟨periodic_roundStrand, fun _ => rfl⟩
  independent _ s _ := by
    rw [deriv_roundStrand, LinearIndependent.pair_iff]
    intro x y e
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero, mul_zero, add_zero,
      mul_one, zero_add, mul_neg, neg_eq_zero, mul_eq_zero] at e
    obtain ⟨e1, e2, e3⟩ := e
    refine ⟨?_, e3⟩
    by_contra hx
    have h1 := e1.resolve_left hx
    have h2 := e2.resolve_left hx
    simp only [div_eq_zero_iff, Real.pi_ne_zero, OfNat.ofNat_ne_zero, or_self, false_or] at h1 h2
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    rw [h1, h2] at this
    norm_num at this
  injective r r' s hs s' hs' e := by
    refine ⟨Subsingleton.elim r r', ?_⟩
    obtain ⟨k, hk⟩ := roundStrand_eq_iff.1 e
    have h1 : |s - s'| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩
    rw [hk] at h1 ⊢
    have h2 : |k| ≤ 1 := by exact_mod_cast h1
    have h3 := abs_le.1 h2
    rcases (show k = 0 ∨ k = 1 ∨ k = -1 by omega) with rfl | rfl | rfl
    · exact Or.inl (sub_eq_zero.1 (by simpa using hk))
    · exact Or.inr (by norm_num)
    · exact Or.inr (by norm_num)
  mem_openCube _ s _ := roundStrand_mem_openCube s

/-- A meridian plane of the round circle is transversal to it. -/
theorem det3_roundStrandTangent (x k l : ℝ) :
    det3 (k • roundStrandTangent x) (0, 0, 1) (l • roundRadial x) = k * l := by
  simp only [det3, roundStrandTangent, roundRadial, Prod.smul_mk, smul_eq_mul]
  linear_combination k * l * Real.sin_sq_add_cos_sq (2 * Real.pi * x)

/-- Meridian circles of the round circle slide to other angles of the same order, with their
ellipses changing to circles. -/
theorem exists_isDeformableTo_sliding {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {n : ℕ} {x θ σ μ κ κ' : Fin n → ℝ} (hx : StrictMono x)
    (hθ : StrictMono θ) (hxs : ∀ j k, x j - x k < 1) (hθs : ∀ j k, θ j - θ k < 1)
    (hσ : ∀ j, σ j ≠ 0) (hμ : ∀ j, μ j ≠ 0) (hκ : ∀ j, 0 < κ j)
    (hκ' : ∀ j, 0 < κ' j) :
    ∃ δ₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 δ₀, ∀ δ ∈ Ioc 0 δ₀, ∀ col : Fin (n + 1) → C,
      ∃ (h0 : IsLoopSystem (withMeridians roundStrand x (fun _ => (0, 0, 1))
          (fun j => (σ j * κ' j) • roundRadial (x j)) ε)
          (withNormals (fun _ => (0, 0, 1)) fun j => (μ j * κ j) • roundStrandTangent (x j)))
        (h1 : IsLoopSystem (roundMeridians θ σ δ) (roundMeridianNormals θ μ)),
        (Diagram.ofLoops h0 col).IsDeformableTo (Diagram.ofLoops h1 col) := by
  set p : Fin n → ℝ → ℝ := fun j t => (1 - t) * x j + t * θ j with hp
  set m : Fin n → ℝ → ℝ := fun j t => (1 - t) * κ j + t with hm
  set m' : Fin n → ℝ → ℝ := fun j t => (1 - t) * κ' j + t with hm'
  have hline : ∀ a, (0 : ℝ) < a → ∀ t ∈ Icc (0 : ℝ) 1, 0 < (1 - t) * a + t := fun a ha t ht => by
    have := convex_Ioi (0 : ℝ) ha (show (1 : ℝ) ∈ Ioi 0 by simp)
      (show 0 ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
    simpa using this
  have hmpos : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 0 < m j t := fun j => hline _ (hκ j)
  have hmpos' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 0 < m' j t := fun j => hline _ (hκ' j)
  obtain ⟨δ₀, h0, h⟩ := exists_isDeformableTo_withMeridians (C := C)
    (γ := fun z => roundStrand z.2) (ν := fun _ => ((0, 0, 1) : ℝ × ℝ × ℝ))
    (p := p) (a := fun _ _ => ((0, 0, 1) : ℝ × ℝ × ℝ))
    (b := fun j t => (σ j * m' j t) • roundRadial (p j t))
    (c := fun j t => (μ j * m j t) • roundStrandTangent (p j t))
    (contDiff_roundStrand.comp contDiff_snd) contDiff_const
    (fun t _ => isLoopSystem_roundStrand) (fun j => by simp only [hp]; fun_prop)
    (fun _ => contDiff_const) (fun j => by simp only [hp, hm', roundRadial]; fun_prop)
    (fun j => by simp only [hp, hm, roundStrandTangent]; fun_prop)
    (fun t ht j k e => by
      obtain ⟨i, hi⟩ := roundStrand_eq_iff.1 e
      wlog hjk : j < k generalizing j k i
      · rcases eq_or_lt_of_le (not_lt.1 hjk) with h | h
        · exact h.symm
        · exact (this k j e.symm (-i) (by push_cast; linarith) h).symm
      exfalso
      have ha : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h1 := convex_Ioo (0 : ℝ) 1 ⟨sub_pos.2 (hx hjk), hxs k j⟩
        ⟨sub_pos.2 (hθ hjk), hθs k j⟩ ha.1 ht.1 (by ring)
      have hd : p k t - p j t = (1 - t) • (x k - x j) + t • (θ k - θ j) := by
        simp [hp]
        ring
      rw [← hd, show p k t - p j t = ((-i : ℤ) : ℝ) by push_cast; linarith] at h1
      obtain ⟨h2, h3⟩ := h1
      have h4 : (0 : ℤ) < -i := by exact_mod_cast h2
      have h5 : -i < (1 : ℤ) := by exact_mod_cast h3
      omega)
    (fun t ht j => by
      rw [deriv_roundStrand_eq_smul_roundStrandTangent, det3_roundStrandTangent]
      exact mul_ne_zero (by positivity) (mul_ne_zero (hσ j) (hmpos' j t ht).ne'))
    (fun t ht j => by
      rw [det3_roundStrandTangent]
      exact mul_ne_zero (mul_ne_zero (hμ j) (hmpos j t ht).ne')
        (mul_ne_zero (hσ j) (hmpos' j t ht).ne'))
  refine ⟨δ₀, h0, fun ε hε δ hδ col => ?_⟩
  have := h ε hε δ hδ col
  simpa only [hp, hm, hm', sub_zero, sub_self, one_mul, zero_mul, add_zero, zero_add, mul_one,
    one_smul, roundMeridians, roundMeridianNormals] using this

end RibbonGraphB

namespace RibbonDiagramB.UnknotLoop

open RibbonGraphB

/-- The point of height `z` of the upward strand of the loop, below the crossing. -/
def strandPoint (z : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 4, z)

/-- The parameter of the round circle where the strand point of height `z` ends. -/
def endAngle (z : ℝ) : ℝ :=
  Real.arctan (8 * (z - 5 / 8)) / (2 * Real.pi)

theorem midPoint_one_eq_strandPoint {z : ℝ} (hz : z ≤ 3 / 4) :
    midPoint 1 z = strandPoint z := by
  rw [midPoint, crossOffset_low hz, crossSide_low hz, strandPoint]
  norm_num

/-- The strand runs upwards at its points below the crossing. -/
theorem isDirection_strandPoint {z : ℝ} (hz : z ∈ Ioo (1 / 2 : ℝ) (5 / 8)) :
    IsDirection (strandPoint z) (0, 0, 1) := by
  have hev : ∀ᶠ y in nhds z, y ≤ 3 / 4 :=
    (eventually_lt_nhds (by linarith [hz.2] : z < 3 / 4)).mono fun y hy => hy.le
  have h1 : deriv crossOffset z = 0 := by
    rw [Filter.EventuallyEq.deriv_eq (hev.mono fun y hy => crossOffset_low hy), deriv_const]
  have h2 : deriv crossSide z = 0 := by
    rw [Filter.EventuallyEq.deriv_eq (hev.mono fun y hy => crossSide_low hy), deriv_const]
  refine Or.inr (Or.inr ⟨z, ⟨hz.1.le, by linarith [hz.2]⟩, 1, Or.inl rfl, 1, one_pos,
    (midPoint_one_eq_strandPoint (by linarith [hz.2])).symm, ?_⟩)
  rw [h1, h2, one_smul]

theorem framing_strandPoint {z : ℝ} (hz : z ≤ 5 / 8) : framing (strandPoint z) = (1, 0, 0) :=
  framing_eq_of_twistStep (Or.inl (twistStep_low hz))

theorem fderiv_flatY_strandPoint {z : ℝ} (hz : z ∈ Ioo (1 / 2 : ℝ) (5 / 8)) :
    fderiv ℝ (flatY 1) (strandPoint z) (0, 0, 1) = 0 := by
  have hd : HasDerivAt strandPoint (0, 0, 1) z :=
    (hasDerivAt_const z _).prodMk ((hasDerivAt_const z _).prodMk (hasDerivAt_id z))
  rw [← hd.deriv, ← fderiv_comp_deriv z (differentiable_flatY 1 _) hd.differentiableAt,
    Filter.EventuallyEq.deriv_eq (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hz) fun y hy =>
      (isDirection_strandPoint hy).onLoop.flatY_one : flatY 1 ∘ strandPoint =ᶠ[nhds z]
        fun _ => (0 : ℝ)), deriv_const]

theorem target_strandPoint {z : ℝ} (hz : z ∈ Ioo (1 / 2 : ℝ) (5 / 8)) :
    target 1 1 1 (strandPoint z) = roundStrand (endAngle z) := by
  have h := (isDirection_strandPoint hz).onLoop
  have hX : flatX 1 (strandPoint z) = 1 / 8 := by
    rw [flatX, mulIm_low 1 (by show z ≤ 3 / 4; linarith [hz.2]),
      mulRe_low 1 (by show z ≤ 3 / 4; linarith [hz.2])]
    norm_num [strandPoint]
  have hR : Real.sqrt ((1 / 8) ^ 2 + (z - 5 / 8) ^ 2) =
      1 / 8 * Real.sqrt (1 + (8 * (z - 5 / 8)) ^ 2) := by
    rw [show (1 / 8 : ℝ) ^ 2 + (z - 5 / 8) ^ 2 = (1 / 8) ^ 2 * (1 + (8 * (z - 5 / 8)) ^ 2) by
      ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [roundStrand, show 2 * Real.pi * endAngle z = Real.arctan (8 * (z - 5 / 8)) by
    rw [endAngle]
    field_simp, Real.cos_arctan, Real.sin_arctan]
  simp only [target, tilt, h.flatY_one, h.radial_eq, hX, Prod.mk_add_mk, Prod.mk.injEq, mul_one,
    Real.cos_pi_div_two, Real.sin_pi_div_two, show (strandPoint z).2.2 = z from rfl, hR]
  have : Real.sqrt (1 + (8 * (z - 5 / 8)) ^ 2) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem endAngle_mem (z : ℝ) : endAngle z ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := by
  have h1 := Real.neg_pi_div_two_lt_arctan (8 * (z - 5 / 8))
  have h2 := Real.arctan_lt_pi_div_two (8 * (z - 5 / 8))
  rw [endAngle, mem_Ioo, lt_div_iff₀ Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
  constructor <;> nlinarith

theorem endAngle_strictMono : StrictMono endAngle := fun _ _ h =>
  div_lt_div_of_pos_right (Real.arctan_strictMono (by linarith)) Real.two_pi_pos

/-- The cross product of two vectors of space. -/
def normalTo (u v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)

/-- Two independent vectors and their cross product, times a nonzero number, are independent. -/
theorem det3_normalTo_ne_zero {u v : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![u, v]) {k l : ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) : det3 (k • u) v (l • normalTo u v) ≠ 0 := by
  have e : det3 (k • u) v (l • normalTo u v) = k * l * ((normalTo u v).1 ^ 2 +
      ((normalTo u v).2.1 ^ 2 + (normalTo u v).2.2 ^ 2)) := by
    simp only [det3, normalTo, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e]
  refine mul_ne_zero (mul_ne_zero hk hl) fun h0 => ?_
  have h1 := sq_nonneg (normalTo u v).1
  have h2 := sq_nonneg (normalTo u v).2.1
  have h3 := sq_nonneg (normalTo u v).2.2
  have e1 : (normalTo u v).1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have e2 : (normalTo u v).2.1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have e3 : (normalTo u v).2.2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  simp only [normalTo] at e1 e2 e3
  rw [LinearIndependent.pair_iff] at h
  have c1 := h v.1 (-u.1) (Prod.ext (by simp; ring) (Prod.ext (by simp; linarith)
    (by simp; linarith)))
  have c2 := h v.2.1 (-u.2.1) (Prod.ext (by simp; linarith) (Prod.ext (by simp; ring)
    (by simp; linarith)))
  have c3 := h v.2.2 (-u.2.2) (Prod.ext (by simp; linarith) (Prod.ext (by simp; linarith)
    (by simp; ring)))
  have hu : u = 0 := Prod.ext (neg_eq_zero.1 c1.2) (Prod.ext (neg_eq_zero.1 c2.2)
    (neg_eq_zero.1 c3.2))
  exact one_ne_zero (h 1 0 (by simp [hu])).1

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The closure of a vertical strand with small horizontal circles around the strand is
deformable to the round annulus with meridian circles.**  For heights `z j` in the lower part of
the strand, increasing, angles `θ j` in the same order and within one turn, signs `σ j` and
ratios `ρ j > 0`: for all small `δ`, every parametrisation `γ` of the closure and all small `ε`
every diagram with the figure of `γ` and of the ellipses of semiaxes `ε` and `|σ j| ρ j ε` is
deformable to the round circle with the meridian circles of radius `δ`, framed by the multiples
`μ j` of the verticals and of the unit tangents. -/
theorem exists_isDeformableTo_roundMeridians {n : ℕ} {z θ σ μ ρ : Fin n → ℝ}
    (hz : ∀ j, z j ∈ Ioo (1 / 2 : ℝ) (5 / 8)) (hzm : StrictMono z) (hθ : StrictMono θ)
    (hθs : ∀ j k, θ j - θ k < 1) (hσ : ∀ j, σ j ≠ 0) (hμ : ∀ j, μ j ≠ 0) (hρ : ∀ j, 0 < ρ j) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ γ : ℝ → ℝ × ℝ × ℝ, IsCourse γ →
      ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ (V : C) (W : Fin n → C),
      ∃ h : IsLoopSystem (roundMeridians θ σ δ) (roundMeridianNormals θ μ),
        ∀ D : Diagram (Boundary.empty : Boundary C) Boundary.empty,
          D.figure = ((curveFigure γ (fun s => framing (γ s)) 1 V).1 ∪
            ⋃ j, (curveFigure (meridianCircle (strandPoint (z j)) (ε, 0, 0)
              (0, σ j * ρ j * ε, 0)) (fun _ => (0, 0, μ j)) 1 (W j)).1, ∅) →
          D.IsDeformableTo (Diagram.ofLoops h (Fin.cons V W)) := by
  choose w hw hw' using fun j => exists_round_speed (isDirection_strandPoint (hz j))
    (fderiv_flatY_strandPoint (hz j)) (target_strandPoint (hz j))
  set κ : Fin n → ℝ := fun j => w j * (Real.pi / 2) with hκ
  obtain ⟨δ₀, hδ₀, hslide⟩ := exists_isDeformableTo_sliding (C := C)
    (endAngle_strictMono.comp hzm) hθ
    (fun j k => by
      have h1 := (endAngle_mem (z j)).2
      have h2 := (endAngle_mem (z k)).1
      simp only [Function.comp_apply]
      linarith) hθs hσ hμ (fun j => mul_pos (hw j) (by positivity) : ∀ j, 0 < κ j)
    (κ' := fun j => ρ j * κ j) (fun j => mul_pos (hρ j) (mul_pos (hw j) (by positivity)))
  refine ⟨δ₀, hδ₀, fun δ hδ γ hγ => ?_⟩
  choose p hp using fun j => hγ.exists_parameter (isDirection_strandPoint (hz j)).onLoop
  -- the moving tangent of the strand and the moving framing at its points
  set v : Fin n → ℝ → ℝ × ℝ × ℝ := fun j t =>
    fderiv ℝ (placeAt t) (strandPoint (z j)) (0, 0, 1) with hv
  set a : Fin n → ℝ → ℝ × ℝ × ℝ := fun j t =>
    newFraming (stage 0 t) (stage 1 t) (stage 2 t) (stage 4 t) (strandPoint (z j)) with ha
  have hvs : ∀ j, ContDiff ℝ ∞ (v j) := fun j => by
    have h1 := (contDiff_placeAt.fderiv_right (m := ∞) (by simp)).comp
      ((contDiff_id (𝕜 := ℝ) (E := ℝ)).prodMk (contDiff_const (c := strandPoint (z j))))
    have h2 := h1.clm_apply (contDiff_const (c := ((0 : ℝ), ((0 : ℝ), (0 : ℝ), (1 : ℝ)))))
    have e : v j = fun t => fderiv ℝ (fun q : ℝ × ℝ × ℝ × ℝ => placeAt q.1 q.2)
        (t, strandPoint (z j)) ((0 : ℝ), ((0 : ℝ), (0 : ℝ), (1 : ℝ))) := by
      funext t
      have hd := (contDiff_placeAt.differentiable (by simp) (t, strandPoint (z j))).hasFDerivAt
      exact congrArg (fun L => L ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
        (hd.comp (strandPoint (z j)) (hasFDerivAt_prodMk_right t (strandPoint (z j)))).fderiv
    rw [e]
    exact h2
  have has : ∀ j, ContDiff ℝ ∞ (a j) := fun j =>
    (contDiff_stage 0).unknotLoop_newFraming (contDiff_stage 1) (contDiff_stage 2)
      (contDiff_stage 4) contDiff_const
  have hind : ∀ j t, LinearIndependent ℝ ![v j t, a j t] := fun j t => by
    rw [LinearIndependent.pair_iff]
    intro x y e
    exact independent (isDirection_strandPoint (hz j)) (stage_mem 0 t) (stage_mem 1 t)
      (stage_mem 2 t) (stage_mem 3 t) (fderiv_flatY_strandPoint (hz j)) (stage_cases t) e
  -- the tangent of the parametrisation at the points
  have hspeed : ∀ j t, ∃ τ : ℝ, τ ≠ 0 ∧
      deriv (fun s => moved γ (t, s)) (p j) = τ • v j t := fun j t => by
    have hdir := hγ.direction (p j)
    rw [hp j] at hdir
    rcases hdir with ⟨s, hs, r, -, e, -⟩ | ⟨s, hs, r, -, e, -⟩ |
      ⟨y, hy, ι, hι, r, hr, e, hτ⟩
    · have := (lowPoint_height hs).2
      rw [← e] at this
      exact absurd this (not_le.2 (hz j).1)
    · have := (highPoint_height hs).1
      rw [← e] at this
      exact absurd (this : (7 / 8 : ℝ) ≤ z j) (not_le.2 (show z j < 7 / 8 by linarith [(hz j).2]))
    · obtain rfl : z j = y := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e
      refine ⟨r * ι, mul_ne_zero hr.ne' (by rcases hι with rfl | rfl <;> norm_num), ?_⟩
      rw [hγ.deriv_moved, hp j, hτ]
      have hev : ∀ᶠ y in nhds (z j), y ≤ 3 / 4 :=
        (eventually_lt_nhds (by linarith [(hz j).2] : z j < 3 / 4)).mono fun y hy => hy.le
      rw [Filter.EventuallyEq.deriv_eq (hev.mono fun y hy => crossOffset_low hy),
        Filter.EventuallyEq.deriv_eq (hev.mono fun y hy => crossSide_low hy), deriv_const,
        deriv_const, hv]
      rw [show r • ((0 : ℝ), (0 : ℝ), ι) = (r * ι) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, map_smul]
  obtain ⟨ε₁, hε₁, hmove⟩ := exists_isDeformableTo_withMeridians (C := C)
    (γ := moved γ) (ν := movedFraming γ) (p := fun j _ => p j) (a := a)
    (b := fun j t => (σ j * ρ j) • normalTo (v j t) (a j t)) (c := fun j t => μ j • v j t)
    hγ.contDiff_moved hγ.contDiff_movedFraming (fun t _ => hγ.isLoopSystem t)
    (fun _ => contDiff_const) has (fun j => by
      have h1 := hvs j
      have h2 := has j
      simp only [normalTo]
      fun_prop) (fun j => (hvs j).const_smul (μ j))
    (fun t _ j k e => by
      have e' := (hγ.onLoop (p j)).placeAt_injective (hγ.onLoop (p k)) e
      rw [hp j, hp k] at e'
      exact hzm.injective (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e'))
    (fun t _ j => by
      obtain ⟨τ, hτ, e⟩ := hspeed j t
      rw [e]
      exact det3_normalTo_ne_zero (hind j t) hτ (mul_ne_zero (hσ j) (hρ j).ne'))
    (fun t _ j => by
      exact det3_normalTo_ne_zero (hind j t) (hμ j) (mul_ne_zero (hσ j) (hρ j).ne'))
  refine ⟨min ε₁ δ₀, lt_min hε₁ hδ₀, fun ε hε V W => ?_⟩
  have hε' : ε ∈ Ioc 0 ε₁ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  obtain ⟨g0, g1, hstep⟩ := hmove ε hε' ε hε' (Fin.cons V W)
  obtain ⟨k0, k1, hround⟩ := hslide ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩ δ hδ (Fin.cons V W)
  -- the starting and the middle values
  have hv0 : ∀ j, v j 0 = (0, 0, 1) := fun j => by
    simp only [hv, show placeAt 0 = fun q => q from funext placeAt_zero, fderiv_fun_id]
    rfl
  have ha0 : ∀ j, a j 0 = (1, 0, 0) := fun j => by
    simp only [ha]
    rw [stage_eq_zero (by norm_num), stage_eq_zero (by norm_num), stage_eq_zero (by norm_num),
      stage_eq_zero (by norm_num), newFraming_zero, framing_strandPoint (hz j).2.le]
  have hv1 : ∀ j, v j 1 = κ j • roundStrandTangent (endAngle (z j)) := fun j => by
    simp only [hv, placeAt_one, hw', deriv_roundStrand_eq_smul_roundStrandTangent, smul_smul, hκ]
  have ha1 : ∀ j, a j 1 = (0, 0, 1) := fun j => by
    simpa [ha, movedFraming] using movedFraming_one (fun _ => strandPoint (z j)) 0
  refine ⟨k1, fun D hD => ?_⟩
  refine ((Diagram.isDeformableTo_of_figure_eq (D' := Diagram.ofLoops g0 (Fin.cons V W)) ?_).trans
    hstep).trans ((Diagram.isDeformableTo_of_figure_eq ?_).trans hround)
  · have hfig : (curveFigure γ (fun s => framing (γ s)) 1 V).1 =
        (curveFigure (fun s => moved γ (0, s)) (fun s => movedFraming γ (0, s)) 1 V).1 := by
      simp only [moved, movedFraming, placeAt_zero, stage_eq_zero (t := 0) (i := 0) (by norm_num),
        stage_eq_zero (t := 0) (i := 1) (by norm_num),
        stage_eq_zero (t := 0) (i := 2) (by norm_num),
        stage_eq_zero (t := 0) (i := 4) (by norm_num), newFraming_zero]
    rw [hD, Diagram.figure_ofLoops, hfig]
    refine Prod.ext (Set.ext fun y => ?_) rfl
    simp only [mem_union, mem_iUnion, Fin.exists_fin_succ, withMeridians, withNormals,
      Fin.cons_zero, Fin.cons_succ, moved, hp, placeAt_zero, hv0, ha0, normalTo, Prod.smul_mk,
      smul_eq_mul, mul_one, mul_zero, sub_zero, mul_comm ε (σ _ * ρ _)]
  · rw [Diagram.figure_ofLoops, Diagram.figure_ofLoops]
    refine Prod.ext (Set.ext fun y => ?_) rfl
    simp only [mem_iUnion, Fin.exists_fin_succ, withMeridians, withNormals, Fin.cons_zero,
      Fin.cons_succ]
    rw [hγ.curveFigure_moved_one]
    simp only [moved, hp, placeAt_one, hv1, ha1, target_strandPoint (hz _), normalTo,
      roundStrandTangent, roundRadial, hκ, Function.comp_apply, Prod.smul_mk, smul_eq_mul,
      mul_one, mul_zero, sub_zero, zero_sub, neg_neg, mul_neg, mul_assoc]

end RibbonDiagramB.UnknotLoop

end
