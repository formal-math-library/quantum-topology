/-
The limits of a normal section at an end of the time.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.DiracTerm
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeCoordinates
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticRetraction
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformZeros

/-!
# Static ends of a section

A normal section over `ℝ × Y` comes to rest at the ends of the time. Its limits are again normal
sections, with a retraction to their zeros that keeps the time.

## Main result

* `SeibergWitten.VortexSurface.IsCurveSetting.exists_static`: the limits at an end of the time.
-/

open Filter SeibergWitten.LargeField Set Topology
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The components of a vector. -/
private theorem inner_unit_imQ (w : Fin 3 → ℝ) (k : Fin 3) : ⟪unit k.succ, imQ w⟫ = w k := by
  obtain ⟨-, h1, h2, h3⟩ := inner_unit_left (imQ w)
  fin_cases k
  exacts [h1, h2, h3]

/-- Vectors converge if the imaginary quaternions do. -/
private theorem tendsto_of_imQ {w : ℝ → Fin 3 → ℝ} {w₀ : Fin 3 → ℝ}
    (h : Tendsto (fun t => imQ (w t)) atTop (𝓝 (imQ w₀))) : Tendsto w atTop (𝓝 w₀) := by
  refine tendsto_pi_nhds.2 fun k => ?_
  have h1 := (tendsto_const_nhds (x := unit k.succ)).inner (𝕜 := ℝ) h
  simp only [inner_unit_imQ] at h1
  exact h1

/-- The projections to the line bundle at late times. -/
private theorem tendsto_alphaPart {w : ℝ → Fin 3 → ℝ} {w₀ n : Fin 3 → ℝ}
    (hw : Tendsto w atTop (𝓝 w₀)) (hn : n ⬝ᵥ n = 1) {q : ℍ[ℝ]} (hq : imQ w₀ * q = q * imQ n) :
    Tendsto (fun t => alphaPart (w t) n q) atTop (𝓝 q) := by
  have h1 : Continuous fun a : Fin 3 → ℝ => alphaPart a n q := by
    have h2 : Continuous imQ := imQCLM.continuous
    unfold alphaPart
    fun_prop
  have h2 := (h1.tendsto w₀).comp hw
  rwa [← alphaCLM_apply, alphaCLM_eq_self hn hq] at h2

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} [IsManifold (𝓡 3) ∞ Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {σ : ℝ → Y → ℍ[ℝ]} {ς : ℝ}

include he in
/-- The derivatives of a section at late times, for both directions of the time. -/
private theorem tendsto_pathDeriv {x : Y → ℍ[ℝ]} (h : HasEnd e x fun t => σ (ς * t))
    (hς : |ς| = 1)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hx : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x) (s : ℝ) (y : Y) (k : Fin 4) :
    Tendsto (fun t => pathDeriv e σ (ς * t) y (unit k)) atTop
      (𝓝 (pathDeriv e (fun _ => x) s y (unit k))) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ (ς * p.1) p.2 :=
    hσ.comp ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)
  have h2 (f : ℝ → Y → ℍ[ℝ]) (t : ℝ) (k : Fin 4) : pathDeriv e f t y (unit k) =
      ∑ j, ⟪unit k, normalVector e f t y (unit j)⟫ • unit j := by
    simp_rw [← inner_pathDeriv, real_inner_comm (unit _), sum_inner_unit_smul]
  have h3 (k : Fin 4) : Tendsto (fun t => pathDeriv e (fun t => σ (ς * t)) t y (unit k)) atTop
      (𝓝 (pathDeriv e (fun _ => x) 0 y (unit k))) := by
    simp_rw [h2]
    exact tendsto_finsetSum _ fun j _ => (tendsto_const_nhds.inner (h.tendsto_normalVector
      (he := he) h1 hx tendsto_id tendsto_const_nhds tendsto_const_nhds)).smul_const _
  refine Fin.cases ?_ (fun k => ?_) k
  · have h4 := (h3 0).const_smul ς
    simp only [pathDeriv_unit_zero, deriv_const, smul_zero] at h4 ⊢
    refine h4.congr fun t => ?_
    rw [deriv_comp_mul_left ς (fun t => σ t y), smul_smul, ← abs_mul_abs_self, hς, one_mul,
      one_smul]
  · have h4 := h3 k.succ
    simp only [pathDeriv_unit_succ] at h4 ⊢
    exact h4

variable {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)} {P B : ℝ → Y → ℍ[ℝ]} {v₀ : Y → Fin 3 → ℝ}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Normal vectors at late times. -/
private theorem tendsto_normalVector {z : Y → ℍ[ℝ]} {s : ℝ} {y : Y} {w₁ : ℝ → ℍ[ℝ]} {w : ℍ[ℝ]}
    (h : ∀ k, Tendsto (fun t => pathDeriv e σ (ς * t) y (unit k)) atTop
      (𝓝 (pathDeriv e (fun _ => z) s y (unit k)))) (hw : Tendsto w₁ atTop (𝓝 w)) :
    Tendsto (fun t => normalVector e σ (ς * t) y (w₁ t)) atTop
      (𝓝 (normalVector e (fun _ => z) s y w)) :=
  tendsto_finsetSum _ fun k _ => ((h k).inner hw).smul_const _

/-- The errors of the Dirac operator in terms of the derivatives. -/
private theorem pathDirac_sub_eq {f q g : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => f p.1 p.2) (t, y)) :
    pathDirac he u q f t y -
        (1 / 2 : ℝ) • (star (pathGradient e (fun s z => ‖f s z‖ ^ 2) t y) * g t y) =
      ∑ k, star (unit k) * pathDeriv e f t y (unit k) + diracTerm he u y (f t y) -
        (1 / 2 : ℝ) • (star (q t y) * f t y * imQ (direction he u y)) -
        (1 / 2 : ℝ) • (star (normalVector e f t y (f t y) + normalVector e f t y (f t y)) *
          g t y) := by
  simp only [← pathGradient_inner hf hf, ← pathDirac_eq_sum_add, real_inner_self_eq_norm_sq]
  simp [pathDirac]

variable [CompactSpace Y] {z p b : Y → ℍ[ℝ]}
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ z)
  (hv : ∀ y, Tendsto (fun t => v (ς * t) y) atTop (𝓝 (v₀ y)))
  (h0 : ∀ y, Tendsto (fun t => σ (ς * t) y) atTop (𝓝 (z y)))
  (h1 : ∀ s y k, Tendsto (fun t => pathDeriv e σ (ς * t) y (unit k)) atTop
    (𝓝 (pathDeriv e (fun _ => z) s y (unit k))))

include hv h0 in
omit [CompactSpace Y] in
/-- Limits stay in the line bundle. -/
private theorem imQ_mul_limit (h : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
    (y : Y) : imQ (v₀ y) * z y = z y * imQ (direction he u y) :=
  tendsto_nhds_unique (((imQCLM.continuous.tendsto _).comp (hv y)).mul (h0 y))
    (((h0 y).mul_const _).congr fun t => (h (ς * t) y).symm)

include hn1 hv1 hz hv h0 h1

/-- The limits of sections with transverse zeros have transverse zeros. -/
private theorem isTransverseSection_limit (hσ : IsTransverseSection he u v σ) :
    IsTransverseSection he u (fun _ => v₀) fun _ => z where
  contMDiff := hz.comp contMDiff_snd
  exists_norm_le := (hasBoundedDerivs_const he hz).exists_norm_le
  imQ_mul _ := imQ_mul_limit hv h0 hσ.imQ_mul
  exists_le := by
    obtain ⟨c, hc, h2⟩ := hσ.exists_le
    refine ⟨c, hc, fun s y hy w hw => ?_⟩
    have h3 := tendsto_alphaPart (hv y) (hn1 y) hw
    refine le_of_tendsto_of_tendsto (h3.norm.const_mul c)
      (tendsto_normalVector (h1 s y) h3).norm ?_
    filter_upwards [(h0 y).norm.eventually_lt_const hy] with t ht
    exact h2 _ y ht _ (imQ_mul_alphaPart (hv1 _ y) (hn1 y))

/-- The limits of normal sections are normal sections. -/
private theorem isNormalSection_limit (hσ : IsNormalSection he u v Ω σ P B)
    (hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ b)
    (hP : ∀ y, Tendsto (fun t => P (ς * t) y) atTop (𝓝 (p y)))
    (hB : ∀ y, Tendsto (fun t => B (ς * t) y) atTop (𝓝 (b y))) {U : Set Y}
    (hU : ∀ y ∈ U, ∀ᶠ t in atTop, (ς * t, y) ∈ Ω) :
    IsNormalSection he u (fun _ => v₀) (univ ×ˢ U) (fun _ => z) (fun _ => p) fun _ => b where
  contMDiff := hz.comp contMDiff_snd
  contMDiff_form := hp.comp contMDiff_snd
  contMDiff_spinor := hb.comp contMDiff_snd
  exists_norm_le l := by
    obtain ⟨C₁, h2⟩ := (hasBoundedDerivs_const (e := e) he hz).exists_norm_le l
    obtain ⟨C₂, h3⟩ := (hasBoundedDerivs_const (e := e) he hp).exists_norm_le l
    obtain ⟨C₃, h4⟩ := (hasBoundedDerivs_const (e := e) he hb).exists_norm_le l
    exact ⟨max C₁ (max C₂ C₃), fun t y => ⟨(h2 t y).trans (le_max_left _ _),
      (h3 t y).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (h4 t y).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  imQ_mul _ := imQ_mul_limit hv h0 hσ.imQ_mul
  imQ_mul_spinor _ y := tendsto_nhds_unique (((imQCLM.continuous.tendsto _).comp (hv y)).mul (hB y))
    (((hB y).mul_const _).neg.congr fun t => (hσ.imQ_mul_spinor (ς * t) y).symm)
  exists_pathDirac_le := by
    obtain ⟨C, h2⟩ := hσ.exists_pathDirac_le
    refine ⟨C, fun s y hy => le_of_tendsto_of_tendsto (f := fun t => ‖pathDirac he u P σ (ς * t) y -
      (1 / 2 : ℝ) • (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) (ς * t) y) * B (ς * t) y)‖)
      (Tendsto.norm ?_) (((h0 y).norm.pow 2).const_mul C)
        ((hU y hy.2).mono fun t => h2 (ς * t) y)⟩
    have h3 := tendsto_normalVector (h1 s y) (h0 y)
    simp only [pathDirac_sub_eq (hσ.contMDiff.mdifferentiableAt (by simp)),
      pathDirac_sub_eq (f := fun _ => z) (q := fun _ => p) (g := fun _ => b)
        ((hz.comp contMDiff_snd).mdifferentiableAt (by simp))]
    exact (((tendsto_finsetSum _ fun k _ => (h1 s y k).const_mul _).add
      (((diracTerm he u y).continuous.tendsto _).comp (h0 y))).sub
        ((((hP y).star.mul (h0 y)).mul_const _).const_smul _)).sub
          (((h3.add h3).star.mul (hB y)).const_smul _)
  exists_normalVector_le := by
    obtain ⟨C, h2⟩ := hσ.exists_normalVector_le
    refine ⟨C, fun s y hy w hw => ?_⟩
    have h3 := tendsto_alphaPart (hv y) (hn1 y) hw
    refine le_of_tendsto_of_tendsto
      (((tendsto_normalVector (h1 s y) h3).norm.pow 2).sub (h3.norm.pow 2)).abs
      ((((h0 y).norm.pow 2).const_mul C).mul (h3.norm.pow 2)) ?_
    filter_upwards [hU y hy.2] with t ht
    exact h2 _ y ht _ (imQ_mul_alphaPart (hv1 _ y) (hn1 y))

omit hn1 hv1 hz hv h0 h1 in
/-- **The limits of a section at an end of the time** have zeros with a retraction that keeps the
time. -/
theorem IsCurveSetting.exists_static [T2Space Y] {d : ℝ} {foot : ℝ × Y → ℝ × Y}
    {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) (hς : |ς| = 1) {v₀ : Y → Fin 3 → ℝ} {x : Fin 4 → Y → ℍ[ℝ]}
    (hx : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (x i) ∧
      HasEnd e (x i) fun t => ![σ, P, B, fun t y => imQ (v t y)] i (ς * t))
    (hv : ∀ y, imQ (v₀ y) = x 3 y) {U : Set Y} (hU : ∀ y ∈ U, ∀ᶠ t in atTop, (ς * t, y) ∈ Ω) :
    ∃ (d₀ : ℝ) (foot₀ : Y → Y) (R₀ : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
      IsCurveSetting he u (fun _ => v₀) (univ ×ˢ U) (fun _ => x 0) (fun _ => x 1) (fun _ => x 2) d₀
        (fun p => (p.1, foot₀ p.2)) R₀ ∧ IsTransverseSection he u (fun _ => v₀) fun _ => x 0 := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  have hvt (y : Y) := tendsto_of_imQ (w₀ := v₀ y) (hv y ▸ (hx 3).2.tendsto y)
  have hv₀ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v₀ := contMDiff_pi_space.2 fun k => by
    have h1 := (innerSL ℝ (unit k.succ)).contMDiff.comp (hx 3).1
    refine h1.congr fun y => ?_
    simp [← hv, inner_unit_imQ]
  have hv1 (y : Y) : v₀ y ⬝ᵥ v₀ y = 1 := tendsto_nhds_unique
    (((continuous_id.dotProduct continuous_id).tendsto (v₀ y)).comp (hvt y))
      (tendsto_const_nhds.congr fun t => (h.dotProduct_self (ς * t) y).symm)
  have h1 := tendsto_pathDeriv (he := he) (hx 0).2 hς hσ.contMDiff (hx 0).1
  have hσ₀ := isTransverseSection_limit hn1 h.dotProduct_self (hx 0).1 hvt (hx 0).2.tendsto h1 hσ
  have hS := isNormalSection_limit hn1 h.dotProduct_self (hx 0).1 hvt (hx 0).2.tendsto h1
    h.isNormalSection (hx 1).1 (hx 2).1 (hx 1).2.tendsto (hx 2).2.tendsto hU
  have hvb := hasBoundedDerivs_const (e := e) he hv₀
  obtain ⟨d₁, foot₀, R₀, hR⟩ := hσ₀.exists_isRetraction_static hn hn1 hvb hv1
  obtain ⟨d₀, -, hR, hd⟩ := hR.exists_coordinate hn hn1 hvb.contMDiff hvb.exists_norm_le
    (fun _ => hv1) hσ₀.contMDiff hσ₀.exists_norm_le hσ₀.imQ_mul
  exact ⟨d₀, foot₀, R₀, ⟨h.contMDiff_field, h.field_ne_zero, hvb.contMDiff, fun _ => hv1,
    hvb.exists_norm_le, hS, hR, hd⟩, hσ₀⟩

end SeibergWitten.VortexSurface
