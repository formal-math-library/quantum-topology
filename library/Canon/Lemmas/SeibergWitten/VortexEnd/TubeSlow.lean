/-
The fields of solutions near an end with many sheets change slowly along the sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SectionAlong
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeDerivatives
import Canon.Lemmas.SeibergWitten.VortexEnd.TubePlane
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeSolution

/-!
# Solutions in a tube change slowly along the sheets

In a linear tube at an end with many sheets we consider the connection and the spinor of a solution
of the curvature equation, and the planes along the sheets.

## Main definition

* `SeibergWitten.VortexEnd.IsSheetField`: the fields and the planes near a point.

## Main results

* `SeibergWitten.VortexEnd.IsSheetField.pathDirac_eq_zero`: the equations.
* `SeibergWitten.VortexEnd.IsSheets.exists_isSlowAlong`: the field changes slowly along the planes.
-/

open Complex Filter Laplacian Manifold MonopoleFloer Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ ν ς t ρ k S S₀ ε : ℝ} {p : ℝ × ℂ} {g : ℂ → ℂ → ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {n : ℝ → Y → Fin 3 → ℝ}
  {A φ : ℝ → Y → ℍ[ℝ]} {w : ℝ → Y → ℝ}

/-- Near a point of the tube, the connection with the one-form `A` and the spinor `φ` are the field
of a section `P exp g` with zeros on the sheets `a`. The planes `n` are those along the sheets, and
`w` is the distance from them. -/
def IsSheetField (T : LinearTube e) (κ ν ς k ρ : ℝ) (a : Fin m → ℂ → ℂ) (g : ℂ → ℂ → ℝ)
    (n : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (w : ℝ → Y → ℝ) (t : ℝ) (p : ℝ × ℂ) : Prop :=
  ∀ᶠ q in 𝓝 (t, p), A q.1 (T q.2) = tubeForm ν k ρ (fun b => g (ς * b)) q.1 q.2 ∧
    φ q.1 (T q.2) = tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b))
      q.1 q.2 ∧
    n q.1 (T q.2) = tubePlane ρ (fun i b => a i (ς * b)) ν q.1 q.2 ∧
    w q.1 (T q.2) = sheetDistance ρ a (endPoint ν ς q.1 q.2).1 (endPoint ν ς q.1 q.2).2

/-- The first complex component is an isometry. -/
private theorem norm_I_mul (h : ℍ[ℝ]) : ‖imQ ![1, 0, 0] * h‖ = ‖h‖ := by
  rw [norm_mul, norm_imQ (by simp [dotProduct, Fin.sum_univ_three]), one_mul]

/-- The length of a tangent vector in the flat coordinates. -/
private theorem norm_endVector_le' (hς : ς = 1 ∨ ς = -1) (t : ℝ) (h : ℍ[ℝ]) :
    ‖endVector ν ς t h‖ ≤ ‖h‖ :=
  have h1 := norm_endVector_le (ν := ν) (t := t) (by rcases hς with rfl | rfl <;> simp) h
  max_le h1.1 h1.2

/-- A component of a quaternion. -/
private theorem abs_imI_le (h : ℍ[ℝ]) : |h.imI| ≤ ‖h‖ := by
  have h1 := (norm_endVector_le (ν := 0) (t := 0) (abs_one (α := ℝ)) h).1
  rw [endVector, ofReal_one, one_mul] at h1
  exact (abs_im_le_norm ⟨h.re, h.imI⟩).trans h1

/-- A bound from a quadratic inequality. -/
private theorem le_of_sq_le_mul {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ^ 2 ≤ c * x) :
    x ≤ c := by
  rcases hx.eq_or_lt with rfl | hx
  · exact hc
  · exact le_of_mul_le_mul_right ((sq x).symm.trans_le h) hx

namespace IsSheetField

/-- The vectors of the planes in the flat coordinates. -/
theorem exists_endVector_eq (hf : IsSheetField T κ ν ς k ρ a g n A φ w t p)
    (hT : T.IsAdapted he u v b₀) (hς : ς = 1 ∨ ς = -1) (hp : ‖p.2‖ < T.radius) {h : ℍ[ℝ]}
    (hh : imQ (v (T p)) * h = -(h * imQ (n t (T p)))) : ∃ β : ℂ, ‖β‖ ≤ ‖h‖ ∧
      endVector ν ς p.1 h =
        (β, β * sheetSlope ρ a (endPoint ν ς t p).1 (endPoint ν ς t p).2) := by
  rw [hT.field_eq p hp, hf.self_of_nhds.2.2.1] at hh
  exact ⟨_, (norm_endVector_le (ν := ν) (t := 0) (by rcases hς with rfl | rfl <;> simp) h).1,
    endVector_eq_of_tubePlane hh⟩

/-- The length of the spinor, and its bilinear term. -/
theorem norm_spinor (hf : IsSheetField T κ ν ς k ρ a g n A φ w t p) (hT : T.IsAdapted he u v b₀)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hp : ‖p.2‖ < T.radius) :
    let E := endSection (sheetPolynomial ρ a) g (endPoint ν ς t p).1 (ρ * (endPoint ν ς t p).2)
    ‖φ t (T p)‖ = ρ * √(2 * κ) * ‖E‖ ∧
      φ t (T p) * imQ (direction he u (T p)) * star (φ t (T p)) =
        (2 * κ * ρ ^ 2 * ‖E‖ ^ 2) • imQ (v (T p)) := by
  intro E
  have h1 : φ t (T p) = orbitSpinor ((ρ * √(2 * κ) : ℝ) * (exp (k * p.1 * I) * E)) := by
    rw [hf.self_of_nhds.2.1, tubeSpinor, smul_orbitSpinor]
    simp only [E, endPoint, flatPoint, endSection, mul_assoc]
  have h2 : ‖φ t (T p)‖ = ρ * √(2 * κ) * ‖E‖ := by
    rw [h1, norm_orbitSpinor, norm_mul, norm_mul (exp _), ← ofReal_mul, norm_exp_ofReal_mul_I,
      one_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  have h3 : 2 * κ * ρ ^ 2 * ‖E‖ ^ 2 = ‖φ t (T p)‖ ^ 2 := by
    rw [h2, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  refine ⟨h2, ?_⟩
  rw [h3, hT.direction_eq _ hp, hT.field_eq _ hp, h1, ← imQ_mul_orbitSpinor, mul_assoc (imQ _),
    Quaternion.self_mul_star, Quaternion.mul_coe_eq_smul, Quaternion.normSq_eq_norm_mul_self, sq]

/-- **The field of a solution** satisfies the Seiberg-Witten equations. -/
theorem pathDirac_eq_zero (hf : IsSheetField T κ ν ς k ρ a g n A φ w t p)
    (hT : T.IsAdapted he u v b₀) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hς : ς = 1 ∨ ς = -1) (hκ : 0 < κ)
    (hp : ‖p.2‖ < T.radius) (ha : IsSheets T.period (ς * ν * T.period) S₀ a)
    (hg : IsNearPotential κ ρ T.period (ς * ν * T.period) S ε (sheetPolynomial ρ a) g)
    (hgv : IsEndVortex κ ρ S (sheetPolynomial ρ a) g) (hS₀ : S₀ < ς * t) (hS : S < ς * t) :
    pathDirac he u A φ t (T p) = 0 ∧
      pathCurvature he u A t (T p) - φ t (T p) * imQ (direction he u (T p)) * star (φ t (T p)) +
        (2 * κ * ρ ^ 2) • imQ (v (T p)) = 0 := by
  have hc : S < (ς * (flatPoint ν ρ t p).1).re := by
    rw [flatPoint, re_ofReal_mul]
    exact hS
  have h3 : ContDiffAt ℝ 2 (fun c : ℂ × ℂ => g c.1 c.2)
      (ς * (flatPoint ν ρ t p).1, (flatPoint ν ρ t p).2) :=
    contDiffAt_infty.1 (hg.contDiffOn.contDiffAt ((isOpen_lt continuous_const
      (continuous_re.comp continuous_fst)).mem_nhds hc)) 2
  obtain ⟨h4, h5⟩ := pathDirac_tube (v := v) hT hn (fun t => (hν t).1) (fun t => (hν t).2) hκ.le hp
    (hf.mono fun q hq => hq.1) (hf.mono fun q hq => hq.2.1)
    (by simpa only [sheetPolynomial, eval_prod, eval_sub, eval_X, eval_C] using
      ha.differentiableAt_prod (ν := ν) (ρ := ρ) (p := p) hS₀ Finset.univ)
    (ContDiffAt.comp (g := fun c : ℂ × ℂ => g c.1 c.2) (flatPoint ν ρ t p) h3
      (f := fun c : ℂ × ℂ => ((ς * c.1, c.2) : ℂ × ℂ))
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffAt)
  refine ⟨h4, h5.trans (smul_eq_zero_of_left ?_ _)⟩
  have h6 := hgv (ς * (flatPoint ν ρ t p).1) (flatPoint ν ρ t p).2 hc
  rw [← laplacian_comp_sign hς h3] at h6
  have h7 : endSection (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b))
      (flatPoint ν ρ t p).1 (flatPoint ν ρ t p).2 =
        endSection (sheetPolynomial ρ a) g (ς * (flatPoint ν ρ t p).1) (flatPoint ν ρ t p).2 := rfl
  rw [h7]
  linear_combination 2 * h6

/-- The spinor has no second part. -/
theorem eventually_betaPart_eq_zero (hf : IsSheetField T κ ν ς k ρ a g n A φ w t p)
    (hT : T.IsAdapted he u v b₀) (hp : ‖p.2‖ < T.radius) : ∀ᶠ q in 𝓝 (t, p),
      betaPart (v (T q.2)) (direction he u (T q.2)) (φ q.1 (T q.2)) = 0 := by
  filter_upwards [hf, (isOpen_lt (continuous_snd.snd.norm (E := ℂ)) continuous_const).mem_nhds hp]
    with q hq hq'
  rw [hT.field_eq _ hq', hT.direction_eq _ hq', hq.2.1, tubeSpinor, smul_orbitSpinor, betaPart,
    imQ_mul_orbitSpinor, mul_assoc (orbitSpinor _), imQ_mul_self_of_dotProduct_self
      (by simp [dotProduct, Fin.sum_univ_three]), mul_neg_one, add_neg_cancel, smul_zero]

end IsSheetField

/-- **Solutions in a tube** change slowly along the planes of the sheets. -/
theorem IsSheets.exists_isSlowAlong (ha : IsSheets T.period (ς * ν * T.period) S₀ a)
    (hT : T.IsAdapted he u v b₀) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hς : ς = 1 ∨ ς = -1) (hκ : 0 < κ) :
    ∃ ε S₁ : ℝ, 0 < ε ∧ S₀ ≤ S₁ ∧ ∀ k₀ : ℝ, ∃ K ρ₀ : ℝ, ∀ (ρ k S : ℝ) (g : ℂ → ℂ → ℝ)
      (n : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (w : ℝ → Y → ℝ) (Ω : Set (ℝ × Y)), ρ₀ ≤ ρ →
      |k| ≤ k₀ → S₁ ≤ S →
      IsNearPotential κ ρ T.period (ς * ν * T.period) S ε (sheetPolynomial ρ a) g →
      IsEndVortex κ ρ S (sheetPolynomial ρ a) g →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => A q.1 q.2) →
      (∀ t y, (t, y) ∈ Ω → ∃ p, T p = y ∧ ‖p.2‖ < T.radius ∧ S + 1 < ς * t ∧
        IsSheetField T κ ν ς k ρ a g n A φ w t p) →
      IsSlowAlong he u (fun _ => v) n Ω K ρ A φ := by
  obtain ⟨C, ε, S₁, ρ₁, hC, hε, hS₁, hρ₁, h1⟩ := ha.exists_norm_fderiv_along_le T.period_pos hκ
  obtain ⟨K₁, S₂, hK₁, hS₂, h2⟩ := ha.exists_norm_fderiv_plane_le T.period_pos ν
    (by rcases hς with rfl | rfl <;> simp : |ς| = 1)
  refine ⟨ε, max S₁ S₂, hε, hS₁.trans (le_max_left _ _), fun k₀ => ?_⟩
  obtain ⟨K, hK⟩ : ∃ K, K = K₁ * (1 + |ν|) + (2 * C + (2 * |k₀| + |ν|)) + 2 * C * (1 + |ν|) +
    √(2 * κ) * (1 + C) * (1 + |k₀|) + 2 * κ * C := ⟨_, rfl⟩
  refine ⟨K, ρ₁, fun ρ k S g n A φ w Ω hρ hk hS hg hgv hA hΩ => ?_⟩
  have hρ1 : 1 ≤ ρ := hρ₁.trans hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  rw [max_le_iff] at hS
  obtain ⟨G, hG⟩ : ∃ G : ℂ × ℂ → ℝ, G = fun c => g c.1 (ρ * c.2) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℂ × ℂ → ℂ, E = fun c => endSection (sheetPolynomial ρ a) g c.1 (ρ * c.2) :=
    ⟨_, rfl⟩
  -- the constants
  obtain ⟨hKa, hKb, hKc, hKd, hKe⟩ : K₁ * (1 + |ν|) ≤ K ∧ 2 * C + (2 * |k₀| + |ν|) ≤ K ∧
      2 * C * (1 + |ν|) ≤ K ∧ √(2 * κ) * (1 + C) * (1 + |k₀|) ≤ K ∧ 2 * κ * C ≤ K := by
    have i1 : 0 ≤ K₁ * (1 + |ν|) := by positivity
    have i2 : 0 ≤ 2 * C * (1 + |ν|) := by positivity
    have i3 : 0 ≤ √(2 * κ) * (1 + C) * (1 + |k₀|) := by positivity
    have i4 : 0 ≤ 2 * κ * C := by positivity
    have i5 : 0 ≤ 2 * C + (2 * |k₀| + |ν|) := by positivity
    rw [hK]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hK0 : 0 ≤ K := le_trans (by positivity) hKa
  have hk0 : |k| ≤ |k₀| := hk.trans (le_abs_self k₀)
  have hkν : |2 * k + ν| ≤ 2 * |k₀| + |ν| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]
    linarith
  -- the data at a point
  have key (t : ℝ) (y : Y) (hty : (t, y) ∈ Ω) : ∃ p, T p = y ∧ ‖p.2‖ < T.radius ∧ S + 1 < ς * t ∧
      IsSheetField T κ ν ς k ρ a g n A φ w t p ∧ ContDiffAt ℝ ∞ G (endPoint ν ς t p) ∧
      ‖E (endPoint ν ς t p)‖ ≤ 1 + C ∧ ‖E (endPoint ν ς t p)‖ ^ 2 ≤ 1 + C / ρ ∧
      ‖fderiv ℝ G (endPoint ν ς t p)‖ ≤ C * ρ ∧ ∀ β : ℂ,
        let σ := sheetSlope ρ a (endPoint ν ς t p).1 (endPoint ν ς t p).2
        |fderiv ℝ G (endPoint ν ς t p) (β, β * σ)| ≤ C * ‖β‖ ∧
        ‖fderiv ℝ E (endPoint ν ς t p) (β, β * σ)‖ ≤ C * ‖β‖ ∧
        ∀ x, |fderiv ℝ (fderiv ℝ G) (endPoint ν ς t p) x (β, β * σ)| ≤ C * ρ * ‖β‖ * ‖x‖ := by
    obtain ⟨p, rfl, hp, ht, hf⟩ := hΩ t y hty
    have hx : S + 1 < (endPoint ν ς t p).1.re := by simpa [endPoint] using ht
    obtain ⟨a1, a2, a3⟩ := h1 ρ S g hρ hS.1 hg hgv (endPoint ν ς t p) hx
    rw [← hE] at a1
    simp only [← hG, ← hE] at a2 a3
    refine ⟨p, rfl, hp, ht, hf, ?_, ?_, a1, a2, a3⟩
    · rw [hG]
      exact hg.contDiffAt (by linarith)
    · nlinarith [norm_nonneg (E (endPoint ν ς t p)), div_le_self hC hρ1]
  have hin {t : ℝ} {p : ℝ × ℂ} (hf : IsSheetField T κ ν ς k ρ a g n A φ w t p)
      (hGd : ContDiffAt ℝ ∞ G (endPoint ν ς t p)) (h : ℍ[ℝ]) : |⟪A t (T p), h⟫| ≤
        2 * |fderiv ℝ G (endPoint ν ς t p) (endVector ν ς p.1 (imQ ![1, 0, 0] * h))| +
          (2 * |k₀| + |ν|) * ‖h‖ := by
    have h4 := mul_le_mul hkν (abs_imI_le h) (abs_nonneg _) (by positivity)
    rw [hG] at hGd
    rw [hf.self_of_nhds.1, inner_tubeForm hρ0.ne' (hGd.differentiableAt (by simp)), ← hG]
    refine (abs_sub _ _).trans (add_le_add ?_ ((abs_mul _ _).trans_le h4))
    rw [abs_neg, abs_mul, abs_two]
  have hder {t : ℝ} {p : ℝ × ℂ} (hp : ‖p.2‖ < T.radius)
      (hf : IsSheetField T κ ν ς k ρ a g n A φ w t p) (hGd : ContDiffAt ℝ ∞ G (endPoint ν ς t p))
      (hG2 : ‖fderiv ℝ G (endPoint ν ς t p)‖ ≤ C * ρ) (h h' : ℍ[ℝ]) :
      |⟪VortexSurface.pathDeriv e A t (T p) h, h'⟫| ≤
        2 * |fderiv ℝ (fderiv ℝ G) (endPoint ν ς t p) (endVector ν ς p.1 h)
          (endVector ν ς p.1 (imQ ![1, 0, 0] * h'))| + 2 * |ν| * (C * ρ) * ‖h‖ * ‖h'‖ := by
    refine (abs_inner_pathDeriv_form_le he hν hp hς hρ0.ne' hG (contDiffAt_infty.1 hGd 2)
      (hf.mono fun q hq => hq.1) (hA.mdifferentiableAt (by simp)) h h').trans ?_
    gcongr
  refine ⟨fun t y hty => ?_, fun t y i j hty => ?_, fun t y hty => ⟨?_, ?_⟩, fun t y h hty hh => ?_,
    fun t y i hty => ?_, fun t y hty => ?_, fun t y hty => ?_⟩
  all_goals obtain ⟨p, rfl, hp, ht, hf, hGd, aE, a1, a2, a3⟩ := key t y hty
  · rw [hf.self_of_nhds.2.2.1]
    exact slopePlane_dotProduct_self _
  · obtain ⟨b1, b2, b3⟩ := h2 ρ (endPoint ν ς t p) hρ1
      (by rw [endPoint, re_ofReal_mul]; linarith)
    have h3 := hf.mono fun q hq => hq.2.2.1.trans (tubePlane_eq hς)
    constructor
    · rw [pathDeriv_tube_eq he hν hp h3 (b1.differentiableAt (by simp))]
      refine (ContinuousLinearMap.le_of_opNorm_le _ b2 _).trans ((mul_le_mul_of_nonneg_left
        ((norm_endVector_le' hς _ _).trans_eq (norm_unit i)) hK₁).trans ?_)
      nlinarith [abs_nonneg ν]
    · refine (norm_pathDerivs_tube_le he hν hp hς h3 b1 i j).trans ((add_le_add b3
        (mul_le_mul_of_nonneg_left b2 (abs_nonneg ν))).trans (le_trans ?_
          (mul_le_mul_of_nonneg_right hKa hρ0.le)))
      nlinarith [mul_nonneg (abs_nonneg ν) hK₁]
  · have h3 := hin hf hGd (A t (T p))
    have h4 := (ContinuousLinearMap.le_of_opNorm_le _ a2 (endVector ν ς p.1
      (imQ ![1, 0, 0] * A t (T p)))).trans (mul_le_mul_of_nonneg_left
        ((norm_endVector_le' hς _ _).trans_eq (norm_I_mul _)) (by positivity))
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h3
    rw [Real.norm_eq_abs] at h4
    refine le_of_sq_le_mul (norm_nonneg _) (by positivity) (h3.trans ?_)
    have h5 : 2 * C * ρ + (2 * |k₀| + |ν|) ≤ K * ρ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hKb hρ0.le)
      nlinarith [abs_nonneg k₀, abs_nonneg ν]
    have h6 := mul_le_mul_of_nonneg_right h5 (norm_nonneg (A t (T p)))
    linarith
  · rw [(hf.norm_spinor hT hκ hρ0 hp).1]
    rw [hE] at aE
    refine (mul_le_mul_of_nonneg_left aE (by positivity)).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right hKd hρ0.le))
    have h4 : 0 ≤ ρ * √(2 * κ) * (1 + C) * |k₀| := by positivity
    linarith
  · have hh' : imQ (v (T p)) * (imQ ![1, 0, 0] * h) = -(imQ ![1, 0, 0] * h * imQ (n t (T p))) := by
      rw [hT.field_eq p hp] at hh ⊢
      rw [mul_assoc, ← mul_neg, ← hh]
    obtain ⟨β, hβ, hβ'⟩ := hf.exists_endVector_eq hT hς hp hh
    obtain ⟨γ, hγ, hγ'⟩ := hf.exists_endVector_eq hT hς hp hh'
    rw [norm_I_mul] at hγ
    refine ⟨?_, ?_, ?_, fun i => ?_⟩
    · refine (hin hf hGd h).trans ?_
      rw [hγ']
      have h3 := (a3 γ).1.trans (mul_le_mul_of_nonneg_left hγ hC)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hKb (norm_nonneg h))
      linarith
    · obtain ⟨B, hB⟩ : ∃ B, B = VortexSurface.pathDeriv e A t (T p) h := ⟨_, rfl⟩
      have h3 := hder hp hf hGd a2 h B
      rw [← hB, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _),
        ((contDiffAt_infty.1 hGd 2).isSymmSndFDerivAt (by simp)).eq, hβ'] at h3
      have h4 := (a3 β).2.2 (endVector ν ς p.1 (imQ ![1, 0, 0] * B))
      have h5 := mul_le_mul hβ ((norm_endVector_le' (ν := ν) hς p.1 _).trans_eq (norm_I_mul B))
        (norm_nonneg _) (norm_nonneg h)
      rw [← hB]
      refine le_of_sq_le_mul (norm_nonneg _) (by positivity) (h3.trans ?_)
      have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ C * ρ)
      have h7 := mul_le_mul_of_nonneg_right hKc (by positivity : 0 ≤ ρ * ‖h‖ * ‖B‖)
      linarith
    · have h4 : DifferentiableAt ℝ E (endPoint ν ς t p) := by
        rw [hE]
        refine (ha.contDiffAt_section hg ?_ ?_).differentiableAt (by simp) <;>
          (rw [endPoint, re_ofReal_mul]; linarith)
      have h5 : ‖k * h.imI * I * E (endPoint ν ς t p)‖ ≤ |k₀| * ‖h‖ * (1 + C) := by
        rw [norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
        exact mul_le_mul (mul_le_mul hk0 (abs_imI_le h) (abs_nonneg _) (abs_nonneg _)) aE
          (norm_nonneg _) (by positivity)
      have h6 := (norm_add_le _ _).trans (add_le_add ((a3 β).2.1.trans
        (mul_le_mul_of_nonneg_left hβ hC)) h5)
      have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ ρ * √(2 * κ))
      have h8 := mul_le_mul_of_nonneg_right hKd (by positivity : 0 ≤ ρ * ‖h‖)
      rw [pathDeriv_spinor_eq he hν hp hς hE h4 (hf.mono fun q hq => hq.2.1), norm_smul,
        norm_orbitSpinor, norm_mul (exp _), ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul, hβ',
        Real.norm_of_nonneg (by positivity)]
      refine h7.trans (le_trans ?_ (h8.trans_eq (by ring)))
      have h9 : 0 ≤ ρ * √(2 * κ) * ‖h‖ := by positivity
      linarith
    · have h3 := hder hp hf hGd a2 (unit i) h
      rw [hγ', norm_unit, mul_one] at h3
      have h4 := (a3 γ).2.2 (endVector ν ς p.1 (unit i))
      have h5 := mul_le_mul hγ ((norm_endVector_le' (ν := ν) hς p.1 _).trans_eq (norm_unit i))
        (norm_nonneg _) (norm_nonneg h)
      have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ C * ρ)
      have h7 := mul_le_mul_of_nonneg_right hKc (by positivity : 0 ≤ ρ * ‖h‖)
      linarith
  · have h3 := hf.eventually_betaPart_eq_zero hT hp
    rw [h3.self_of_nhds, pathDeriv_tube_eq (ς := ς) (N := fun _ => 0) he hν hp h3
      (differentiableAt_const _)]
    simpa using ⟨hK0, mul_nonneg hK0 hρ0.le⟩
  · rw [(hf.pathDirac_eq_zero hT hn hν hς hκ hp ha hg hgv (by linarith) (by linarith)).1, norm_zero]
    positivity
  · have h3 := (hf.pathDirac_eq_zero hT hn hν hς hκ hp ha hg hgv (by linarith) (by linarith)).2
    rw [(hf.norm_spinor hT hκ hρ0 hp).2] at h3
    rw [hE] at a1
    set x := ‖endSection (sheetPolynomial ρ a) g (endPoint ν ς t p).1
      (ρ * (endPoint ν ς t p).2)‖ ^ 2 with hx
    have h5 : pathCurvature he u A t (T p) = (2 * κ * ρ ^ 2 * (x - 1)) • imQ (v (T p)) := by
      rw [mul_sub, sub_smul, mul_one]
      exact eq_sub_of_add_eq (by rw [← sub_eq_zero, ← h3]; abel)
    have h6 : 2 * κ * ρ ^ 2 * (x - 1) ≤ 2 * κ * C * ρ := by
      have h7 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ 2 * κ * ρ ^ 2)
      have h8 : 2 * κ * ρ ^ 2 * (1 + C / ρ) = 2 * κ * ρ ^ 2 + 2 * κ * C * ρ := by
        field_simp
      linarith
    refine ⟨max 0 (-(2 * κ * ρ ^ 2 * (x - 1))), le_max_left _ _, ?_⟩
    rw [h5, ← add_smul, norm_smul, hT.field_eq p hp,
      norm_imQ (by simp [dotProduct, Fin.sum_univ_three]), mul_one, Real.norm_eq_abs]
    have h7 := mul_le_mul_of_nonneg_right hKe hρ0.le
    have h8 : 0 ≤ 2 * κ * C * ρ := by positivity
    rcases max_cases 0 (-(2 * κ * ρ ^ 2 * (x - 1))) with h9 | h9
    · rw [h9.1, add_zero, abs_of_nonneg (by linarith)]
      linarith
    · rw [h9.1, add_neg_cancel, abs_zero]
      linarith

end SeibergWitten.VortexEnd
