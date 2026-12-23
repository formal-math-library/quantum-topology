/-
The linearised equation on the variation of a vortex, up to small terms.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.TubeOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.ModePoint
import Canon.Lemmas.SeibergWitten.VortexSurface.VariationCurvature
import Canon.Lemmas.SeibergWitten.VortexSurface.VariationDirac

/-!
# The linearised equation on the variation of a vortex

The linearised Seiberg-Witten equations take the variation of a vortex along a normal field `η` to
the mode of the second type of the linearised equation of the curve on `η`, up to multiples of the
vectors `1` and `v` and terms that are small near the curve.

## Main result

* `SeibergWitten.VortexSurface.ModePoint.exists_isBigO_pathHessian`
-/

open Asymptotics Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface.ModePoint

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {κ δ C : ℝ} {g : ℂ → ℝ}
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}

/-- The decay of the vortex at the point. -/
def decay (δ : ℝ) (i : ModePoint he u v Ω σ) : ℝ := vortexDecay δ (i.rho * i.size)

/-- The spinor of the mode of the second type, up to terms of order zero. -/
def spinor (i : ModePoint he u v Ω σ) (P B : ℝ → Y → ℍ[ℝ]) : ℍ[ℝ] :=
  pathDirac he u P i.field i.t i.y - (i.fstCoord • i.grad + i.sndCoord • i.turn P) * B i.t i.y

theorem radius_nonneg (i : ModePoint he u v Ω σ) : 0 ≤ i.rho * i.size :=
  mul_nonneg (zero_le_one.trans i.one_le) i.size_pos.le

variable [CompactSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hg : IsProfile κ g) (hκ : 0 < κ) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : HasBoundedDerivs e v)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hC : HasRadialBounds g C δ) (l : Filter (ModePoint he u v Ω σ))

include hn hn1 hv1 hσ in
theorem isBigO_spinorValue : (fun i : ModePoint he u v Ω σ => i.spinor P B) =O[l] jet := by
  have h1 (i : ModePoint he u v Ω σ) : i.jet / i.size * i.size = i.jet :=
    div_mul_cancel₀ _ i.size_pos.ne'
  exact (isBigO_pathDirac_field l hn hσ).sub ((((((isBigO_fstCoord l).smul
    (hσ.isBigO_normalVector l t y)).congr_right h1).add (((isBigO_sndCoord l hn1).smul
      (isBigO_turn l hn1 hv1 hσ)).congr_right h1)).mul
        (hσ.hasBoundedDerivs.2.2.isBigO l t y)).congr_right fun i => mul_one _)

include hu hu0 hg hn hn1 hv hv1 hσ hC in
/-- The equation for the curvature, up to small terms. -/
private theorem exists_isBigO_im : ∃ (β : ModePoint he u v Ω σ → ℝ)
    (V : ModePoint he u v Ω σ → ℍ[ℝ]),
    (∀ i : ModePoint he u v Ω σ, (pathHessian he u 1 (vortexForm he u v g i.rho P σ)
        (vortexSpinor κ g i.rho σ B) (fun s z => modeVariation he u v κ g i.rho P σ B s z
          (i.field s z)) i.t i.y).fst.im =
      (comode he u κ g i.rho σ (fun _ _ => i.spinor P B) i.t i.y).fst +
        (β i • imQ (v i.t i.y) + V i)) ∧
    β =O[l] (fun i => i.rho * (i.decay δ * i.jet)) ∧
      V =O[l] fun i => i.rho * (i.size * i.decay δ * i.jet) := by
  have hs (i : ModePoint he u v Ω σ) : i.size ≠ 0 := i.size_pos.ne'
  have hρ (i : ModePoint he u v Ω σ) : 0 < i.rho := zero_lt_one.trans_le i.one_le
  have hE (i : ModePoint he u v Ω σ) : Real.exp (g (i.rho * i.size : ℝ)) *
      Real.exp (-g (i.rho * i.size : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hD (i : ModePoint he u v Ω σ) := smul_pathDirac_eq (P := P) (G := i.grad) (T := i.turn P)
    hn hn1 hv1 hσ.contMDiff hσ.imQ_mul i.contMDiff i.imQ_mul i.ne i.inner_eq_fstCoord
    i.inner_eq_sndCoord rfl rfl
  obtain ⟨hσb, hPb, hBb⟩ := hσ.hasBoundedDerivs
  obtain ⟨m1, m2⟩ := isBigO_massFactor hC (l := l) radius_nonneg
  obtain ⟨f1, f2⟩ := isBigO_moveFactor hC (l := l) radius_nonneg
  obtain ⟨b1, b2, b3⟩ := isBigO_radius hC (l := l) radius_nonneg
  have t1 := isBigO_turnFactor hC (l := l) radius_nonneg
  obtain ⟨β, V, h1, h2, h3⟩ := exists_isBigO_variation_form (l := l) (v := fun i => v i.t i.y)
    (n := fun i => direction he u i.y) (S := fun i => σ i.t i.y) (b := fun i => B i.t i.y)
    (G := grad) (D := fun i => pathDirac he u P σ i.t i.y) (T := fun i => i.turn P)
    (W := fun i => pathDirac he u P σ i.t i.y * imQ (direction he u i.y) * star (σ i.t i.y))
    (A := fun i => star (pathGradient e (fun s z => ⟪i.field s z, σ s z⟫) i.t i.y))
    (C := fun i => star (pathGradient e
      (fun s z => ⟪i.field s z, σ s z * imQ (direction he u z)⟫) i.t i.y))
    (w := fun i => i.spinor P B) (N := fun i => i.size ^ 2)
    (L := fun i => i.rho ^ 2 * slope g (i.rho * i.size))
    (E := fun i => Real.exp (g (i.rho * i.size : ℝ)))
    (E' := fun i => Real.exp (-g (i.rho * i.size : ℝ)))
    (R := fun i => massFactor g (i.rho * i.size)) (F := fun i => moveFactor g (i.rho * i.size))
    (f := fun i => turnFactor g (i.rho * i.size)) (r := fun i => i.rho ^ 2) (p := fstCoord)
    (q := sndCoord) (s := size) (μ := fun i => i.decay δ) (k := jet)
    (fun i => hv1 _ _) (fun i => hn1 _) (fun i => hσ.imQ_mul _ _) (fun i => hσ.imQ_mul_spinor _ _)
    (fun i => rfl) hs (fun i => rfl) (fun i => rfl) (fun i => rfl) hE
    (fun i => by rw [moveFactor]; ring)
    (fun i => by
      rw [turnFactor]
      linear_combination
        i.rho ^ 2 * slope g (i.rho * i.size) * massFactor g (i.rho * i.size) * hE i)
    (fun i => rfl) (fun i => rfl)
    (fun i => by
      rw [spinor, ← hD i, size, inv_smul_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 i.ne))])
    (hσb.isBigO l t y).norm_left (hσ.isBigO_normalVector l t y) (hσ.isBigO_pathDirac l mem)
    (hσ.isBigO_pathDirac_sub l mem) (hσ.isBigO_norm_sq_sub l mem) (hBb.isBigO l t y)
    (isBigO_fst_sub l hn1 hn hv1 hσ hv) (isBigO_snd_sub l hn1 hn hv1 hσ hv) (isBigO_fstCoord l)
    (isBigO_sndCoord l hn1) m1
    (((b1.mul f2).const_mul_left 2).congr (fun i => by ring) fun i => one_mul _)
    (((t1.add (f1.const_mul_left 2)).mul b3).congr (fun i => by ring) fun i => mul_one _)
  obtain ⟨M, -, -, hM⟩ := exists_norm_modeVector_le (he := he) hn hv hPb hσb
  have h4 (i : ModePoint he u v Ω σ) := pathHessian_modeVariation_im (κ := κ) (B := B) (G := i.grad)
    (T := i.turn P) hg (hρ i) hn hn1 hv.contMDiff hv1 hσ.contMDiff hσ.imQ_mul
    hσ.contMDiff_form i.contMDiff i.imQ_mul hσ.contMDiff_spinor (hM _ i.contMDiff).1 hu hu0 i.ne
    i.inner_eq_fstCoord i.inner_eq_sndCoord rfl rfl rfl rfl (fun _ _ => i.spinor P B)
  obtain ⟨c, hc, hcσ⟩ := exists_hasBoundedDerivs_vacuumCurvature hn hn1 hv hv1
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv.contMDiff hv.exists_norm_le
  have x1 : (fun i : ModePoint he u v Ω σ => (1 / 2 * massFactor g (i.rho * ‖σ i.t i.y‖) *
      (i.fstCoord * ‖σ i.t i.y‖ ^ 2)) • (pathCurvature he u (vacuumForm he u v σ) i.t i.y -
        pathCurvature he u P i.t i.y)) =O[l] fun i => i.size * i.decay δ * i.jet := by
    have y1 := (((hc.comp he imQCLM.contDiff).isBigO l t y).congr_left
      (f₂ := fun i : ModePoint he u v Ω σ => pathCurvature he u (vacuumForm he u v σ) i.t i.y)
        fun i => (hcσ σ hσ.contMDiff hσ.imQ_mul _ _ i.ne).symm).sub
          ((hasBoundedDerivs_pathCurvature hn hPb).isBigO l t y)
    refine (((m1.const_mul_left (1 / 2)).mul ((isBigO_fstCoord l).mul
      ((isBigO_section l).norm_left.pow 2))).smul y1).congr_right fun i => ?_
    have := hs i
    rw [smul_eq_mul, decay]
    field_simp
  have x2 : (fun i : ModePoint he u v Ω σ => (1 / 2 * massFactor g (i.rho * ‖σ i.t i.y‖)) •
      ((lineForm he v i.t i.y - (1 / 2 : ℝ) • P i.t i.y) * i.spinor P B * star (σ i.t i.y) -
        ∑ k, unit k * i.spinor P B * imQ (direction he u i.y) * star (betaPart (v i.t i.y)
          (direction he u i.y) (pathDeriv e σ i.t i.y (unit k)))).im) =O[l]
      fun i => i.size * i.decay δ * i.jet := by
    have ow := isBigO_spinorValue hn hn1 hv1 hσ l
    have y1 := ((hσ.isBigO_lineForm l t y hv).mul ow).mul (isBigO_star (isBigO_section l))
    have y2 : (∑ k : Fin 4, fun i : ModePoint he u v Ω σ => unit k * i.spinor P B *
        imQ (direction he u i.y) * star (betaPart (v i.t i.y) (direction he u i.y)
          (pathDeriv e σ i.t i.y (unit k)))) =O[l] fun i => 1 * i.jet * i.size :=
      IsBigO.sum fun k _ => ((((isBigO_of_le l fun i => (by rw [norm_unit, norm_one] :
        ‖unit k‖ ≤ ‖(1 : ℝ)‖)).mul ow).mul (isBigO_direction l hn1)).mul (isBigO_star
          (isBigO_of_le' (c := K) (g := size) l fun i => (hK.norm_betaPart_le _ _ _).trans_eq (by
            rw [norm_unit, mul_one, size, norm_norm])))).congr_right fun i => by ring
    refine (((m1.const_mul_left (1 / 2)).smul (isBigO_im (y1.sub y2))).congr_left
      fun i => ?_).congr_right fun i => ?_
    · rw [Finset.sum_apply]
      rfl
    · rw [smul_eq_mul, decay]
      ring
  have h5 {f : ModePoint he u v Ω σ → ℍ[ℝ]} {a : ModePoint he u v Ω σ → ℝ} (h : f =O[l] a) :
      ∃ X : ModePoint he u v Ω σ → ℍ[ℝ], (∀ i, f i = X i) ∧ X =O[l] a := ⟨f, fun _ => rfl, h⟩
  obtain ⟨X, hX, oX⟩ := h5 (x1.add x2)
  have oρ : (fun i : ModePoint he u v Ω σ => i.rho * √(κ / 2)) =O[l] fun i => i.rho :=
    ((isBigO_refl _ l).const_mul_left (√(κ / 2))).congr_left fun i => mul_comm _ _
  have oN : (fun i : ModePoint he u v Ω σ => (‖σ i.t i.y‖ ^ 2)⁻¹) =O[l] fun i => (i.size ^ 2)⁻¹ :=
    isBigO_refl _ l
  refine ⟨fun i => i.rho * √(κ / 2) * ((‖σ i.t i.y‖ ^ 2)⁻¹ * β i), fun i => (i.rho * √(κ / 2)) •
    ((‖σ i.t i.y‖ ^ 2)⁻¹ • V i + X i), fun i => ?_, (oρ.mul (oN.mul h2)).congr_right fun i => ?_,
    (oρ.smul (((oN.smul h3).congr_right fun i => ?_).add oX)).congr_right fun i => smul_eq_mul _ _⟩
  · refine (h4 i).trans ((congrArg₂ (fun x z => (comode he u κ g i.rho σ (fun _ _ => i.spinor P B)
      i.t i.y).fst + (i.rho * √(κ / 2)) • ((‖σ i.t i.y‖ ^ 2)⁻¹ • x + z)) (h1 i) (hX i)).trans ?_)
    module
  · have := hs i
    field_simp
  · have := hs i
    rw [smul_eq_mul]
    field_simp

include hg hκ hn hn1 hv hv1 hσ hC in
/-- The Dirac equation, up to small terms. -/
private theorem isBigO_snd : (fun i : ModePoint he u v Ω σ => (pathHessian he u 1
      (vortexForm he u v g i.rho P σ) (vortexSpinor κ g i.rho σ B) (fun s z =>
        modeVariation he u v κ g i.rho P σ B s z (i.field s z)) i.t i.y).snd -
      (comode he u κ g i.rho σ (fun _ _ => i.spinor P B) i.t i.y).snd) =O[l]
    fun i => i.rho * (i.size * i.decay δ * i.jet) := by
  have hρ (i : ModePoint he u v Ω σ) : 0 < i.rho := zero_lt_one.trans_le i.one_le
  obtain ⟨hσb, hPb, hBb⟩ := hσ.hasBoundedDerivs
  obtain ⟨M, -, -, hM⟩ := exists_norm_modeVector_le (he := he) hn hv hPb hσb
  obtain ⟨m1, m2⟩ := isBigO_massFactor hC (l := l) radius_nonneg
  obtain ⟨f1, f2⟩ := isBigO_moveFactor hC (l := l) radius_nonneg
  obtain ⟨b1, b2, b3⟩ := isBigO_radius hC (l := l) radius_nonneg
  have t1 := isBigO_turnFactor hC (l := l) radius_nonneg
  have h1 := isBigO_variation_spinor (l := l) (n := fun i => direction he u i.y)
    (S := fun i => σ i.t i.y) (b := fun i => B i.t i.y) (d := fun i => pathDirac he u P B i.t i.y)
    (G := grad) (D := fun i => pathDirac he u P σ i.t i.y) (N := fun i => i.size ^ 2)
    (L := fun i => i.rho ^ 2 * slope g (i.rho * i.size))
    (E := fun i => Real.exp (g (i.rho * i.size : ℝ)))
    (E' := fun i => Real.exp (-g (i.rho * i.size : ℝ)))
    (R := fun i => massFactor g (i.rho * i.size)) (F := fun i => moveFactor g (i.rho * i.size))
    (f := fun i => turnFactor g (i.rho * i.size)) (r := fun i => i.rho ^ 2) (p := fstCoord)
    (q := sndCoord) (s := size) (μ := fun i => i.decay δ) (k := jet) (κ := fun _ => κ)
    (fun i => hn1 _) (fun i => rfl) (fun i => i.size_pos.ne') (fun i => rfl)
    (hσ.isBigO_pathDirac_sub l mem) (hBb.isBigO l t y) (isBigO_fstCoord l) (isBigO_sndCoord l hn1)
    (hσ.isBigO_pathDirac l mem) ((hasBoundedDerivs_pathDirac hn hPb hBb).isBigO l t y)
    (isBigO_fst_sub l hn1 hn hv1 hσ hv) (isBigO_snd_sub l hn1 hn hv1 hσ hv) t1 f1
    ((f1.mul b2).congr (fun i => by ring) fun i => mul_one _)
    ((t1.mul b2).congr (fun i => by ring) fun i => mul_one _)
    (((b1.mul m2).const_mul_left κ).congr (fun i => by ring) fun i => one_mul _)
    (((m1.mul b3).const_mul_left κ).congr (fun i => by ring) fun i => mul_one _)
  refine ((isBigO_refl (fun i : ModePoint he u v Ω σ => i.rho) l).smul h1).congr_left fun i => ?_
  have h2 := pathHessian_modeVariation_snd (κ := κ) (B := B) (G := i.grad) (T := i.turn P) hg hκ
    (hρ i) hn hn1 hv.contMDiff hv1 hσ.contMDiff hσ.imQ_mul hσ.contMDiff_spinor hσ.imQ_mul_spinor
    i.contMDiff i.imQ_mul i.ne ((contMDiff_modeVariation hg (hρ i) hn hn1 hv.contMDiff hv1
      hσ.contMDiff hσ.imQ_mul hσ.contMDiff_spinor i.contMDiff
        (hM _ i.contMDiff).1).mdifferentiableAt (by simp)) rfl i.inner_eq_fstCoord
    i.inner_eq_sndCoord rfl rfl rfl rfl rfl
  have h3 : (comode he u κ g i.rho σ (fun _ _ => i.spinor P B) i.t i.y).snd =
      i.rho • (moveFactor g (i.rho * ‖σ i.t i.y‖) • i.spinor P B) := by
    rw [comode, modeValue, WithLp.smul_snd, WithLp.toLp_snd, moveFactor]
  rw [h2, h3, ← smul_sub, spinor]
  simp only [size]
  congr 1
  abel

omit [CompactSpace Y] in
/-- Pairs with small components. -/
theorem isBigO_pair {ι : Type*} {l : Filter ι} {V : ι → SpinorPair} {a : ι → ℝ}
    (h1 : (fun i => (V i).fst) =O[l] a) (h2 : (fun i => (V i).snd) =O[l] a) : V =O[l] a := by
  refine (isBigO_of_le l fun i => ?_).trans (h1.norm_left.add h2.norm_left)
  rw [Real.norm_of_nonneg (by positivity), WithLp.prod_norm_eq_of_L2]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [norm_nonneg (V i).fst, norm_nonneg (V i).snd]

include hn hn1 hv hσ hC in
/-- The variation of a vortex. -/
private theorem isBigO_modeVariation : (fun i : ModePoint he u v Ω σ =>
    modeVariation he u v κ g i.rho P σ B i.t i.y (i.field i.t i.y)) =O[l]
      fun i => i.rho * (i.decay δ * i.jet) := by
  obtain ⟨hσb, hPb, hBb⟩ := hσ.hasBoundedDerivs
  obtain ⟨M, -, hM, -⟩ := exists_norm_modeVector_le (he := he) hn hv hPb hσb
  have m1 := (isBigO_massFactor hC (l := l) radius_nonneg).1
  have f1 := (isBigO_moveFactor hC (l := l) radius_nonneg).1
  have t1 := isBigO_turnFactor hC (l := l) radius_nonneg
  have oη := isBigO_field l
  have oρ := isBigO_refl (fun i : ModePoint he u v Ω σ => i.rho) l
  have oσ := hσb.isBigO l t y
  have oB := hBb.isBigO l t y
  have on := isBigO_direction l hn1
  refine isBigO_pair ?_ ?_
  · have h1 : (fun i : ModePoint he u v Ω σ =>
        modeVector he u v P σ i.t i.y (i.field i.t i.y)) =O[l] jet :=
      (isBigO_of_le' l fun i => hM _ _ _).trans oη
    refine ((((oρ.const_mul_left (√(κ / 2))).mul m1.neg_left).smul (isBigO_star h1)).congr_left
      fun i => ?_).congr_right fun i => by rw [smul_eq_mul, mul_assoc, decay]
    rw [modeVariation, WithLp.toLp_fst, size, mul_comm (√(κ / 2))]
  · have h1 := f1.smul oη
    have h2 := ((((t1.add (f1.const_mul_left 2)).const_mul_left (1 / 2)).mul
      (isBigO_inner oη oσ)).smul oB).congr_right (g₂ := fun i => i.decay δ • i.jet)
        fun i => by simp [decay]
    have h3 := (((t1.const_mul_left (1 / 2)).mul (isBigO_inner oη (oσ.mul on))).smul
      (oB.mul on)).congr_right (g₂ := fun i => i.decay δ • i.jet) fun i => by simp [decay]
    refine (oρ.smul ((h1.sub h2).add h3)).congr_left fun i => ?_
    rw [modeVariation, WithLp.toLp_snd, size]

include hg hn hn1 hv hv1 hσ hC in
/-- The gauge condition, up to small terms. -/
private theorem isBigO_re_fst : (fun i : ModePoint he u v Ω σ => (pathHessian he u 1
      (vortexForm he u v g i.rho P σ) (vortexSpinor κ g i.rho σ B) (fun s z =>
        modeVariation he u v κ g i.rho P σ B s z (i.field s z)) i.t i.y).fst.re) =O[l]
    fun i => i.rho * (i.decay δ * i.jet) := by
  have hρ (i : ModePoint he u v Ω σ) : 0 < i.rho := zero_lt_one.trans_le i.one_le
  obtain ⟨hσb, hPb, hBb⟩ := hσ.hasBoundedDerivs
  obtain ⟨M, hM0, -, hM⟩ := exists_norm_modeVector_le (he := he) hn hv hPb hσb
  obtain ⟨m1, m2⟩ := isBigO_massFactor hC (l := l) radius_nonneg
  obtain ⟨f1, f2⟩ := isBigO_moveFactor hC (l := l) radius_nonneg
  obtain ⟨b1, b2, b3⟩ := isBigO_radius hC (l := l) radius_nonneg
  have t1 := isBigO_turnFactor hC (l := l) radius_nonneg
  have oρ := isBigO_refl (fun i : ModePoint he u v Ω σ => i.rho) l
  have h1 := isBigO_variation_function (l := l) (n := fun i => direction he u i.y)
    (S := fun i => σ i.t i.y) (b := fun i => B i.t i.y) (G := grad)
    (D := fun i => pathDirac he u P σ i.t i.y) (N := fun i => i.size ^ 2)
    (E := fun i => Real.exp (g (i.rho * i.size : ℝ)))
    (E' := fun i => Real.exp (-g (i.rho * i.size : ℝ)))
    (R := fun i => massFactor g (i.rho * i.size)) (F := fun i => moveFactor g (i.rho * i.size))
    (f := fun i => turnFactor g (i.rho * i.size)) (r := fun i => i.rho ^ 2) (p := fstCoord)
    (q := sndCoord) (s := size) (μ := fun i => i.decay δ) (k := jet)
    (fun i => hn1 _) (fun i => rfl) (fun i => i.size_pos.ne') (fun i => rfl)
    (hσ.isBigO_pathDirac_sub l mem) (hBb.isBigO l t y) (isBigO_fstCoord l) (isBigO_sndCoord l hn1)
    (hσb.isBigO l t y).norm_left (hσ.isBigO_normalVector l t y) (hσ.isBigO_norm_sq_sub l mem)
    (((b1.mul f2).const_mul_left 2).congr (fun i => by ring) fun i => one_mul _)
    ((t1.mul b3).congr (fun i => by ring) fun i => mul_one _)
  have h2 (i : ModePoint he u v Ω σ) := pathHessian_modeVariation_re (κ := κ) (B := B) (G := i.grad)
    (T := i.turn P) hg (hρ i) hn hn1 hv.contMDiff hv1 hσ.contMDiff hσ.imQ_mul i.contMDiff i.imQ_mul
    hσ.contMDiff_spinor (hM _ i.contMDiff).1 i.ne i.inner_eq_fstCoord i.inner_eq_sndCoord rfl rfl
  have h3 (k : Fin 4) : (fun i : ModePoint he u v Ω σ => pathDeriv e
      (fun s z => modeVector he u v P σ s z (i.field s z)) i.t i.y (unit k)) =O[l] jet := by
    refine isBigO_of_le' l (c := M) fun i => ((hM _ i.contMDiff).2 _ _ k).trans
      (mul_le_mul_of_nonneg_left ?_ hM0)
    rw [jet, Real.norm_of_nonneg (by positivity)]
    exact add_le_add_right (Finset.single_le_sum
      (f := fun k => ‖pathDeriv e i.field i.t i.y (unit k)‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ k)) _
  have h4 : (∑ k : Fin 4, fun i : ModePoint he u v Ω σ => unit k * star (pathDeriv e
      (fun s z => modeVector he u v P σ s z (i.field s z)) i.t i.y (unit k))) =O[l] jet :=
    IsBigO.sum fun k _ => ((isBigO_of_le l fun i => (by rw [norm_unit, norm_one] :
      ‖unit k‖ ≤ ‖(1 : ℝ)‖)).mul (isBigO_star (h3 k))).congr_right fun i => one_mul _
  have h5 : HasBoundedDerivs e fun _ => sliceTerm u 0 he := hasBoundedDerivs_const he
    (contMDiff_sliceTerm_of_direction hn ⟨contMDiff_const, contMDiff_const⟩)
  have h6 : (fun i : ModePoint he u v Ω σ => sliceTerm u 0 he i.y
      (modeVariation he u v κ g i.rho P σ B i.t i.y (i.field i.t i.y))) =O[l]
        fun i => i.rho * (i.decay δ * i.jet) :=
    (isBigO_of_le l fun i => (ContinuousLinearMap.le_opNorm _ _).trans_eq (by
      rw [norm_mul, norm_norm, norm_norm])).trans (((h5.isBigO l t y).norm_left.mul
        (isBigO_modeVariation hn hn1 hv hσ hC l).norm_left).congr_right fun i => one_mul _)
  have h7 := isBigO_re ((isBigO_of_le l fun i => WithLp.norm_fst_le _ _).trans h6)
  have h8 := ((oρ.const_mul_left (√(κ / 2))).mul (m1.mul (isBigO_re h4)))
  refine ((((oρ.const_mul_left (√(κ / 2))).mul h1)).add (h7.sub h8)).congr_left fun i => ?_
  refine ((h2 i).trans ((congrArg (fun x => i.rho * √(κ / 2) * x + _) (variation_function
    (W := pathDirac he u P σ i.t i.y * imQ (direction he u i.y) * star (σ i.t i.y)) (hv1 _ _)
    (hn1 _) (hσ.imQ_mul _ _) (hσ.imQ_mul_spinor _ _) rfl rfl rfl)).trans ?_)).symm
  rw [Finset.sum_apply]
  simp only [size]
  ring

omit [CompactSpace Y] in
include hn1 hσ hC in
/-- The modes of the second type are small. -/
private theorem isBigO_comode {w : ModePoint he u v Ω σ → ℝ → Y → ℍ[ℝ]}
    {a : ModePoint he u v Ω σ → ℝ} (hw : (fun i => w i i.t i.y) =O[l] a) :
    (fun i : ModePoint he u v Ω σ => comode he u κ g i.rho σ (w i) i.t i.y) =O[l]
      fun i => i.rho * (i.decay δ * a i) := by
  have m1 := (isBigO_massFactor hC (l := l) radius_nonneg).1
  have f1 := (isBigO_moveFactor hC (l := l) radius_nonneg).1
  have oρ := isBigO_refl (fun i : ModePoint he u v Ω σ => i.rho) l
  have h1 : (∑ k : Fin 4, fun i : ModePoint he u v Ω σ => unit k * w i i.t i.y *
      imQ (direction he u i.y) * star (pathDeriv e σ i.t i.y (unit k))) =O[l] a :=
    IsBigO.sum fun k _ => ((((isBigO_of_le l fun i => (by rw [norm_unit, norm_one] :
      ‖unit k‖ ≤ ‖(1 : ℝ)‖)).mul hw).mul (isBigO_direction l hn1)).mul (isBigO_star
        ((hσ.hasBoundedDerivs.1.pathDeriv he k).isBigO l t y))).congr_right fun i => by ring
  refine isBigO_pair ?_ ?_
  · refine ((((oρ.const_mul_left (√(κ / 2))).mul (m1.const_mul_left (1 / 2))).smul
      (isBigO_im h1)).congr_left fun i => ?_).congr_right fun i => by
        rw [smul_eq_mul, mul_assoc, decay]
    rw [Finset.sum_apply, comode, modeValue, WithLp.smul_fst, WithLp.toLp_fst, massFactor, size]
    module
  · refine (oρ.smul (f1.smul hw)).congr_left fun i => ?_
    rw [comode, modeValue, WithLp.smul_snd, WithLp.toLp_snd, moveFactor, size]

include hn hn1 hv hv1 hσ in
/-- The spinor of the mode of the second type and the linearised equation of the curve. -/
private theorem isBigO_spinor_sub : (fun i : ModePoint he u v Ω σ => i.spinor P B -
    curveOperator he u P B σ i.field i.t i.y) =O[l] fun i => i.size * i.jet := by
  refine ((((isBigO_inner (isBigO_field l) ((isBigO_section l).mul (isBigO_direction l hn1))).smul
    (isBigO_star (hσ.isBigO_lineForm l t y hv))).mul (hσ.hasBoundedDerivs.2.2.isBigO l t
      y)).neg_left.congr_left fun i => ?_).congr_right fun i => ?_
  · rw [inner_eq_sndCoord, spinor, curveOperator, star_normalVector_eq (G := i.grad)
      (T := i.turn P) hn hn1 hv.contMDiff hv1 hσ.contMDiff hσ.imQ_mul (i.imQ_mul _ _) i.ne
      i.inner_eq_fstCoord i.inner_eq_sndCoord rfl rfl, sub_mul]
    abel
  · rw [smul_eq_mul]
    ring

include hu hu0 hg hκ hn hn1 hv hv1 hσ hC in
/-- **The linearised equation on the variation of a vortex**, up to small terms. -/
theorem exists_isBigO_pathHessian : ∃ (α β : ModePoint he u v Ω σ → ℝ)
    (V : ModePoint he u v Ω σ → SpinorPair),
    (∀ i : ModePoint he u v Ω σ, pathHessian he u 1 (vortexForm he u v g i.rho P σ)
        (vortexSpinor κ g i.rho σ B) (fun s z => modeVariation he u v κ g i.rho P σ B s z
          (i.field s z)) i.t i.y =
      comode he u κ g i.rho σ (curveOperator he u P B σ i.field) i.t i.y +
        WithLp.toLp 2 (α i + β i • imQ (v i.t i.y), 0) + V i) ∧
    α =O[l] (fun i => i.rho * (i.decay δ * i.jet)) ∧
    β =O[l] (fun i => i.rho * (i.decay δ * i.jet)) ∧
    V =O[l] fun i => i.rho * (i.size * i.decay δ * i.jet) := by
  obtain ⟨β, V, h1, oβ, oV⟩ := exists_isBigO_im hu hu0 hg hn hn1 hv hv1 hσ hC l
  have h2 := isBigO_snd hg hκ hn hn1 hv hv1 hσ hC l
  have h3 := isBigO_re_fst (κ := κ) hg hn hn1 hv hv1 hσ hC l
  have h4 := (isBigO_comode (κ := κ) hn1 hσ hC l (w := fun i s z => i.spinor P B -
    curveOperator he u P B σ i.field s z) (isBigO_spinor_sub hn hn1 hv hv1 hσ l)).congr_right
      (g₂ := fun i => i.rho * (i.size * i.decay δ * i.jet)) fun i => by ring
  refine ⟨_, β, fun i => WithLp.toLp 2 (V i, (pathHessian he u 1 (vortexForm he u v g i.rho P σ)
      (vortexSpinor κ g i.rho σ B) (fun s z => modeVariation he u v κ g i.rho P σ B s z
        (i.field s z)) i.t i.y).snd -
      (comode he u κ g i.rho σ (fun _ _ => i.spinor P B) i.t i.y).snd) +
    comode he u κ g i.rho σ (fun s z => i.spinor P B - curveOperator he u P B σ i.field s z)
      i.t i.y, fun i => ?_, h3, oβ, IsBigO.add (isBigO_pair oV h2) h4⟩
  beta_reduce
  rw [comode_sub (w := fun _ _ => i.spinor P B)]
  refine pair_ext ?_ ?_
  · refine (Quaternion.re_add_im _).symm.trans ?_
    rw [h1 i]
    simp only [WithLp.add_fst, WithLp.sub_fst, WithLp.toLp_fst]
    abel
  · simp only [WithLp.add_snd, WithLp.sub_snd, WithLp.toLp_snd]
    abel

end SeibergWitten.VortexSurface.ModePoint
