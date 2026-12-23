/-
Kauffman brackets of flat annuli on the upper sheet of the standard surface, alone and with a
clasp round some of them.
-/
import Canon.Lemmas.Skein.Bracket.Clasp
import Canon.Lemmas.Diagram.ClaspCircles
import Canon.Lemmas.QuantumRep.InfiniteImage.SheetAnnuli
import Canon.Lemmas.Skein.Stack

/-!
# Brackets of annuli on the upper sheet

The lifts to the upper sheet of the standard surface of genus `g` of pairwise disjoint annuli of
the plane are graphs over plane annuli, so the framed link of `ℝ³` which they sweep out is a
trivial link with the framing of the plane.  Together with a *clasp* — a band in the plane
`y = 0`, off the surface, which runs once round the part of the surface over a segment of the
`x`-axis — they form a framed link whose Kauffman bracket is computed by
`Skein.FramedLink.bracket_eq_of_clasp`.

## Main definitions and results

* `Surface.StandardModel.bracket_eq_of_sheetBand`: the bracket of `n` lifted annuli is
  `(-A ^ 2 - A ^ (-2)) ^ n`.
* `Surface.StandardModel.IsSheetClasp`: a clasp of the standard surface over a segment of the
  `x`-axis.
* `Surface.StandardModel.bracket_eq_of_sheetBand_of_isSheetClasp`: lifted annuli whose cores
  cross the clasp in `k ≤ 3` strands.
* `Surface.StandardModel.bracket_eq_of_annuliInRegion_of_isSheetClasp`: round annuli centred on
  the `x`-axis; the strands are the ends of the diameters of their cores inside the clasp.
-/

open scoped Manifold ContDiff

open Set Real Skein Skein.KauffmanSphere Skein.PlanarAnnuli Skein.CircleBand
  Diagram.ClaspPosition

noncomputable section

namespace Surface.StandardModel

variable {R : Type*} [CommRing R] {g n : ℕ}

/-! ### Lifted bands as graphs -/

/-- A family of bands of the complex plane is a family of bands of the Euclidean plane. -/
theorem isBandFamily_repr {b : Fin n → ℝ × ℝ → ℂ} (hb : IsBandFamily 𝓘(ℝ, ℂ) b) :
    IsBandFamily 𝓘(ℝ, E2) fun i p => Complex.orthonormalBasisOneI.repr (b i p) := by
  set e : ℂ ≃L[ℝ] E2 := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv with he
  exact hb.comp_of_injOn (f := e) e.contDiff.contMDiff e.injective.injOn
    (fun x _ => by
      rw [mfderiv_eq_fderiv, e.fderiv]
      exact e.injective)
    fun _ _ => BoundarylessManifold.isInteriorPoint

/-- The lift of a band of the plane to the upper sheet is the graph of the height
`√(profile g)` over the band. -/
theorem sheetBand_eq_heightBand (g : ℕ) (b : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    sheetBand g b p = heightBand (fun p => Complex.orthonormalBasisOneI.repr (b p))
      (fun p => √(profile g (b p).re (b p).im)) p := by
  ext l
  fin_cases l
  · rfl
  · rfl
  · show 1 * √(profile g (b p).re (b p).im) = _
    rw [one_mul]
    rfl

/-- The height of the upper sheet over a band of the region of the sheets is smooth. -/
theorem contDiff_sqrt_profile {b : ℝ × ℝ → ℂ} (hb : ContDiff ℝ ∞ b)
    (hΩ : ∀ p, b p ∈ sheetRegion g) :
    ContDiff ℝ ∞ fun p => √(profile g (b p).re (b p).im) :=
  ((contDiff_profile_complex g).comp hb).sqrt fun p => (mem_sheetRegion.1 (hΩ p)).ne'

/-- **The bracket of annuli on the upper sheet.**  A framed link of `ℝ³` swept out by the lifts
to the upper sheet of `n` pairwise disjoint annuli of the region of the sheets has the Kauffman
bracket `(-A ^ 2 - A ^ (-2)) ^ n`. -/
theorem bracket_eq_of_sheetBand (A : Rˣ) {b : Fin n → ℝ × ℝ → ℂ}
    (hb : IsBandFamily 𝓘(ℝ, ℂ) b) (hΩ : ∀ i p, b i p ∈ sheetRegion g)
    {K : FramedLink 𝓘(ℝ, E3) E3} (hK : (K : Set E3) = sheet g 1 '' bandSet b) :
    K.bracket A = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ n := by
  have hsm : ∀ i, ContDiff ℝ ∞ (b i) := fun i => contMDiff_iff_contDiff.1 (hb.1 i)
  refine FramedLink.bracket_eq_of_heightBand A (isBandFamily_repr hb)
    (fun i => contDiff_sqrt_profile (hsm i) (hΩ i)) (fun i s t => by simp only [hb.2.1 i s t]) ?_
  rw [hK, ← bandSet_sheetBand]
  exact congrArg bandSet (funext fun i => funext fun p => sheetBand_eq_heightBand g (b i) p)

/-! ### Clasps -/

/-- The band `B` of `ℝ³` is a clasp of the standard surface of genus `g` over the segment
`[x₁, x₂]` of the `x`-axis: it does not meet the surface; it lies in the plane `y = 0`; its core
is the curve `θ ↦ (ξ (ρ cos θ), 0, μ (ρ cos θ) ρ sin θ)`, the image of a round circle under a
map `(X, w) ↦ (ξ X, μ X * w)` with `ξ' > 0` and `μ > 0`, which runs from `ξ (-ρ) = x₁` to
`ξ ρ = x₂`; and the part of the surface in the plane `y = 0` over the open segment lies inside
this curve. -/
structure IsSheetClasp (g : ℕ) (B : ℝ × ℝ → E3) (x₁ x₂ : ℝ) : Prop where
  /-- The clasp is an embedded annulus. -/
  isBandFamily : IsBandFamily 𝓘(ℝ, E3) fun _ : Fin 1 => B
  /-- The clasp does not meet the surface. -/
  disjoint : Disjoint (Surface.standard g : Set E3) (bandSet fun _ : Fin 1 => B)
  /-- The clasp lies in the plane `y = 0`. -/
  apply_one : ∀ p, B p 1 = 0
  /-- The core of the clasp is a round circle in suitable coordinates of the plane, and the
  surface lies inside it. -/
  exists_chart : ∃ (ξ μ : ℝ → ℝ) (I : Set ℝ) (ρ : ℝ), 0 < ρ ∧ IsOpen I ∧ Icc (-ρ) ρ ⊆ I ∧
    ContDiffOn ℝ ∞ ξ I ∧ ContDiffOn ℝ ∞ μ I ∧ (∀ X ∈ Icc (-ρ) ρ, 0 < deriv ξ X) ∧
    (∀ X ∈ Icc (-ρ) ρ, 0 < μ X) ∧ ξ (-ρ) = x₁ ∧ ξ ρ = x₂ ∧
    (∀ s, B (s, 0) =
      !₂[ξ (ρ * cos (2 * π * s)), 0, μ (ρ * cos (2 * π * s)) * (ρ * sin (2 * π * s))]) ∧
    ∀ X ∈ Ioo (-ρ) ρ, profile g (ξ X) 0 < μ X ^ 2 * (ρ ^ 2 - X ^ 2)

/-- **The bracket of annuli on the upper sheet with a clasp.**  Let a framed link of `ℝ³` be
swept out by the lifts to the upper sheet of `n` pairwise disjoint annuli of the region of the
sheets and by a clasp of the surface over the segment `[x₁, x₂]`.  If the cores of the annuli
are in strand position with `k ≤ 3` strands in a box `[x₁, x₂] × [-η, η]`, the Kauffman bracket
of the link is `(-A ^ 2 - A ^ (-2)) ^ (n + 1 - k) * (-A ^ 4 - A ^ (-4)) ^ k`. -/
theorem bracket_eq_of_sheetBand_of_isSheetClasp (A : Rˣ) {k : ℕ} {b : Fin n → ℝ × ℝ → ℂ}
    (hb : IsBandFamily 𝓘(ℝ, ℂ) b) (hΩ : ∀ i p, b i p ∈ sheetRegion g) {B : ℝ × ℝ → E3}
    {x₁ x₂ : ℝ} (hB : IsSheetClasp g B x₁ x₂) {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    {st : Fin k → Fin n} {f : Fin k → ℝ → ℝ} {ε : Fin k → ℝ}
    (hst : IsStrandPosition (fun i s => (b i (s, 0)).re) (fun i s => (b i (s, 0)).im) x₁ x₂ 0 η
      k st f M ε) (hk : k ≤ 3) {K : FramedLink 𝓘(ℝ, E3) E3}
    (hK : (K : Set E3) = sheet g 1 '' bandSet b ∪ bandSet fun _ : Fin 1 => B) :
    K.bracket A = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (n + 1 - k) *
      (-(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4) ^ k := by
  obtain ⟨ξ, μ, I, ρ, hρ, hI, hIρ, hξ, hμ, hξ', hμ0, hx₁, hx₂, hcore, hin⟩ := hB.exists_chart
  have hsm : ∀ i, ContDiff ℝ ∞ (b i) := fun i => contMDiff_iff_contDiff.1 (hb.1 i)
  have hdisj : Disjoint (bandSet fun i => sheetBand g (b i)) (bandSet fun _ : Fin 1 => B) := by
    rw [bandSet_sheetBand]
    refine hB.disjoint.mono_left (image_sheet_subset_standard ?_)
    rintro w ⟨i, s, t, -, rfl⟩
    exact (mem_sheetRegion.1 (hΩ i (s, t))).le
  have hfam := (isBandFamily_sheetBand hb hΩ).append hB.isBandFamily hdisj
  have hl : Fin.last n = Fin.natAdd n (0 : Fin 1) := rfl
  subst hx₁ hx₂
  refine FramedLink.bracket_eq_of_clasp A hfam ?_ (isBandFamily_repr hb)
    (fun i => contDiff_sqrt_profile (hsm i) (hΩ i)) (fun i s t => by simp only [hb.2.1 i s t])
    ?_ hρ hI hIρ hξ hμ hξ' hμ0 ?_ ?_ ?_ hη hM hst hk
  · rw [hK, bandSet_append, bandSet_sheetBand]
  · intro i p
    rw [show Fin.castSucc i = Fin.castAdd 1 i from rfl, Fin.append_left]
    exact sheetBand_eq_heightBand g (b i) p
  · intro p
    rw [hl, Fin.append_right]
    exact hB.apply_one p
  · intro s
    rw [hl, Fin.append_right]
    exact hcore s
  · intro i s hy X hX hx
    have hy' : (b i (s, 0)).im = 0 := hy
    have hx' : (b i (s, 0)).re = ξ X := hx
    show |√(profile g (b i (s, 0)).re (b i (s, 0)).im)| < μ X * √(ρ ^ 2 - X ^ 2)
    rw [hx', hy', abs_of_nonneg (Real.sqrt_nonneg _)]
    have hpos : 0 < ρ ^ 2 - X ^ 2 := by nlinarith [hX.1, hX.2]
    have hμX := hμ0 X (Ioo_subset_Icc_self hX)
    rw [Real.sqrt_lt' (mul_pos hμX (Real.sqrt_pos.2 hpos)), mul_pow, Real.sq_sqrt hpos.le]
    exact hin X hX

/-! ### Round annuli -/

/-- **The bracket of round annuli on the upper sheet with a clasp.**  Let a framed link of `ℝ³`
be swept out by the lifts to the upper sheet of `n` round annuli of the region of the sheets,
with centres `a i` on the `x`-axis and radii `ρ₁ i < ρ₂ i`, and by a clasp of the surface over
the segment `[x₁, x₂]`.  Let `R i = (ρ₁ i + ρ₂ i) / 2 ≥ 2 η` be the radii of the cores, and let
`k ≤ 3` ends `a (st j) + σ j * R (st j)` of the diameters of the cores, on different cores and
listed from left to right with gaps of more than `η`, lie in `[x₁ + η, x₂ - η]`, while all other
ends are not within `η` of `[x₁, x₂]`.  Then the Kauffman bracket of the link is
`(-A ^ 2 - A ^ (-2)) ^ (n + 1 - k) * (-A ^ 4 - A ^ (-4)) ^ k`. -/
theorem bracket_eq_of_annuliInRegion_of_isSheetClasp (A : Rˣ) {k : ℕ} {a ρ₁ ρ₂ : Fin n → ℝ}
    (h : AnnuliInRegion g (fun i => (a i : ℂ)) ρ₁ ρ₂) {B : ℝ × ℝ → E3} {x₁ x₂ : ℝ}
    (hB : IsSheetClasp g B x₁ x₂) {η : ℝ} {st : Fin k → Fin n} {σ : Fin k → ℝ} (hη : 0 < η)
    (hR : ∀ i, 2 * η ≤ (ρ₁ i + ρ₂ i) / 2) (hst : Function.Injective st)
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (hin : ∀ j, x₁ + η ≤ a (st j) + σ j * ((ρ₁ (st j) + ρ₂ (st j)) / 2) ∧
      a (st j) + σ j * ((ρ₁ (st j) + ρ₂ (st j)) / 2) + η ≤ x₂)
    (hout : ∀ i s, s = 1 ∨ s = -1 → x₁ - η < a i + s * ((ρ₁ i + ρ₂ i) / 2) →
      a i + s * ((ρ₁ i + ρ₂ i) / 2) < x₂ + η → ∃ j, st j = i ∧ σ j = s)
    (hord : ∀ j j', j < j' → a (st j) + σ j * ((ρ₁ (st j) + ρ₂ (st j)) / 2) + η <
      a (st j') + σ j' * ((ρ₁ (st j') + ρ₂ (st j')) / 2))
    (hk : k ≤ 3) {K : FramedLink 𝓘(ℝ, E3) E3}
    (hK : (K : Set E3) = sheet g 1 '' {w | ∃ i, ρ₁ i ≤ ‖w - (a i : ℂ)‖ ∧
      ‖w - (a i : ℂ)‖ ≤ ρ₂ i} ∪ bandSet fun _ : Fin 1 => B) :
    K.bracket A = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (n + 1 - k) *
      (-(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4) ^ k := by
  have hpos := isStrandPosition_circles (a := a) (R := fun i => (ρ₁ i + ρ₂ i) / 2) (y₀ := 0)
    hη hR hst hσ hin hout hord
  have hcore : ∀ i s, clampBand (PlanarAnnuli.annulusBand (a i : ℂ) (ρ₁ i) (ρ₂ i)) (s, 0) =
      (a i : ℂ) + (((ρ₁ i + ρ₂ i) / 2 : ℝ) : ℂ) * curve s := by
    intro i s
    rw [clampBand_apply_of_abs_le _ _ (by simp), PlanarAnnuli.annulusBand, radius, zero_mul,
      add_zero]
  have hre : ∀ i s, (clampBand (PlanarAnnuli.annulusBand (a i : ℂ) (ρ₁ i) (ρ₂ i)) (s, 0)).re =
      a i + (ρ₁ i + ρ₂ i) / 2 * cos (2 * π * s) := by
    intro i s
    rw [hcore, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, re_curve]
  have him : ∀ i s, (clampBand (PlanarAnnuli.annulusBand (a i : ℂ) (ρ₁ i) (ρ₂ i)) (s, 0)).im =
      0 + (ρ₁ i + ρ₂ i) / 2 * sin (2 * π * s) := by
    intro i s
    rw [hcore, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, im_curve]
  have hpos' : IsStrandPosition
      (fun i s => (clampBand (PlanarAnnuli.annulusBand (a i : ℂ) (ρ₁ i) (ρ₂ i)) (s, 0)).re)
      (fun i s => (clampBand (PlanarAnnuli.annulusBand (a i : ℂ) (ρ₁ i) (ρ₂ i)) (s, 0)).im)
      x₁ x₂ 0 η k st
      (fun j y => a (st j) + σ j * √(((ρ₁ (st j) + ρ₂ (st j)) / 2) ^ 2 - (y - 0) ^ 2)) 1 σ := by
    rw [funext fun i => funext fun s => hre i s, funext fun i => funext fun s => him i s]
    exact hpos
  exact bracket_eq_of_sheetBand_of_isSheetClasp A h.isBandFamily_clampBand h.clampBand_mem hB
    hη zero_le_one hpos' hk (by rw [hK, h.bandSet_clampBand])

end Surface.StandardModel
