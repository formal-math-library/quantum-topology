/-
The static Seiberg-Witten equations near a line of zeros on a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldGluing
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatEquations
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatInverse
import Canon.Lemmas.SeibergWitten.ZeroLine.FlatLine

/-!
# The static equations in flat coordinates

Near a line of zeros of the perturbation a connection and a spinor on a three-manifold are a pair of
functions of the flat coordinates. For pairs that do not change in time the Seiberg-Witten equations
are those of `ZeroLine.StaticField`.

## Main results

* `SeibergWitten.ZeroLine.contDiffAt_pairIsometry_symm`: the pair of smooth fields is smooth.
* `SeibergWitten.ZeroLine.flatPair_neg_left`: the half turn about the line.
* `SeibergWitten.ZeroLine.IsFlatLine.smul`: multiples of the perturbation.
* `SeibergWitten.ZeroLine.IsFlatLine.pathError_eq`: the equations.
-/

open Complex Filter Function Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.ZeroLine

/-- The half turn in terms of pairs. -/
theorem flatPair_neg_left {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} (h : IsFlatFrame v n 1 (imQ m) w)
    {x y : EuclideanSpace ℂ (Fin 2)} {a q : ℍ[ℝ]}
    (hx : WithLp.toLp 2 (-(1 / 2 : ℝ) • star a, q) = flatPair v n 1 (imQ m) w x y) :
    WithLp.toLp 2 (-(1 / 2 : ℝ) • star (-(imQ v * a * imQ v)), imQ v * q * imQ n) =
      flatPair v n 1 (imQ m) w (-x) y := by
  obtain ⟨-, -, -, h4, h5, h6, h7, h8⟩ := h.rules
  have h1 : -(1 / 2 : ℝ) • star a = lineValue v (y 0) - imQ m * lineValue v (x 0) := by
    simpa [flatPair] using congrArg (fun p : SpinorPair => p.fst) hx
  have h2 : q = w * lineValue n (x 1) - imQ m * (w * lineValue n (y 1)) := by
    simpa [flatPair] using congrArg (fun p : SpinorPair => p.snd) hx
  rw [star_one, mul_one] at h4
  have h9 (a : ℂ) : lineValue n a * imQ n = imQ n * lineValue n a := lineValue_mul_imQ
  have h10 (a : ℂ) : lineValue v a * imQ v = imQ v * lineValue v a := lineValue_mul_imQ
  have h14 (q : ℍ[ℝ]) : imQ v * (imQ v * q) = -q := by
    rw [← mul_assoc, imQ_mul_self_of_dotProduct_self h.direction, neg_one_mul]
  have h15 (q : ℍ[ℝ]) : imQ n * (imQ n * q) = -q := by
    rw [← mul_assoc, imQ_mul_self_of_dotProduct_self h.spinorDirection, neg_one_mul]
  refine pair_ext ?_ ?_
  · change -(1 / 2 : ℝ) • star (-(imQ v * a * imQ v)) =
      star 1 * (lineValue v (y 0) - imQ m * star 1 * lineValue v (-x 0))
    have h13 : -(1 / 2 : ℝ) • star (-(imQ v * a * imQ v)) =
        -(imQ v * (-(1 / 2 : ℝ) • star a) * imQ v) := by
      rw [star_neg, star_mul, star_mul, h8]
      simp [mul_assoc]
    rw [h13, h1, lineValue_neg]
    simp only [star_one, one_mul, mul_one, mul_sub, sub_mul, mul_assoc, h10, h4, h14, mul_neg,
      neg_mul]
    abel
  · change imQ v * q * imQ n =
      w * lineValue n (-x 1) - imQ m * star 1 * (w * lineValue n (y 1))
    rw [h2, lineValue_neg]
    simp only [star_one, mul_one, mul_sub, sub_mul, mul_assoc, h9, h4, h5, h15, mul_neg, neg_mul]
    abel

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)}
  {f : ℝ × ℂ → Y} {μ : ℂ} {c : ℝ → ℝ} {F : Y → Fin 3 → ℝ}

theorem acrossField_mul (s : ℝ) (p : ℝ × ℂ) :
    acrossField (fun t => s * c t) (s * μ) p = s * acrossField c μ p := by
  simp [acrossField]
  ring

/-- The pair of a connection and a spinor which are smooth. -/
theorem contDiffAt_pairIsometry_symm (hf : IsFlatRegion e v m D f)
    (hw : IsFlatFrame v n 1 (imQ m) w) {p : ℝ × ℂ} (hp : p ∈ D) {A φ : Y → ℍ[ℝ]}
    (hA : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A (f p)) (hφ : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ (f p)) :
    ContDiffAt ℝ ∞ (fun q => hw.pairIsometry.symm
      (WithLp.toLp 2 (-(1 / 2 : ℝ) • star (A (f q)), φ (f q)))) p := by
  have h1 : ContDiffAt ℝ ∞ (fun q => A (f q)) p := (hA.comp p (hf.contMDiffAt hp)).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun q => φ (f q)) p := (hφ.comp p (hf.contMDiffAt hp)).contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun q => -(1 / 2 : ℝ) • star (A (f q))) p :=
    ((contMDiff_star_quaternion contMDiff_id).contDiff.contDiffAt.comp p h1).const_smul _
  exact hw.pairIsometry.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp p
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.contDiffAt.comp p
      (h3.prodMk h2))

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- Multiples of the perturbation. -/
theorem IsFlatLine.smul (hF : IsFlatLine he u v m n w D f μ c F) {s : ℝ} (hs : s ≠ 0) :
    IsFlatLine he u v m n w D f (s * μ) (fun t => s * c t) fun y => s • F y where
  isFlatRegion := hF.isFlatRegion
  injOn := hF.injOn
  isFlatFrame := hF.isFlatFrame
  direction_eq := hF.direction_eq
  rate_ne_zero := mul_ne_zero (ofReal_ne_zero.2 hs) hF.rate_ne_zero
  contDiff := contDiff_const.mul hF.contDiff
  field_apply p hp := by
    have h1 : 2 * I * acrossField (fun t => s * c t) (s * μ) p =
        s * (2 * I * acrossField c μ p) := by
      rw [acrossField_mul]
      ring
    rw [hF.field_apply p hp, h1, re_ofReal_mul, im_ofReal_mul]
    module

variable [T2Space Y] [CompactSpace Y]

/-- **The static Seiberg-Witten equations** near a line of zeros of the perturbation. -/
theorem IsFlatLine.pathError_eq (hF : IsFlatLine he u v m n w D f μ c F)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {S : Set (ℝ × ℂ)} (hS : IsOpen S) (hSD : S ⊆ D) {A φ : Y → ℍ[ℝ]}
    (hA : ∀ q ∈ S, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A (f q) ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ (f q))
    {U : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))}
    (hU : ∀ q ∈ S, WithLp.toLp 2 (-(1 / 2 : ℝ) • star (A (f q)), φ (f q)) =
      flatPair v n 1 (imQ m) w (U q).fst (U q).snd) {p : ℝ × ℂ} (hp : p ∈ S) :
    pathError he u (fun _ => F) (fun _ => A) (fun _ => φ) 0 (f p) = flatCopair v n 1 (imQ m) w
      (staticValue (1 / 2) c (acrossField c μ) U p).snd
      (staticValue (1 / 2) c (acrossField c μ) U p).fst := by
  have hf := hF.isFlatRegion
  have hw := hF.isFlatFrame
  have hO := hf.isOpen_image he hS hSD
  have hfp := mem_image_of_mem f hp
  -- fields that are smooth on the whole manifold
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    hO.isClosed_compl (isClosed_singleton (x := f p))
    (disjoint_singleton_right.2 (notMem_compl_iff.2 hfp))
  rw [nhdsSet_singleton] at hχ1
  have hsm {B : Y → ℍ[ℝ]} (hB : ∀ q ∈ S, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ B (f q)) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => χ y • B y := by
    intro y
    by_cases hy : y ∈ f '' S
    · obtain ⟨q, hq, rfl⟩ := hy
      exact (χ.contMDiff _).smul (hB q hq)
    · refine contMDiffAt_const (c := (0 : ℍ[ℝ])) |>.congr_of_eventuallyEq ?_
      filter_upwards [(eventually_nhdsSet_iff_forall.1 hχ0) y hy] with z hz
      rw [hz, zero_smul]
  have hA1 := hsm fun q hq => (hA q hq).1
  have hφ1 := hsm fun q hq => (hA q hq).2
  have h1 (B : Y → ℍ[ℝ]) : ∀ᶠ q : ℝ × Y in 𝓝 (0, f p), B q.2 = χ q.2 • B q.2 := by
    filter_upwards [continuous_snd.continuousAt.eventually hχ1] with q hq
    rw [hq, one_smul]
  rw [pathError_congr (A' := fun _ y => χ y • A y) (φ' := fun _ y => χ y • φ y) (h1 A) (h1 φ)]
  -- their pairs
  let U' (q : ℝ × ℂ) := hw.pairIsometry.symm
    (WithLp.toLp 2 (-(1 / 2 : ℝ) • star (χ (f q) • A (f q)), χ (f q) • φ (f q)))
  have hU' (q : ℝ × ℂ) : WithLp.toLp 2 (-(1 / 2 : ℝ) • star (χ (f q) • A (f q)),
      χ (f q) • φ (f q)) = flatPair v n 1 (imQ m) w (U' q).fst (U' q).snd :=
    (hw.pairIsometry.apply_symm_apply _).symm
  have hUU : U' =ᶠ[𝓝 p] U := by
    filter_upwards [hS.mem_nhds hp,
      (hf.contMDiffAt (hSD hp)).continuousAt.eventually hχ1] with q hq hq1
    refine hw.pairIsometry.symm_apply_eq.2 (Eq.trans ?_ (hU q hq))
    simp only [hq1, one_smul]
  have hd : DifferentiableAt ℝ U' p :=
    (contDiffAt_pairIsometry_symm hf hw (hSD hp) (hA1 _) (hφ1 _)).differentiableAt (by simp)
  clear_value U'
  have hd' : HasFDerivAt (fun q : ℂ × ℂ => U' (q.1.im, q.2)) ((fderiv ℝ U' p).comp
      ((imCLM.comp (.fst ℝ ℂ ℂ)).prod (.snd ℝ ℂ ℂ))) ((⟨0, p.1⟩ : ℂ), p.2) :=
    HasFDerivAt.comp (f := fun q : ℂ × ℂ => (q.1.im, q.2)) ((⟨0, p.1⟩ : ℂ), p.2) hd.hasFDerivAt
      ((imCLM.hasFDerivAt.comp _ hasFDerivAt_fst).prodMk hasFDerivAt_snd)
  refine (hf.pathError_eq_flatCopair hu hu0 (fun q hq => hF.direction_eq q hq) hw
    (r := fun _ => F) (A := fun _ y => χ y • A y) (φ := fun _ y => χ y • φ y)
    (hA1.comp contMDiff_snd) (hφ1.comp contMDiff_snd) (b := ⟨0, p.1⟩) (z := p.2) (hSD hp)
    (x := fun b z => (U' (b.im, z)).fst) (y := fun b z => (U' (b.im, z)).snd) ?_ ?_
    (fun b z => hU' (b.im, z)) (hF.field_apply p (hSD hp)) rfl rfl).trans ?_
  · exact ((WithLp.fstL 2 ℝ _ _).hasFDerivAt.comp _ hd').differentiableAt
  · exact ((WithLp.sndL 2 ℝ _ _).hasFDerivAt.comp _ hd').differentiableAt
  obtain ⟨h20, h21, h22⟩ := staticBasis_apply
  have h3 : HasFDerivAt (fun z => U' (p.1, z)) _ p.2 :=
    HasFDerivAt.comp (f := fun z => (p.1, z)) p.2 hd.hasFDerivAt (hasFDerivAt_prodMk_right p.1 p.2)
  have h4 (L : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℝ] ℂ) (v : ℂ) :
      fderiv ℝ (fun z => L (U' (p.1, z))) p.2 v = L (fderiv ℝ U' p (0, v)) :=
    congrArg (· v) (L.hasFDerivAt.comp p.2 h3).fderiv
  have hx (i : Fin 2) (v : ℂ) :
      fderiv ℝ (fun z => (U' (p.1, z)).fst i) p.2 v = (fderiv ℝ U' p (0, v)).fst i :=
    h4 (((EuclideanSpace.proj i).restrictScalars ℝ).comp (WithLp.fstL 2 ℝ _ _)) v
  have hy (i : Fin 2) (v : ℂ) :
      fderiv ℝ (fun z => (U' (p.1, z)).snd i) p.2 v = (fderiv ℝ U' p (0, v)).snd i :=
    h4 (((EuclideanSpace.proj i).restrictScalars ℝ).comp (WithLp.sndL 2 ℝ _ _)) v
  have h5 : HasFDerivAt (fun a : ℂ => U' (a.im, p.2)) _ (⟨0, p.1⟩ : ℂ) :=
    hd'.comp (f := fun a => (a, p.2)) (⟨0, p.1⟩ : ℂ) (hasFDerivAt_prodMk_left (⟨0, p.1⟩ : ℂ) p.2)
  have hx' (a : ℂ) : fderiv ℝ (fun a : ℂ => (U' (a.im, p.2)).fst) (⟨0, p.1⟩ : ℂ) a =
      (fderiv ℝ U' p (a.im, 0)).fst :=
    congrArg (· a) ((WithLp.fstL 2 ℝ _ _).hasFDerivAt.comp _ h5).fderiv
  have hy' (a : ℂ) : fderiv ℝ (fun a : ℂ => (U' (a.im, p.2)).snd) (⟨0, p.1⟩ : ℂ) a =
      (fderiv ℝ U' p (a.im, 0)).snd :=
    congrArg (· a) ((WithLp.sndL 2 ℝ _ _).hasFDerivAt.comp _ h5).fderiv
  have h6 : staticValue (1 / 2) c (acrossField c μ) U p =
      staticValue (1 / 2) c (acrossField c μ) U' p := by
    rw [staticValue, staticValue, hUU.fderiv_eq, hUU.self_of_nhds]
  have h7 : fderiv ℝ U' p (0, 0) = 0 := map_zero _
  have h8 (a : ℂ) : ((‖a‖ : ℂ) ^ 2).re = a.re * a.re + a.im * a.im := by
    rw [← ofReal_pow, ofReal_re, Complex.sq_norm, normSq_apply]
  rw [h6, staticValue, Fin.sum_univ_three, h20, h21, h22]
  congr 1
  · ext i
    fin_cases i
    · simp [staticSymbol, bracket, bracketSecond, linearised, wirtinger, hx, hy', h7, h8]
      ring
    · simp [staticSymbol, bracket, bracketSecond, linearised, dbar, wirtingerBar, hx, hy', h7]
      ring
  · ext i
    fin_cases i
    · simp [staticSymbol, bracket, bracketFirst, adjointLinearised, wirtingerBar, hy, hx', h7]
      ring
    · simp [staticSymbol, bracket, bracketFirst, adjointLinearised, del, wirtinger, hy, hx', h7]
      ring

end SeibergWitten.ZeroLine
