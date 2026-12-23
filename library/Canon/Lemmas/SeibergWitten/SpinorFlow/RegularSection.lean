/-
Sections of a line bundle of spinors with regular zeros.
-/
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.RegularParameters
import Canon.Lemmas.SeibergWitten.LargeField.VacuumCurvature
import Canon.Lemmas.SeibergWitten.SpinorFlow.Follows
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFields
import Canon.Lemmas.SeibergWitten.VortexSurface.Basic

/-!
# Sections with regular zeros

Let `v` and `n` be unit fields on a three-manifold `Y`.  The spinors `b` with `v b = -b n` form a
complex line bundle.  We look for a section of it over the product `ℝ × Y` that has given values at
the ends of the product, near some closed orbits, and regular zeros.  We add to any section the part
in the line bundle of a constant spinor, cut off where the values are given.  For almost every
spinor the zeros are regular, also along a given surface.

## Main definitions

* `SeibergWitten.SpinorFlow.addSpinor v n χ b c`: the section `b` plus this part of the spinor `c`.

## Main results

* `SeibergWitten.SpinorFlow.ae_forall_exists_im_ne_zero`: almost all these sections have regular
  zeros along a smooth map.
* `SeibergWitten.SpinorFlow.exists_section_regular`: the section with given ends.
-/

open Complex EmbeddedContact Manifold MeasureTheory Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface (pathDeriv)
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

section Algebra

variable {v n : Fin 3 → ℝ}

theorem betaPart_eq_self (hn : n ⬝ᵥ n = 1) {w : ℍ[ℝ]} (h : imQ v * w = -(w * imQ n)) :
    betaPart v n w = w := by
  rw [betaPart, h, neg_mul, mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one, neg_neg,
    ← two_smul ℝ, smul_smul]
  norm_num

/-- The part `β` of a sum in which only the first two terms have one. -/
theorem betaPart_add_sub (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) {b : ℍ[ℝ]}
    (hb : imQ v * b = -(b * imQ n)) (t : ℝ) (c m : ℍ[ℝ]) :
    betaPart v n (b + t • c - alphaPart v n m) = b + t • betaPart v n c := by
  have h : betaPart v n (b + t • c - alphaPart v n m) =
      betaPart v n b + t • betaPart v n c - betaPart v n (alphaPart v n m) := by
    simp only [betaPart, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    module
  have h' : betaPart v n (alphaPart v n m) = 0 := by
    rw [betaPart, imQ_mul_alphaPart hv hn, mul_assoc, imQ_mul_self_of_dotProduct_self hn,
      mul_neg_one, add_neg_cancel, smul_zero]
  rw [h, h', sub_zero, betaPart_eq_self hn hb]

theorem exists_betaPart_ne_zero (v n : Fin 3 → ℝ) : ∃ w : ℍ[ℝ], betaPart v n w ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_alphaPart_ne_zero v (-n)
  refine ⟨w, ?_⟩
  rwa [alphaPart, show imQ (-n) = -imQ n from map_neg imQCLM n, mul_neg, sub_neg_eq_add] at hw

/-- If a function takes all values in the line of the parts `β`, then two of its values span this
line. -/
theorem exists_im_ne_zero (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) {V : Type*} {D : V → ℍ[ℝ]}
    (hD : ∀ w, imQ v * w = -(w * imQ n) → ∃ h, D h = w) :
    ∃ h h', (spinorInner n (D h) (D h')).im ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_betaPart_ne_zero v n
  obtain ⟨w, hw⟩ : ∃ w, w = betaPart v n c := ⟨_, rfl⟩
  have h1 : imQ v * w = -(w * imQ n) := hw ▸ imQ_mul_betaPart hv hn
  have h2 : spinorSMul n I w = -(w * imQ n) := by simp [spinorSMul]
  obtain ⟨h', hh'⟩ := hD w h1
  obtain ⟨h, hh⟩ := hD (spinorSMul n I w) (by rw [h2, mul_neg, ← mul_assoc, h1, neg_mul])
  refine ⟨h, h', ?_⟩
  have h3 : spinorSMul n I w ≠ 0 := by
    rw [h2, neg_ne_zero]
    refine mul_ne_zero (hw ▸ hc) fun h => ?_
    simpa [h] using imQ_mul_self_of_dotProduct_self hn
  rw [hh, hh', spinorInner, ← Quaternion.normSq_def]
  exact Quaternion.normSq_ne_zero.2 h3

/-- Two of the values of a linear map of the plane span a complex line only if those at `1` and `i`
do. -/
theorem im_spinorInner_ne_zero {D : ℂ →L[ℝ] ℍ[ℝ]} {h h' : ℂ}
    (hD : (spinorInner n (D h) (D h')).im ≠ 0) : (spinorInner n (D I) (D 1)).im ≠ 0 := by
  have h1 (z : ℂ) : D z = z.re • D 1 + z.im • D I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  refine fun h2 => hD ?_
  have h3 : (spinorInner n (D h) (D h')).im =
      (h.im * h'.re - h.re * h'.im) * (spinorInner n (D I) (D 1)).im := by
    rw [h1 h, h1 h']
    simp [spinorInner, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  rw [h3, h2, mul_zero]

theorem contDiff_betaPart :
    ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℍ[ℝ] => betaPart p.1 p.2.1 p.2.2 := by
  have h1 : ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℍ[ℝ] => imQ p.1 :=
    imQCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℍ[ℝ] => imQ p.2.1 :=
    imQCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have h3 : ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℍ[ℝ] => p.2.2 :=
    contDiff_snd.comp contDiff_snd
  exact (h3.add ((h1.mul h3).mul h2)).const_smul (1 / 2 : ℝ)

/-- The derivative of the part `β` at a zero. -/
theorem hasDerivAt_betaPart {p m : ℝ → Fin 3 → ℝ} {g : ℝ → ℍ[ℝ]} {w : ℍ[ℝ]} {t : ℝ}
    (hp : DifferentiableAt ℝ p t) (hm : DifferentiableAt ℝ m t) (hg : HasDerivAt g w t)
    (h0 : g t = 0) :
    HasDerivAt (fun s => betaPart (p s) (m s) (g s)) (betaPart (p t) (m t) w) t := by
  have h1 : HasDerivAt (fun s => imQ (p s)) (imQCLM (deriv p t)) t :=
    imQCLM.hasFDerivAt.comp_hasDerivAt t hp.hasDerivAt
  have h2 : HasDerivAt (fun s => imQ (m s)) (imQCLM (deriv m t)) t :=
    imQCLM.hasFDerivAt.comp_hasDerivAt t hm.hasDerivAt
  have h3 : HasDerivAt (fun s => imQ (p s) * g s * imQ (m s)) (imQ (p t) * w * imQ (m t)) t :=
    ((h1.mul hg).mul h2).congr_deriv (by simp [h0])
  exact (hg.add h3).const_smul (1 / 2 : ℝ)

end Algebra

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace ℍ[ℝ]] [BorelSpace ℍ[ℝ]] {μ : Measure ℍ[ℝ]} [μ.IsAddHaarMeasure]

/-- For almost every spinor `c` the zeros on an open subset of a vector space are regular. -/
theorem ae_forall_exists_fderiv_eq {W : Set E} (hW : IsOpen W) {v n : E → Fin 3 → ℝ} {χ : E → ℝ}
    {b : E → ℍ[ℝ]} (hv : ContDiffOn ℝ ∞ v W) (hn : ContDiffOn ℝ ∞ n W) (hχ : ContDiffOn ℝ ∞ χ W)
    (hb : ContDiffOn ℝ ∞ b W) (hv1 : ∀ z ∈ W, v z ⬝ᵥ v z = 1) (hn1 : ∀ z ∈ W, n z ⬝ᵥ n z = 1)
    (hχ0 : ∀ z ∈ W, χ z ≠ 0) (hbv : ∀ z ∈ W, imQ (v z) * b z = -(b z * imQ (n z))) :
    ∀ᵐ c ∂μ, ∀ z ∈ W, b z + χ z • betaPart (v z) (n z) c = 0 →
      ∀ w, imQ (v z) * w = -(w * imQ (n z)) →
        ∃ h, fderiv ℝ (fun z => b z + χ z • betaPart (v z) (n z) c) z h = w := by
  let F (p : ℍ[ℝ] × E × ℍ[ℝ]) : ℍ[ℝ] :=
    b p.2.1 + χ p.2.1 • p.1 - alphaPart (v p.2.1) (n p.2.1) p.2.2
  have hO : IsOpen ((univ : Set ℍ[ℝ]) ×ˢ W ×ˢ (univ : Set ℍ[ℝ])) :=
    isOpen_univ.prod (hW.prod isOpen_univ)
  have hF : ContDiffOn ℝ ∞ F (univ ×ˢ W ×ˢ univ) := by
    have h {V : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V}
        (hf : ContDiffOn ℝ ∞ f W) :
        ContDiffOn ℝ ∞ (fun p : ℍ[ℝ] × E × ℍ[ℝ] => f p.2.1) (univ ×ˢ W ×ˢ univ) :=
      hf.comp (contDiff_fst.comp contDiff_snd).contDiffOn fun p hp => hp.2.1
    have h1 : ContDiffOn ℝ ∞ (fun p : ℍ[ℝ] × E × ℍ[ℝ] => p.2.2) (univ ×ˢ W ×ˢ univ) :=
      (contDiff_snd.comp contDiff_snd).contDiffOn
    have h2 := h1.sub (contDiff_betaPart.comp_contDiffOn ((h hv).prodMk ((h hn).prodMk h1)))
    exact (((h hb).add ((h hχ).smul contDiff_fst.contDiffOn)).sub h2).congr fun p _ =>
      congrArg (_ - ·) (eq_sub_of_add_eq (alphaPart_add_betaPart _ _ p.2.2))
  have hs := KnotContact.ae_surjective_fderiv (μ := μ) hO hF fun p hp _ =>
    KnotContact.surjective_fderiv_of_line ((hF.contDiffAt (hO.mem_nhds hp)).differentiableAt
      (by simp)) fun w => ⟨((χ p.2.1)⁻¹ • w, 0), fun ε => by
        simp only [F, Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, Prod.fst_add, Prod.smul_fst,
          smul_add, smul_comm _ ε, smul_inv_smul₀ (hχ0 _ hp.2.1)]
        abel⟩
  filter_upwards [hs] with c hc z hz h0 w hw
  have h1 : F (c, z, χ z • c) = 0 := by
    have h2 : alphaPart (v z) (n z) (χ z • c) = χ z • alphaPart (v z) (n z) c := by
      simp only [alphaPart, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm (χ z)]
    rw [← h0]
    simp only [F, h2]
    rw [add_sub_assoc, ← smul_sub, sub_eq_iff_eq_add'.2 (alphaPart_add_betaPart _ _ c).symm]
  obtain ⟨k, hk⟩ := hc (z, χ z • c) ⟨mem_univ _, hz, mem_univ _⟩ h1 w
  have hl {V : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V}
      (hf : ContDiffOn ℝ ∞ f W) : DifferentiableAt ℝ (fun ε : ℝ => f (z + ε • k.1)) 0 :=
    (((hf.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt
      k.1).differentiableAt
  have hg : HasDerivAt (fun ε : ℝ => F (c, (z, χ z • c) + ε • k)) w 0 := by
    rw [← hk]
    exact (((hF.contDiffAt (hO.mem_nhds ⟨mem_univ _, hz, mem_univ _⟩)).differentiableAt
      (by simp)).comp (z, χ z • c) (differentiableAt_const c |>.prodMk
        differentiableAt_id)).hasFDerivAt.hasLineDerivAt k
  have hg' := hasDerivAt_betaPart (hl hv) (hl hn) hg (by rw [zero_smul, add_zero, h1])
  simp only [zero_smul, add_zero] at hg'
  rw [betaPart_eq_self (hn1 z hz) hw] at hg'
  have hB : (fun ε : ℝ => b (z + ε • k.1) + χ (z + ε • k.1) •
      betaPart (v (z + ε • k.1)) (n (z + ε • k.1)) c) =ᶠ[𝓝 0] fun ε =>
        betaPart (v (z + ε • k.1)) (n (z + ε • k.1)) (F (c, (z, χ z • c) + ε • k)) := by
    have h : ContinuousAt (fun ε : ℝ => z + ε • k.1) 0 := by fun_prop
    filter_upwards [h (by simpa using hW.mem_nhds hz)] with ε hε
    exact (betaPart_add_sub (hv1 _ hε) (hn1 _ hε) (hbv _ hε) _ _ _).symm
  refine ⟨k.1, ?_⟩
  rw [← DifferentiableAt.lineDeriv_eq_fderiv]
  · exact (hg'.congr_of_eventuallyEq hB).deriv
  · exact (((hb.add (hχ.smul (contDiff_betaPart.comp_contDiffOn (hv.prodMk (hn.prodMk
      contDiffOn_const))))).contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {v n : Y → Fin 3 → ℝ} {χ : ℝ × Y → ℝ} {b : ℝ × Y → ℍ[ℝ]}

variable (v n χ b) in
/-- The section `b` plus the part `β` of the spinor `c`, cut off by `χ`. -/
def addSpinor (c : ℍ[ℝ]) (q : ℝ × Y) : ℍ[ℝ] :=
  b q + χ q • betaPart (v q.2) (n q.2) c

variable (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
  (hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ χ)
  (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ b)
include hv hn hχ hb

omit [MeasurableSpace ℍ[ℝ]] [BorelSpace ℍ[ℝ]] in
theorem contMDiff_addSpinor (c : ℍ[ℝ]) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (addSpinor v n χ b c) := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun q : ℝ × Y => betaPart (v q.2) (n q.2) c :=
    contDiff_betaPart.contMDiff.comp ((hv.comp contMDiff_snd).prodMk_space
      ((hn.comp contMDiff_snd).prodMk_space contMDiff_const))
  exact hb.add (hχ.smul h)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [SecondCountableTopology X] {f : X → ℝ × Y} {U : Set X}

/-- **Almost every spinor** gives a section with regular zeros along a smooth map. -/
theorem ae_forall_exists_im_ne_zero (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    (hbv : ∀ q, imQ (v q.2) * b q = -(b q * imQ (n q.2)))
    (hU : IsOpen U) (hf : ContMDiffOn I (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f U)
    (hχ0 : ∀ x ∈ U, χ (f x) ≠ 0) :
    ∀ᵐ c ∂μ, ∀ x ∈ U, addSpinor v n χ b c (f x) = 0 →
      let D : E →L[ℝ] ℍ[ℝ] := mfderiv I 𝓘(ℝ, ℍ[ℝ]) (fun x => addSpinor v n χ b c (f x)) x
      ∃ h h', (spinorInner (n (f x).2) (D h) (D h')).im ≠ 0 := by
  have hl (x₀ : X) : ∀ᵐ c ∂μ, ∀ x ∈ U, x ∈ (chartAt H x₀).source → addSpinor v n χ b c (f x) = 0 →
      ∀ w, imQ (v (f x).2) * w = -(w * imQ (n (f x).2)) → ∃ h : E,
        (mfderiv I 𝓘(ℝ, ℍ[ℝ]) (fun x => addSpinor v n χ b c (f x)) x : E →L[ℝ] ℍ[ℝ]) h = w := by
    let φ := extChartAt I x₀
    let W := φ.target ∩ φ.symm ⁻¹' U
    have hW : IsOpen W := (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
      (isOpen_extChartAt_target x₀) hU
    have hg : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (f ∘ φ.symm) W :=
      hf.comp ((contMDiffOn_extChartAt_symm x₀).mono inter_subset_left) inter_subset_right
    have h := ae_forall_exists_fderiv_eq (μ := μ) hW
      (hv.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hg)).contDiffOn
      (hn.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hg)).contDiffOn
      (hχ.comp_contMDiffOn hg).contDiffOn (hb.comp_contMDiffOn hg).contDiffOn
      (fun z _ => hv1 _) (fun z _ => hn1 _) (fun z hz => hχ0 _ hz.2) (fun z _ => hbv _)
    filter_upwards [h] with c hc x hxU hxs h0 w hw
    have hx : φ.symm (φ x) = x := φ.left_inv (by rwa [extChartAt_source])
    have hφx : φ x ∈ φ.target := φ.map_source (by rwa [extChartAt_source])
    obtain ⟨h, hh⟩ := hc (φ x) ⟨hφx, by rwa [mem_preimage, hx]⟩
      (by simpa only [Function.comp_apply, hx, addSpinor] using h0) w
      (by simpa only [Function.comp_apply, hx] using hw)
    refine ⟨mfderiv 𝓘(ℝ, E) I φ.symm (φ x) h, ?_⟩
    rw [← hh, ← mfderiv_eq_fderiv]
    exact (mfderiv_comp_apply_of_eq (φ x) (((contMDiff_addSpinor hv hn hχ hb c).contMDiffAt.comp x
      (hf.contMDiffAt (hU.mem_nhds hxU))).mdifferentiableAt (by simp))
      (((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hφx)).mdifferentiableAt (by simp)) hx h).symm
  obtain ⟨t, ht, htX⟩ :=
    TopologicalSpace.countable_cover_nhds fun x : X => chart_source_mem_nhds H x
  filter_upwards [(ae_ball_iff ht).2 fun x _ => hl x] with c hc x hx h0
  obtain ⟨x₀, hx₀, hx'⟩ := mem_iUnion₂.1 (htX.ge (mem_univ x))
  exact exists_im_ne_zero (hv1 _) (hn1 _) (hc x₀ hx₀ x hx hx' h0)

end Generic

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- All derivatives of a function on the product are derivatives along the frame. -/
theorem exists_pathDeriv_eq {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {f : ℝ × Y → ℍ[ℝ]} {s : ℝ} {y : Y}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) f (s, y))
    (h : ℝ × EuclideanSpace ℝ (Fin 3)) : ∃ w, pathDeriv e (fun s y => f (s, y)) s y w =
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) f (s, y) :
        ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ]) h := by
  let B : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := he.toBasisAt (mem_univ y)
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] := mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => f (s, y)) y
  have h1 : D h.2 = ∑ i, B.repr h.2 i • frameDeriv e i (fun y => f (s, y)) y := by
    conv_lhs => rw [← B.sum_repr h.2, map_sum]
    refine Finset.sum_congr rfl fun i _ => (map_smul D _ _).trans ?_
    exact congrArg (fun v => B.repr h.2 i • D v) (he.toBasisAt_coe (mem_univ y) i)
  refine ⟨⟨h.1, B.repr h.2 0, B.repr h.2 1, B.repr h.2 2⟩, ?_⟩
  let D' : ℝ →L[ℝ] ℍ[ℝ] := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) (fun s => f (s, y)) s
  have h2 : D' h.1 = h.1 • deriv (fun s => f (s, y)) s :=
    (congrArg (fun L : ℝ →L[ℝ] ℍ[ℝ] => L h.1) mfderiv_eq_fderiv).trans (fderiv_eq_smul_deriv h.1)
  have h3 : D' h.1 + D h.2 = (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) f (s, y) :
      ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ]) h := (mfderiv_prod_eq_add_apply hf).symm
  rw [← h3, h1, h2]
  simp only [pathDeriv, Fin.sum_univ_three, add_assoc]

variable [CompactSpace Y] [T2Space Y]

/-- A section over the product with a line which is given at its ends over a closed set. -/
theorem exists_section_eq {v n : Y → Fin 3 → ℝ} {C O : Set Y} (hC : IsClosed C) (hO : IsOpen O)
    (hCO : C ⊆ O) {b₀ b₁ : Y → ℍ[ℝ]} (hb₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ b₀)
    (hb₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ b₁)
    (h₀ : ∀ y ∈ O, imQ (v y) * b₀ y = -(b₀ y * imQ (n y)))
    (h₁ : ∀ y ∈ O, imQ (v y) * b₁ y = -(b₁ y * imQ (n y))) :
    ∃ b : ℝ × Y → ℍ[ℝ], ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ b ∧
      (∀ q, imQ (v q.2) * b q = -(b q * imQ (n q.2))) ∧
      ∀ q, q.2 ∈ C → (q.1 ≤ -1 → b q = b₀ q.2) ∧ (1 ≤ q.1 → b q = b₁ q.2) := by
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤)
    hO.isClosed_compl hC (disjoint_compl_left_iff_subset.2 hCO)
  refine ⟨fun q => f q.2 •
    (Real.smoothTransition (-q.1) • b₀ q.2 + Real.smoothTransition q.1 • b₁ q.2), ?_, fun q => ?_,
    fun q hq => ?_⟩
  · exact (f.contMDiff.comp contMDiff_snd).smul
      ((((Real.smoothTransition.contDiff.comp contDiff_neg).contMDiff.comp contMDiff_fst).smul
        (hb₀.comp contMDiff_snd)).add ((Real.smoothTransition.contDiff.contMDiff.comp
          contMDiff_fst).smul (hb₁.comp contMDiff_snd)))
  · by_cases hq : q.2 ∈ O
    · simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h₀ _ hq, h₁ _ hq]
      module
    · have h : f q.2 = 0 := hf0 hq
      simp [h]
  · have h : f q.2 = 1 := hf1 hq
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · simp [h, Real.smoothTransition.one_of_one_le (x := -q.1) (by linarith),
        Real.smoothTransition.zero_of_nonpos (x := q.1) (by linarith)]
    · simp [h, Real.smoothTransition.zero_of_nonpos (x := -q.1) (by linarith),
        Real.smoothTransition.one_of_one_le (x := q.1) (by linarith)]

variable {o : Manifold.Orientation (𝓡 3) Y}
  (e : InstantonFloer.Closed.OrientedFrame o) {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {ψ : (y : Y) → TangentSpace (𝓡 3) y} {v n : Y → Fin 3 → ℝ} {ι K : Type*} [Finite ι]
  {T : ι → LinearTube e.toFun} {u : K → Parametrisation Y}

/-- **A section with regular zeros.**  The spinors `b` with `v b = -b n` have a section over the
product with a line which is given at the ends in the tubes, and whose zeros are regular, also
along given surfaces. -/
theorem exists_section_regular (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    [Finite K] (hu : ∀ k, IsFramedSurface α ψ (u k))
    (hu' : {q | ¬ (fibre u q).Subsingleton}.Finite) {b₀ b₁ : Y → ℍ[ℝ]}
    (hb₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ b₀) (hb₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ b₁)
    (h₀ : ∀ i, ∀ y ∈ (T i).image (T i).radius, b₀ y ≠ 0 ∧ imQ (v y) * b₀ y = -(b₀ y * imQ (n y)))
    (h₁ : ∀ i, ∀ y ∈ (T i).image (T i).radius, b₁ y ≠ 0 ∧ imQ (v y) * b₁ y = -(b₁ y * imQ (n y))) :
    ∃ b : ℝ × Y → ℍ[ℝ], ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ b ∧
      (∀ q, imQ (v q.2) * b q = -(b q * imQ (n q.2))) ∧
      (∀ i p, ‖p.2‖ ≤ (T i).radius / 2 → ∀ s : ℝ,
        (s ≤ -1 → b (s, T i p) = b₀ (T i p)) ∧ (1 ≤ s → b (s, T i p) = b₁ (T i p))) ∧
      (∀ s y, b (s, y) = 0 → ∃ h h', (spinorInner (n y)
        (pathDeriv e.toFun (fun s y => b (s, y)) s y h)
        (pathDeriv e.toFun (fun s y => b (s, y)) s y h')).im ≠ 0) ∧
      (∀ q, b q = 0 → (fibre u q).Subsingleton) ∧
      ∀ k, ∀ z ∈ (u k).interior, b ((u k).map z) = 0 → crossingSign n b (u k) z ≠ 0 := by
  have : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  choose C hC hCT hpC using fun i => (T i).exists_isCompact (half_lt_self (T i).radius_pos)
  have hCc : IsClosed (⋃ i, C i) := isClosed_iUnion_of_finite fun i => (hC i).isClosed
  have hO : IsOpen (⋃ i, (T i).image (T i).radius) :=
    isOpen_iUnion fun i => (T i).isOpen_image e.isFrame le_rfl
  have hCO : ⋃ i, C i ⊆ ⋃ i, (T i).image (T i).radius := iUnion_mono hCT
  obtain ⟨b', hb', hbv, hb0⟩ := exists_section_eq (v := v) (n := n) hCc hO hCO hb₀ hb₁
    (fun y hy => (mem_iUnion.1 hy).elim fun i hi => (h₀ i y hi).2)
    (fun y hy => (mem_iUnion.1 hy).elim fun i hi => (h₁ i y hi).2)
  have hS : IsClosed {q : ℝ × Y | 1 ≤ |q.1| ∧ q.2 ∈ ⋃ i, C i} :=
    (isClosed_le continuous_const (continuous_abs.comp continuous_fst)).inter
      (hCc.preimage continuous_snd)
  obtain ⟨χ, hχs, hχ, -⟩ :=
    hS.isOpen_compl.exists_contMDiff_support_eq (𝓘(ℝ, ℝ).prod (𝓡 3)) (n := ⊤)
  have hχ0 (q) : χ q = 0 ↔ 1 ≤ |q.1| ∧ q.2 ∈ ⋃ i, C i := by
    rw [← Function.notMem_support, hχs, notMem_compl_iff, mem_ofPred_eq]
  have hχo : IsOpen {q | χ q ≠ 0} := isOpen_ne_fun hχ.continuous continuous_const
  borelize ℍ[ℝ]
  let μ : Measure ℍ[ℝ] := Measure.addHaar
  have hA := ae_forall_exists_im_ne_zero (μ := μ) hv hn hχ hb' hv1 hn1 hbv (f := id)
    hχo contMDiffOn_id fun q hq => hq
  have hB (k) : ∀ᵐ c ∂μ, ∀ z ∈ (u k).interior, χ ((u k).map z) ≠ 0 →
      addSpinor v n χ b' c ((u k).map z) = 0 →
        crossingSign n (addSpinor v n χ b' c) (u k) z ≠ 0 := by
    obtain ⟨_, _, _, hs, -⟩ := hu k
    have : SecondCountableTopology (u k).Domain :=
      ChartedSpace.secondCountable_of_sigmaCompact ℂ (u k).Domain
    have := HeegaardFloer.SmoothEmbedding.isManifold_real (u k).Domain
    have hi : IsOpen (u k).interior := (u k).punctures.finite_toSet.isClosed.isOpen_compl
    filter_upwards [ae_forall_exists_im_ne_zero (μ := μ) hv hn hχ hb' hv1 hn1 hbv
      (hs.continuousOn.isOpen_inter_preimage hi hχo) (hs.mono inter_subset_left)
      fun z hz => hz.2] with c hc z hz h h0
    obtain ⟨w, w', hw⟩ := hc z ⟨hz, h⟩ h0
    rcases lt_or_gt_of_ne (im_spinorInner_ne_zero hw) with h | h
    · exact (congrArg ((↑) : SignType → ℤ) (sign_neg h)).trans_ne (by simp)
    · exact (congrArg ((↑) : SignType → ℤ) (sign_pos h)).trans_ne (by simp)
  have hP : ∀ᵐ c ∂μ, ∀ q ∈ {q | ¬ (fibre u q).Subsingleton}, χ q ≠ 0 →
      addSpinor v n χ b' c q ≠ 0 := by
    refine (ae_ball_iff hu'.countable).2 fun q _ => ?_
    by_cases h : χ q = 0
    · exact ae_of_all _ fun c h' => absurd h h'
    filter_upwards [ae_forall_exists_im_ne_zero (μ := μ) (I := 𝓘(ℝ, ℝ)) (X := ℝ) hv hn hχ hb' hv1
      hn1 hbv isOpen_univ (contMDiffOn_const (c := q)) fun _ _ => h] with c hc _ h0
    obtain ⟨w, w', hw⟩ := hc 0 (mem_univ _) h0
    have h1 (t : ℝ) : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) (fun _ : ℝ => addSpinor v n χ b' c q) 0 :
        ℝ →L[ℝ] ℍ[ℝ]) t = 0 := by
      rw [mfderiv_const]
      rfl
    have h2 : (spinorInner (n q.2) 0 0).im = 0 := by simp [spinorInner]
    exact hw ((congrArg₂ (fun a b => (spinorInner (n q.2) a b).im) (h1 w) (h1 w')).trans h2)
  obtain ⟨c, hcA, hcB, hcP⟩ := (hA.and ((ae_all_iff.2 hB).and hP)).exists
  have hb1 (q) (hq : χ q = 0) : addSpinor v n χ b' c q = b' q := by
    rw [addSpinor, hq, zero_smul, add_zero]
  have hne (q) (h0 : addSpinor v n χ b' c q = 0) : χ q ≠ 0 := fun h => by
    obtain ⟨h1, h2⟩ := (hχ0 q).1 h
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hCO h2)
    rw [hb1 q h] at h0
    rcases le_abs.1 h1 with h1 | h1
    · exact (h₁ i _ hi).1 (((hb0 q h2).2 h1).symm.trans h0)
    · exact (h₀ i _ hi).1 (((hb0 q h2).1 (by linarith)).symm.trans h0)
  refine ⟨addSpinor v n χ b' c, contMDiff_addSpinor hv hn hχ hb' c, fun q => ?_, fun i p hp s => ?_,
    fun s y h0 => ?_, fun q h0 => by_contra fun h => hcP q h (hne q h0) h0,
    fun k z hz h0 => hcB k z hz (hne _ h0) h0⟩
  · rw [addSpinor, mul_add, mul_smul_comm, hbv, imQ_mul_betaPart (hv1 _) (hn1 _), add_mul,
      smul_mul_assoc, neg_add, smul_neg]
  · have hp' : T i p ∈ ⋃ i, C i := mem_iUnion.2 ⟨i, hpC i p hp⟩
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · rw [hb1 _ ((hχ0 (s, T i p)).2 ⟨le_abs.2 (.inr (by linarith)), hp'⟩)]
      exact (hb0 (s, T i p) hp').1 hs
    · rw [hb1 _ ((hχ0 (s, T i p)).2 ⟨le_abs.2 (.inl hs), hp'⟩)]
      exact (hb0 (s, T i p) hp').2 hs
  · obtain ⟨w, w', hw⟩ := hcA (s, y) (hne _ h0) h0
    have hd := ((contMDiff_addSpinor hv hn hχ hb' c).mdifferentiable (by simp)) (s, y)
    obtain ⟨h, hh⟩ := exists_pathDeriv_eq e.isFrame hd w
    obtain ⟨h', hh'⟩ := exists_pathDeriv_eq e.isFrame hd w'
    refine ⟨h, h', ?_⟩
    rw [hh, hh']
    exact hw

end SeibergWitten.SpinorFlow
