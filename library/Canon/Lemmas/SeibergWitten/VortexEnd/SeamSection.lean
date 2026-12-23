/-
Normal sections that are holomorphic on a compact part of a flat tube.
-/
import Canon.Lemmas.SeibergWitten.FrameRotation.Dirac
import Canon.Lemmas.SeibergWitten.LargeField.Holomorphic
import Canon.Lemmas.SeibergWitten.VortexEnd.SeamFactor
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDeriv
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables

/-!
# Normal sections in flat tubes

Let `σ` be a section that is given by polynomials with holomorphic coefficients on an open part of a
flat tube. A normal section of its zeros can be changed there on a compact set to a holomorphic
multiple of `σ`.

## Main result

* `SeibergWitten.VortexEnd.exists_isSeam_union`
-/

open Asymptotics Complex Filter Manifold Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Topology
open Set hiding unit
open scoped ComplexConjugate ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {b₀ : Y → Fin 3 → ℝ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

/-- A function is smooth if it is smooth in the coordinates of a tube. -/
theorem contMDiffAt_of_tube (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {T : LinearTube e} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W}
    {F : ℝ × ℝ × ℂ → W} {q : ℝ × ℝ × ℂ} (hq : ‖q.2.2‖ < T.radius) (hF : ContDiffAt ℝ ∞ F q)
    (h : ∀ᶠ x in 𝓝 q, f x.1 (T x.2) = F x) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ (fun x : ℝ × Y => f x.1 x.2) (q.1, T q.2) := by
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_localInverse (he := he) T hq
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℝ × ℂ) ∞ (fun x : ℝ × Y => (x.1, Ψ x.2))
      (q.1, T q.2) :=
    contMDiffAt_fst.prodMk_space
      (ContMDiffAt.comp (g := Ψ) (q.1, T q.2) hΨ'.self_of_nhds.1 contMDiffAt_snd)
  have h2 : Tendsto (fun x : ℝ × Y => (x.1, Ψ x.2)) (𝓝 (q.1, T q.2)) (𝓝 q) := by
    simpa only [ContinuousAt, hΨ] using h1.continuousAt
  refine (ContMDiffAt.comp (g := F) (q.1, T q.2) (by
    simpa only [hΨ] using hF.contMDiffAt) h1).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually hΨ', h2.eventually h] with x hx hx'
  rwa [hx.2] at hx'

include hn hn1 hv hv1

/-- **Multiples of holomorphic sections** are holomorphic for another connection. -/
theorem exists_pathDirac_spinorSMul_eq_zero {σ P : ℝ → Y → ℍ[ℝ]} {q : ℝ → Y → ℂ}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => P p.1 p.2)
    (hq : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => q p.1 p.2)
    (hq0 : ∀ s y, q s y ≠ 0) : ∃ P' : ℝ → Y → ℍ[ℝ],
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => P' p.1 p.2) ∧
      ∀ s y, imQ (v s y) * σ s y = σ s y * imQ (direction he u y) → pathDirac he u P σ s y = 0 →
        pathDirac he u P' (fun s y => spinorSMul (direction he u y) (q s y) (σ s y)) s y = 0 := by
  have ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => (q p.1 p.2).re :=
    reCLM.contMDiff.comp hq
  have hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => (q p.1 p.2).im :=
    imCLM.contMDiff.comp hq
  obtain ⟨a, ha'⟩ : ∃ a : ℝ → Y → ℝ, a = fun s y => (q s y).re := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b : ℝ → Y → ℝ, b = fun s y => (q s y).im := ⟨_, rfl⟩
  replace ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => a p.1 p.2 := ha' ▸ ha
  replace hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => b p.1 p.2 := hb' ▸ hb
  have hab (s : ℝ) (y : Y) : a s y ^ 2 + b s y ^ 2 ≠ 0 := by
    rw [ha', hb', sq, sq, ← normSq_apply]
    exact (normSq_pos.2 (hq0 s y)).ne'
  have hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => imQ (v p.1 p.2) :=
    imQCLM.contMDiff.comp hv
  refine ⟨fun s y => P s y + (2 * (a s y ^ 2 + b s y ^ 2)⁻¹) • ((b s y • 1 + a s y • imQ (v s y)) *
    (pathGradient e a s y + imQ (v s y) * pathGradient e b s y)), ?_, fun s y h0 h => ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y =>
        (a p.1 p.2 ^ 2 + b p.1 p.2 ^ 2)⁻¹ := fun p =>
      (contDiffAt_inv ℝ (hab p.1 p.2)).contMDiffAt.comp p ((ha.pow 2).add (hb.pow 2)).contMDiffAt
    have h2 {f g : ℝ × Y → ℍ[ℝ]} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ f)
        (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p => f p * g p :=
      (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff.comp hf).clm_apply hg :)
    exact hP.add ((contMDiff_const.mul h1).smul (h2 ((hb.smul contMDiff_const).add (ha.smul hV))
      ((contMDiff_pathGradient he ha).add (h2 hV (contMDiff_pathGradient he hb)))))
  · have hσn : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y =>
        σ p.1 p.2 * imQ (direction he u p.2) :=
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff.comp hσ).clm_apply
        ((imQCLM.contMDiff.comp hn).comp contMDiff_snd)
    have hd {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W}
        (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2) :
        MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun p : ℝ × Y => f p.1 p.2) (s, y) :=
      (hf _).mdifferentiableAt (by simp)
    obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → Y → ℍ[ℝ],
      ψ = fun s y => a s y • σ s y - b s y • (σ s y * imQ (direction he u y)) := ⟨_, rfl⟩
    have hψs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => ψ p.1 p.2 := by
      rw [hψ]
      exact (ha.smul hσ).sub (hb.smul hσn)
    have h1 : (fun s y => spinorSMul (direction he u y) (q s y) (σ s y)) = ψ := by
      funext s y
      rw [spinorSMul, mul_sub, Quaternion.mul_coe_eq_smul, mul_smul_comm, hψ, ha', hb']
    obtain ⟨χ, hχ⟩ : ∃ χ : ℝ → Y → ℍ[ℝ], χ = fun s y => σ s y * imQ (direction he u y) := ⟨_, rfl⟩
    replace hσn : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => χ p.1 p.2 :=
      hχ ▸ hσn
    have h2 := pathDirac_add (he := he) (u := u) (P := P) (hd hψs)
      (χ := fun s y => b s y • χ s y) (hd (f := fun s y => b s y • χ s y) (hb.smul hσn))
    have h3 := pathDirac_smul (he := he) (u := u) (P := P) (hd hb) (hd hσn)
    have h4 := pathDirac_smul (he := he) (u := u) (P := P) (hd ha) (hd hσ)
    have h5 := pathDirac_mul_direction (he := he) (u := u) (P := P) hn hn1 hσ s y
    rw [← hχ, h, zero_mul] at h5
    rw [show (fun s y => ψ s y + b s y • χ s y) = fun s y => a s y • σ s y by simp [hψ, hχ], h4, h3,
      h5, h, smul_zero, smul_zero, add_zero, add_zero] at h2
    rw [h1, pathDirac_eq_sub P, ← sub_eq_iff_eq_add.2 h2, sub_eq_zero, add_sub_cancel_left]
    have hV1 : imQ (v s y) * (imQ (v s y) * σ s y) = -σ s y := by
      rw [← mul_assoc, imQ_mul_self_of_unit (hv1 s y), neg_one_mul]
    have h6 : ψ s y * imQ (direction he u y) = a s y • (imQ (v s y) * σ s y) + b s y • σ s y := by
      simp only [hψ]
      rw [← h0, sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, ← h0, hV1, smul_neg,
        sub_neg_eq_add]
    have h7 : (b s y • 1 - a s y • imQ (v s y)) * (a s y • (imQ (v s y) * σ s y) + b s y • σ s y) =
        (a s y ^ 2 + b s y ^ 2) • σ s y := by
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, hV1]
      module
    have h8 : 1 / 2 * (2 * (a s y ^ 2 + b s y ^ 2)⁻¹) * (a s y ^ 2 + b s y ^ 2) = 1 := by
      rw [← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul, inv_mul_cancel₀ (hab s y)]
    rw [mul_assoc, h6, Quaternion.star_smul, star_mul, star_add, star_add, star_mul,
      Quaternion.star_smul, Quaternion.star_smul, star_one, star_imQ, smul_neg, ← sub_eq_add_neg,
      smul_mul_assoc, mul_assoc, h7, mul_smul_comm, smul_smul, smul_smul, add_mul, mul_neg, neg_mul,
      mul_assoc (star (pathGradient e b s y)), h0, hχ, h8, one_smul, sub_eq_add_neg]

/-- **Normal sections in flat tubes** can be changed on a compact set `K` so that they are
holomorphic multiples of a given holomorphic section there. -/
theorem exists_isSeam_union [T2Space Y] [CompactSpace Y] {T : LinearTube e}
    (hT : ∀ t, T.IsAdapted he u (v t) b₀) {ν k c : ℝ} (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)
    (hc : 0 < c) {Ω L U K : Set (ℝ × Y)} {σ σ' P B : ℝ → Y → ℍ[ℝ]} {q : ℝ → Y → ℂ}
    (hσ' : IsNormalSection he u v Ω σ' P B) (hp : IsPositiveMultiple Ω c σ σ')
    (hq : IsSeam he u Ω L c σ σ' P B q) (hU : IsOpen U) (hUΩ : U ⊆ Ω \ L) (hK : IsCompact K)
    (hKU : K ⊆ U) (hUT : ∀ x ∈ U, x.2 ∈ T.image T.radius) {R : ℂ → ℂ[X]}
    (hσ : ∀ s p, ‖p.2‖ < T.radius → (s, T p) ∈ U →
      DifferentiableAt ℂ (fun x : ℂ × ℂ => (R x.1).eval x.2) (flatPoint ν 1 s p) ∧
      σ s (T p) = orbitSpinor (exp (k * p.1 * I) *
        (R ⟨s, p.1⟩).eval (exp (-(ν * p.1 * I)) * p.2))) :
    ∃ (σ'' P' B' : ℝ → Y → ℍ[ℝ]) (q' : ℝ → Y → ℂ),
      IsNormalSection he u v Ω σ'' P' B' ∧ IsPositiveMultiple Ω c σ σ'' ∧
      (∀ s y, (s, y) ∉ U → σ'' s y = σ' s y ∧ P' s y = P s y ∧ B' s y = B s y ∧ q' s y = q s y) ∧
      IsSeam he u Ω (L ∪ K) c σ σ'' P' B' q' := by
  obtain ⟨K₁, hK₁, hKK₁, hK₁U⟩ := exists_compact_between hK hU hKU
  obtain ⟨K₂, hK₂, hK₁K₂, hK₂U⟩ := exists_compact_between hK₁ hU hK₁U
  obtain ⟨G, hG⟩ : ∃ G : ℂ × ℂ → ℂ, G = fun c => exp (k * c.1) * (R c.1).eval c.2 := ⟨_, rfl⟩
  have hσG (s : ℝ) (p : ℝ × ℂ) (hp : ‖p.2‖ < T.radius) (hU : (s, T p) ∈ U) :
      σ s (T p) = orbitSpinor (Real.exp (-(k * s)) * G (flatPoint ν 1 s p)) := by
    have h1 : exp (k * p.1 * I) = Real.exp (-(k * s)) * exp (k * (⟨s, p.1⟩ : ℂ)) := by
      rw [ofReal_exp, ← exp_add, mk_eq_add_mul_I]
      push_cast
      ring_nf
    rw [(hσ s p hp hU).2, hG, h1, mul_assoc]
    simp [flatPoint]
  have hUq (q : ℝ × ℝ × ℂ) (hq : ‖q.2.2‖ < T.radius) (hqU : (q.1, T q.2) ∈ U) :
      ∀ᶠ x in 𝓝 q, ‖x.2.2‖ < T.radius ∧ (x.1, T x.2) ∈ U :=
    ((continuous_snd.comp continuous_snd).norm.continuousAt.eventually_lt continuousAt_const hq).and
      ((contMDiffAt_tube T hq).continuousAt.eventually (hU.mem_nhds hqU))
  have hGs (q : ℝ × ℝ × ℂ) (hq : ‖q.2.2‖ < T.radius) (hqU : (q.1, T q.2) ∈ U) :
      ∀ᶠ c in 𝓝 (flatPoint ν 1 q.1 q.2), ContDiffAt ℂ ∞ G c := by
    have h1 : Tendsto (tubePoint ν) (𝓝 (flatPoint ν 1 q.1 q.2)) (𝓝 q) := by
      simpa only [ContinuousAt, tubePoint_flatPoint] using
        (contDiff_tubePoint ν).continuous.continuousAt (x := flatPoint ν 1 q.1 q.2)
    have h2 : ∀ᶠ c in 𝓝 (flatPoint ν 1 q.1 q.2), DifferentiableAt ℂ G c := by
      filter_upwards [h1.eventually (hUq q hq hqU)] with c hc
      have h3 := (hσ _ _ hc.1 hc.2).1
      rw [flatPoint_tubePoint] at h3
      rw [hG]
      exact ((differentiableAt_const _).mul differentiableAt_fst).cexp.mul h3
    obtain ⟨O, hO, hO', hqO⟩ := eventually_nhds_iff.1 h2
    filter_upwards [hO'.mem_nhds hqO] with c hc
    exact (StableMappingClass.Moduli.contDiffOn_of_differentiableOn hO'
      fun c hc => (hO c hc).differentiableWithinAt).contDiffAt (hO'.mem_nhds hc)
  have hσs (x : ℝ × Y) (hx : x ∈ U) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x : ℝ × Y => σ x.1 x.2) x := by
    obtain ⟨p, hp, hpx⟩ := hUT x hx
    obtain ⟨s, y⟩ := x
    obtain rfl : T p = y := hpx
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => G (flatPoint ν 1 q.1 q.2)) (s, p) :=
      ((hGs (s, p) hp hx).self_of_nhds.restrict_scalars ℝ).comp (s, p)
        (contDiff_flatPoint ν 1).contDiffAt
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (Real.exp (-(k * q.1)) : ℂ) :=
      ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst).neg.exp
    exact contMDiffAt_of_tube he (q := (s, p)) hp (contDiff_orbitSpinor.contDiffAt.comp (s, p)
      (h2.contDiffAt.mul h1)) ((hUq (s, p) hp hx).mono fun q hq => hσG q.1 q.2 hq.1 hq.2)
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ, ℝ).prod (𝓡 3)) (n := (⊤ : ℕ∞)) hK₁.isClosed hK₁K₂
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ → Y → ℍ[ℝ], τ = fun s y => χ (s, y) • σ s y := ⟨_, rfl⟩
  have hτs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => τ p.1 p.2 := fun x => by
    rw [hτ]
    by_cases hx : x ∈ K₂
    · exact χ.contMDiff.contMDiffAt.smul (hσs x (hK₂U hx))
    · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [hK₂.isClosed.isOpen_compl.mem_nhds hx] with x hx
      simp [hχ0 x hx]
  have hτσ (x : ℝ × Y) (hx : x ∈ K₁) : ∀ᶠ x' in 𝓝 x, τ x'.1 x'.2 = σ x'.1 x'.2 := by
    filter_upwards [nhds_le_nhdsSet hx hχ1] with x' hx'
    simp [hτ, hx']
  obtain ⟨g, hg⟩ : ∃ g : ℝ → Y → ℂ, g = fun s y => Real.exp (k * s) • firstValue (τ s y) :=
    ⟨_, rfl⟩
  have hks : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun x : ℝ × Y => Real.exp (k * x.1) :=
    (contDiff_const.mul contDiff_id).exp.contMDiff.comp contMDiff_fst
  have hgs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => g p.1 p.2 := by
    rw [hg]
    exact hks.smul (firstValue.contMDiff.comp hτs)
  have hfirst (z : ℂ) : firstValue (orbitSpinor z) = z := by
    rw [firstValue_apply]
    exact Complex.ext rfl (neg_neg _)
  have hgG (s : ℝ) (p : ℝ × ℂ) (hp : ‖p.2‖ < T.radius) (hpU : (s, T p) ∈ U)
      (h : τ s (T p) = σ s (T p)) : g s (T p) = G (flatPoint ν 1 s p) := by
    simp only [hg]
    rw [h, hσG s p hp hpU, hfirst, real_smul, ← mul_assoc, ← ofReal_mul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, ofReal_one, one_mul]
  have hσg (x : ℝ × Y) (hx : x ∈ U) (h : τ x.1 x.2 = σ x.1 x.2) :
      σ x.1 x.2 = Real.exp (-(k * x.1)) • orbitSpinor (g x.1 x.2) := by
    obtain ⟨p, hp, hpx⟩ := hUT x hx
    obtain ⟨s, y⟩ := x
    obtain rfl : T p = y := hpx
    rw [hgG s p hp hx h, hσG s p hp hx, smul_orbitSpinor]
  have hloc (x : ℝ × Y) (hx : x ∈ K₁) (h0 : g x.1 x.2 = 0) :
      (pathDerivs e g [0] x.1 x.2 ≠ 0 ∨ pathDerivs e g [2] x.1 x.2 ≠ 0) ∧
      (fun x : ℝ × Y => orbitSpinor (flatFactor e g x.1 x.2 * g x.1 x.2) - σ' x.1 x.2)
        =O[𝓝 x] (fun x => ‖g x.1 x.2‖ ^ 2) ∧
      ∀ k, (fun x : ℝ × Y => pathDeriv e (fun s y => orbitSpinor (flatFactor e g s y * g s y) -
        σ' s y) x.1 x.2 (unit k)) =O[𝓝 x] fun x => ‖g x.1 x.2‖ ^ 2 := by
    obtain ⟨p, hp', hpx⟩ := hUT x (hK₁U hx)
    obtain ⟨s, y⟩ := x
    obtain rfl : T p = y := hpx
    obtain ⟨C₀, d₀, hd₀, hC₀⟩ := hp
    obtain ⟨C₂, hC₂⟩ := hσ'.exists_normalVector_le
    have hE := Real.exp_pos (-(k * s))
    have h1 : Tendsto (fun x : ℝ × Y => Real.exp (-(k * x.1))) (𝓝 (s, T p))
      (𝓝 (Real.exp (-(k * s)))) := Continuous.tendsto (by fun_prop) (s, T p)
    have h2 := (h1.eventually_const_lt (half_lt_self hE)).and (h1.eventually_lt_const
      (lt_two_mul_self hE))
    have h3 : ∀ᶠ x in 𝓝 (s, T p), x ∈ U ∧ τ x.1 x.2 = σ x.1 x.2 :=
      Filter.Eventually.and (hU.mem_nhds (hK₁U hx)) (hτσ _ hx)
    refine isBigO_flatFactor (C := max (max (|C₀| * (2 * Real.exp (-(k * s))))
      (|C₀| * (2 * Real.exp (-(k * s))) ^ 2)) |C₂|) (d := d₀ * (Real.exp (-(k * s)) / 2)) hT hν hp'
      (hGs (s, p) hp' (hK₁U hx)) ?_ h0 hσ'.contMDiff hσ'.imQ_mul (by positivity) ?_ ?_
    · filter_upwards [hUq (s, p) hp' (hK₁U hx),
        (contMDiffAt_tube T (q := (s, p)) hp').continuousAt.eventually (hτσ _ hx)] with q hq hq'
      exact hgG q.1 q.2 hq.1 hq.2 hq'
    · filter_upwards [h2, h3] with x h2 h3
      obtain ⟨f, h4, h5, -, h6, -⟩ := hC₀ x (hUΩ h3.1).1
      have h7 : (f * Real.exp (-(k * x.1))) • orbitSpinor (g x.1 x.2) = f • σ x.1 x.2 := by
        rw [hσg x h3.1 h3.2, smul_smul]
      have h8 := h5.trans (le_abs_self C₀)
      refine ⟨f * Real.exp (-(k * x.1)), ⟨?_, ?_⟩, ?_⟩
      · exact mul_le_mul h4 h2.1.le (by positivity) (hd₀.le.trans h4)
      · exact (mul_le_mul h8 h2.2.le (Real.exp_pos _).le (abs_nonneg _)).trans
          ((le_max_left _ _).trans (le_max_left _ _))
      · rw [h7]
        refine h6.trans ?_
        rw [hσg x h3.1 h3.2, norm_smul, norm_orbitSpinor, Real.norm_of_nonneg (Real.exp_pos _).le,
          mul_pow, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right (le_trans ?_ ((le_max_right _ _).trans (le_max_left _ _)))
          (sq_nonneg _)
        gcongr
        · exact le_abs_self _
        · exact h2.2.le
    · filter_upwards [h3] with x h3 w hw
      refine (hC₂ x.1 x.2 (hUΩ h3.1).1 w hw).trans ?_
      gcongr
      exact (le_abs_self _).trans (le_max_right _ _)
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : ℝ → Y → ℂ, q₁ = fun s y => Real.exp (k * s) • flatFactor e g s y :=
    ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Set (ℝ × Y), N = {x | pathDerivs e g [0] x.1 x.2 ≠ 0 ∨
    pathDerivs e g [2] x.1 x.2 ≠ 0} := ⟨_, rfl⟩
  have hNo : IsOpen N := by
    have h1 (l : List (Fin 4)) := (contMDiff_pathDerivs he hgs l).continuous
    rw [hN]
    exact ((h1 _).isOpen_preimage _ isOpen_ne).union ((h1 _).isOpen_preimage _ isOpen_ne)
  have hq₁s (x : ℝ × Y) (hx : x ∈ N) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
      (fun x : ℝ × Y => q₁ x.1 x.2) x := by
    rw [hN] at hx
    rw [hq₁]
    exact hks.contMDiffAt.smul (contMDiffAt_flatFactor he hgs hx)
  obtain ⟨W, hW⟩ : ∃ W : Set (ℝ × Y), W = {x | x ∈ N ∧ |(q₁ x.1 x.2).im| < (q₁ x.1 x.2).re / 2 ∧
    ‖τ x.1 x.2‖ < c} := ⟨_, rfl⟩
  have hZW : {x ∈ K₁ | g x.1 x.2 = 0} ⊆ interior W := by
    rintro x ⟨hx, h0⟩
    have h1 : x ∈ N := hN ▸ (hloc x hx h0).1
    have h2 := (hq₁s x h1).continuousAt
    obtain ⟨h3, h4⟩ := isBigO_im_flatFactor he hgs (hN ▸ h1)
    have h5 : (flatFactor e g x.1 x.2).im = 0 := by
      obtain ⟨C, hC⟩ := h4.bound
      simpa [h0] using hC.self_of_nhds
    have h6 : |(q₁ x.1 x.2).im| < (q₁ x.1 x.2).re / 2 := by
      simp only [hq₁, smul_im, h5, smul_eq_mul, mul_zero, abs_zero, smul_re]
      exact half_pos (mul_pos (Real.exp_pos _) (h3 h0))
    have h7 : ‖τ x.1 x.2‖ < c := by
      have h8 := (hτσ x hx).self_of_nhds
      have h9 : orbitSpinor 0 = 0 := by rw [← norm_eq_zero, norm_orbitSpinor, norm_zero]
      rwa [h8, hσg x (hK₁U hx) h8, h0, h9, smul_zero, norm_zero]
    rw [mem_interior_iff_mem_nhds, hW]
    filter_upwards [hNo.mem_nhds h1, (continuous_im.continuousAt.comp h2).abs.eventually_lt
      ((continuous_re.continuousAt.comp h2).div_const 2) h6,
      hτs.continuous.norm.continuousAt.eventually_lt continuousAt_const h7] with x h8 h9 h10
      using ⟨h8, h9, h10⟩
  obtain ⟨K₃, hK₃, hZK₃, hK₃W⟩ := exists_compact_between
    (hK₁.inter_right (isClosed_singleton.preimage hgs.continuous)) isOpen_interior hZW
  obtain ⟨θ, hθ1, hθ0, hθ01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ, ℝ).prod (𝓡 3)) (n := (⊤ : ℕ∞))
    (hK₁.inter_right (isClosed_singleton.preimage hgs.continuous)).isClosed hZK₃
  obtain ⟨q₂, hq₂⟩ : ∃ q₂ : ℝ → Y → ℂ, q₂ = fun s y => 1 + θ (s, y) • (q₁ s y - 1) := ⟨_, rfl⟩
  have hq₂s : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => q₂ p.1 p.2 := fun x => by
    rw [hq₂]
    by_cases hx : x ∈ K₃
    · have h1 : x ∈ N := by
        have := interior_subset (hK₃W hx)
        rw [hW] at this
        exact this.1
      exact contMDiffAt_const.add (θ.contMDiff.contMDiffAt.smul
        ((hq₁s x h1).sub contMDiffAt_const))
    · refine (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hK₃.isClosed.isOpen_compl.mem_nhds hx] with x hx
      simp [hθ0 x hx]
  have hq₂' (x : ℝ × Y) : 0 < (q₂ x.1 x.2).re ∧ |(q₂ x.1 x.2).im| ≤ (q₂ x.1 x.2).re / 2 ∧
      (c ≤ ‖τ x.1 x.2‖ → (q₂ x.1 x.2).im = 0) := by
    by_cases hx : x ∈ K₃
    · have h1 := interior_subset (hK₃W hx)
      rw [hW] at h1
      obtain ⟨-, h1, h2⟩ := h1
      obtain ⟨h3, h4⟩ := hθ01 x
      have h5 := abs_nonneg (q₁ x.1 x.2).im
      simp only [hq₂, add_re, one_re, smul_re, sub_re, add_im, one_im, smul_im, sub_im, sub_zero,
        zero_add, smul_eq_mul, Prod.mk.eta, abs_mul, abs_of_nonneg h3]
      refine ⟨(lt_min one_pos (by linarith : 0 < (q₁ x.1 x.2).re)).trans_le ?_, ?_,
        fun h => absurd h2 h.not_gt⟩
      · nlinarith [min_le_left 1 (q₁ x.1 x.2).re, min_le_right 1 (q₁ x.1 x.2).re]
      · nlinarith
    · simp [hq₂, hθ0 x hx]
  have hq₂0 (s : ℝ) (y : Y) : q₂ s y ≠ 0 := fun h => by
    have h1 := (hq₂' (s, y)).1
    simp only [h] at h1
    exact lt_irrefl _ h1
  obtain ⟨P₁, hP₁s, hP₁⟩ := exists_pathDirac_spinorSMul_eq_zero hn hn1 hv hv1 hτs
    (P := fun _ _ => ⟨0, -(2 * k + ν), 0, 0⟩) contMDiff_const hq₂s hq₂0
  obtain ⟨σ₁, hσ₁⟩ : ∃ σ₁ : ℝ → Y → ℍ[ℝ],
    σ₁ = fun s y => spinorSMul (direction he u y) (q₂ s y) (τ s y) := ⟨_, rfl⟩
  have hσ₁s : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ₁ p.1 p.2 := by
    rw [hσ₁]
    exact contDiff_spinorSMul.contMDiff.comp ((hn.comp contMDiff_snd).prodMk_space
      (hq₂s.prodMk_space hτs))
  have hτv (x : ℝ × Y) (hx : x ∈ K₁) : imQ (v x.1 x.2) * τ x.1 x.2 =
      τ x.1 x.2 * imQ (direction he u x.2) ∧
      pathDirac he u (fun _ _ => ⟨0, -(2 * k + ν), 0, 0⟩) τ x.1 x.2 = 0 ∧
      σ₁ x.1 x.2 = orbitSpinor (q₂ x.1 x.2 * (Real.exp (-(k * x.1)) * g x.1 x.2)) := by
    have h1 := hσg x (hK₁U hx) (hτσ x hx).self_of_nhds
    obtain ⟨p, hp', hpx⟩ := hUT x (hK₁U hx)
    obtain ⟨s, y⟩ := x
    obtain rfl : T p = y := hpx
    rw [← (hτσ _ hx).self_of_nhds, smul_orbitSpinor] at h1
    simp only at h1 ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [(hT s).field_eq p hp', (hT s).direction_eq p hp', h1, imQ_mul_orbitSpinor]
    · refine (pathDirac_tube (κ := 1 / 2) (ρ := 1) (k := k) (g := fun _ _ => 0) (P := R) (hT s) hn
        (fun t => (hν t).1) (fun t => (hν t).2) (by norm_num) hp' (.of_forall fun q => ?_) ?_
        (hσ s p hp' (hK₁U hx)).1 contDiffAt_const).1
      · simp [tubeForm, realConnection, StableMappingClass.Moduli.wirtingerBar]
        rfl
      · filter_upwards [hUq (s, p) hp' (hK₁U hx),
          (contMDiffAt_tube T (q := (s, p)) hp').continuousAt.eventually (hτσ _ hx)] with q hq hq'
        rw [hq', (hσ q.1 q.2 hq.1 hq.2).2]
        simp [tubeSpinor, endSection, flatPoint]
    · rw [hσ₁]
      simp only
      rw [(hT s).direction_eq p hp', h1, spinorSMul_orbitSpinor]
  have key (x : ℝ × Y) (hx : x ∈ interior K₁) (h : σ₁ x.1 x.2 = 0) :
      (fun x : ℝ × Y => (q₂ x.1 x.2).im) =O[𝓝 x] (fun x => ‖σ₁ x.1 x.2‖) ∧
      (fun x : ℝ × Y => σ₁ x.1 x.2 - σ' x.1 x.2) =O[𝓝 x] (fun x => ‖σ₁ x.1 x.2‖ ^ 2) ∧
      ∀ k, (fun x : ℝ × Y => pathDeriv e (fun s z => σ₁ s z - σ' s z) x.1 x.2 (unit k)) =O[𝓝 x]
        fun x => ‖σ₁ x.1 x.2‖ ^ 2 := by
    have hx' := interior_subset hx
    have h0 : g x.1 x.2 = 0 := by
      rw [(hτv x hx').2.2, ← norm_eq_zero, norm_orbitSpinor, norm_eq_zero] at h
      simpa [hq₂0] using h
    have hxN : x ∈ N := hN ▸ (hloc x hx' h0).1
    have h1 : ∀ᶠ x in 𝓝 x, q₂ x.1 x.2 = q₁ x.1 x.2 := by
      filter_upwards [nhds_le_nhdsSet (show x ∈ K₁ ∩ (fun p : ℝ × Y => g p.1 p.2) ⁻¹' {0} from
        ⟨hx', h0⟩) hθ1] with x hx
      simp [hq₂, show θ x = 1 from hx]
    have h2 : ∀ᶠ x in 𝓝 x, σ₁ x.1 x.2 = orbitSpinor (flatFactor e g x.1 x.2 * g x.1 x.2) := by
      filter_upwards [h1, isOpen_interior.mem_nhds hx] with x h1 hx
      have h3 : (Real.exp (k * x.1) : ℂ) * Real.exp (-(k * x.1)) = 1 := by
        rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
      rw [(hτv x (interior_subset hx)).2.2, h1, hq₁]
      simp only [real_smul]
      congr 1
      linear_combination flatFactor e g x.1 x.2 * g x.1 x.2 * h3
    obtain ⟨h3, h4⟩ := isBigO_im_flatFactor he hgs (hN ▸ hxN)
    have h5 : (fun x : ℝ × Y => ‖g x.1 x.2‖) =O[𝓝 x] fun x => ‖σ₁ x.1 x.2‖ := by
      have h5 := (contMDiffAt_flatFactor he hgs (hN ▸ hxN)).continuousAt
      have h6 : flatFactor e g x.1 x.2 ≠ 0 := fun h => by simpa [h] using h3 h0
      have h7 := ((h5.inv₀ h6).norm.isBigO_one ℝ).mul
        (isBigO_refl (fun x : ℝ × Y => ‖σ₁ x.1 x.2‖) (𝓝 x))
      simp only [one_mul] at h7
      refine h7.congr' ?_ .rfl
      filter_upwards [h2, h5.eventually_ne h6] with x h2 h5
      rw [h2, norm_orbitSpinor, norm_mul, Pi.inv_apply, norm_inv,
        inv_mul_cancel_left₀ (norm_ne_zero_iff.2 h5)]
    obtain ⟨-, h6, h7⟩ := hloc x hx' h0
    refine ⟨?_, (h6.congr' ?_ .rfl).trans (h5.pow 2), fun k => ((h7 k).congr' ?_ .rfl).trans
      (h5.pow 2)⟩
    · have h8 := (hks.continuous.continuousAt (x := x)).isBigO_one ℝ |>.mul h4
      simp only [one_mul] at h8
      refine (h8.congr' ?_ .rfl).trans h5
      filter_upwards [h1] with x h1
      rw [h1, hq₁, smul_im, smul_eq_mul]
    · filter_upwards [h2] with x h2
      rw [h2]
    · filter_upwards [eventually_eventually_nhds.2 h2] with x h2
      exact congrFun (pathDeriv_congr (h2.mono fun x h2 => by rw [h2])) (unit k)
  obtain ⟨σ'', P', B', q', h1, h2, h3, h4⟩ := hq.exists_union hn hn1 hσ' hp isOpen_interior
    ((interior_subset.trans hK₁U).trans hUΩ) hK hKK₁ hσ₁s hP₁s hq₂s (fun x hx => by
      have hx := interior_subset hx
      have h1 := (hτσ x hx).self_of_nhds
      obtain ⟨h2, h3, -⟩ := hτv x hx
      refine ⟨by rw [← h1, hσ₁], ?_, by rw [hσ₁]; exact hP₁ _ _ h2 h3⟩
      rw [hσ₁]
      exact imQ_mul_spinorSMul h2 _)
    (fun x hx => by simpa only [(hτσ x (interior_subset hx)).self_of_nhds] using hq₂' x) key
  exact ⟨σ'', P', B', q', h1, h2, fun s y h => h3 s y fun h' => h (hK₁U (interior_subset h')), h4⟩

end SeibergWitten.VortexEnd
