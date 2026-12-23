/-
A small loop around a puncture in the skein algebra of the punctured surface.
-/
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurveTransfer
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.DiagramLoop
import Canon.Lemmas.Skein.NLinkEnds
import Canon.Lemmas.Skein.RogerYang.Quantum.KnotPull
import Canon.Lemmas.Skein.TangleStack
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Skein.CurveClass
import Canon.Surface.PeripheralAround

/-!
# A small loop around a puncture added to a link without ends

The flat loop of the puncture relation is turned into a vertical band around the puncture and
shrunk until its projection misses that of the link: then the union is the product of the link
with the class of a small loop around the puncture.

## Main results

* `Skein.RogerYang.exists_circle_of_isPunctureLoopUnion_pushLink`: the union as a product.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  {U : TopologicalSpace.Opens Sbar}

/-- A regular curve of period `2 π` stays regular with period `1`. -/
theorem mfderiv_comp_two_pi_mul_ne_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {f : ℝ → M}
    (hf : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) f t)
    (hf' : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f t ≠ 0) (σ : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun σ => f (2 * Real.pi * σ)) σ ≠ 0 := by
  have hm : HasFDerivAt (fun σ : ℝ => 2 * Real.pi * σ)
      ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ) σ := (hasFDerivAt_id σ).const_mul _
  intro h0
  have h1 := mfderiv_comp σ (hf (2 * Real.pi * σ)) hm.differentiableAt.mdifferentiableAt
  rw [show f ∘ (fun σ : ℝ => 2 * Real.pi * σ) = fun σ => f (2 * Real.pi * σ) from rfl,
    h0, mfderiv_eq_fderiv, hm.fderiv] at h1
  refine hf' (2 * Real.pi * σ) (ContinuousLinearMap.ext_ring ?_)
  have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f (2 * Real.pi * σ) ((2 * Real.pi) • (1 : ℝ)) = 0 :=
    (DFunLike.congr_fun h1 (1 : ℝ)).symm
  exact (smul_eq_zero.1 (((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f (2 * Real.pi * σ)).map_smul
    (2 * Real.pi) (1 : ℝ)).symm.trans h2)).resolve_left (by positivity)

/-- Two parameters of period `1` with the same point of the circle differ by an integer. -/
theorem exists_int_of_exp_two_pi_mul_eq {σ σ' : ℝ}
    (h : Circle.exp (2 * Real.pi * σ) = Circle.exp (2 * Real.pi * σ')) : ∃ k : ℤ, σ' = σ + k := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h.symm
  refine ⟨k, mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) ?_⟩
  linarith [mul_comm (k : ℝ) (2 * Real.pi)]

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- A band beside a link without ends gives a link. -/
theorem isLinkParam_append_band {n : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    (hc : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) c) (hcV : ∀ p ∈ bandSet c, p.1 ∉ V)
    {f : ℝ × ℝ → Sbar × ℝ} (hf : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => f)
    (hfV : ∀ p ∈ bandSet (fun _ : Fin 1 => f), p.1 ∉ V)
    (hd : Disjoint (bandSet c) (bandSet fun _ : Fin 1 => f))
    (a : Fin 0 → ℝ × ℝ → Sbar × ℝ) :
    IsLinkParam V (Fin.append c fun _ : Fin 1 => f) a := by
  refine ⟨TangleStack.isBandFamily_append hc hf hd, ?_, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ?_⟩
  · rw [TangleStack.bandSet_append]
    rintro p (h | h)
    exacts [hcV p h, hfV p h]
  · rw [arcBandSet, disjoint_iUnion_right]
    exact fun j => j.elim0

/-- **A puncture loop beside a link without ends.** -/
theorem exists_circle_of_isPunctureLoopUnion_pushLink (hU : ∀ x : U, x.1 ∉ V)
    (hU' : ∀ x, x ∉ V → x ∈ U) (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R]
    (A : Rˣ) {v : Sbar} (hv : v ∈ V) {K K' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U × ℝ)}
    (h : IsPunctureLoopUnion o v (pushLink hU K) (pushLink hU K')) :
    ∃ γ : C(Circle, U), Function.Injective γ ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
      Surface.IsPeripheralLoopAround V v (Subtype.val '' range γ) ∧
      Skein.SkeinModule.mk (thickenedOrientation (o.restrictOpens U)) R A K' =
        curveClass (o.restrictOpens U) R A (range γ) *
          Skein.SkeinModule.mk (thickenedOrientation (o.restrictOpens U)) R A K := by
  obtain ⟨φ, ⟨⟨hφs, hφo, hφi⟩, ψ, η, hη, hψ0, hφeq, hmem⟩, hdisj, hset⟩ := h
  obtain ⟨n, b, hb, hK⟩ := K.exists_bands
  set c : Fin n → ℝ × ℝ → Sbar × ℝ := fun i => pushPt ∘ b i
  have hcP : IsLinkParam V c Fin.elim0 := isLinkParam_pushPt hU hb _
  have hLc : (pushLink hU K).1 = bandSet c :=
    (congrArg (pushPt '' ·) hK).trans (bandSet_comp _ _).symm
  have hD : ∀ p, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) φ p) :=
    fun p => injective_mfderiv_of_preserves hφo p
  have hψs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ ψ := by
    refine ((contMDiff_fst.comp hφs).comp (contMDiff_iff_contDiff.2
      (?_ : ContDiff ℝ ∞ fun q : ℝ × ℝ => (!₂[q.1, q.2, 0] : EuclideanSpace ℝ (Fin 3))))).congr
      fun q => by simp [hφeq]
    rw [contDiff_piLp]
    intro i
    fin_cases i <;> simp <;> fun_prop
  -- the tilted bands in the ball
  have hG : ∀ a : ℝ, IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => φ ∘ tiltedBand a :=
    fun a => (isBandFamily_tiltedBand a).comp_of_injOn hφs
      (hφi.mono (bandSet_tiltedBand_subset_standardBall a)) (fun y _ => hD y)
      fun _ _ => BoundarylessManifold.isInteriorPoint
  have hGV : ∀ a : ℝ, ∀ p ∈ bandSet (fun _ : Fin 1 => φ ∘ tiltedBand a), p.1 ∉ V := by
    rintro a _ ⟨j, σ, t, ht, rfl⟩ hV
    obtain ⟨h0, h1⟩ := (hmem _ (tiltedBand_mem_standardBall a ht)).1 hV
    have hr := one_le_tiltedBand_radius (a := a) ht
    have e0 : (3 / 2 + t / 2 * Real.cos a) * Real.cos (2 * Real.pi * σ) = 0 := h0
    have e1 : (3 / 2 + t / 2 * Real.cos a) * Real.sin (2 * Real.pi * σ) = 0 := h1
    rcases mul_eq_zero.1 e0 with e0 | e0
    · linarith
    rcases mul_eq_zero.1 e1 with e1 | e1
    · linarith
    simpa [e0, e1] using Real.cos_sq_add_sin_sq (2 * Real.pi * σ)
  have hdd : ∀ f : ℝ × ℝ → Sbar × ℝ, bandSet (fun _ : Fin 1 => f) ⊆ φ '' standardBall →
      Disjoint (bandSet c) (bandSet fun _ : Fin 1 => f) := fun f hf =>
    hLc ▸ (hdisj.mono_left hf).symm
  have hGsub : ∀ a : ℝ, bandSet (fun _ : Fin 1 => φ ∘ tiltedBand a) ⊆ φ '' standardBall :=
    fun a => (bandSet_comp φ fun _ : Fin 1 => tiltedBand a).trans_subset
      (image_mono (bandSet_tiltedBand_subset_standardBall a))
  -- a radius at which the loop lies under no point of the link
  have hcont : Continuous ψ := hψs.continuous
  have hcl : IsClosed (Prod.fst '' (pushLink hU K).1) := by
    refine (IsCompact.image ?_ continuous_fst).isClosed
    change IsCompact (pushPt '' (K : Set (U × ℝ)))
    exact K.isCompact_coe.image contMDiff_pushPt.continuous
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ q : ℝ × ℝ, dist q (0, 0) < δ →
      ψ q ∉ Prod.fst '' (pushLink hU K).1 := by
    have h0 : ψ (0, 0) ∉ Prod.fst '' (pushLink hU K).1 := by
      rintro ⟨p, ⟨x, -, rfl⟩, hp⟩
      exact hU x.1 (by rw [show (x.1 : Sbar) = ψ (0, 0) from hp, hψ0]; exact hv)
    exact Metric.mem_nhds_iff.1
      (hcont.continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds h0))
  set ε := min (δ / 2) (3 / 2)
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε2 : ε ≤ 3 / 2 := min_le_right _ _
  -- the circles
  set pt : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun l σ =>
    !₂[l * Real.cos σ, l * Real.sin σ, 0]
  have hptball : ∀ l : ℝ, 0 ≤ l → l ≤ 3 / 2 → ∀ σ, pt l σ ∈ standardBall := fun l hl hl' σ k => by
    fin_cases k <;> simp [pt, abs_mul, abs_of_nonneg hl] <;>
      nlinarith [Real.abs_cos_le_one σ, Real.abs_sin_le_one σ, abs_nonneg (Real.cos σ),
        abs_nonneg (Real.sin σ)]
  set crc : ℝ → ℝ → Sbar := fun l σ => ψ (l * Real.cos σ, l * Real.sin σ)
  have hcrcφ : ∀ l σ, φ (pt l σ) = (crc l σ, η 0) := fun l σ => by simp [hφeq, pt, crc]
  have hcrcV : ∀ l : ℝ, 0 < l → l ≤ 3 / 2 → ∀ σ, crc l σ ∉ V := fun l hl hl' σ hV => by
    have h := hmem _ (hptball l hl.le hl' σ)
    rw [hcrcφ] at h
    obtain ⟨h0, h1⟩ := h.1 hV
    simp [pt, hl.ne'] at h0 h1
    nlinarith [Real.cos_sq_add_sin_sq σ]
  have hcrcs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun q : ℝ × ℝ => crc q.1 q.2 :=
    hψs.comp (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ ∞
      fun q : ℝ × ℝ => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)))
  have hcrcimm : ∀ l : ℝ, l ≠ 0 → ∀ σ, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (crc l) σ ≠ 0 := fun l hl σ h0 => by
    have hs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (crc l) :=
      hcrcs.comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id) :
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (l, t))
    have hp : ContDiff ℝ ∞ (pt l) := by
      rw [contDiff_piLp]
      intro i
      fin_cases i <;> simp [pt] <;> fun_prop
    have h1 := mfderiv_comp σ (hφs.mdifferentiableAt (by simp))
      (hp.contMDiff.mdifferentiableAt (x := σ) (by simp))
    rw [show φ ∘ pt l = fun t => (crc l t, η 0) from funext (hcrcφ l), mfderiv_eq_fderiv] at h1
    have h2 := mfderiv_prodMk (hs.mdifferentiableAt (x := σ) (by simp))
      (mdifferentiableAt_const (c := η 0) : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ => η 0) σ)
    rw [h2] at h1
    have h3 := DFunLike.congr_fun h1 (1 : ℝ)
    have h4 : fderiv ℝ (pt l) σ 1 = !₂[-(l * Real.sin σ), l * Real.cos σ, 0] := by
      refine (fderiv_apply_one_eq_deriv).trans ?_
      refine HasDerivAt.deriv (Knot.hasDerivAt_euclidean_iff.2 fun i => ?_)
      fin_cases i
      · simpa [pt] using (Real.hasDerivAt_cos σ).const_mul l
      · simpa [pt] using (Real.hasDerivAt_sin σ).const_mul l
      · simpa [pt] using hasDerivAt_const σ (0 : ℝ)
    have h5 : fderiv ℝ (pt l) σ 1 = 0 := by
      refine hD (pt l σ) ((h3.symm.trans ?_).trans (map_zero _).symm)
      rw [h0, mfderiv_const]
      rfl
    rw [h4] at h5
    have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h5
    have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h5
    simp [hl] at e0 e1
    nlinarith [Real.cos_sq_add_sin_sq σ]
  have hcrcinj : ∀ l : ℝ, 0 < l → l ≤ 3 / 2 → ∀ σ σ', crc l σ = crc l σ' →
      Circle.exp σ = Circle.exp σ' := fun l hl hl' σ σ' h => by
    have h' := hφi (hptball l hl.le hl' σ) (hptball l hl.le hl' σ')
      (by rw [hcrcφ, hcrcφ, h])
    have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h'
    have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h'
    simp [pt, hl.ne'] at e0 e1
    exact Circle.ext (Complex.ext (by simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using e0)
      (by simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using e1))
  -- the vertical bands of radius between `ε` and `3 / 2`
  set a := η (-(1 / 2))
  set d := η (1 / 2)
  have had : a < d := hη (by norm_num)
  set vb : ℝ → ℝ × ℝ → Sbar × ℝ := fun l =>
    verticalBand (fun σ => crc l (2 * Real.pi * σ)) (fun _ => (a + d) / 2) ((d - a) / 2) with hvb
  have hlam : ∀ r ∈ Icc (0 : ℝ) 1, 0 < (1 - r) * (3 / 2) + r * ε ∧
      (1 - r) * (3 / 2) + r * ε ≤ 3 / 2 := fun r hr =>
    ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩
  have hvbfam : ∀ l : ℝ, 0 < l → l ≤ 3 / 2 →
      IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => vb l := fun l hl hl' => by
    refine isBandFamily_verticalBand_const (γ := fun _ σ => crc l (2 * Real.pi * σ))
      (m := fun _ => (a + d) / 2) (r := fun _ => (d - a) / 2) (fun _ => by linarith)
      (fun _ => hcrcs.comp (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ ∞
        fun σ : ℝ => (l, 2 * Real.pi * σ)))) (fun _ σ => ?_) (fun _ σ => ?_)
      (fun _ σ σ' h => ?_) (fun i j hij => absurd (Subsingleton.elim i j) hij)
      fun _ _ => BoundarylessManifold.isInteriorPoint
    · simp [crc, mul_add]
    · exact mfderiv_comp_two_pi_mul_ne_zero (fun t => (hcrcs.comp (contMDiff_iff_contDiff.2
        (contDiff_const.prodMk contDiff_id) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        fun t : ℝ => (l, t))).mdifferentiableAt (by simp)) (hcrcimm l hl.ne') σ
    · exact exists_int_of_exp_two_pi_mul_eq (hcrcinj l hl hl' _ _ h)
  have hvbset : ∀ l : ℝ, bandSet (fun _ : Fin 1 => vb l) = range (crc l) ×ˢ Icc a d := fun l => by
    rw [hvb, bandSet_verticalBand_const_const (fun _ : Fin 1 => fun σ => crc l (2 * Real.pi * σ))
      ((a + d) / 2) (r := (d - a) / 2) (by linarith)]
    have e1 : range (fun σ : ℝ => crc l (2 * Real.pi * σ)) = range (crc l) :=
      Function.Surjective.range_comp (f := fun σ : ℝ => 2 * Real.pi * σ)
        (fun y => ⟨y / (2 * Real.pi), mul_div_cancel₀ y (by positivity)⟩) (crc l)
    rw [iUnion_const, e1]
    congr 1
    ring_nf
  have hηs : Continuous η := by
    refine (continuous_snd.comp (hφs.continuous.comp (?_ : Continuous fun z : ℝ =>
      (!₂[0, 0, z] : EuclideanSpace ℝ (Fin 3))))).congr fun z => by simp [hφeq]
    fun_prop
  have hvbsub : ∀ l : ℝ, 0 < l → l ≤ 3 / 2 →
      bandSet (fun _ : Fin 1 => vb l) ⊆ φ '' standardBall := fun l hl hl' => by
    rw [hvbset]
    rintro ⟨x, y⟩ ⟨⟨σ, rfl⟩, hy⟩
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc (by norm_num) hηs.continuousOn hy
    refine ⟨!₂[l * Real.cos σ, l * Real.sin σ, z], fun k => ?_, by simp [hφeq, crc]⟩
    fin_cases k
    · simpa [pt] using hptball l hl.le hl' σ 0
    · simpa [pt] using hptball l hl.le hl' σ 1
    · simpa using abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hvbV : ∀ l : ℝ, 0 < l → l ≤ 3 / 2 → ∀ p ∈ bandSet (fun _ : Fin 1 => vb l), p.1 ∉ V :=
    fun l hl hl' p hp => by
      rw [hvbset] at hp
      obtain ⟨⟨σ, hσ⟩, -⟩ := hp
      exact hσ ▸ hcrcV l hl hl' σ
  have hpi : bandSet (fun _ : Fin 1 => φ ∘ tiltedBand (Real.pi / 2)) =
      bandSet (fun _ : Fin 1 => vb (3 / 2)) := by
    rw [show bandSet (fun _ : Fin 1 => φ ∘ tiltedBand (Real.pi / 2)) =
        φ '' bandSet (fun _ : Fin 1 => tiltedBand (Real.pi / 2)) from bandSet_comp φ _,
      bandSet_tiltedBand_pi_div_two, hvbset]
    ext ⟨x, y⟩
    constructor
    · rintro ⟨p, ⟨hp, hz⟩, e⟩
      rw [hφeq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have hn : ‖(⟨p 0, p 1⟩ : ℂ)‖ = 3 / 2 := by
        rw [Complex.norm_def, Complex.normSq_mk, hp, show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      refine ⟨⟨Complex.arg ⟨p 0, p 1⟩, ?_⟩, hη.monotone (abs_le.1 hz).1,
        hη.monotone (abs_le.1 hz).2⟩
      simp only [crc]
      rw [← hn, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
    · rintro ⟨⟨σ, rfl⟩, hy⟩
      obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc (by norm_num) hηs.continuousOn hy
      refine ⟨!₂[3 / 2 * Real.cos σ, 3 / 2 * Real.sin σ, z], ⟨?_, abs_le.2 hz⟩, by
        simp [hφeq, crc]⟩
      simp
      nlinarith [Real.cos_sq_add_sin_sq σ]
  -- the two isotopies
  let L₂ : Link V := ⟨bandSet c ∪ bandSet (fun _ : Fin 1 => vb (3 / 2)), _, _, _, Fin.elim0,
    isLinkParam_append_band hcP.1 hcP.2.1 (hvbfam _ (by norm_num) le_rfl)
      (hvbV _ (by norm_num) le_rfl) (hdd _ (hvbsub _ (by norm_num) le_rfl)) _,
    by rw [bandSystemSet_fin_zero_right, TangleStack.bandSet_append]⟩
  let L₃ : Link V := ⟨bandSet c ∪ bandSet (fun _ : Fin 1 => vb ε), _, _, _, Fin.elim0,
    isLinkParam_append_band hcP.1 hcP.2.1 (hvbfam _ hε hε2) (hvbV _ hε hε2)
      (hdd _ (hvbsub _ hε hε2)) _,
    by rw [bandSystemSet_fin_zero_right, TangleStack.bandSet_append]⟩
  have happ : ∀ F : ℝ → ℝ × ℝ → Sbar × ℝ,
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × ℝ × ℝ => F q.1 q.2) →
      ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ =>
        (Fin.append c fun _ : Fin 1 => F q.1) i q.2 := fun F hF i => by
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact (hcP.1.1 i).comp (contMDiff_iff_contDiff.2 contDiff_snd)
    | right i => simpa only [Fin.append_right] using hF
  have e1 : LinkClass.mk (pushLink hU K') = LinkClass.mk L₂ := by
    refine Quot.sound ⟨n + 1, 0, fun r => Fin.append c fun _ : Fin 1 => φ ∘ tiltedBand
      (r * (Real.pi / 2)), fun _ => Fin.elim0,
      ⟨happ (fun r => φ ∘ tiltedBand (r * (Real.pi / 2))) ?_, fun j => j.elim0⟩,
      fun r _ => isLinkParam_append_band hcP.1 hcP.2.1 (hG _) (hGV _) (hdd _ (hGsub _)) _, ?_, ?_⟩
    · exact hφs.comp (contMDiff_iff_contDiff.2 (contDiff_tiltedBand.comp
        (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1 * (Real.pi / 2), q.2))))
    · rw [bandSystemSet_fin_zero_right, TangleStack.bandSet_append, zero_mul, ← hLc,
        show bandSet (fun _ : Fin 1 => φ ∘ tiltedBand 0) =
          φ '' bandSet (fun _ : Fin 1 => tiltedBand 0)
          from bandSet_comp φ _, bandSet_tiltedBand_zero]
      exact hset
    · rw [bandSystemSet_fin_zero_right, TangleStack.bandSet_append, one_mul, hpi]
  have e2 : LinkClass.mk L₂ = LinkClass.mk L₃ := by
    refine Quot.sound ⟨n + 1, 0, fun r => Fin.append c fun _ : Fin 1 =>
      vb ((1 - r) * (3 / 2) + r * ε), fun _ => Fin.elim0,
      ⟨happ (fun r => vb ((1 - r) * (3 / 2) + r * ε)) ?_, fun j => j.elim0⟩,
      fun r hr => isLinkParam_append_band hcP.1 hcP.2.1 (hvbfam _ (hlam r hr).1 (hlam r hr).2)
        (hvbV _ (hlam r hr).1 (hlam r hr).2) (hdd _ (hvbsub _ (hlam r hr).1 (hlam r hr).2)) _,
      ?_, ?_⟩
    · exact contMDiff_verticalBand_family (γ := fun q : ℝ × ℝ =>
          crc ((1 - q.1) * (3 / 2) + q.1 * ε) (2 * Real.pi * q.2))
        (hcrcs.comp (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
          ((1 - q.1) * (3 / 2) + q.1 * ε, 2 * Real.pi * q.2))))
        (h := fun _ => (a + d) / 2) contDiff_const (r := fun _ => (d - a) / 2) contDiff_const
    · rw [bandSystemSet_fin_zero_right, TangleStack.bandSet_append]
      simp [L₂]
    · rw [bandSystemSet_fin_zero_right, TangleStack.bandSet_append]
      simp [L₃]
  -- the small loop in `U`
  have hcirc : ∀ z : Circle, (ε * (z : ℂ).re, ε * (z : ℂ).im) =
      (ε * Real.cos (Complex.arg z), ε * Real.sin (Complex.arg z)) := fun z => by
    rw [Complex.cos_arg z.coe_ne_zero, Complex.sin_arg, Circle.norm_coe, div_one, div_one]
  let γ : C(Circle, U) := ⟨fun z => ⟨ψ (ε * (z : ℂ).re, ε * (z : ℂ).im), hU' _ (by
      rw [hcirc]; exact hcrcV ε hε hε2 _)⟩, by fun_prop⟩
  have hγexp : ∀ t, (γ (Circle.exp t) : Sbar) = crc ε t := fun t => by
    simp [γ, crc, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hγsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t : ℝ => γ (Circle.exp t) :=
    (ContMDiff.subtypeVal_comp_iff U _).1 ((hcrcs.comp (contMDiff_iff_contDiff.2
      (contDiff_const.prodMk contDiff_id) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      fun t : ℝ => (ε, t))).congr hγexp)
  have hγinj : Function.Injective γ := fun z z' h => by
    rw [← Circle.exp_arg z, ← Circle.exp_arg z'] at h ⊢
    exact hcrcinj ε hε hε2 _ _ (by rw [← hγexp, ← hγexp, h])
  have hγimm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0 :=
    fun t h0 => by
      refine hcrcimm ε hε.ne' t ?_
      have h1 := mfderiv_comp t ((contMDiff_subtype_val (n := 1) (U := U)).mdifferentiableAt
        (x := γ (Circle.exp t)) one_ne_zero) (hγsm.mdifferentiableAt (x := t) (by simp))
      rw [h0, ContinuousLinearMap.comp_zero] at h1
      rw [show Subtype.val ∘ (fun t : ℝ => γ (Circle.exp t)) = crc ε from funext hγexp] at h1
      exact h1
  have hrange : Subtype.val '' range γ = range (crc ε) := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨Complex.arg z, (hγexp _).symm.trans (by rw [Circle.exp_arg])⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, hγexp t⟩
  have hdisc : ∀ z : Metric.closedBall (0 : ℂ) 1,
      (!₂[ε * (z : ℂ).re, ε * (z : ℂ).im, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall :=
      fun z => by
    have hn : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have h0 := (Complex.abs_re_le_norm (z : ℂ)).trans hn
    have h1 := (Complex.abs_im_le_norm (z : ℂ)).trans hn
    intro k
    fin_cases k <;> simp [abs_mul, abs_of_pos hε] <;>
      nlinarith [abs_nonneg (z : ℂ).re, abs_nonneg (z : ℂ).im]
  refine ⟨γ, hγinj, hγsm, hγimm, ⟨hv, fun z => ψ (ε * (z : ℂ).re, ε * (z : ℂ).im), ?_, ?_, ?_, ?_⟩,
    ?_⟩
  rotate_right
  · -- the product
    obtain ⟨C, hC⟩ := KCF.exists_framedLink_range (I := 𝓡 2) γ hγinj hγsm hγimm
      fun _ => BoundarylessManifold.isInteriorPoint
    obtain ⟨K₃, hK₃⟩ := exists_pushLink_eq hU hU' L₃ (by
      rintro p (hp | hp)
      exacts [hcP.2.1 p hp, hvbV _ hε hε2 p hp])
    have hiso := isotopicB_of_mk_pushLink_eq hU hU' ((e1.trans e2).trans (by rw [hK₃]))
    rw [Skein.SkeinModule.mk_eq_of_isotopic _ R A hiso, curveClass, inwardCopy_of_boundaryless,
      ← hC, FramedLink.ofSet_coe]
    -- a copy of the loop at the heights of the band
    obtain ⟨k, β, hβ, hβset⟩ := exists_isBandFamily_iUnion_prod_Icc (I := 𝓡 2)
      (γ := fun _ : Fin 1 => fun σ : ℝ => γ (Circle.exp (2 * Real.pi * σ))) (a := fun _ => a)
      (b := fun _ => d) (fun _ => had)
      (fun _ => hγsm.comp (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ ∞
        fun σ : ℝ => 2 * Real.pi * σ)))
      (fun _ σ => by simp [mul_add])
      (fun _ σ => mfderiv_comp_two_pi_mul_ne_zero
        (fun t => hγsm.mdifferentiableAt (by simp)) hγimm σ)
      (fun _ σ σ' h => exists_int_of_exp_two_pi_mul_eq (hγinj h))
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      fun _ _ => BoundarylessManifold.isInteriorPoint
    have hrange' : range (fun σ : ℝ => γ (Circle.exp (2 * Real.pi * σ))) = range γ :=
      Function.Surjective.range_comp (f := fun σ : ℝ => Circle.exp (2 * Real.pi * σ))
        (fun z => ⟨Complex.arg z / (2 * Real.pi), by
          dsimp only
          rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩) γ
    let C' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U × ℝ) := ⟨range γ ×ˢ Icc a d, k, β, hβ, by
      rw [← hβset, iUnion_const, hrange']⟩
    have hCC : C'.BandIsotopic C := FramedLink.bandIsotopic_of_iUnion_prod_Icc
      (γ := fun _ : Fin 1 => fun σ : ℝ => γ (Circle.exp (2 * Real.pi * σ))) (a := fun _ => a)
      (b := fun _ => d) (a' := fun _ => -1) (b' := fun _ => 1) (fun _ => had)
      (fun _ => by norm_num)
      (fun _ => hγsm.comp (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ ∞
        fun σ : ℝ => 2 * Real.pi * σ)))
      (fun _ σ => by simp [mul_add])
      (fun _ σ => mfderiv_comp_two_pi_mul_ne_zero
        (fun t => hγsm.mdifferentiableAt (by simp)) hγimm σ)
      (fun _ σ σ' h => exists_int_of_exp_two_pi_mul_eq (hγinj h))
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun _ _ => BoundarylessManifold.isInteriorPoint)
      (by rw [iUnion_const, hrange']; rfl) (by rw [iUnion_const, hrange']; exact hC)
    rw [← Skein.SkeinModule.mk_eq_of_isotopic _ R A hCC.isotopic]
    refine (SkeinAlgebra.mk_mul_mk_of_disjoint (o.restrictOpens U) R A ?_ ?_).symm
    · rw [disjoint_left]
      rintro _ ⟨⟨x, y⟩, ⟨hx, -⟩, rfl⟩ ⟨q, hq, e⟩
      have hx' : (x : Sbar) ∈ range (crc ε) := hrange ▸ mem_image_of_mem _ hx
      obtain ⟨σ, hσ⟩ := hx'
      refine hδ' (ε * Real.cos σ, ε * Real.sin σ) ?_ ⟨pushPt q, ⟨q, hq, rfl⟩, ?_⟩
      · have hεδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_mul, abs_mul,
          abs_of_pos hε]
        exact max_lt ((mul_le_of_le_one_right hε.le (Real.abs_cos_le_one σ)).trans_lt hεδ)
          ((mul_le_of_le_one_right hε.le (Real.abs_sin_le_one σ)).trans_lt hεδ)
      · change (q.1 : Sbar) = crc ε σ
        exact (congrArg Subtype.val e).trans hσ.symm
    · refine injective_pushPt.image_injective ?_
      have hK₃' : pushPt '' (K₃ : Set (U × ℝ)) = L₃.1 := congrArg Subtype.val hK₃
      rw [hK₃', image_union, union_comm]
      change bandSet c ∪ _ = (pushLink hU K).1 ∪ _
      rw [hLc, hvbset, ← hrange]
      congr 1
      ext ⟨x, y⟩
      constructor
      · rintro ⟨⟨x', hx', rfl⟩, hy⟩
        exact ⟨(x', y), ⟨hx', hy⟩, rfl⟩
      · rintro ⟨⟨x', y'⟩, ⟨hx', hy⟩, e⟩
        cases e
        exact ⟨⟨x', hx', rfl⟩, hy⟩
  · refine (Continuous.isClosedEmbedding (by fun_prop) fun z z' e => ?_).isEmbedding
    have h' := hφi (x₁ := !₂[ε * (z : ℂ).re, ε * (z : ℂ).im, 0])
      (x₂ := !₂[ε * (z' : ℂ).re, ε * (z' : ℂ).im, 0]) (hdisc z) (hdisc z')
      (by simpa [hφeq] using e)
    have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h'
    have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h'
    simp [hε.ne'] at e0 e1
    exact Subtype.ext (Complex.ext e0 e1)
  · rw [hrange]
    ext x
    constructor
    · rintro ⟨z, hz : ‖(z : ℂ)‖ = 1, rfl⟩
      exact ⟨Complex.arg z, by
        simp only [crc]
        rw [← Complex.norm_mul_cos_arg (z : ℂ), ← Complex.norm_mul_sin_arg (z : ℂ), hz, one_mul,
          one_mul]⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨⟨(Circle.exp σ : ℂ), by simp⟩, by simp, by
        simp [crc, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]⟩
  · exact ⟨⟨0, by simp⟩, by simp, by simpa using hψ0⟩
  · rintro x ⟨⟨z, rfl⟩, hx⟩
    have h := (hmem _ (hdisc z)).1 (by simpa [hφeq] using hx)
    simp [hε.ne'] at h
    simp [show (z : ℂ) = 0 from Complex.ext h.1 h.2, hψ0]

end Skein.RogerYang
