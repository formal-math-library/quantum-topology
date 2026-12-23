/-
From the official frames of the discs of a diagram to the frames of the collars.
-/
import Canon.Lemmas.FloerApplications.Signs.Coordinates.TorusHomotopy
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.StillDisc
import Canon.Lemmas.FloerAnalysis.SquareStrip.CollarEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarFrames

/-!
# Official frames and collars

The sign of a disc in Heegaard Floer homology is defined with complex linear frames along the strip
that are standard at the corners. For the surface of the disc one wants frames whose vectors move
one point each near the edges. There is a path from the one frame to the other, with limits at the
ends that depend on the corners alone.

## Main result

* `SeibergWitten.HeegaardPlug.exists_framedTori_collar`: **the path to the frames of the collars**.
-/

open FarFloer.Signs FloerAnalysis FloerAnalysis.BP FloerAnalysis.Orientation HeegaardFloer Set
open HeegaardFloer.CurveFamily SymmetricProductSpace
open scoped ContDiff Function Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ}

omit [RiemannSurface S] [Nonempty S] in
/-- The weights for which the frames of the collars are orthonormal for the two-form. -/
theorem IsSqueeze.isCollarWeight {w δ : ℝ} {P : ℂ → S} {ν : ℂ × ℝ → ℂ} (h : IsSqueeze w δ P ν) :
    IsCollarWeight w δ fun z => (√(ν (z, 0)).im)⁻¹ where
  contDiffOn := by
    have h1 : ContDiffOn ℝ ∞ (fun z => (ν (z, 0)).im) {z | |z.im| < δ} :=
      Complex.imCLM.contDiff.comp_contDiffOn (h.contDiffOn.comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun z hz => ⟨hz, mem_univ _⟩)
    exact (h1.sqrt fun z hz => (h.im_pos z 0 hz).ne').inv fun z hz =>
      (Real.sqrt_pos.2 (h.im_pos z 0 hz)).ne'
  pos z hz := inv_pos.2 (Real.sqrt_pos.2 (h.im_pos z 0 hz))
  add_period z := by rw [h.add_period]

omit [RiemannSurface S] [Nonempty S] in
/-- The vectors of the frames of the collars, in the coordinates of the collars. -/
theorem IsSqueeze.discDeriv_apply {w δ : ℝ} {P : ℂ → S} {ν : ℂ × ℝ → ℂ} (h : IsSqueeze w δ P ν)
    {z : ℂ} (hz : |z.im| < δ) (k : ℝ) (y : ℂ) :
    discDeriv P z (k • (y.re + y.im * ν (z, 0)) : ℂ) = k * discDeriv P z 1 * y := by
  have h1 : discDeriv P z (ν (z, 0)) = Complex.I * discDeriv P z 1 :=
    h.mfderiv_apply z 0 hz (by norm_num)
  have h2 : (y.re + y.im * ν (z, 0) : ℂ) = y.re • (1 : ℂ) + y.im • ν (z, 0) := by simp
  rw [map_smul, h2, map_add, map_smul, map_smul, h1]
  simp only [Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im y]
  ring

/-- A frame of the torus and the frame of the collars along an edge. -/
private theorem exists_edge {C : Fin g → Set S} {w δ : ℝ} {P : Fin g → ℂ → S} {c : Fin g → ℂ → ℝ}
    (hP : ∀ i, IsCollar (C i) w δ (P i)) (hC : Pairwise (Disjoint on C)) (hw : 0 < w) (hδ : 0 < δ)
    (hc : ∀ i, IsCollarWeight w δ (c i))
    {K f : SymmetricProductSpace S g → (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)}
    (hK : ∀ z : Fin g → ℂ, (∀ i, |(z i).im| < δ) →
      K (SymmetricProductSpace.mk fun i => P i (z i)) = tupleFrame P c z)
    {M : ℝ → (Fin g → Circle) → Matrix (Fin g) (Fin g) ℝ} (hM : IsMatrixHomotopy M)
    (hf : ∀ x, f x = torusFrame (fun i => collarCircle w (P i))
      (torusParam (fun i => collarCircle w (P i)) x)
        (M 1 (torusParam (fun i => collarCircle w (P i)) x))) :
    ∃ l : SymmetricProductSpace S g → ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ),
      (∀ x ∈ torus C, IsRealHomotopy (fun p => l x p.1) (l x) (l x) fun _ =>
        Ring.inverse ((K x).restrictScalars ℝ) * (f x).restrictScalars ℝ) ∧
      ∀ {T T' : Set (SymmetricProductSpace S g)} {x y : SymmetricProductSpace S g}
        {φ : WhitneyClass T T' x y} {r : StripRep g (SymmetricProductSpace S g)} {e : ℝ}
        {G : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}, r.IsOver φ → e ∈ Icc (0 : ℝ) 1 →
        (∀ t, r.map (e, t) ∈ torus C) → x ∈ torus C → y ∈ torus C →
        (∀ t v, r.frame (e, t) (G t v) = f (r.map (e, t)) v) →
        ∃ V, IsRealHomotopy V (l x) (l y) fun t => Ring.inverse (frameAlong r K (e, t)) * G t := by
  have hcf := isCurveFamily_collarCircle hP hC hw.ne' hδ
  have hr : range ∘ (fun i => collarCircle w (P i)) = C := funext fun i =>
    (hP i).range_collarCircle hδ hw.ne'
  obtain ⟨hρ, hρs⟩ := contDiff_collarFactor hc hδ hw
  let N (s : ℝ) (σ : Fin g → Circle) := Matrix.diagonal
    (fun i => 1 - s + s * (collarFactor w c σ i)⁻¹) * M s σ
  have hN : IsMatrixHomotopy N := hM.diagonal_mul (ρ := fun σ i => (collarFactor w c σ i)⁻¹)
    (contDiff_pi.2 fun i => ((contDiff_pi.1 hρs i).inv fun φ => (hρ _ i).ne'))
      fun σ i => inv_pos.2 (hρ σ i)
  let l (x : SymmetricProductSpace S g) (s : ℝ) := ofMatrix
    ((N s (torusParam (fun i => collarCircle w (P i)) x)).map fun x : ℝ => (x : ℂ))
  -- the two frames on the torus
  have hl {x : SymmetricProductSpace S g} (hx : x ∈ torus C) :
      Function.Bijective (K x) ∧ ∀ v, K x (l x 1 v) = f x v := by
    obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus (c := fun i => collarCircle w (P i)) (by rwa [hr])
    have hpar := torusParam_apply hcf σ
    have hK1 : K (SymmetricProductSpace.mk fun i => collarCircle w (P i) (σ i)) =
        torusFrame (fun i => collarCircle w (P i)) σ (Matrix.diagonal (collarFactor w c σ)) := by
      rw [← tupleFrame_arg hP hδ hw.ne', ← hK _ fun i => by rwa [Complex.ofReal_im, abs_zero]]
      rfl
    have h4 : Matrix.diagonal (collarFactor w c σ) * N 1 σ = M 1 σ := by
      simp only [N]
      rw [← mul_assoc, Matrix.diagonal_mul_diagonal]
      simp [(hρ σ _).ne']
    refine ⟨?_, fun v => ?_⟩
    · rw [hK1]
      refine bijective_torusFrame hcf _ ?_
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => (hρ σ i).ne'
    · rw [hf, hpar, ← h4, hK1, torusFrame_apply, torusFrame_apply, ofMatrix_apply,
        Matrix.mulVec_mulVec, hpar]
      exact congrArg (fun A : Matrix (Fin g) (Fin g) ℂ => IndexBridge.torusVector
        SymmetricProductSpace.mk (fun i => collarCircle w (P i)) σ (A.mulVec v))
          (Matrix.map_mul (f := Complex.ofRealHom)).symm
  refine ⟨l, fun x hx => ?_, ?_⟩
  · have h1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := isRealMap_ofMatrix
      (hN.det_ne_zero s hs (torusParam (fun i => collarCircle w (P i)) x))
    have h2 : ContDiff ℝ ∞ (l x) := contDiff_ofMatrix fun i j => by
      have h2 := (hN.contDiff i j).comp (contDiff_id.prodMk (contDiff_const (c := fun k =>
        Complex.arg (torusParam (fun i => collarCircle w (P i)) x k))))
      simp only [Function.comp_def, Circle.exp_arg] at h2
      exact Complex.ofRealCLM.contDiff.comp h2
    obtain ⟨hb, h3⟩ := hl hx
    have hu : IsUnit ((K x).restrictScalars ℝ) := ContinuousLinearMap.isUnit_iff_bijective.2 hb
    exact {
      contDiffOn := (h2.comp contDiff_fst).contDiffOn
      isUnit := fun p hp => (h1 p.1 hp.1).isUnit
      commute := fun p hp => (h1 p.1 hp.1).commute
      mem_realVectors := fun p hp v hv =>
        ⟨(h1 p.1 hp.1).mem_realVectors v hv, (h1 p.1 hp.1).inverse.mem_realVectors v hv⟩
      left := .of_fst h2.contDiffOn _
      right := .of_fst h2.contDiffOn _
      isUnit_end := fun s hs => ⟨(h1 s hs).isUnit, (h1 s hs).isUnit⟩
      zero := fun t => by simp [l, hN.zero]
      one := fun t => by
        rw [← show (K x).restrictScalars ℝ * l x 1 = (f x).restrictScalars ℝ from
          ContinuousLinearMap.ext h3, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul] }
  intro T T' x y φ r e G hro he hT hx hy hG
  refine ⟨_, { isRealHomotopy_ofMatrix hcf (fun k => (hP k).contMDiff_collarCircle hδ) hN hro he
    (by rwa [hr]) (by rwa [hr]) (by rwa [hr]) with one := fun t => ?_ }⟩
  obtain ⟨h1, h2⟩ := hro.2.1 (e, t) ⟨he, mem_univ _⟩
  obtain ⟨hb, h3⟩ := hl (hT t)
  have hu : IsUnit (frameAlong r K (e, t)) := by
    have h3 : IsUnit (r.coframe (e, t)) := ⟨⟨_, r.frame (e, t), h2, h1⟩, rfl⟩
    exact h3.mul (ContinuousLinearMap.isUnit_iff_bijective.2 hb)
  have h5 : frameAlong r K (e, t) * l (r.map (e, t)) 1 = G t := by
    ext v : 1
    show r.coframe (e, t) (K (r.map (e, t)) (l (r.map (e, t)) 1 v)) = G t v
    rw [h3, ← hG]
    exact DFunLike.congr_fun h2 _
  rw [← h5, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

omit [RiemannSurface S] [Nonempty S] in
/-- The torus of the curves is in the collars. -/
theorem torus_subset_collarTuples {C : Fin g → Set S} {w δ : ℝ} {P : Fin g → ℂ → S}
    (hP : ∀ i, IsCollar (C i) w δ (P i)) (hδ : 0 < δ) : torus C ⊆ collarTuples P δ := by
  rintro _ ⟨p, hp, rfl⟩
  choose z hz hzp using fun i => (hP i).subset (hp i)
  exact ⟨z, fun i => by rwa [show (z i).im = 0 from hz i, abs_zero],
    congrArg SymmetricProductSpace.mk (funext hzp)⟩

/-- **From the official frames to the collars.** The tori of two crossing families have frames that
define the official signs, and each gauge of a strip for these frames is joined to a frame whose
vectors move one point each near the edges, in the collar of the point and in the direction of the
curve. The limits of the path depend on the corners and on the turns of the gauge alone. -/
theorem exists_framedTori_collar {a b : Fin g → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) {w δ : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    {P Q : Fin g → ℂ → S} (hP : ∀ i, IsCollar (range (a i)) w δ (P i))
    (hQ : ∀ i, IsCollar (range (b i)) w δ (Q i))
    (hPd : Pairwise (Disjoint on fun i => P i '' {z | |z.im| < δ}))
    (hQd : Pairwise (Disjoint on fun i => Q i '' {z | |z.im| < δ})) {c c' : Fin g → ℂ → ℝ}
    (hc : ∀ i, IsCollarWeight w δ (c i)) (hc' : ∀ i, IsCollarWeight w δ (c' i)) :
    ∃ F : FramedTori (d := g) (torus (range ∘ a)) (torus (range ∘ b)), F.ExtendsLocally ∧
      IsCoordinateFrame (torus (range ∘ a)) F.frameα ∧
      IsCoordinateFrame (torus (range ∘ b)) F.frameβ ∧
      ∀ ℓ : ℝ, 0 < ℓ → 10 * ℓ ≤ 1 →
        ∃ C : SymmetricProductSpace S g → ℝ → ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ),
        (∀ x ∈ torus (range ∘ a) ∩ torus (range ∘ b), IsCollarEnd (C x)) ∧
        ∀ {x y : SymmetricProductSpace S g}
          {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y}
          {r : StripRep g (SymmetricProductSpace S g)} {k : ℤ}
          {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}, r.IsOver φ → IsGauge F r x y k G →
          (∀ p ∈ strip, p.1 ≤ 4 * ℓ → r.map p ∈ collarTuples Q δ) →
          (∀ p ∈ strip, 1 - 4 * ℓ ≤ p.1 → r.map p ∈ collarTuples P δ) →
          ∃ W : ℝ → ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ),
            IsFramePath W (turnedCollar (C x) 0) (turnedCollar (C y) k) ∧
            (∀ p ∈ strip, W 0 p = 1) ∧
            (∀ p ∈ strip, p.1 ≤ ℓ → ∀ z : Fin g → ℂ, (∀ i, |(z i).im| < δ) →
              r.map p = SymmetricProductSpace.mk (fun i => Q i (z i)) →
                ∀ v, r.frame p (G p (W 1 p v)) = tupleFrame Q c' z v) ∧
            ∀ p ∈ strip, 1 - ℓ ≤ p.1 → ∀ z : Fin g → ℂ, (∀ i, |(z i).im| < δ) →
              r.map p = SymmetricProductSpace.mk (fun i => P i (z i)) →
                ∀ v, r.frame p (G p (W 1 p v)) = tupleFrame P c z v := by
  have ha' := isCurveFamily_collarCircle hP ha.disjoint hw.ne' hδ
  have hb' := isCurveFamily_collarCircle hQ hb.disjoint hw.ne' hδ
  have hra : range ∘ (fun i => collarCircle w (P i)) = range ∘ a := funext fun i =>
    (hP i).range_collarCircle hδ hw.ne'
  have hrb : range ∘ (fun i => collarCircle w (Q i)) = range ∘ b := funext fun i =>
    (hQ i).range_collarCircle hδ hw.ne'
  have hF := exists_framedTori_homotopic ha' hb' (crosses_of_range ha hb ha' hb'
    (fun i => congrFun hra i) (fun i => congrFun hrb i) hab)
    (fun k => (hP k).contMDiff_collarCircle hδ) fun k => (hQ k).contMDiff_collarCircle hδ
  rw [hra, hrb] at hF
  obtain ⟨F, Ma, Mb, hFe, hFα, hFβ, hMa, hMb, hα, hβ⟩ := hF
  obtain ⟨Kα, hNα, hKα, hbα, hKα'⟩ := exists_collarField hP hPd hc
  obtain ⟨Kβ, hNβ, hKβ, hbβ, hKβ'⟩ := exists_collarField hQ hQd hc'
  obtain ⟨lα, -, hlα⟩ := exists_edge hP ha.disjoint hw hδ hc hKα' hMa hα
  obtain ⟨lβ, -, hlβ⟩ := exists_edge hQ hb.disjoint hw hδ hc' hKβ' hMb hβ
  have hT {z : SymmetricProductSpace S g} (hz : z ∈ torus (range ∘ a) ∩ torus (range ∘ b)) :
      z ∈ collarTuples P δ ∩ collarTuples Q δ :=
    ⟨torus_subset_collarTuples hP hδ hz.1, torus_subset_collarTuples hQ hδ hz.2⟩
  refine ⟨F, hFe, hFα, hFβ, fun ℓ hℓ hℓ1 =>
    ⟨fun x => gaugeCollar F Kα Kβ ℓ (lβ x) (lα x) x, fun x hx => ?_, ?_⟩⟩
  · obtain ⟨φ, r, hr, hG, hrx⟩ := exists_stillDisc F hx
    obtain ⟨Vβ, hVβ⟩ := hlβ hr (left_mem_Icc.2 zero_le_one) (fun t => (map_edge_mem hr t).2) hx.2
      hx.2 hG.edge_zero
    obtain ⟨Vα, hVα⟩ := hlα hr (right_mem_Icc.2 zero_le_one) (fun t => (map_edge_mem hr t).1) hx.1
      hx.1 hG.edge_one
    have hT' := hT hx
    obtain ⟨W, hW, -⟩ := hG.exists_turnedPath hr hNα hNβ hKα hKβ hbα hbβ hℓ hℓ1
      (fun p _ _ => (hrx p).symm ▸ hT'.2) (fun p _ _ => (hrx p).symm ▸ hT'.1) hT' hT' hVβ hVα
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    exact hW.isCollarEnd hℓ hℓ1 hx.2 ⟨hbβ x hT'.2, hbα x hT'.1⟩
      ⟨(hVβ.isUnit_end 1 h1).1, (hVα.isUnit_end 1 h1).1⟩
  intro x y φ r k G hr hG h0 h1
  obtain ⟨hx, hy⟩ := mem_inter_of_isOver hr
  obtain ⟨Vβ, hVβ⟩ := hlβ hr (left_mem_Icc.2 zero_le_one) (fun t => (map_edge_mem hr t).2) hx.2 hy.2
    hG.edge_zero
  obtain ⟨Vα, hVα⟩ := hlα hr (right_mem_Icc.2 zero_le_one) (fun t => (map_edge_mem hr t).1) hx.1
    hy.1 hG.edge_one
  obtain ⟨W, hW, hW0, hW1, hW2⟩ := hG.exists_turnedPath hr hNα hNβ hKα hKβ hbα hbβ hℓ hℓ1 h0 h1
    (hT hx) (hT hy) hVβ hVα
  have hfr {K : SymmetricProductSpace S g → (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)} {p : ℝ × ℝ}
      (hp : p ∈ strip) (h : G p * W 1 p = frameAlong r K p) (v : Fin g → ℂ) :
      r.frame p (G p (W 1 p v)) = K (r.map p) v := by
    rw [show G p (W 1 p v) = r.coframe p (K (r.map p) v) from DFunLike.congr_fun h v]
    exact DFunLike.congr_fun (hr.2.1 p hp).1 _
  refine ⟨W, hW, hW0, fun p hp hpℓ z hz hzp v => ?_, fun p hp hpℓ z hz hzp v => ?_⟩
  · rw [hfr hp (hW1 p hp hpℓ), hzp, hKβ' z hz]
  · rw [hfr hp (hW2 p hp hpℓ), hzp, hKα' z hz]

end SeibergWitten.HeegaardPlug
