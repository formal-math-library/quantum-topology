/-
Monopoles of nearby data near a persisting monopole.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.ReadConjugation
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Isolation
import Canon.Lemmas.SeibergWitten.Cylinder.EndPersistence.Pulled
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndOperatorData
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndSobolev
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.Read

/-!
# Monopoles of nearby data near a persisting monopole

As the data move to nearby classes let monopoles of the moved data tend to a monopole of the
datum read in the moved frames, with one bound below of their operators, and let other monopoles
of the moved data have, read in the frame of the datum, conjugates tending to that monopole in
square mean with bounded spinors.  Then eventually each of the second is conjugate to that of
the first.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_forall_isConjugate_near`: isolation
  in the moved frames.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.eventually_isConjugate_of_tendsto`: the
  conjugation.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal Matrix
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)
  {α : Type*} {l : Filter α} {S : α → d.Shift}

/-- A small move of the frame changes the square mean of a difference at most eight times. -/
private theorem eLpNorm_read_back_sub_le {T : d.Shift} (hN : ∀ x i k,
      |frameMatrix d.isFrame T.frame x i k| ≤ 2)
    (hν : frameVolume T.frame ≤ ENNReal.ofReal 2 • frameVolume d.frame)
    (h f : P.carrier → C₇) :
    eLpNorm (fun x => ((h x).1, frameMatrix d.isFrame T.frame x *ᵥ (h x).2) -
        ((f x).1, frameMatrix d.isFrame T.frame x *ᵥ (f x).2)) 2 (frameVolume T.frame) ≤
      ENNReal.ofReal 6 * (2 * eLpNorm (fun x => h x - f x) 2 (frameVolume d.frame)) := by
  refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 6) (g := fun x => h x - f x)
    (ae_of_all _ fun x => ?_) 2) (mul_le_mul' le_rfl (eLpNorm_le_two_mul hν _))
  set v := h x - f x
  have e : ((h x).1, frameMatrix d.isFrame T.frame x *ᵥ (h x).2) -
      ((f x).1, frameMatrix d.isFrame T.frame x *ᵥ (f x).2) =
      (v.1, frameMatrix d.isFrame T.frame x *ᵥ v.2) := by
    simp [v, Matrix.mulVec_sub]
  rw [e]
  refine max_le ((norm_fst_le v).trans (le_mul_of_one_le_left (norm_nonneg v) (by norm_num))) ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
    (le_of_eq (by simp; ring : ∑ _k : Fin 3, 2 * ‖v‖ = 6 * ‖v‖)))
  rw [norm_mul]
  exact mul_le_mul (hN x j k) ((norm_le_pi_norm _ k).trans (norm_snd_le v)) (norm_nonneg _)
    zero_le_two

/-- **Isolation in the moved frames**, one threshold for all small moves: a monopole near a
monopole `g` of a moved datum with bounds below of the operators is conjugate to it. -/
theorem exists_forall_isConjugate_near (hE : P.numEnds ≠ 0) (C B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (T : d.Shift), (∀ x i, |T.weight x i| ≤ 1 / 12) →
      ∀ (u' : P.Field) (g h' : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)),
      IsEndField T.isFrame d.endField u' →
      (∀ x, 1 < d.exhaustion x →
        direction T.isFrame u' x = direction T.isFrame d.endField x) →
      IsEndMonopole T.isFrame u' T.form d.reference g →
      Tendsto (fun x => g x - d.reference x) (comap d.exhaustion atTop) (𝓝 0) →
      (∀ x, ‖(g x).1‖ ≤ B) →
      (∀ hgm : MemLp (linearizationField T.isFrame u' g) ∞ (frameVolume T.frame),
        (∀ J, ‖J‖ ≤ C * ‖boundedLinearization T.isFrame u' g hgm J‖) ∧
          ∀ q, ‖q‖ ≤ C * ‖gaugeImage T.isFrame u' g hgm q‖) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ h' → (∀ x, ‖(h' x).1‖ ≤ B) →
      (∀ x, seibergWittenAt T.isFrame u' T.form x
        (h' x, fun i => frameDeriv T.frame i h' x) = 0) →
      (∀ i, MemLp (fun x => frameDeriv T.frame i h' x - frameDeriv T.frame i g x) 2
        (frameVolume T.frame)) →
      eLpNorm (fun x => h' x - g x) 2 (frameVolume T.frame) ≤ ENNReal.ofReal δ →
      IsConjugate T.isFrame (u', h') (u', g) := by
  obtain ⟨S₀, hS₀⟩ := d.exists_eLpNorm_four_le_jet (V := V₈)
  set S₄ : ℝ≥0 := (2 : ℝ).toNNReal ^ (1 / 4 : ℝ) * S₀ * (√2 * (1 + 3 * 2)).toNNReal
  obtain ⟨δ, hδ, hiso⟩ := exists_forall_isConjugate_of_near (M := P.carrier) (I := 𝓡 3)
    finrank_euclideanSpace_fin C S₄ B
  refine ⟨δ, hδ, fun T hT u' g h' hu's hdu' hgm hgl hgB hgb hhs hhB heq hdd hclose => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume T.isFrame
  set d' := T.preData hE
  have hb := fun x => shiftFrame_bounds T.isFrame (x := x) (hT x)
  have hglim : Tendsto g (comap d.exhaustion atTop)
      (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) :=
    tendsto_sub_nhds_zero_iff.1 (hgl.congr' (((eventually_gt_atTop (0 : ℝ)).comap
      d.exhaustion).mono fun x hx => by rw [d.reference_eq hx]))
  have hlim' : Tendsto g (comap (fun x => d'.exhaustion x - max 1 0) atTop)
      (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) := by
    rw [d'.comap_exhaustion_sub]
    exact hglim
  have hgmem := d'.memLp_top_linearizationField_of_tendsto hdu' hu's hgm.contMDiff.continuous hglim
  obtain ⟨S₆, hS₆⟩ := d'.exists_eLpNorm_four_le_jet (V := V₈)
  exact hiso (he := T.isFrame) (c := g) (η := T.form)
    (d'.isCylindricalEnd hdu') (mul_pos two_pos (Real.sqrt_pos.2 d.strength_pos)).ne'
    ⟨hu's.contMDiff, hu's.ne_zero⟩ hgmem hlim' hgm.contMDiff
    (fun i j => T.isSmoothForm_form.contMDiff_apply_vectorFields
      (contMDiff_totalSpace_of_isLocalFrameOn T.isFrame _)
      (contMDiff_totalSpace_of_isLocalFrameOn T.isFrame _))
    hgm.equation (hgb hgmem).1 (hgb hgmem).2
    (eLpNorm_le_of_frames (he := d.isFrame) T.isFrame zero_le_two
      (fun x => (hb x).2.1) (fun x => (hb x).2.2.1) (fun x => (hb x).2.2.2) ENNReal.ofNat_ne_top
      fun J => (hS₀ J).1)
    ⟨S₆, fun J => (hS₆ J).2⟩ hgB hhB hhs heq hdd hclose

/-- One conjugate read back in a moved frame. -/
private theorem exists_read_back {T : d.Shift} (hws : ∀ x i, |T.weight x i| ≤ 1 / 12)
    {u v u₀ w₀ : P.Field} {f g₀ k₀ h₀ : P.carrier → C₇}
    (hdir' : direction T.isFrame u₀ = direction d.isFrame u)
    (hws' : IsEndField T.isFrame d.endField w₀)
    (hdirw : direction T.isFrame w₀ = direction d.isFrame v)
    (hf : IsEndMonopole d.isFrame u (d.form u) d.reference f)
    (hgm : IsEndMonopole T.isFrame u₀ T.form d.reference g₀)
    (hkm : IsEndMonopole T.isFrame w₀ T.form d.reference k₀)
    (hconj : IsConjugate d.isFrame
      (v, fun y => ((k₀ y).1, frameMatrix T.isFrame d.frame y *ᵥ (k₀ y).2)) (u, h₀))
    (hhs : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ h₀)
    (hfin : eLpNorm (fun x => h₀ x - f x) 2 (frameVolume d.frame) < ⊤)
    (hback : MemLp (fun x => h₀ x - d.reference x) 2 (frameVolume d.frame) →
      ∀ i, MemLp (fun x => frameDeriv T.frame i
        (fun y => ((h₀ y).1, frameMatrix d.isFrame T.frame y *ᵥ (h₀ y).2)) x -
          frameDeriv T.frame i d.reference x) 2 (frameVolume T.frame)) :
    ∃ h' : P.carrier → C₇, ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ h' ∧ (∀ x, (h' x).1 = (h₀ x).1) ∧
      IsConjugate T.isFrame (w₀, k₀) (u₀, h') ∧
      (∀ x, seibergWittenAt T.isFrame u₀ T.form x
        (h' x, fun i => frameDeriv T.frame i h' x) = 0) ∧
      (∀ i, MemLp (fun x => frameDeriv T.frame i h' x - frameDeriv T.frame i g₀ x) 2
        (frameVolume T.frame)) ∧
      eLpNorm (fun x => h' x - g₀ x) 2 (frameVolume T.frame) ≤
        ENNReal.ofReal 6 * (2 * eLpNorm (fun x => h₀ x - f x) 2 (frameVolume d.frame)) +
          eLpNorm (fun x => g₀ x - ((f x).1, frameMatrix d.isFrame T.frame x *ᵥ (f x).2)) 2
            (frameVolume T.frame) := by
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  have := isLocallyFiniteMeasure_frameVolume T.isFrame
  have hb := fun x => shiftFrame_bounds T.isFrame (x := x) (hws x)
  have hν : frameVolume T.frame ≤ ENNReal.ofReal 2 • frameVolume d.frame :=
    frameVolume_le_smul_of_frameRatio_le d.isFrame T.isFrame fun x => (hb x).2.1
  -- the conjugate read back in the moved frame
  set h' : P.carrier → C₇ :=
    fun y => ((h₀ y).1, frameMatrix d.isFrame T.frame y *ᵥ (h₀ y).2)
  have hh's : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ h' := contMDiff_read T.isFrame d.isFrame hhs
  have hconj' : IsConjugate T.isFrame (w₀, k₀) (u₀, h') := by
    have h1 := IsConjugate.read (he := T.isFrame) (he' := d.isFrame) hdirw.symm hdir'.symm
      hconj
    have e : (fun y => (((k₀ y).1, frameMatrix T.isFrame d.frame y *ᵥ (k₀ y).2).1,
        frameMatrix d.isFrame T.frame y *ᵥ
          ((k₀ y).1, frameMatrix T.isFrame d.frame y *ᵥ (k₀ y).2).2)) = k₀ :=
      funext fun y => Prod.ext rfl (frameMatrix_mulVec_mulVec d.isFrame T.isFrame y (k₀ y).2)
    rwa [e] at h1
  have heq : ∀ x, seibergWittenAt T.isFrame u₀ T.form x
      (h' x, fun i => frameDeriv T.frame i h' x) = 0 := fun x => by
    refine norm_eq_zero.1 ((hconj'.norm_seibergWittenAt
      (contMDiff_direction _ w₀ hws'.contMDiff hws'.ne_zero)
      (fun y => dotProduct_direction_self _ w₀ (hws'.ne_zero y)) hkm.contMDiff _ x).trans ?_)
    rw [hkm.equation x, norm_zero]
  -- its difference from the persisting monopole
  have hhf : MemLp (fun x => h₀ x - f x) 2 (frameVolume d.frame) :=
    ⟨(hhs.continuous.sub hf.contMDiff.continuous).aestronglyMeasurable, hfin⟩
  have hh2 : MemLp (fun x => h₀ x - d.reference x) 2 (frameVolume d.frame) :=
    (hhf.add hf.memLp_sub).ae_eq (ae_of_all _ fun x => by simp)
  have hd' := hback hh2
  have hdd : ∀ i, MemLp (fun x => frameDeriv T.frame i h' x -
      frameDeriv T.frame i g₀ x) 2 (frameVolume T.frame) := fun i =>
    ((hd' i).sub (hgm.memLp_frameDeriv_sub i)).ae_eq (ae_of_all _ fun x => by simp [h'])
  have hclose : eLpNorm (fun x => h' x - g₀ x) 2 (frameVolume T.frame) ≤
      ENNReal.ofReal 6 * (2 * eLpNorm (fun x => h₀ x - f x) 2 (frameVolume d.frame)) +
        eLpNorm (fun x => g₀ x - ((f x).1, frameMatrix d.isFrame T.frame x *ᵥ (f x).2)) 2
          (frameVolume T.frame) := by
    set fm := fun x => ((f x).1, frameMatrix d.isFrame T.frame x *ᵥ (f x).2)
    have hfm : Continuous fm :=
      (contMDiff_read T.isFrame d.isFrame hf.contMDiff).continuous
    rw [show (fun x => h' x - g₀ x) = (fun x => h' x - fm x) - fun x => g₀ x - fm x from
      funext fun x => by simp]
    exact (eLpNorm_sub_le (hh's.continuous.sub hfm).aestronglyMeasurable
      (hgm.contMDiff.continuous.sub hfm).aestronglyMeasurable one_le_two).trans
      (add_le_add (d.eLpNorm_read_back_sub_le (T := T) (fun x i j => (hb x).1 i j) hν h₀ f) le_rfl)
  exact ⟨h', hh's, fun _ => rfl, hconj', heq, hdd, hclose⟩

/-- **Monopoles of nearby data near a persisting one are conjugate to it.**  Here `g` are the
persisting monopoles, `(w, k)` the others, of fields with the direction of `v`, and `h` the
conjugates of these read in the frame of the datum. -/
theorem eventually_isConjugate_of_tendsto (hE : P.numEnds ≠ 0)
    (hw : ∀ ε > 0, ∀ᶠ s in l, ∀ x i, |(S s).weight x i| ≤ ε ∧
      ∀ j, |frameDeriv d.frame j (fun y => (S s).weight y i) x| ≤ ε)
    {u v : P.Field}
    (hdu : ∀ x, 1 < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    {f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hf : IsEndMonopole d.isFrame u (d.form u) d.reference f)
    {u' w : α → P.Field} {g k h : α → P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)} {C B : ℝ}
    (hu' : ∀ᶠ s in l, IsEndField (S s).isFrame d.endField (u' s) ∧
      direction (S s).isFrame (u' s) = direction d.isFrame u)
    (hg : ∀ᶠ s in l, IsEndMonopole (S s).isFrame (u' s) (S s).form d.reference (g s) ∧
      Tendsto (fun x => g s x - d.reference x) (comap d.exhaustion atTop) (𝓝 0) ∧
      (∀ x, ‖(g s x).1‖ ≤ B) ∧
      ∀ hgm : MemLp (linearizationField (S s).isFrame (u' s) (g s)) ∞ (frameVolume (S s).frame),
        (∀ J, ‖J‖ ≤ C * ‖boundedLinearization (S s).isFrame (u' s) (g s) hgm J‖) ∧
        ∀ q, ‖q‖ ≤ C * ‖gaugeImage (S s).isFrame (u' s) (g s) hgm q‖)
    (hgf : Tendsto (fun s => eLpNorm (fun x => g s x -
      ((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2)) 2 (frameVolume (S s).frame))
      l (𝓝 0))
    (hk : ∀ᶠ s in l, IsEndField (S s).isFrame d.endField (w s) ∧
      direction (S s).isFrame (w s) = direction d.isFrame v ∧
      IsEndMonopole (S s).isFrame (w s) (S s).form d.reference (k s))
    (hh : ∀ᶠ s in l, IsConjugate d.isFrame
        (v, fun y => ((k s y).1, frameMatrix (S s).isFrame d.frame y *ᵥ (k s y).2)) (u, h s) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ (h s) ∧ (∀ x, ‖(h s x).1‖ ≤ B) ∧
      ∀ i, MemLp (fun x => frameDeriv d.frame i (h s) x - frameDeriv d.frame i d.reference x) 2
        (frameVolume d.frame))
    (hlim : Tendsto (fun s => eLpNorm (fun x => h s x - f x) 2 (frameVolume d.frame)) l (𝓝 0)) :
    ∀ᶠ s in l, IsConjugate (S s).isFrame (w s, k s) (u' s, g s) := by
  obtain ⟨δ, hδ, hiso⟩ := d.exists_forall_isConjugate_near hE C B
  have hbig : Tendsto (fun s => ENNReal.ofReal 6 *
      (2 * eLpNorm (fun x => h s x - f x) 2 (frameVolume d.frame)) +
      eLpNorm (fun x => g s x - ((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2)) 2
        (frameVolume (S s).frame)) l (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal 6)
      (ENNReal.Tendsto.const_mul (a := 2) hlim (Or.inr (by simp))) (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero, mul_zero] at h1
    exact (h1.add hgf).trans_eq (congrArg 𝓝 (zero_add (0 : ℝ≥0∞)))
  filter_upwards [hw (1 / 12) (by norm_num), hu', hg, hk, hh,
    hbig.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hδ)),
    d.eventually_read_back_le hw 1 one_pos,
    hlim.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with
    s hws ⟨hu's, hdir'⟩ ⟨hgm, hgl, hgB, hgb⟩ ⟨hws', hdirw, hkm⟩ ⟨hconj, hhs, hhB, hhd⟩ hnear
      hback hfin
  obtain ⟨h', hh's, hspin, hconj', heq, hdd, hclose⟩ := d.exists_read_back (T := S s)
    (fun x i => (hws x i).1) hdir' hws' hdirw hf hgm hkm hconj hhs hfin
    fun hh2 => (hback (h s) hhs hh2 hhd).1.2
  refine hconj'.trans (hiso (S s) (fun x i => (hws x i).1) _ _ _ hu's (fun x hx => ?_) hgm hgl hgB
    hgb hh's (fun x => (hspin x).symm ▸ hhB x) heq hdd (hclose.trans hnear))
  rw [hdir', (S s).direction_eq]
  exact hdu x hx

end SeibergWitten.TorsionSide.TorusManifold.PreData
