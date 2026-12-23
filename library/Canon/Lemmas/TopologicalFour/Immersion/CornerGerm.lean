/-
The germ of a Whitney chart at a corner of the bigon.
-/
import Canon.Lemmas.TopologicalFour.Immersion.Signs
import Canon.Lemmas.TopologicalFour.Immersion.WhitneyModel
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Corner germs

At a transverse meeting of two sheets `G` and `F` a chart of the manifold gives a germ of local
diffeomorphism at a corner of the model bigon which takes the model sheet to `G` and the model
bowl to `F`: a point of the model splits into a point of the sheet and a point of the bowl, and
the chart adds their images.  Two meetings of opposite signs have corner germs preserving the
same orientation of the model.

## Main results

* `TopologicalFour.Whitney.exists_cornerGerm`: the germ.
* `TopologicalFour.Whitney.exists_cornerGerms`: both germs, with one orientation.
-/

open Set Function Filter Manifold Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace TopologicalFour.Whitney

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M] {G F : ℝ × ℝ → M}

/-- The two corners of the bigon lie on the sheet and on the bowl. -/
theorem bowl_corner {s : ℝ} (hs : s ^ 2 = 1) : bowl (-1) (s, 0) = sheet (s, 0) := by
  simp [bowl, sheet, hs]

/-- The differential of the bowl is smooth. -/
theorem contDiff_bowl (c : ℝ) : ContDiff ℝ ∞ (bowl c) :=
  (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).prodMk
    ((contDiff_fst.pow 2).add contDiff_const)

/-- The sheet is smooth. -/
theorem contDiff_sheet : ContDiff ℝ ∞ sheet :=
  (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).prodMk contDiff_const

/-- **The corner germ.**  Two sheets meeting transversally at `(s, 0)`, `s = ± 1`, are the images
of the model sheet and bowl under a germ of local diffeomorphism at the corner. -/
theorem exists_cornerGerm (hdim : finrank ℝ EM = 4) {s : ℝ} (hs : s ^ 2 = 1)
    (hG : ∀ᶠ a in 𝓝 (s, (0 : ℝ)), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ G a)
    (hF : ∀ᶠ a in 𝓝 (s, (0 : ℝ)), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ F a)
    (hmeet : G (s, 0) = F (s, 0)) (hint : I.IsInteriorPoint (G (s, 0)))
    (hsurj : Surjective (sumDeriv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) I G F (s, 0) (s, 0))) :
    ∃ ψ : Space → M, IsLocalDiffeomorphAt 𝓘(ℝ, Space) I ∞ ψ (sheet (s, 0)) ∧
      ψ ∘ sheet =ᶠ[𝓝 (s, 0)] G ∧ ψ ∘ bowl (-1) =ᶠ[𝓝 (s, 0)] F := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hSpace : finrank ℝ Space = finrank ℝ EM := by simp [Space, hdim]
  let L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EM :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin.trans hdim.symm)
  obtain ⟨e, hpe, hp0, -, het, heo, hei, -⟩ :=
    exists_openPartialHomeomorph_of_isInteriorPoint L hint univ_mem
  set z₀ : Space := sheet (s, 0) with hz₀
  let B : Space → ℝ × ℝ := fun z => (s * Real.sqrt (1 + z.2), z.1.2.2)
  let A : Space → ℝ × ℝ := fun z => (z.1.1 - s * Real.sqrt (1 + z.2) + s, z.1.2.1)
  have hBz : B z₀ = (s, 0) := by simp [B, hz₀, sheet]
  have hAz : A z₀ = (s, 0) := by simp [A, hz₀, sheet]
  have hroot : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ (fun z : Space => Real.sqrt (1 + z.2)) z := by
    filter_upwards [(continuous_snd.continuousAt (x := z₀)).preimage_mem_nhds
      (Ioi_mem_nhds (show (-1 : ℝ) < z₀.2 by simp [hz₀, sheet]))] with z hz
    exact (contDiffAt_const.add contDiffAt_snd).sqrt
      (ne_of_gt (by linarith [show (-1 : ℝ) < z.2 from hz]))
  have hAs : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ A z := hroot.mono fun z hz =>
    (((contDiffAt_fst.fst).sub (contDiffAt_const.mul hz)).add contDiffAt_const).prodMk
      contDiffAt_fst.snd.fst
  have hBs : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ B z := hroot.mono fun z hz =>
    (contDiffAt_const.mul hz).prodMk contDiffAt_fst.snd.snd
  have hAc : Tendsto A (𝓝 z₀) (𝓝 (s, 0)) := hAz ▸ hAs.self_of_nhds.continuousAt.tendsto
  have hBc : Tendsto B (𝓝 z₀) (𝓝 (s, 0)) := hBz ▸ hBs.self_of_nhds.continuousAt.tendsto
  have hGe : ∀ᶠ a in 𝓝 (s, (0 : ℝ)), G a ∈ e.source :=
    hG.self_of_nhds.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hpe)
  have hFe : ∀ᶠ a in 𝓝 (s, (0 : ℝ)), F a ∈ e.source :=
    hF.self_of_nhds.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (hmeet ▸ hpe))
  let ψ : Space → M := fun z => e.symm (e (G (A z)) + e (F (B z)))
  have hψs : ∀ᶠ z in 𝓝 z₀, ContMDiffAt 𝓘(ℝ, Space) I ∞ ψ z := by
    filter_upwards [hAs, hBs, hAc.eventually (hG.and hGe), hBc.eventually (hF.and hFe)]
      with z hA hB hg hf
    have h1 : ContMDiffAt 𝓘(ℝ, Space) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
        (fun z => e (G (A z))) z :=
      (heo.contMDiffAt (e.open_source.mem_nhds hg.2)).comp z (hg.1.comp z hA.contMDiffAt)
    have h2 : ContMDiffAt 𝓘(ℝ, Space) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
        (fun z => e (F (B z))) z :=
      (heo.contMDiffAt (e.open_source.mem_nhds hf.2)).comp z (hf.1.comp z hB.contMDiffAt)
    exact hei.contMDiffAt.comp z (h1.add h2)
  have hsheet : ψ ∘ sheet =ᶠ[𝓝 (s, 0)] G := by
    filter_upwards [hGe] with a ha
    have h1 : A (sheet a) = a := by simp [A, sheet]
    have h2 : B (sheet a) = (s, 0) := by simp [B, sheet]
    show e.symm (e (G (A (sheet a))) + e (F (B (sheet a)))) = G a
    rw [h1, h2, ← hmeet, hp0, add_zero, e.left_inv ha]
  have hbowl : ψ ∘ bowl (-1) =ᶠ[𝓝 (s, 0)] F := by
    filter_upwards [hFe, (continuous_fst.const_mul s).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (show (0 : ℝ) < s * (s, (0 : ℝ)).1 by
        simp only; nlinarith [sq_nonneg s]))] with b hb hpos
    have hr : s * Real.sqrt (b.1 ^ 2) = b.1 := by
      rcases sq_eq_one_iff.1 hs with rfl | rfl
      · rw [one_mul, Real.sqrt_sq (by simpa using (show 0 < (1 : ℝ) * b.1 from hpos).le)]
      · rw [← neg_sq, Real.sqrt_sq (by linarith [show 0 < (-1 : ℝ) * b.1 from hpos])]
        ring
    have h1 : A (bowl (-1) b) = (s, 0) := by simp [A, bowl, hr]
    have h2 : B (bowl (-1) b) = b := by simp [B, bowl, hr]
    show e.symm (e (G (A (bowl (-1) b))) + e (F (B (bowl (-1) b)))) = F b
    rw [h1, h2, hp0, zero_add, e.left_inv hb]
  refine ⟨ψ, ?_, hsheet, hbowl⟩
  -- the differential is onto, as it is on the two sheets
  have hψd : MDifferentiableAt 𝓘(ℝ, Space) I ψ z₀ :=
    hψs.self_of_nhds.mdifferentiableAt (by simp)
  have hsh : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space) sheet (s, (0 : ℝ)) :=
    (contDiff_sheet.differentiable (by simp) _).mdifferentiableAt
  have hbw : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space) (bowl (-1)) (s, (0 : ℝ)) :=
    ((contDiff_bowl _).differentiable (by simp) _).mdifferentiableAt
  have hz' : bowl (-1) (s, 0) = z₀ := bowl_corner hs
  let D : Space →L[ℝ] EM := mfderiv 𝓘(ℝ, Space) I ψ z₀
  have hDs : Surjective D := fun w => by
    obtain ⟨⟨u, v⟩, huv⟩ := hsurj w
    have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (ψ ∘ sheet) (s, 0) = _ := mfderiv_comp (s, (0 : ℝ)) hψd hsh
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (ψ ∘ bowl (-1)) (s, 0) = _ :=
      mfderiv_comp (s, (0 : ℝ)) (g := ψ) (by rw [hz']; exact hψd) hbw
    rw [hsheet.mfderiv_eq] at h1
    rw [hbowl.mfderiv_eq, hz'] at h2
    let u' : Space := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space) sheet (s, 0) u
    let v' : Space := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space) (bowl (-1)) (s, 0) v
    refine ⟨u' + v', ?_⟩
    rw [map_add]
    refine Eq.trans ?_ huv
    rw [sumDeriv_apply]
    exact congrArg₂ (fun a b : EM => a + b)
      (congrArg (fun T : ℝ × ℝ →L[ℝ] EM => T u) h1).symm
      (congrArg (fun T : ℝ × ℝ →L[ℝ] EM => T v) h2).symm
  have hDb : Bijective D := ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hSpace
    (f := D.toLinearMap)).2 hDs, hDs⟩
  exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    hψs hDb

/-- **Two corner germs of one orientation.**  If the meetings of two sheets at `(1, 0)` and at
`(-1, 0)` have opposite signs, the corner germs preserve one orientation of the model. -/
theorem exists_cornerGerms (hdim : finrank ℝ EM = 4) (o : Manifold.Orientation I M)
    (o₁ o₂ : _root_.Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ))))
    (hsm : ∀ s : ℝ, s ^ 2 = 1 → ∀ᶠ a in 𝓝 (s, (0 : ℝ)),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ G a ∧ ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ F a)
    (hint : ∀ s : ℝ, s ^ 2 = 1 → G (s, 0) = F (s, 0) ∧ I.IsInteriorPoint (G (s, 0)))
    (hne : intersectionSign (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) o₁)
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) o₂) o G F (1, 0) (1, 0) ≠ 0)
    (hsum : intersectionSign (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) o₁)
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) o₂) o G F (1, 0) (1, 0) +
      intersectionSign (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) o₁)
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) o₂) o G F (-1, 0) (-1, 0) = 0) :
    ∃ (oE : _root_.Orientation ℝ Space (Fin (finrank ℝ Space))) (ψ : ℝ → Space → M),
      ∀ s : ℝ, s ^ 2 = 1 → IsLocalDiffeomorphAt 𝓘(ℝ, Space) I ∞ (ψ s) (sheet (s, 0)) ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, Space) oE).PreservesAt o (ψ s) (sheet (s, 0)) ∧
        ψ s ∘ sheet =ᶠ[𝓝 (s, 0)] G ∧ ψ s ∘ bowl (-1) =ᶠ[𝓝 (s, 0)] F := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have h1sq : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have hm1sq : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hex : ∀ s : ℝ, s ^ 2 = 1 →
      Surjective (sumDeriv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) I G F (s, 0) (s, 0)) := fun s hs => by
    refine ((intersectionSign_ne_zero_iff (oA := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) o₁)
      (oB := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) o₂) (oN := o)).1 ?_).2.2
    rcases sq_eq_one_iff.1 hs with rfl | rfl
    · exact hne
    · intro h0; rw [h0, add_zero] at hsum; exact hne hsum
  obtain ⟨ψp, hp, hps, hpb⟩ := exists_cornerGerm hdim h1sq ((hsm 1 h1sq).mono fun a h => h.1)
    ((hsm 1 h1sq).mono fun a h => h.2) (hint 1 h1sq).1 (hint 1 h1sq).2 (hex 1 h1sq)
  obtain ⟨ψm, hm, hms, hmb⟩ := exists_cornerGerm hdim hm1sq
    ((hsm (-1) hm1sq).mono fun a h => h.1) ((hsm (-1) hm1sq).mono fun a h => h.2)
    (hint (-1) hm1sq).1 (hint (-1) hm1sq).2 (hex (-1) hm1sq)
  obtain ⟨oE, hoE⟩ : ∃ oE : _root_.Orientation ℝ Space (Fin (finrank ℝ Space)),
      (Manifold.Orientation.ofModel 𝓘(ℝ, Space) oE).PreservesAt o ψp (sheet (1, 0)) := by
    let A : Space ≃ₗ[ℝ] EM :=
      (hp.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)).toLinearEquiv
    refine ⟨(_root_.Orientation.congr A).symm
      (show _root_.Orientation ℝ EM (Fin (finrank ℝ EM)) from o.toFun (ψp (sheet (1, 0)))),
      A, fun v => ?_, (_root_.Orientation.congr A).apply_symm_apply _⟩
    rfl
  refine ⟨oE, fun s => if s = 1 then ψp else ψm, fun s hs => ?_⟩
  rcases sq_eq_one_iff.1 hs with rfl | rfl
  · simpa using ⟨hp, hoE, hps, hpb⟩
  simp only [if_neg (show (-1 : ℝ) ≠ 1 by norm_num)]
  refine ⟨hm, ?_, hms, hmb⟩
  -- otherwise the two signs would be equal
  refine (Manifold.Orientation.preservesAt_or_neg _ o
    (hm.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)).bijective).resolve_right
    fun hneg => ?_
  set o₁' := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) o₁
  set o₂' := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) o₂
  set oE' := Manifold.Orientation.ofModel 𝓘(ℝ, Space) oE
  have hd : ∀ {φ : ℝ × ℝ → Space}, ContDiff ℝ ∞ φ → ∀ a,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space) φ a := fun hφ a =>
    (hφ.differentiable (by simp) _).mdifferentiableAt
  have hGd : ∀ s : ℝ, s ^ 2 = 1 → MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I G (s, 0) ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I F (s, 0) := fun s hs =>
    ⟨(hsm s hs).self_of_nhds.1.mdifferentiableAt (by simp),
      (hsm s hs).self_of_nhds.2.mdifferentiableAt (by simp)⟩
  have e1 : intersectionSign o₁' o₂' o G F (1, 0) (1, 0) =
      intersectionSign o₁' o₂' oE' sheet (bowl (-1)) (1, 0) (1, 0) :=
    intersectionSign_eq_of_coordinates (α := id) (β := id) (q := ψp) hps.symm hpb.symm
      (bowl_corner h1sq).symm (Manifold.Orientation.preservesAt_id _ _)
      (Manifold.Orientation.preservesAt_id _ _) hoE mdifferentiableAt_id mdifferentiableAt_id
      (hp.mdifferentiableAt (by simp)) (hGd 1 h1sq).1 (hGd 1 h1sq).2 (hd contDiff_sheet _)
      (hd (contDiff_bowl _) _)
  have e2 : intersectionSign o₁' o₂' (-o) G F (-1, 0) (-1, 0) =
      intersectionSign o₁' o₂' oE' sheet (bowl (-1)) (-1, 0) (-1, 0) :=
    intersectionSign_eq_of_coordinates (α := id) (β := id) (q := ψm) hms.symm hmb.symm
      (bowl_corner hm1sq).symm (Manifold.Orientation.preservesAt_id _ _)
      (Manifold.Orientation.preservesAt_id _ _) hneg mdifferentiableAt_id mdifferentiableAt_id
      (hm.mdifferentiableAt (by simp)) (hGd _ hm1sq).1 (hGd _ hm1sq).2 (hd contDiff_sheet _)
      (hd (contDiff_bowl _) _)
  rw [intersectionSign_neg_target] at e2
  let e₀ : Space ≃ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ) := LinearEquiv.ofFinrankEq _ _ (by simp [Space])
  obtain ⟨hne', hsum'⟩ := intersectionSign_add_eq_zero_of_det o₁ o₂ oE
    (bowl_corner h1sq).symm (bowl_corner hm1sq).symm
    (contDiff_sheet.differentiable (by simp) _) (contDiff_sheet.differentiable (by simp) _)
    ((contDiff_bowl _).differentiable (by simp) _) ((contDiff_bowl _).differentiable (by simp) _)
    e₀ (det_sheet_bowl_mul_neg e₀)
  simp only [o₁', o₂', oE'] at e1 e2 hsum hne
  omega

end TopologicalFour.Whitney
