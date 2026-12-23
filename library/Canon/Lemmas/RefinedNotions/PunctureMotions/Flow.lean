/-
Isotopies of the plane which follow a path of blocks in the square.
-/
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk
import Canon.Lemmas.Manifold.TimeFlow
import Canon.Lemmas.RibbonGraph.StructureDiagrams

/-!
# Isotopies which follow moving blocks

## Main results

* `RefinedNotions.PunctureMotions.exists_isotopy_following`: a path of blocks in the square is followed
  by a compactly supported isotopy of the plane.
-/

open Filter Manifold RibbonGraphB Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace RefinedNotions.PunctureMotions

/-- A field on the plane that depends on time, as a smooth field on the product with the line. -/
private theorem contMDiff_field {w : ℝ × ℝ × ℝ → ℝ × ℝ} (hw : ContDiff ℝ ∞ w) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)).tangent ∞
      (fun p : ℝ × ℝ × ℝ => (⟨p, ((1 : ℝ), w p)⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (ℝ × ℝ × ℝ))) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ).tangent ∞
      (fun p : ℝ × ℝ × ℝ => (⟨p.1, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (contMDiff_modelSpace_constField 𝓘(ℝ, ℝ) (1 : ℝ)).comp contMDiff_fst
  have h0 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ w :=
    hw.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun p : ℝ × ℝ × ℝ => (⟨p.2, w p⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
    contMDiffOn_univ.1 (contMDiffOn_tangentBundle_modelSpace_mk_iff.2
      ⟨contMDiff_snd.contMDiffOn, h0.contMDiffOn⟩)
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓘(ℝ, ℝ × ℝ))
    (M' := ℝ × ℝ)).comp (h1.prodMk h2)

/-- A curve with the velocity of the field is an integral curve, with the time. -/
private theorem isMIntegralCurve_of_hasDerivAt {w : ℝ × ℝ × ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (h : ∀ t, HasDerivAt γ (w (t, γ t)) t) :
    IsMIntegralCurve (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ × ℝ) (fun t => (t, γ t))
      (fun p => ((1 : ℝ), w p)) := fun t => by
  refine ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).prodMk
    (h t).hasFDerivAt.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  change ((1 : ℝ), (1 : ℝ) • w (t, γ t)) = (1 : ℝ) • ((1 : ℝ), w (t, γ t))
  simp

/-- The velocity of an integral curve with the time. -/
private theorem hasDerivAt_of_isMIntegralCurve {w : ℝ × ℝ × ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (h : IsMIntegralCurve (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ × ℝ) (fun t => (t, γ t))
      (fun p => ((1 : ℝ), w p))) (t : ℝ) : HasDerivAt γ (w (t, γ t)) t := by
  have h1 := (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (t, γ t)).comp t (h t)
  have h2 : HasFDerivAt γ ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ), w (t, γ t)))) t := hasMFDerivAt_iff_hasFDerivAt.1 h1
  exact h2.hasDerivAt.congr_deriv (by simp)

/-- **Following moving blocks.**  Every path of blocks in the square is followed, on a compact part
of the blocks, by an isotopy of the plane, which rests when the path does. -/
theorem exists_isotopy_following {κ : Type*} [Fintype κ] {P : ℝ → κ → Block}
    (hP : Block.IsPath P) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ openSquare) :
    ∃ ψ : ℝ → (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ),
      IsCompactlySupportedIsotopy 𝓘(ℝ, ℝ × ℝ) ψ ∧
      (∃ δ > 0, (∀ t < δ, ∀ x, ψ t x = x) ∧ ∀ t, 1 - δ < t → ∀ x, ψ t x = ψ 1 x) ∧
      ∀ j t, ∀ x ∈ K, ψ t ((P 0 j).app x) = (P t j).app x := by
  have hdet : ∀ t j, (P t j).det ≠ 0 := fun t j => ((hP.isConfig t).1 j).ne'
  have hPj : ∀ j, ContDiff ℝ ∞ fun t => P t j := contDiff_pi.1 hP.contDiff
  obtain ⟨δ, hδ, hδ0, hδ1⟩ := hP.const_near
  have hopen : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨L, hL, hKL, hLs⟩ := exists_compact_between hK hopen hKs
  obtain ⟨β, hβ1, hβ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℝ × ℝ)
    (n := (⊤ : ℕ∞)) hK.isClosed hKL
  let r (j : κ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ := (P p.1 j).inv.app p.2
  let w (p : ℝ × ℝ × ℝ) : ℝ × ℝ := ∑ j, β (r j p) • (deriv P p.1 j).app (r j p)
  have hr : ∀ j, ContDiff ℝ ∞ (r j) := fun j =>
    Block.contDiff_app (Block.contDiff_inv ((hPj j).comp contDiff_fst) fun _ => hdet _ _)
      contDiff_snd
  have hd : ContDiff ℝ ∞ (deriv P) := (contDiff_infty_iff_deriv.1 hP.contDiff).2
  have hw : ContDiff ℝ ∞ w := ContDiff.sum fun j _ => (β.contMDiff.contDiff.comp (hr j)).smul
    (Block.contDiff_app ((contDiff_pi.1 hd j).comp contDiff_fst) (hr j))
  -- the path rests near the ends
  have hrest : ∀ t, t < δ ∨ 1 - δ < t → deriv P t = 0 := by
    rintro t (h | h)
    · rw [EventuallyEq.deriv_eq (f := fun _ => P 0)
        (eventually_of_mem (Iio_mem_nhds h) fun s hs => hδ0 s (le_of_lt hs)), deriv_const]
    · rw [EventuallyEq.deriv_eq (f := fun _ => P 1)
        (eventually_of_mem (Ioi_mem_nhds h) fun s hs => hδ1 s (le_of_lt hs)), deriv_const]
  have hw0 : ∀ t, t < δ ∨ 1 - δ < t → ∀ x, w (t, x) = 0 := fun t ht x =>
    Finset.sum_eq_zero fun j _ => by simp [hrest t ht, Block.app]
  -- the field vanishes outside a compact set
  let S : Set (ℝ × ℝ) :=
    ⋃ j, (fun q : ℝ × ℝ × ℝ => (P q.1 j).app q.2) '' (Icc (0 : ℝ) 1 ×ˢ L)
  have hS : IsCompact S := isCompact_iUnion fun j => (isCompact_Icc.prod hL).image
    (Block.contDiff_app ((hPj j).comp contDiff_fst) contDiff_snd).continuous
  have hSw : ∀ p : ℝ × ℝ × ℝ, p.2 ∉ S → w p = 0 := fun p hp => by
    by_cases h : p.1 ∈ Icc (0 : ℝ) 1
    · refine Finset.sum_eq_zero fun j _ => ?_
      rw [hβ0 _ fun hl => hp (mem_iUnion.2 ⟨j, (p.1, r j p), ⟨h, hl⟩,
        Block.app_app_inv (hdet _ _) _⟩), zero_smul]
    · refine hw0 p.1 ?_ p.2
      rw [mem_Icc, not_and_or, not_le, not_le] at h
      exact h.imp (fun h => by linarith) fun h => by linarith
  obtain ⟨ψ, hψ, hψw, -⟩ := exists_isotopy_of_timeField
    (W := fun p : ℝ × ℝ × ℝ => ((1 : ℝ), w p)) (contMDiff_field hw) (fun _ => rfl) hS hSw
  have hψd : ∀ x t, HasDerivAt (fun t => ψ t x) (w (t, ψ t x)) t := fun x =>
    hasDerivAt_of_isMIntegralCurve (hψw x)
  have hψ0 : ∀ x, ψ 0 x = x := fun x => by
    rw [hψ.2.1]
    rfl
  refine ⟨ψ, hψ, ⟨δ, hδ, fun t ht x => ?_, fun t ht x => ?_⟩, fun j t x hx => ?_⟩
  · exact (isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio
      (fun s _ => (hψd x s).differentiableAt.differentiableWithinAt)
      (fun s hs => (hψd x s).deriv.trans (hw0 s (Or.inl hs) _)) ht hδ).trans (hψ0 x)
  · exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun s _ => (hψd x s).differentiableAt.differentiableWithinAt)
      (fun s hs => (hψd x s).deriv.trans (hw0 s (Or.inr hs) _)) ht (by linarith : 1 - δ < 1)
  -- the blocks move along the field
  have hγ : ∀ t, HasDerivAt (fun t => (P t j).app x) (w (t, (P t j).app x)) t := fun t => by
    have h1 : HasDerivAt (fun t => P t j) (deriv P t j) t :=
      hasDerivAt_pi.1 (hP.contDiff.differentiable (by simp) t).hasDerivAt j
    have h3 : HasDerivAt (fun t => (P t j).1) (deriv P t j).1 t := h1.fst
    have h4 : HasDerivAt (fun t => (P t j).2) (deriv P t j).2 t := h1.snd
    have h5 : HasDerivAt (fun t => (P t j).2.1) (deriv P t j).2.1 t := h4.fst
    have h6 : HasDerivAt (fun t => (P t j).2.2) (deriv P t j).2.2 t := h4.snd
    have h2 : HasDerivAt (fun t => (P t j).app x) ((deriv P t j).app x) t :=
      (h3.add (h5.const_smul x.1)).add (h6.const_smul x.2)
    refine h2.congr_deriv ?_
    have hrj : r j (t, (P t j).app x) = x := Block.app_inv_app (hdet t j) x
    change _ = ∑ i, β (r i (t, (P t j).app x)) • _
    rw [Finset.sum_eq_single j (fun i _ hij => ?_) fun h => absurd (Finset.mem_univ j) h, hrj,
      hβ1.self_of_nhdsSet x hx, one_smul]
    rw [hβ0 _ fun hl => (hP.isConfig t).2.2 i j hij _ (hLs hl) x (hKs hx)
      (Block.app_app_inv (hdet t i) _), zero_smul]
  have h := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    ((contMDiff_field hw).of_le (by simp)) (hψw ((P 0 j).app x))
    (isMIntegralCurve_of_hasDerivAt hγ) (Prod.ext rfl (hψ0 _))
  exact congrArg Prod.snd (congrFun h t)

end RefinedNotions.PunctureMotions

end
