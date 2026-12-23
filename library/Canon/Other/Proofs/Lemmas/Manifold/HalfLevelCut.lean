import Canon.Other.Proofs.Lemmas.Manifold.ProductBox
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerGluing
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# A level in a side cut by a transversal function

A compact part of a level in a side, cut by a second function at a value that crosses the level and
its edge transversally, has the Euler characteristic of the two parts less that of the cut.

## Main results

* `Canon.HasEulerChar.of_halfLevel_cut`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The part `0 ≤ h` of a level of `G` cut along `ρ = c` has the sum of the Euler characteristics of
its two parts less that of the cut. -/
theorem HasEulerChar.of_halfLevel_cut {ρ G h : M → ℝ} {W T : Set M} {c : ℝ}
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G)
    (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h) (hW : IsOpen W)
    (hT : T = {x | x ∈ W ∧ 0 ≤ h x ∧ G x = 0}) (hc : IsCompact T)
    (hreg : ∀ x ∈ T, ρ x = c →
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (fun y => (ρ y, G y)) x))
    (hregh : ∀ x ∈ T, ρ x = c → h x = 0 →
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((ρ y, G y), h y)) x))
    {a b d : ℤ} (ha : HasEulerChar ↥(T ∩ {x | ρ x ≤ c}) a)
    (hb : HasEulerChar ↥(T ∩ {x | c ≤ ρ x}) b) (hd : HasEulerChar ↥(T ∩ {x | ρ x = c}) d) :
    HasEulerChar T (a + b - d) := by
  set Y := T ∩ {x | ρ x = c}
  have hpair : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => (ρ y - c, G y) :=
    (hρ.sub contMDiff_const).prodMk_space hG
  have hsub : ∀ x, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (fun y => (ρ y - c, G y)) x
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (fun y => (ρ y, G y)) x) := fun x => by
    have h1 := (((hρ.prodMk_space hG).mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).sub
      (hasMFDerivAt_const ((c, 0) : ℝ × ℝ) x)
    refine HasMFDerivAt.congr_mfderiv (f := fun y => (ρ y - c, G y)) ?_ (sub_zero _)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp)
  obtain ⟨O, hO, hYO, hOW, r, hr, hbox⟩ := exists_productBox hW hpair.contMDiffOn
    hh.contMDiffOn (C := Y) (by
      ext x
      rw [show Y = T ∩ {x | ρ x = c} from rfl, hT]
      simp only [mem_inter_iff, mem_ofPred, Prod.mk_eq_zero, sub_eq_zero]
      tauto)
    (hc.inter_right (isClosed_eq hρ.continuous continuous_const))
    (fun x hx => by rw [(hsub x).mfderiv]; exact hreg x hx.1 hx.2)
    (fun x hx h0 => by
      have h1 := (((hρ.prodMk_space hG).prodMk_space hh).mdifferentiableAt (x := x)
        (by simp)).hasMFDerivAt.sub (hasMFDerivAt_const (((c, 0), 0) : (ℝ × ℝ) × ℝ) x)
      rw [((h1.congr_of_eventuallyEq
        (f₁ := fun y => ((ρ y - c, G y), h y))
        (Eventually.of_forall fun y => by simp)).congr_mfderiv (sub_zero _)).mfderiv]
      exact hregh x hx.1 hx.2 h0)
  obtain ⟨φ, hφ, -, hφ0⟩ := hbox r ⟨hr, le_rfl⟩
  let ι : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hι0 : (ι 0 : ℝ) = 0 := by
    show ((orderIsoIooNegOneOne ℝ).toHomeomorph 0 : ℝ) = 0
    unfold orderIsoIooNegOneOne
    exact zero_div (1 + |(0 : ℝ)|)
  have hle : ∀ t u, (ι t : ℝ) ≤ ι u ↔ t ≤ u := fun t u =>
    Subtype.coe_le_coe.trans (orderIsoIooNegOneOne ℝ).le_iff_le
  have hj : ∀ t, ((r * ι t, 0) : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) r := fun t => by
    simpa [Prod.norm_def, abs_of_pos hr, hr] using
      mul_lt_of_lt_one_right hr (abs_lt.2 (ι t).2)
  let j : ℝ → ball (0 : ℝ × ℝ) r := fun t => ⟨(r * ι t, 0), hj t⟩
  have hjc : IsEmbedding j := by
    refine IsEmbedding.codRestrict ?_ (ball (0 : ℝ × ℝ) r) hj
    exact (isEmbedding_prodMkLeft (0 : ℝ)).comp (((Homeomorph.mulLeft₀ r hr.ne').isEmbedding).comp
      (IsEmbedding.subtypeVal.comp ι.isEmbedding))
  let k : Y × ℝ → {x | x ∈ O ∧ 0 ≤ h x ∧ (ρ x - c, G x) ∈ ball (0 : ℝ × ℝ) r} :=
    fun p => φ.symm (p.1, j p.2)
  have hkG : ∀ p, ρ (k p).1 - c = r * ι p.2 ∧ G (k p).1 = 0 := fun p => by
    have h1 := hφ (k p)
    simp only [k, Homeomorph.apply_symm_apply] at h1
    exact ⟨(congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm⟩
  have hkT : ∀ p, (k p).1 ∈ T := fun p => hT ▸ ⟨hOW (k p).2.1, (k p).2.2.1, (hkG p).2⟩
  let e : Y × ℝ → T := fun p => ⟨(k p).1, hkT p⟩
  have he : IsOpenEmbedding e := by
    refine ⟨IsEmbedding.codRestrict (IsEmbedding.subtypeVal.comp
      (φ.symm.isEmbedding.comp (IsEmbedding.id.prodMap hjc))) T hkT, ?_⟩
    rw [show range e = Subtype.val ⁻¹' (O ∩ {x | |ρ x - c| < r}) from ?_]
    · exact (hO.inter (isOpen_lt (hρ.continuous.sub continuous_const).abs
        continuous_const)).preimage continuous_subtype_val
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨(k p).2.1, ?_⟩
      show |ρ (k p).1 - c| < r
      rw [(hkG p).1, abs_mul, abs_of_pos hr]
      exact mul_lt_of_lt_one_right hr (abs_lt.2 (ι p.2).2)
    · rintro ⟨hxO, hxr⟩
      obtain ⟨-, hx0, hxG⟩ : (x : M) ∈ W ∧ 0 ≤ h x ∧ G x = 0 := hT.le x.2
      let z : {x | x ∈ O ∧ 0 ≤ h x ∧ (ρ x - c, G x) ∈ ball (0 : ℝ × ℝ) r} :=
        ⟨x, hxO, hx0, by simpa [Prod.norm_def, hxG, hr] using hxr⟩
      have hs : (ρ x.1 - c) / r ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 (by
        rw [abs_div, abs_of_pos hr, div_lt_one hr]
        exact hxr)
      refine ⟨((φ z).1, ι.symm ⟨_, hs⟩), Subtype.ext ?_⟩
      show ((φ.symm ((φ z).1, j (ι.symm ⟨_, hs⟩))) : M) = z.1
      rw [show ((φ z).1, j (ι.symm ⟨_, hs⟩)) = φ z from Prod.ext rfl (Subtype.ext ?_),
        φ.symm_apply_apply]
      rw [hφ z]
      simp [j, z, hxG, mul_div_cancel₀ _ hr.ne']
  have key := HasEulerChar.of_seam (X := T) (A := Subtype.val ⁻¹' {x | ρ x ≤ c})
    (B := Subtype.val ⁻¹' {x | c ≤ ρ x}) (e := e)
    ((isClosed_le hρ.continuous continuous_const).preimage continuous_subtype_val)
    ((isClosed_le continuous_const hρ.continuous).preimage continuous_subtype_val)
    (eq_univ_of_forall fun x => le_total (ρ x.1) c) he
    (fun p => by
      show ρ (k p).1 ≤ c ↔ _
      rw [← sub_nonpos, (hkG p).1, mul_nonpos_iff_pos_imp_nonpos, ← hle p.2 0, hι0]
      exact ⟨fun h => h.1 hr, fun h => ⟨fun _ => h, fun _ => hr.le⟩⟩)
    (fun p => by
      show c ≤ ρ (k p).1 ↔ _
      rw [← sub_nonneg, (hkG p).1, mul_nonneg_iff_of_pos_left hr, ← hle 0 p.2, hι0])
    (fun x hx => by
      have hxY : x.1 ∈ Y := ⟨x.2, le_antisymm hx.1 hx.2⟩
      let z : {x | x ∈ O ∧ 0 ≤ h x ∧ (ρ x - c, G x) ∈ ball (0 : ℝ × ℝ) r} :=
        ⟨x, hYO hxY, (hT.le x.2).2.1, by
          simpa [show ρ x.1 = c from hxY.2, (hT.le x.2).2.2] using hr⟩
      refine ⟨(⟨x, hxY⟩, 0), Subtype.ext ?_⟩
      show (φ.symm _ : M) = z.1
      rw [show ((⟨x, hxY⟩ : Y), j 0) = φ z from Prod.ext (Subtype.ext (hφ0 z hxY).symm)
        (Subtype.ext ?_), φ.symm_apply_apply]
      rw [hφ z]
      simp [j, z, hι0, show ρ x.1 = c from hxY.2, (hT.le x.2).2.2])
    (ha.of_homeomorph ?_) (hb.of_homeomorph ?_) hd
  · exact key
  · exact (subsetHomeomorph inter_subset_left).trans
      (Homeomorph.setCongr (by ext x; simp))
  · exact (subsetHomeomorph inter_subset_left).trans
      (Homeomorph.setCongr (by ext x; simp))

end Canon

end
