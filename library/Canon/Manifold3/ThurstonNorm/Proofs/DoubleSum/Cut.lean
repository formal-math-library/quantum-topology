/-
The Euler characteristic of a part of a level cut along a transversal function.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ProductBox
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.Pieces
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerGluing
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# A part of a level cut along a transversal function

A compact part of a level in a side, cut along the zeros of a function that is transversal to it
and to its intersection with the edge, has the Euler characteristic of the two parts less that of
the cutting curve. The curve may have ends on the edge.

## Main results

* `Manifold3.DoubleSum.hasEulerChar_of_cut`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Manifold3.DoubleSum

open Canon Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- The Euler characteristic of a part of a level is that of its two sides of a transversal
function less that of the zeros of the function on it. -/
theorem hasEulerChar_of_cut {L O : Set N} {h F : N → ℝ} (hL : IsLevelPart L O h F) {s : N → ℝ}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hpair : ∀ x ∈ L, s x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, s y)) x))
    (htriple : ∀ x ∈ L, s x = 0 → h x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((F y, s y), h y)) x))
    {a b c : ℤ} (ha : HasEulerChar ↥(L ∩ {x | s x ≤ 0}) a)
    (hb : HasEulerChar ↥(L ∩ {x | 0 ≤ s x}) b) (hc : HasEulerChar ↥(L ∩ {x | s x = 0}) c) :
    HasEulerChar L (a + b - c) := by
  have hmem : ∀ {x}, x ∈ L ↔ x ∈ O ∧ 0 ≤ h x ∧ F x = 0 := fun {x} => by rw [hL.eq]; rfl
  set Y : Set N := L ∩ {x | s x = 0}
  obtain ⟨O', hO', hYO', hO'O, r₀, hr₀, hbox⟩ := exists_productBox (G := fun y => (F y, s y))
    (f := h) (C := Y) hL.isOpen (hL.contMDiff.prodMk_space hs).contMDiffOn
    hL.isCompactSide.contMDiff.contMDiffOn
    (ext fun x => ⟨fun ⟨hx, hx0⟩ => ⟨(hmem.1 hx).1, (hmem.1 hx).2.1,
        Prod.ext (hmem.1 hx).2.2 hx0⟩,
      fun ⟨h1, h2, h3⟩ => ⟨hmem.2 ⟨h1, h2, congrArg Prod.fst h3⟩, congrArg Prod.snd h3⟩⟩)
    (hL.isCompact.inter_right (isClosed_eq hs.continuous continuous_const))
    (fun x hx => hpair x hx.1 hx.2) fun x hx h0 => htriple x hx.1 hx.2 h0
  obtain ⟨e, he, -, hefix⟩ := hbox r₀ ⟨hr₀, le_rfl⟩
  let ι : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hι0 : (ι 0 : ℝ) = 0 := by
    show ((orderIsoIooNegOneOne ℝ).toHomeomorph 0 : ℝ) = 0
    unfold orderIsoIooNegOneOne
    exact zero_div (1 + |(0 : ℝ)|)
  have hle : ∀ t u, (ι t : ℝ) ≤ ι u ↔ t ≤ u := fun t u =>
    Subtype.coe_le_coe.trans (orderIsoIooNegOneOne ℝ).le_iff_le
  have hball : ∀ t : ℝ, ((0 : ℝ), r₀ * ι t) ∈ ball (0 : ℝ × ℝ) r₀ := fun t => by
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
      Real.norm_eq_abs, abs_mul, abs_of_pos hr₀]
    exact mul_lt_of_lt_one_right hr₀ (abs_lt.2 (ι t).2)
  -- the neighbourhood of the curve in the part
  let D : Set L := {x | x.1 ∈ O' ∧ |s x.1| < r₀}
  have hD : IsOpen D := (hO'.preimage continuous_subtype_val).inter
    (isOpen_lt (hs.continuous.abs.comp continuous_subtype_val) continuous_const)
  have hto : ∀ p : Y × ℝ,
      (e.symm (p.1, ⟨_, hball p.2⟩)).1 ∈ L ∧ s (e.symm (p.1, ⟨_, hball p.2⟩)).1 = r₀ * ι p.2 :=
    fun p => by
    set q := e.symm (p.1, ⟨_, hball p.2⟩)
    have hq : (F q.1, s q.1) = ((0 : ℝ), r₀ * ι p.2) := by rw [← he q, e.apply_symm_apply]
    exact ⟨hmem.2 ⟨hO'O q.2.1, q.2.2.1, congrArg Prod.fst hq⟩, congrArg Prod.snd hq⟩
  have hbox' : ∀ x : D,
      x.1.1 ∈ {y | y ∈ O' ∧ 0 ≤ h y ∧ (F y, s y) ∈ ball (0 : ℝ × ℝ) r₀} := fun x => by
    refine ⟨x.2.1, (hmem.1 x.1.2).2.1, ?_⟩
    rw [(hmem.1 x.1.2).2.2, mem_ball_zero_iff, Prod.norm_def, norm_zero,
      max_eq_right (norm_nonneg _), Real.norm_eq_abs]
    exact x.2.2
  let E : Y × ℝ ≃ₜ D :=
    { toFun := fun p => ⟨⟨_, (hto p).1⟩, (e.symm (p.1, ⟨_, hball p.2⟩)).2.1, by
        show |s (e.symm (p.1, ⟨_, hball p.2⟩)).1| < r₀
        rw [(hto p).2, abs_mul, abs_of_pos hr₀]
        exact mul_lt_of_lt_one_right hr₀ (abs_lt.2 (ι p.2).2)⟩
      invFun := fun x => ((e ⟨x.1.1, hbox' x⟩).1, ι.symm ⟨s x.1.1 / r₀, abs_lt.1 (by
        rw [abs_div, abs_of_pos hr₀, div_lt_one hr₀]; exact x.2.2)⟩)
      left_inv := fun p => by
        refine Prod.ext ?_ (ι.injective ?_)
        · show (e ⟨(e.symm (p.1, ⟨_, hball p.2⟩)).1, _⟩).1 = p.1
          rw [Subtype.coe_eta, e.apply_symm_apply]
        · refine (ι.apply_symm_apply _).trans (Subtype.ext ?_)
          show s (e.symm (p.1, ⟨_, hball p.2⟩)).1 / r₀ = _
          rw [(hto p).2, mul_div_cancel_left₀ _ hr₀.ne']
      right_inv := fun x => Subtype.ext <| Subtype.ext <| by
        set w : ℝ := (ι (ι.symm ⟨s x.1.1 / r₀, abs_lt.1 (by
          rw [abs_div, abs_of_pos hr₀, div_lt_one hr₀]; exact x.2.2)⟩) : ℝ) with hw
        show (e.symm ((e ⟨x.1.1, hbox' x⟩).1, ⟨((0 : ℝ), r₀ * w), _⟩)).1 = x.1.1
        have hq : ((0 : ℝ), r₀ * w) = ((e ⟨x.1.1, hbox' x⟩).2 : ℝ × ℝ) := by
          rw [he, (hmem.1 x.1.2).2.2, hw, ι.apply_symm_apply]
          exact Prod.ext rfl (mul_div_cancel₀ _ hr₀.ne')
        simp only [hq, Subtype.coe_eta, Prod.mk.eta, e.symm_apply_apply]
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact (continuous_subtype_val.comp e.symm.continuous).comp (continuous_fst.prodMk
          ((continuous_const.prodMk (continuous_const.mul (continuous_subtype_val.comp
            (ι.continuous.comp continuous_snd)))).subtype_mk _))
      continuous_invFun := by
        refine (continuous_fst.comp (e.continuous.comp ((continuous_subtype_val.comp
          continuous_subtype_val).subtype_mk _))).prodMk
          (ι.symm.continuous.comp (Continuous.subtype_mk ?_ _))
        exact (hs.continuous.comp (continuous_subtype_val.comp
          continuous_subtype_val)).div_const r₀ }
  have hsE : ∀ p, s (E p).1.1 = r₀ * ι p.2 := fun p => (hto p).2
  have hsub : ∀ {P : Set N}, L ∩ P ⊆ L := fun {P} _ hx => hx.1
  refine HasEulerChar.of_seam (X := L) (Y := Y) (A := Subtype.val ⁻¹' (L ∩ {x | s x ≤ 0}))
    (B := Subtype.val ⁻¹' (L ∩ {x | 0 ≤ s x})) (e := fun p => (E p).1)
    ((hL.isCompact.isClosed.inter (isClosed_le hs.continuous continuous_const)).preimage
      continuous_subtype_val)
    ((hL.isCompact.isClosed.inter (isClosed_le continuous_const hs.continuous)).preimage
      continuous_subtype_val)
    (eq_univ_of_forall fun x => (le_total (s x.1) 0).imp (⟨x.2, ·⟩) (⟨x.2, ·⟩))
    (hD.isOpenEmbedding_subtypeVal.comp E.isOpenEmbedding)
    (fun p => ⟨fun hp => ?_, fun hp => ⟨(E p).1.2, ?_⟩⟩)
    (fun p => ⟨fun hp => ?_, fun hp => ⟨(E p).1.2, ?_⟩⟩) (fun x hx => ?_)
    (ha.of_homeomorph (subsetHomeomorph hsub)) (hb.of_homeomorph (subsetHomeomorph hsub)) hc
  · have h1 : r₀ * (ι p.2 : ℝ) ≤ 0 := hsE p ▸ hp.2
    rw [← hle p.2 0, hι0]
    exact nonpos_of_mul_nonpos_right h1 hr₀
  · show s (E p).1.1 ≤ 0
    rw [hsE, ← mul_zero r₀, ← hι0]
    exact mul_le_mul_of_nonneg_left ((hle _ _).2 hp) hr₀.le
  · have h1 : 0 ≤ r₀ * (ι p.2 : ℝ) := hsE p ▸ hp.2
    rw [← hle 0 p.2, hι0]
    exact nonneg_of_mul_nonneg_right h1 hr₀
  · show 0 ≤ s (E p).1.1
    rw [hsE, ← mul_zero r₀, ← hι0]
    exact mul_le_mul_of_nonneg_left ((hle _ _).2 hp) hr₀.le
  · have h0 : s x.1 = 0 := le_antisymm hx.1.2 hx.2.2
    have hxY : x.1 ∈ Y := ⟨x.2, h0⟩
    have hxD : x ∈ D := ⟨hYO' hxY, by rw [h0, abs_zero]; exact hr₀⟩
    exact ⟨E.symm ⟨x, hxD⟩, congrArg Subtype.val (E.apply_symm_apply ⟨x, hxD⟩)⟩

end Manifold3.DoubleSum

end
