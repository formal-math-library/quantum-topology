import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.Sides
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# The model of the closed lens

The closed lens of a pinched product retracts along the lines of the band onto the part, bijectively
on path classes, and near the rim its frontier is the product of the rim with the line, the lower
sheet being the one half and the upper the other.

## Main results

* `Canon.Crossing.Pinch.exists_lens_retraction`, `Canon.Crossing.Pinch.exists_lens_collar`
-/

noncomputable section

open Set Function Topology Filter
open Path.Homotopic (Quotient)

namespace Canon

namespace Crossing.Pinch

variable {X : Type*} [TopologicalSpace X] [T2Space X] {S T O : Set X} {C : Crossing S T O}
  (P : C.Pinch)

/-- The pinched product is the closed lens by the lines of the band. -/
private theorem exists_coords :
    ∃ φ : P.region ≃ₜ closure P.lens, ∀ q, (φ q : X) = C.leftLine q := by
  have : CompactSpace P.region := isCompact_iff_compactSpace.1 P.isCompact_region
  let f : P.region → closure P.lens := fun q =>
    ⟨C.leftLine q, P.closure_lens.superset (mem_image_of_mem _ q.2)⟩
  have hf : Bijective f := by
    refine ⟨fun a b h => Subtype.ext (P.injOn_leftLine a.2 b.2 (congrArg Subtype.val h)), fun x => ?_⟩
    obtain ⟨q, hq, hx⟩ := P.closure_lens.subset x.2
    exact ⟨⟨q, hq⟩, Subtype.ext hx⟩
  exact ⟨((C.continuous_leftLine.comp continuous_subtype_val).subtype_mk _ :
    Continuous f).homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf), fun q => rfl⟩

/-- The closed lens retracts along its lines onto the part, bijectively on path classes. -/
theorem exists_lens_retraction :
    ∃ r : C(closure P.lens, P.part),
      (∀ (x : closure P.lens) y t, (x : X) = C.leftLine (y, t) → (y, t) ∈ P.region →
        (r x : (S ∩ O : Set X)) = y) ∧
      ∀ x y, Bijective fun γ : Quotient x y => γ.map r := by
  obtain ⟨φ, hφ⟩ := P.exists_coords
  let r : C(closure P.lens, P.part) :=
    ⟨fun x => ⟨(φ.symm x).1.1, P.mem_part_of_mem_region (φ.symm x).2⟩,
      ((continuous_fst.comp continuous_subtype_val).comp φ.symm.continuous).subtype_mk _⟩
  let s : C(P.part, closure P.lens) :=
    ⟨fun y => φ ⟨(y.1, 0), le_rfl, (P.depth_nonneg_iff _).2 y.2⟩,
      φ.continuous.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)⟩
  refine ⟨r, fun x y t hx hq => ?_, ?_⟩
  · have : φ.symm x = ⟨(y, t), hq⟩ := φ.symm_apply_eq.2 (Subtype.ext (hx.trans (hφ ⟨(y, t), hq⟩).symm))
    show (φ.symm x).1.1 = y
    rw [this]
  have hrs : r.comp s = ContinuousMap.id _ := ContinuousMap.ext fun y => Subtype.ext (by
    show (φ.symm (φ ⟨(y.1, 0), _⟩)).1.1 = y.1
    rw [φ.symm_apply_apply])
  let G : unitInterval × closure P.lens → P.region := fun w =>
    ⟨((φ.symm w.2).1.1, (w.1 : ℝ) * (φ.symm w.2).1.2),
      mul_nonneg w.1.2.1 (φ.symm w.2).2.1,
      (mul_le_of_le_one_left (φ.symm w.2).2.1 w.1.2.2).trans (φ.symm w.2).2.2⟩
  have hG : Continuous G := by
    have h := continuous_subtype_val.comp (φ.symm.continuous.comp (continuous_snd (X := unitInterval)))
    exact ((continuous_fst.comp h).prodMk
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_snd.comp h))).subtype_mk _
  let H : ContinuousMap.Homotopy (s.comp r) (ContinuousMap.id _) :=
    { toContinuousMap := ⟨fun w => φ (G w), φ.continuous.comp hG⟩
      map_zero_left := fun x => congrArg φ (Subtype.ext (by simp [G, r]))
      map_one_left := fun x => (congrArg φ (Subtype.ext (by simp [G]))).trans
        (φ.apply_symm_apply x) }
  let e : ContinuousMap.HomotopyEquiv (closure P.lens) P.part :=
    ⟨r, s, ⟨H⟩, by rw [hrs]⟩
  exact fun x y =>
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor.map_bijective _ _

/-- Near the rim the frontier of the lens is the product of the rim with the line, lower sheet
and upper sheet being its two halves. -/
theorem exists_lens_collar :
    ∃ (ε : ℝ) (c : P.rim × ℝ → (Subtype.val ⁻¹' frontier P.lens : Set (closure P.lens))),
      0 < ε ∧ IsOpenEmbedding c ∧ (∀ p, ((c (p, 0) : closure P.lens) : X) = (p.1 : X)) ∧
      ∀ p t, ∃ b : Ioo (-1 : ℝ) 1, (b : ℝ) ∈ Icc 0 ε ∧
        (C.crossLeft (p.1, b), if 0 ≤ t then (0 : ℝ) else (b : ℝ)) ∈ P.region ∧
        ((c (p, t) : closure P.lens) : X) =
          C.leftLine (C.crossLeft (p.1, b), if 0 ≤ t then (0 : ℝ) else (b : ℝ)) := by
  obtain ⟨φ, hφ⟩ := P.exists_coords
  let ε : ℝ := P.width / 4
  have hε : 0 < ε := div_pos P.width_pos four_pos
  have hεw : ε = P.width / 4 := rfl
  let σ : ℝ ≃o Ioo (-1 : ℝ) 1 := orderIsoIooNegOneOne ℝ
  have hσ0 : (σ 0 : ℝ) = 0 := by simp [σ, orderIsoIooNegOneOne, Set.codRestrict]
  let u : ℝ → ℝ := fun t => ε * σ t
  have hu : ∀ t, |u t| < ε := fun t => by
    rw [abs_mul, abs_of_pos hε]
    exact mul_lt_of_lt_one_right hε (abs_lt.2 (σ t).2)
  have hb : ∀ t, |(halfClamp |u t| : ℝ)| < ε := fun t => by
    rw [halfClamp_of_abs_le (by rw [abs_abs]; linarith [hu t, P.width_le, P.width_pos, hεw]), abs_abs]
    exact hu t
  have hbe : ∀ t, (halfClamp |u t| : ℝ) = |u t| := fun t =>
    halfClamp_of_abs_le (by rw [abs_abs]; linarith [hu t, P.width_le, P.width_pos, hεw])
  have hdep : ∀ p ∈ P.rim, ∀ b : Ioo (-1 : ℝ) 1, |(b : ℝ)| < ε →
      P.depth (C.crossLeft (p, b)) = b := fun p hp b hb => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hb
    have := P.width_pos
    have := hεw
    rw [P.depth_crossLeft hp (by linarith), min_eq_right (by linarith),
      max_eq_right (by linarith)]
  let q : P.rim × ℝ → (S ∩ O : Set X) × ℝ := fun w =>
    (C.crossLeft (w.1.1, halfClamp |u w.2|), max 0 (-u w.2))
  have hqd : ∀ w, P.depth (q w).1 = |u w.2| := fun w =>
    (hdep _ w.1.2 _ (hb _)).trans (hbe _)
  have hqR : ∀ w, q w ∈ P.region := fun w =>
    ⟨le_max_left _ _, (max_le (abs_nonneg _) (neg_le_abs _)).trans (hqd w).ge⟩
  have hqfr : ∀ w, (q w).2 = 0 ∨ (q w).2 = P.depth (q w).1 := fun w => by
    rcases le_total 0 (u w.2) with h | h
    · exact .inl (max_eq_left (by linarith))
    · exact .inr ((max_eq_right (by linarith)).trans ((abs_of_nonpos h).symm.trans (hqd w).symm))
  let A : Set (closure P.lens) := Subtype.val ⁻¹' frontier P.lens
  have hA : ∀ w, φ ⟨q w, hqR w⟩ ∈ A := fun w =>
    P.frontier_lens.superset ⟨q w, ⟨hqR w, hqfr w⟩, (hφ ⟨q w, hqR w⟩).symm⟩
  have huc : Continuous u := continuous_const.mul (continuous_subtype_val.comp σ.continuous)
  have hqc : Continuous q := (C.continuous_crossLeft.comp ((continuous_subtype_val.comp
    continuous_fst).prodMk (continuous_halfClamp.comp (huc.comp continuous_snd).abs))).prodMk
      (continuous_const.max (huc.comp continuous_snd).neg)
  let B : Set (S ∩ O : Set X) :=
    C.crossLeft '' (P.rim ×ˢ {b : Ioo (-1 : ℝ) 1 | |(b : ℝ)| < ε})
  have hB : IsOpen B := C.isOpenEmbedding_crossLeft.isOpenMap _
    (P.isClopen_rim.isOpen.prod (isOpen_lt (by fun_prop) continuous_const))
  let N : Set A := {x | (φ.symm x.1).1.1 ∈ B}
  have hcoord : Continuous fun x : A => (φ.symm x.1).1 :=
    continuous_subtype_val.comp (φ.symm.continuous.comp continuous_subtype_val)
  have hN : IsOpen N := hB.preimage (continuous_fst.comp hcoord)
  let e := C.isOpenEmbedding_crossLeft.isEmbedding.toHomeomorph
  have he : ∀ w (h : C.crossLeft w ∈ range C.crossLeft), e.symm ⟨_, h⟩ = w := fun w _ =>
    e.symm_apply_eq.2 (Subtype.ext rfl)
  have hBr : ∀ x : N, (φ.symm x.1.1).1.1 ∈ range C.crossLeft := fun x =>
    image_subset_range _ _ x.2
  have hBc : ∀ x : N, (e.symm ⟨_, hBr x⟩).1 ∈ P.rim := fun x => by
    obtain ⟨w, hw, hwx⟩ := x.2
    rw [show (⟨_, hBr x⟩ : range C.crossLeft) = ⟨C.crossLeft w, mem_range_self w⟩ from
      Subtype.ext hwx.symm, he]
    exact hw.1
  have hsgn : ∀ x : A,
      |P.depth (φ.symm x.1).1.1 - 2 * (φ.symm x.1).1.2| = P.depth (φ.symm x.1).1.1 := fun x => by
    obtain ⟨w, ⟨hw, hs⟩, hx⟩ := P.frontier_lens.subset x.2
    rw [show φ.symm x.1 = ⟨w, hw⟩ from φ.symm_apply_eq.2 (Subtype.ext (hx.symm.trans (hφ ⟨w, hw⟩).symm))]
    have hd := hw.1.trans hw.2
    rcases hs with hs | hs <;> simp only [hs]
    · rw [mul_zero, sub_zero, abs_of_nonneg hd]
    · rw [abs_of_nonpos (by linarith)]
      ring
  have hv : ∀ x : N, (P.depth (φ.symm x.1.1).1.1 - 2 * (φ.symm x.1.1).1.2) / ε ∈
      Ioo (-1 : ℝ) 1 := fun x => by
    obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, hx⟩ := x.2
    have := hsgn x.1
    rw [← hx, hdep p hp b hb] at this ⊢
    refine abs_lt.1 ?_
    rw [abs_div, abs_of_pos hε, div_lt_one hε, this]
    exact (le_abs_self _).trans_lt hb
  let inv : N → P.rim × ℝ := fun x => (⟨_, hBc x⟩, σ.symm ⟨_, hv x⟩)
  have hinv : Continuous inv := by
    have h1 : Continuous fun x : N => (φ.symm x.1.1).1 := hcoord.comp continuous_subtype_val
    exact (Continuous.subtype_mk (continuous_fst.comp (e.symm.continuous.comp
      ((continuous_fst.comp h1).subtype_mk _))) _).prodMk (σ.symm.continuous.comp
      ((((P.continuous_depth.comp (continuous_fst.comp h1)).sub
        (continuous_const.mul (continuous_snd.comp h1))).div_const ε).subtype_mk _))
  let toN : P.rim × ℝ → N := fun w => ⟨⟨φ ⟨q w, hqR w⟩, hA w⟩, by
    show (φ.symm (φ ⟨q w, hqR w⟩)).1.1 ∈ B
    rw [φ.symm_apply_apply]
    exact mem_image_of_mem _ ⟨w.1.2, hb w.2⟩⟩
  let cN : P.rim × ℝ ≃ₜ N :=
    { toFun := toN
      invFun := inv
      left_inv := fun w => by
        refine Prod.ext (Subtype.ext ?_) (σ.symm_apply_eq.2 (Subtype.ext ?_))
        · show (e.symm ⟨(φ.symm (φ ⟨q w, hqR w⟩)).1.1, _⟩).1 = w.1.1
          simp only [φ.symm_apply_apply, q, he]
        · show (P.depth (φ.symm (φ ⟨q w, hqR w⟩)).1.1 - 2 * (φ.symm (φ ⟨q w, hqR w⟩)).1.2) / ε = σ w.2
          rw [φ.symm_apply_apply, hqd, div_eq_iff hε.ne', mul_comm _ ε]
          show |u w.2| - 2 * max 0 (-u w.2) = u w.2
          rcases le_total 0 (u w.2) with h | h
          · rw [abs_of_nonneg h, max_eq_left (by linarith), mul_zero, sub_zero]
          · rw [abs_of_nonpos h, max_eq_right (by linarith)]
            ring
      right_inv := fun x => by
        refine Subtype.ext (Subtype.ext (φ.symm.injective ?_))
        show φ.symm (φ ⟨q (inv x), _⟩) = φ.symm x.1.1
        rw [φ.symm_apply_apply]
        refine Subtype.ext ?_
        have hσu : u (inv x).2 = P.depth (φ.symm x.1.1).1.1 - 2 * (φ.symm x.1.1).1.2 := by
          show ε * (σ (σ.symm ⟨_, hv x⟩) : ℝ) = _
          rw [σ.apply_symm_apply]
          exact mul_div_cancel₀ _ hε.ne'
        show (C.crossLeft ((inv x).1.1, halfClamp |u (inv x).2|), max 0 (-u (inv x).2)) = _
        rw [hσu, hsgn x.1]
        obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, hx⟩ := x.2
        have hp' : (inv x).1.1 = p := by
          show (e.symm ⟨_, hBr x⟩).1 = p
          rw [show (⟨_, hBr x⟩ : range C.crossLeft) = ⟨C.crossLeft (p, b), mem_range_self _⟩ from
            Subtype.ext hx.symm, he]
        have hd : P.depth (φ.symm x.1.1).1.1 = (b : ℝ) := by rw [← hx, hdep p hp b hb]
        refine Prod.ext ?_ ?_
        · rw [hp', hd, ← hx]
          exact congrArg (fun b => C.crossLeft (p, b)) (Subtype.ext (halfClamp_of_abs_le (by
            linarith [show |(b : ℝ)| < ε from hb, P.width_le, P.width_pos, hεw])))
        · obtain ⟨w, ⟨hw, hs⟩, hwx⟩ := P.frontier_lens.subset x.1.2
          show max 0 (-(P.depth (φ.symm x.1.1).1.1 - 2 * (φ.symm x.1.1).1.2)) =
            (φ.symm x.1.1).1.2
          rw [show φ.symm x.1.1 = ⟨w, hw⟩ from
            φ.symm_apply_eq.2 (Subtype.ext (hwx.symm.trans (hφ ⟨w, hw⟩).symm))]
          have hd' := hw.1.trans hw.2
          rcases hs with hs | hs <;> simp only [hs]
          · rw [max_eq_left (by linarith)]
          · rw [max_eq_right (by linarith)]
            ring
      continuous_toFun :=
        ((φ.continuous.comp (hqc.subtype_mk hqR)).subtype_mk _).subtype_mk _
      continuous_invFun := hinv }
  refine ⟨ε, fun w => (cN w).1, hε, hN.isOpenEmbedding_subtypeVal.comp cN.isOpenEmbedding,
    fun p => ?_, fun p t => ⟨halfClamp |u t|, ⟨?_, ?_⟩, ?_⟩⟩
  · show (φ ⟨q (p, 0), _⟩ : X) = _
    rw [hφ]
    show C.leftLine (C.crossLeft (p.1, halfClamp |ε * σ 0|), max 0 (-(ε * σ 0))) = _
    rw [hσ0, mul_zero, abs_zero, neg_zero, max_self, halfClamp_zero]
    show C.left (C.crossLeft (p.1, _), halfClamp 0) = _
    rw [halfClamp_zero, C.left_zero, C.crossLeft_zero]
  · rw [hbe]; exact abs_nonneg _
  · rw [hbe]; exact (hu t).le
  · have hz : (if 0 ≤ t then (0 : ℝ) else (halfClamp |u t| : ℝ)) = max 0 (-u t) := by
      rw [hbe]
      split_ifs with ht
      · have h1 : (0 : ℝ) ≤ σ t := hσ0.symm.le.trans (σ.monotone ht)
        exact (max_eq_left (neg_nonpos.2 (mul_nonneg hε.le h1))).symm
      · have h0 : (σ t : ℝ) ≤ σ 0 := σ.monotone (not_le.1 ht).le
        have h1 : (σ t : ℝ) ≤ 0 := h0.trans hσ0.le
        have h2 : u t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.le h1
        rw [abs_of_nonpos h2, max_eq_right (neg_nonneg.2 h2)]
    rw [hz]
    exact ⟨hqR (p, t), hφ _⟩

end Crossing.Pinch

end Canon

end
