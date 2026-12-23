import Canon.Other.Proofs.Lemmas.Analysis.MonotoneInterpolation
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.RealisesTransport
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.StageGrow

/-!
# The grown tree put in standard position

The leaf of the grown tree, far to the south-west, is brought back by a drop of the new line, a
product of maps of the lines, shears and the turn round the whole leaf, and the class of the
layers is computed there.

## Main results

* `Canon.Clasper.Realises.exists_stageGrow`
-/

noncomputable section

open Set
open scoped ContDiff
open Real (smoothTransition)

namespace Canon.Clasper

open PlaneMotion (MeetsInLines Homotopic IsTracks TrackGroup slots slotPoint stemDrop moveOne
  bandExchange exchangeLoop bandPoints isTracks_tracks shearIm)

variable {f : Fin 3 → ℝ → ℝ} {C : Set ℂ} {m : ℕ}
  {T : GraphClasper (standardOrientation 3)} {v : Fin T.numConstituents}

theorem wideTwist_fixed {w : ℂ} (hx : w.re ∈ Icc (-2 : ℝ) (1 / 8)) (hy : |w.im| ≤ 6) (z : ℝ) :
    wideTwist.toFun z w = w := by
  refine wideTwist_toFun_eq_self (.inl ?_) z
  obtain ⟨a, b⟩ := abs_le.1 hy
  nlinarith [hx.1, hx.2]

theorem stageShift_toFun_one (w : ℂ) : stageShift.toFun 1 w = w + 1 := by
  rw [stageShift, PlaneMotion.shearRe_toFun_one]
  apply Complex.ext <;> simp

theorem isCompact_stageWindow (m : ℕ) : IsCompact (stageWindow m) := by
  have e : stageWindow m =
      Complex.equivRealProdCLM.symm '' (Icc (-200 : ℝ) (m + 1) ×ˢ Icc (-200 : ℝ) 200) := by
    ext w
    constructor
    · exact fun hw => ⟨(w.re, w.im), hw, Complex.equivRealProdCLM.symm_apply_apply w⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
  rw [e]
  exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

/-- Coordinates that put a leaf far to the south-west in standard position and shift the upper
right of the plane by `1`. -/
theorem exists_stageChart {f₂ : Fin 3 → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f₂ i))
    (hm : ∀ i, StrictMono (f₂ i)) (hbox : ∀ a ∈ Icc (-5 : ℝ) 7, ∀ b ∈ Icc (-4 : ℝ) 4,
      f₂ 0 a ∈ Icc (-3 / 2 : ℝ) (-9 / 8) ∧ f₂ 1 b < -200) :
    ∃ (Φ : PlaneMotion) (f' : Fin 3 → ℝ → ℝ) (g₀ g₁ : ℝ → ℝ),
      IsStageLeaf f' ∧ (∀ i, ContDiff ℝ ∞ (f' i)) ∧ (∀ i, StrictMono (f' i)) ∧ f' 2 = f₂ 2 ∧
      StrictMono g₀ ∧ StrictMono g₁ ∧ (∀ t, -3 / 4 ≤ t → g₀ t = t) ∧ g₀ (-2) = -4 ∧
      (∀ w, Φ.toFun 1 w =
        ⟨g₀ w.re + 1, g₁ w.im + 20 * smoothTransition (-8 * g₀ w.re - 6)⟩) ∧
      (∀ w : ℂ, -3 / 4 ≤ w.re → -8 ≤ w.im → Φ.toFun 1 w = stageShift.toFun 1 w) ∧
      ∀ a ∈ Icc (-5 : ℝ) 7, ∀ b ∈ Icc (-4 : ℝ) 4,
        Φ.toFun 1 ⟨f₂ 0 a, f₂ 1 b⟩ = ⟨f' 0 a, f' 1 b⟩ := by
  set x₀ : Fin 7 → ℝ :=
    ![-2, f₂ 0 (-5), f₂ 0 (-9 / 2), f₂ 0 (-33 / 10), f₂ 0 (-1 / 2), f₂ 0 0, f₂ 0 7]
  set y₀ : Fin 7 → ℝ := ![-4, -3, -5 / 2, -17 / 8, -9 / 8, -1, -7 / 8]
  set x₁ : Fin 7 → ℝ :=
    ![f₂ 1 (-4), f₂ 1 (-3), f₂ 1 (-11 / 4), f₂ 1 (-5 / 2), f₂ 1 (-2), f₂ 1 0, f₂ 1 4]
  set y₁ : Fin 7 → ℝ := ![-26, -321 / 16, -20, -319 / 16, -19, -18, -14]
  have hx₀ : StrictMono x₀ := by
    have h1 := (hbox (-5) (by norm_num) 0 (by norm_num)).1.1
    have := @hm 0
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> simp [x₀] <;> first | linarith | exact this (by norm_num)
  have hy₀ : StrictMono y₀ := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> simp [y₀] <;> norm_num
  have hx₁ : StrictMono x₁ := by
    have := @hm 1
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> simp [x₁] <;> exact this (by norm_num)
  have hy₁ : StrictMono y₁ := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> simp [y₁] <;> norm_num
  have hlow₀ : ∀ i, x₀ i < -3 / 4 := fun i => by
    have h1 := (hbox 7 (by norm_num) 0 (by norm_num)).1.2
    have h2 : x₀ i ≤ x₀ 6 := hx₀.monotone (Fin.le_last i)
    have h3 : x₀ 6 = f₂ 0 7 := by simp [x₀]
    linarith
  have hlow₁ : ∀ i, x₁ i < -8 := fun i => by
    have h1 := (hbox 0 (by norm_num) 4 (by norm_num)).2
    have h2 : x₁ i ≤ x₁ 6 := hx₁.monotone (Fin.le_last i)
    have h3 : x₁ 6 = f₂ 1 4 := by simp [x₁]
    linarith
  obtain ⟨g₀, hg₀, hd₀, hs₀, hid₀, hv₀⟩ := exists_deriv_pos_interpolation_below Finset.univ x₀ y₀
    (fun i _ => hlow₀ i) (fun i _ => by fin_cases i <;> simp [y₀] <;> norm_num)
    (fun i _ j _ h => hy₀ (hx₀.lt_iff_lt.1 h))
    (fun i _ j _ h => by rw [hx₀.injective h])
  obtain ⟨g₁, hg₁, hd₁, hs₁, hid₁, hv₁⟩ := exists_deriv_pos_interpolation_below Finset.univ x₁ y₁
    (fun i _ => hlow₁ i) (fun i _ => by fin_cases i <;> simp [y₁] <;> norm_num)
    (fun i _ j _ h => hy₁ (hx₁.lt_iff_lt.1 h))
    (fun i _ j _ h => by rw [hx₁.injective h])
  obtain ⟨P, hP, -⟩ := PlaneMotion.exists_product hg₀ hg₁ hd₀ hd₁ hs₀ hs₁
  have hφ : ContDiff ℝ ∞ fun x : ℝ => 20 * smoothTransition (-8 * x - 6) :=
    contDiff_const.mul (smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))
  set Φ : PlaneMotion := (P.trans (shearIm _ hφ)).trans stageShift
  have hΦ : ∀ w, Φ.toFun 1 w =
      ⟨g₀ w.re + 1, g₁ w.im + 20 * smoothTransition (-8 * g₀ w.re - 6)⟩ := fun w => by
    simp only [Φ, PlaneMotion.trans_toFun_one, hP, PlaneMotion.shearIm_toFun_one,
      stageShift_toFun_one]
    apply Complex.ext <;> simp
  have hm₀ := strictMono_of_deriv_pos hd₀
  have hm₁ := strictMono_of_deriv_pos hd₁
  refine ⟨Φ, ![fun a => g₀ (f₂ 0 a) + 1, fun b => g₁ (f₂ 1 b) + 20, f₂ 2], g₀, g₁, ?_,
    fun i => ?_, fun i => ?_, rfl, hm₀, hm₁, hid₀, ?_, hΦ, fun w a b => ?_, fun a ha b hb => ?_⟩
  · have a : ∀ i, g₀ (x₀ i) = y₀ i := fun i => hv₀ i (Finset.mem_univ i)
    have b : ∀ i, g₁ (x₁ i) = y₁ i := fun i => hv₁ i (Finset.mem_univ i)
    have a1 := a 1; have a2 := a 2; have a3 := a 3; have a4 := a 4; have a5 := a 5
    have a6 := a 6; have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3
    have b4 := b 4; have b5 := b 5; have b6 := b 6
    simp [x₀, y₀, x₁, y₁] at a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6
    constructor <;> simp [*] <;> norm_num
  · fin_cases i <;> simp
    exacts [(hg₀.comp (hf 0)).add contDiff_const, (hg₁.comp (hf 1)).add contDiff_const, hf 2]
  · fin_cases i <;> simp
    exacts [(hm₀.comp (hm 0)).add_const 1, (hm₁.comp (hm 1)).add_const 20, hm 2]
  · simpa [x₀, y₀] using hv₀ 0 (Finset.mem_univ 0)
  · rw [hΦ, stageShift_toFun_one, hid₀ _ a, hid₁ _ b,
      smoothTransition.zero_of_nonpos (show -8 * w.re - 6 ≤ 0 by linarith)]
    apply Complex.ext <;> simp
  · rw [hΦ]
    have hle : g₀ (f₂ 0 a) ≤ -7 / 8 := by
      have := hm₀.monotone ((hm 0).monotone ha.2)
      have e := hv₀ 6 (Finset.mem_univ 6)
      simp [x₀, y₀] at e
      linarith
    dsimp only
    rw [smoothTransition.one_of_one_le (show 1 ≤ -8 * g₀ (f₂ 0 a) - 6 by linarith), mul_one]
    rfl

/-- A tree that realises two layers in standard position grows to a tree in standard position
with one slot more that realises any motion of the class of the layers in their new form. -/
theorem Realises.exists_stageGrow {G₁ G₁' G₂ F : PlaneMotion}
    (h : Realises T v f C (slots m) (G₁.trans G₂)) (hleaf : IsStageLeaf f)
    (hwin : stageWindow m ⊆ C) {K₀ : Knot} (hK₀ : MeetsInLines K₀ C (slots m))
    (hG₁ : G₁.SupportedIn (stageWindow m \ leafZone))
    (hG₁' : G₁'.SupportedIn (sideStrip m))
    (hG₂ : G₂.SupportedIn (sideStrip m)) (h0 : ∀ z, G₂.toFun z 0 = 0)
    (hfix₁ : ∀ q ∈ slots m, G₁.toFun 1 q = q) (hfix₁' : ∀ q ∈ slots m, G₁'.toFun 1 q = q)
    (h0' : G₁'.toFun 1 0 = 0) (hfix₂ : ∀ q ∈ slots m, G₂.toFun 1 q = q)
    (hfirst : ∀ yp ∈ Ioo (2 : ℝ) 6, ∀ R : Set ℂ,
      (∀ q ∈ R, q.re ∈ Icc (-2 : ℝ) (-1) ∧ q.im ≤ -200) → R.Finite →
      Homotopic univ (insert ⟨0, yp⟩ (slots m) ∪ R) G₁.tracks
        (G₁'.changeCoordinates (stemDrop yp).symm).tracks)
    (hF : F.SupportedIn (stageWindow (m + 1) \ leafPlan))
    (hFside : ∀ w : ℂ, w.re = 0 → |w.im| ≤ 1 / 16 → F.toFun 1 w = w)
    (hFfix : ∀ q ∈ slots (m + 1), F.toFun 1 q = q)
    (hom : ∀ R Q : Set ℂ, (∀ q ∈ R, |q.re| ≤ 1 / 8 ∧ q.im = 2) →
      (∀ q ∈ Q, q.re = 0 ∧ |q.im| ≤ 1 / 16) → (R ∪ Q).Finite →
      Homotopic univ (slots (m + 1) ∪ R ∪ Q) (layerForm G₁' G₂).tracks F.tracks) :
    ∃ (T' : GraphClasper (standardOrientation 3)) (v' : Fin T'.numConstituents)
      (f' : Fin 3 → ℝ → ℝ) (C' : Set ℂ), T'.treeDegree = T.treeDegree + 1 ∧ IsStageLeaf f' ∧
        stageWindow (m + 1) ⊆ C' ∧ Realises T' v' f' C' (slots (m + 1)) F := by
  obtain ⟨T₂, v₂, f₂, yp, δ, hdeg, hyp, hf₂, hm₂, hbox, hconf, hreal⟩ :=
    h.exists_grown_exchange hleaf hwin hK₀ hG₁ hG₂ h0 hfix₁ hfix₂ hfirst
  obtain ⟨Φ, f', g₀, g₁, hleaf', hf', hm', hf'2, hg₀, hg₁, hid, hr₀, hΦ, hΦshift, hΦbox⟩ :=
    exists_stageChart hf₂ hm₂ hbox
  set G : PlaneMotion := (stemDrop yp).trans Φ with hG
  set G' : PlaneMotion := G.trans wideTwist with hG'
  have hdrop : ∀ w : ℂ, 3 / 16 ≤ |w.re| → (stemDrop yp).toFun 1 w = w := fun w hw =>
    PlaneMotion.shearIm_toFun_of_eq_zero _ _ (by
      rw [PlaneMotion.stemBump_of_le_abs hw, mul_zero])
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  -- where the points go
  have hGp : G.toFun 1 ⟨0, yp⟩ = 1 := by
    simp only [hG, PlaneMotion.trans_toFun_one]
    rw [show (stemDrop yp).toFun 1 ⟨0, yp⟩ = 0 by
      rw [PlaneMotion.stemDrop, PlaneMotion.shearIm_toFun_one,
        PlaneMotion.stemBump_of_abs_le (by norm_num)]
      apply Complex.ext <;> simp, hΦshift 0 (by norm_num) (by norm_num), stageShift_toFun_one,
      zero_add]
  have hGslot : ∀ q ∈ slots m, G.toFun 1 q = q + 1 := fun q hq => by
    obtain ⟨a, -, c⟩ := re_of_mem_slots hq
    rw [hG, PlaneMotion.trans_toFun_one, hdrop q (le_abs.2 (.inl (by linarith))),
      hΦshift q (by linarith) (by rw [c]; norm_num), stageShift_toFun_one]
  have hGbox : ∀ a ∈ Icc (-5 : ℝ) 7, ∀ b ∈ Icc (-4 : ℝ) 4,
      G.toFun 1 ⟨f₂ 0 a, f₂ 1 b⟩ = ⟨f' 0 a, f' 1 b⟩ := fun a ha b hb => by
    rw [hG, PlaneMotion.trans_toFun_one, hdrop _ (le_abs.2 (.inr ?_)), hΦbox a ha b hb]
    show 3 / 16 ≤ -f₂ 0 a
    linarith [(hbox a ha b hb).1.2]
  have hG'box : ∀ a ∈ Icc (-5 : ℝ) 7, ∀ b ∈ Icc (-4 : ℝ) 4,
      G'.toFun 1 ⟨f₂ 0 a, f₂ 1 b⟩ = ⟨f' 0 a, f' 1 b⟩ := fun a ha b hb => by
    obtain ⟨i, j⟩ := hleaf'.mem_Icc hm' ha hb
    rw [hG', PlaneMotion.trans_toFun_one, hGbox a ha b hb,
      wideTwist_fixed i (abs_le.2 ⟨j.1, j.2⟩)]
  have hwideSlots : ∀ q ∈ slots (m + 1), wideTwist.toFun 1 q = q := by
    rintro _ ⟨i, rfl⟩
    rcases Nat.eq_zero_or_pos (i : ℕ) with e | e
    · rw [show ((fun p : Fin (m + 1) => slotPoint p) i) = 1 from
        Complex.ext (by simp [slotPoint, e]) (by simp [slotPoint])]
      exact twists_toFun_one_one.1
    · refine wideTwist_toFun_eq_self (.inr ?_) 1
      have : (1 : ℝ) ≤ (i : ℕ) := by exact_mod_cast e
      simp [slotPoint]
      nlinarith
  have hGimage : G.toFun 1 '' insert ⟨0, yp⟩ (slots m) = slots (m + 1) := by
    rw [image_insert_eq, hGp, image_congr hGslot]
    refine Subset.antisymm ?_ ?_
    · rintro w (rfl | ⟨_, ⟨i, rfl⟩, rfl⟩)
      · exact ⟨0, Complex.ext (by simp [slotPoint]) (by simp [slotPoint])⟩
      · exact ⟨i.succ, Complex.ext (by simp [slotPoint]) (by simp [slotPoint])⟩
    · rintro _ ⟨i, rfl⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact .inl (Complex.ext (by simp [slotPoint]) (by simp [slotPoint]))
      · exact .inr ⟨slotPoint j, ⟨j, rfl⟩,
          Complex.ext (by simp [slotPoint]) (by simp [slotPoint])⟩
  have hG'image : G'.toFun 1 '' insert ⟨0, yp⟩ (slots m) = slots (m + 1) := by
    rw [show G'.toFun 1 = wideTwist.toFun 1 ∘ G.toFun 1 from
      funext fun w => PlaneMotion.trans_toFun_one _ _ w, image_comp, hGimage]
    exact (image_congr hwideSlots).trans (image_id' _)
  have hplan : ∀ {a b c d : ℝ}, -5 ≤ a → b ≤ 7 → -4 ≤ c → d ≤ 4 →
      ∀ w ∈ planRect f₂ a b c d, G'.toFun 1 w ∈ planRect f' a b c d := by
    rintro a b c d ha hb hc hd _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (hG'box _ ⟨ha.trans hx.1.1, hx.1.2.trans hb⟩ _
      ⟨hc.trans hx.2.1, hx.2.2.trans hd⟩).symm⟩
  -- the motion in the plane of the grown tree
  set F₂ : PlaneMotion := F.changeCoordinates G'.symm with hF₂
  have hinv : ∀ w, G'.symm.invFun 1 w = G'.toFun 1 w := fun w =>
    G'.symm.injective 1 (by rw [G'.symm.right_inv, PlaneMotion.symm_toFun_one, G'.left_inv])
  have hF₂1 : ∀ w, F.toFun 1 (G'.toFun 1 w) = G'.toFun 1 w → F₂.toFun 1 w = w := fun w hw => by
    rw [hF₂, PlaneMotion.changeCoordinates_toFun, hinv, hw, PlaneMotion.symm_toFun_one,
      G'.left_inv]
  set C' : Set ℂ := G'.invFun 1 '' stageWindow (m + 1) with hC'
  have hC'c : IsCompact C' :=
    (isCompact_stageWindow (m + 1)).image G'.endHomeomorph.symm.continuous
  have hsupp : F₂.SupportedIn (C' \ planRect f₂ (-3) 6 (-2) 2) := by
    exact (hF.changeCoordinates G'.symm).mono fun w ⟨u, ⟨hu, hu'⟩, e⟩ => by
      rw [PlaneMotion.symm_toFun_one] at e
      subst e
      refine ⟨⟨u, hu, rfl⟩, fun hm => hu' ?_⟩
      have := hplan (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ hm
      rw [G'.right_inv] at this
      obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := this
      have hhi := ((hm' 1).monotone (hb.2.trans (show (2 : ℝ) ≤ 4 by norm_num))).trans
        hleaf'.north_le
      have hwest := hleaf'.west_le.trans
        ((hm' 0).monotone (show (-5 : ℝ) ≤ a by linarith [ha.1]))
      exact ⟨⟨hwest, ((hm' 0).monotone (show a ≤ 7 by linarith [ha.2])).trans hleaf'.east_le⟩,
        hleaf'.rect_lo.trans ((hm' 1).monotone hb.1), hhi⟩
  have hside : ∀ w ∈ leafSide f₂, F₂.toFun 1 w = w := by
    rintro w ⟨b, hb, rfl⟩
    refine hF₂1 _ ?_
    rw [hG'box 0 (by norm_num) b ⟨by linarith [hb.1], by linarith [hb.2]⟩, hleaf'.centre]
    refine hFside _ rfl (abs_le.2 ⟨?_, ?_⟩)
    · linarith [hleaf'.side_lo, (hm' 1).monotone hb.1.le]
    · linarith [hleaf'.side_hi, (hm' 1).monotone hb.2.le]
  have hfix : ∀ w ∈ insert ⟨0, yp⟩ (slots m), F₂.toFun 1 w = w := by
    exact fun w hw => hF₂1 w (hFfix _ (hG'image.subset (mem_image_of_mem _ hw)))
  have hclass : ∀ R ⊆ leafAxis f₂, ∀ Q ⊆ leafSide f₂, (R ∪ Q).Finite →
      Homotopic univ (insert ⟨0, yp⟩ (slots m) ∪ R ∪ Q)
        ((G₁'.changeCoordinates (stemDrop yp).symm).trans
          ((G₂.changeCoordinates (stemDrop yp).symm).changeCoordinates
            (bandExchange (f₂ 1 0) yp δ))).tracks F₂.tracks := by
    intro R hR Q hQ hfin
    set P : Set ℂ := insert ⟨0, yp⟩ (slots m) ∪ R ∪ Q with hP
    set P' : Set ℂ := slots (m + 1) ∪ G.toFun 1 '' R ∪ G.toFun 1 '' Q with hP'
    have hGP : G.toFun 1 '' P = P' := by rw [hP, image_union, image_union, hGimage]
    have hf'1 : ∀ b ∈ Icc (-4 : ℝ) 4, f' 1 b = g₁ (f₂ 1 b) + 20 := fun b hb => by
      have e := hΦbox 0 (by norm_num) b hb
      rw [hΦ, Complex.mk.injEq, hleaf'.centre] at e
      rw [← e.2, smoothTransition.one_of_one_le
        (show 1 ≤ -8 * g₀ (f₂ 0 0) - 6 by linarith [e.1]), mul_one]
    have hR' : ∀ q ∈ G.toFun 1 '' R, |q.re| ≤ 1 / 8 ∧ q.im = 2 := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hR hu
      rw [hGbox t ⟨by linarith [ht.1], by linarith [ht.2]⟩ 0 (by norm_num)]
      refine ⟨abs_le.2 ⟨?_, ?_⟩, hleaf'.axis⟩
      · linarith [hleaf'.axis_lo, (hm' 0).monotone ht.1.le]
      · linarith [hleaf'.east_le, (hm' 0).monotone (show t ≤ 7 by linarith [ht.2])]
    have hQ' : ∀ q ∈ G.toFun 1 '' Q, q.re = 0 ∧ |q.im| ≤ 1 / 16 := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨b, hb, rfl⟩ := hQ hu
      rw [hGbox 0 (by norm_num) b ⟨by linarith [hb.1], by linarith [hb.2]⟩]
      refine ⟨hleaf'.centre, abs_le.2 ⟨?_, ?_⟩⟩
      · linarith [hleaf'.side_lo, (hm' 1).monotone hb.1.le]
      · linarith [hleaf'.side_hi, (hm' 1).monotone hb.2.le]
    have hwideP : ∀ q ∈ P', wideTwist.toFun 1 q = q := by
      rintro q ((hq | hq) | hq)
      · exact hwideSlots q hq
      · obtain ⟨a, b⟩ := hR' q hq
        obtain ⟨a₁, a₂⟩ := abs_le.1 a
        exact wideTwist_fixed ⟨by linarith, by linarith⟩ (by rw [b]; norm_num) 1
      · obtain ⟨a, b⟩ := hQ' q hq
        exact wideTwist_fixed ⟨by linarith, by linarith⟩ (by linarith) 1
    -- the layers shifted
    have hlayer : ∀ {L₀ : PlaneMotion}, L₀.SupportedIn (sideStrip m) →
        (L₀.changeCoordinates (stemDrop yp).symm).changeCoordinates G =
          L₀.changeCoordinates stageShift := fun {L₀} hL₀ =>
      PlaneMotion.eq_of_toFun_eq (PlaneMotion.changeCoordinates_changeCoordinates.trans
        (PlaneMotion.changeCoordinates_toFun_congr hL₀ fun w hw => by
          rw [PlaneMotion.trans_toFun_one, hG, PlaneMotion.trans_toFun_one,
            PlaneMotion.symm_toFun_one, (stemDrop yp).right_inv,
            hΦshift w hw.1.1 (by linarith [hw.2.1])]))
    have hshift : ∀ {L₀ : PlaneMotion}, L₀.SupportedIn (sideStrip m) →
        (∀ q ∈ slots m, L₀.toFun 1 q = q) → L₀.toFun 1 0 = 0 →
        IsTracks univ P' (L₀.changeCoordinates stageShift).tracks :=
      fun {L₀} hL₀ hfx hz => isTracks_tracks (fun z w hw => absurd (mem_univ w) hw)
        (subset_univ _) fun q hq => by
        have hsub : stageShift.invFun 1 q = q - 1 := stageShift.injective 1 (by
          rw [stageShift.right_inv, stageShift_toFun_one, sub_add_cancel])
        rw [PlaneMotion.changeCoordinates_toFun, hsub]
        suffices L₀.toFun 1 (q - 1) = q - 1 by
          rw [this, stageShift_toFun_one, sub_add_cancel]
        rcases hq with (hq | hq) | hq
        · obtain ⟨i, rfl⟩ := hq
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · rwa [show slotPoint ((0 : Fin (m + 1)) : ℕ) - 1 = 0 from
              Complex.ext (by simp [slotPoint]) (by simp [slotPoint])]
          · rw [show slotPoint (j.succ : ℕ) - 1 = slotPoint j from
              Complex.ext (by simp [slotPoint]) (by simp [slotPoint])]
            exact hfx _ ⟨j, rfl⟩
        · refine hL₀ 1 _ fun hm => ?_
          have := (abs_le.1 (hR' q hq).1).2
          have := hm.1.1
          simp at this
          linarith
        · refine hL₀ 1 _ fun hm => ?_
          have := (hQ' q hq).1
          have := hm.1.1
          simp at this
          linarith
    -- the exchange
    have hbe := ((hconf R hR Q hQ).homotopic_bandExchange (C := univ) (subset_univ _)
      (fun _ _ _ => mem_univ _) fun _ _ _ _ => mem_univ _).mapTracks G
    rw [show bandPoints yp R Q (slots m) = P by rw [hP, bandPoints, union_singleton], hGP,
      image_univ, show range (G.toFun 1) = univ from G.endHomeomorph.surjective.range_eq] at hbe
    set c : ℝ → ℂ := fun z => G.toFun 1 (exchangeLoop (f₂ 1 0) yp δ z) with hc
    have hbe' : Homotopic univ P' ((bandExchange (f₂ 1 0) yp δ).changeCoordinates G).tracks
        (moveOne 1 c) := by
      refine hbe.trans (Homotopic.of_eq hbe.right fun q _ => funext fun z => ?_)
      simp only [PlaneMotion.mapTracks, moveOne]
      by_cases hq : q = 1
      · rw [if_pos hq, if_pos (by rw [hq, ← hGp, G.left_inv])]
      · rw [if_neg hq, if_neg fun e => hq (by rw [← G.right_inv 1 q, e, hGp]), G.right_inv]
    have hshape : ∀ q ∈ P', q = 1 ∨ (2 ≤ q.re ∧ q.im = 0) ∨ (|q.re| ≤ 1 / 8 ∧ q.im = 2) ∨
        (q.re = 0 ∧ |q.im| ≤ 1 / 16) := by
      rintro q ((⟨i, rfl⟩ | hq) | hq)
      · rcases Nat.eq_zero_or_pos (i : ℕ) with e | e
        · exact .inl (Complex.ext (by simp [slotPoint, e]) (by simp [slotPoint]))
        · refine .inr (.inl ⟨?_, rfl⟩)
          have : (1 : ℝ) ≤ (i : ℕ) := by exact_mod_cast e
          simp [slotPoint]
          linarith
      exacts [.inr (.inr (.inl (hR' q hq))), .inr (.inr (.inr (hQ' q hq)))]
    have hcre : ∀ z, (c z).re = g₀ (exchangeLoop (f₂ 1 0) yp δ z).re + 1 := fun z => by
      simp [hc, hG, PlaneMotion.trans_toFun_one, hΦ, PlaneMotion.stemDrop,
        PlaneMotion.shearIm_toFun_one]
    have hg0 : g₀ 0 = 0 := hid 0 (by norm_num)
    -- under the leaf
    have hunder : ∀ z, |(c z).re| ≤ 1 / 8 →
        (exchangeLoop (f₂ 1 0) yp δ z).re < -3 / 4 ∧
          (c z).im = g₁ (exchangeLoop (f₂ 1 0) yp δ z).im + 20 := fun z hz => by
      have hle : g₀ (exchangeLoop (f₂ 1 0) yp δ z).re ≤ -7 / 8 := by
        have := (abs_le.1 hz).2
        rw [hcre] at this
        linarith
      have hlt : (exchangeLoop (f₂ 1 0) yp δ z).re < -3 / 4 := by
        by_contra hge
        have := hid _ (not_lt.1 hge)
        linarith [not_lt.1 hge]
      refine ⟨hlt, ?_⟩
      simp only [hc, hG, PlaneMotion.trans_toFun_one]
      rw [hdrop _ (le_abs.2 (.inr (show 3 / 16 ≤ -(exchangeLoop (f₂ 1 0) yp δ z).re by linarith))),
        hΦ]
      show _ + 20 * _ = _
      rw [smoothTransition.one_of_one_le
        (show 1 ≤ -8 * g₀ (exchangeLoop (f₂ 1 0) yp δ z).re - 6 by linarith), mul_one]
    have hheight : ∀ q ∈ P', q ≠ 1 → |q.re| ≤ 1 / 8 →
        (q.im = 2 ∧ q.im = g₁ (f₂ 1 0) + 20) ∨
          (|q.im| ≤ 1 / 16 ∧ q.im < g₁ (f₂ 1 0 - δ / 2) + 20) := by
      rintro q ((hq | hq) | hq) hne hre
      · exfalso
        rcases hshape q (.inl (.inl hq)) with rfl | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
        · exact hne rfl
        · linarith [(abs_le.1 hre).2]
        · linarith [(re_of_mem_slots hq).2.2]
        · linarith [(re_of_mem_slots hq).1, (abs_le.1 hre).2]
      · refine .inl ⟨(hR' q hq).2, ?_⟩
        rw [(hR' q hq).2, ← hleaf'.axis, hf'1 0 (by norm_num)]
      · refine .inr ⟨(hQ' q hq).2, ?_⟩
        obtain ⟨u, hu, rfl⟩ := hq
        have hlow := ((hconf R hR Q hQ).below u hu).2
        obtain ⟨b, hb, rfl⟩ := hQ hu
        have hb' : b ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
        rw [hGbox 0 (by norm_num) b hb']
        show f' 1 b < _
        rw [hf'1 b hb']
        linarith [hg₁ (show f₂ 1 b < f₂ 1 0 - δ / 2 by
          simp at hlow
          linarith [(hconf R hR Q hQ).delta_mem.1])]
    have hspec := PlaneMotion.exchangeLoop_spec (f₂ 1 0) yp δ
    have hloop : Homotopic univ P' (moveOne 1 c) (narrowTwist.trans wideTwist.symm).tracks := by
      obtain ⟨hN, hW, e⟩ := mk_moveOne_eq_narrowTwist_mul (r₀ := -3) convex_univ (subset_univ _)
        (subset_univ P') hshape hbe'.right ⟨by norm_num, by norm_num⟩
        (by rw [hcre, (hspec 0).1, hr₀]; norm_num)
        (fun z => by
          obtain ⟨-, ⟨a, b⟩, -⟩ := hspec z
          rw [hcre]
          constructor <;> linarith [hg₀.monotone a, hg₀.monotone b])
        (fun q hq hre h2 z hx => by
          obtain ⟨hlt, him⟩ := hunder z (hx ▸ hre)
          obtain ⟨-, b⟩ := (hheight q hq (fun e => by norm_num [e] at hre) hre).resolve_right
            fun h => by rw [h2, abs_le] at h; linarith [h.1.2]
          rw [him]
          refine ⟨fun hz => ?_, fun hz => ?_⟩
          · rw [((hspec z).2.2.1 hz).resolve_left fun e => by linarith]
            linarith [b, hg₁ (show f₂ 1 0 - δ / 2 < f₂ 1 0 by
              linarith [(hconf R hR Q hQ).delta_mem.1])]
          · rw [((hspec z).2.2.2 hz).resolve_left (fun e => by linarith) |>.resolve_left fun e => by
              have := hcre z
              rw [e, hr₀, ← hx] at this
              linarith [(abs_le.1 hre).1]]
            linarith [b, hg₁ (show f₂ 1 0 < f₂ 1 0 + (yp - 2) by linarith [hyp.1])])
        fun q hq h0 h2 z hx => by
          have hre : |q.re| ≤ 1 / 8 := by rw [h0, abs_zero]; norm_num
          obtain ⟨hlt, him⟩ := hunder z (hx ▸ hre)
          obtain ⟨-, b⟩ := (hheight q hq (fun e => by norm_num [e] at hre) hre).resolve_left
            fun h => by rw [h.1, abs_le] at h2; linarith [h2.2]
          rw [him]
          refine b.trans_le ?_
          rcases le_total z (1 / 2) with hz | hz
          · rw [((hspec z).2.2.1 hz).resolve_left fun e => by linarith]
          · rw [((hspec z).2.2.2 hz).resolve_left (fun e => by linarith) |>.resolve_left fun e => by
              have := hcre z
              rw [e, hr₀, ← hx] at this
              linarith [(abs_le.1 hre).1]]
            linarith [hg₁.monotone (show f₂ 1 0 - δ / 2 ≤ f₂ 1 0 + (yp - 2) by
              linarith [hyp.1, (hconf R hR Q hQ).delta_mem.1])]
      have hfixN : ∀ q ∈ P', (narrowTwist.trans wideTwist.symm).toFun 1 q = q := fun q hq => by
        rw [PlaneMotion.trans_toFun_one, TrackGroup.toFun_one hN hq, PlaneMotion.symm_toFun_one]
        exact wideTwist.injective 1 (by rw [wideTwist.right_inv, TrackGroup.toFun_one hW hq])
      have univS : ∀ F₀ : PlaneMotion, F₀.SupportedIn univ := fun _ _ w hw =>
        absurd (mem_univ w) hw
      have hT := isTracks_tracks (univS (narrowTwist.trans wideTwist.symm)) (subset_univ P') hfixN
      have hWs := isTracks_tracks (univS wideTwist.symm) (subset_univ P') fun q hq => by
        rw [PlaneMotion.symm_toFun_one]
        exact wideTwist.injective 1 (by rw [wideTwist.right_inv, TrackGroup.toFun_one hW hq])
      refine (TrackGroup.mk_eq_mk (hS := subset_univ P') hbe'.right hT).1 ?_
      rw [e, TrackGroup.mk_trans hN hWs hT, TrackGroup.mk_symm hW hWs]
    -- put together
    have hseen : Homotopic univ P' (((G₂.changeCoordinates (stemDrop yp).symm).changeCoordinates
          (bandExchange (f₂ 1 0) yp δ)).changeCoordinates G).tracks
        ((G₂.changeCoordinates stageShift).changeCoordinates
          (narrowTwist.trans wideTwist.symm)).tracks := by
      set B := (bandExchange (f₂ 1 0) yp δ).changeCoordinates G
      have e : ((G₂.changeCoordinates (stemDrop yp).symm).changeCoordinates
            (bandExchange (f₂ 1 0) yp δ)).changeCoordinates G =
          (G₂.changeCoordinates stageShift).changeCoordinates B := by
        rw [← hlayer hG₂]
        exact PlaneMotion.eq_of_toFun_eq (funext fun z => funext fun w => by
          simp [B, PlaneMotion.changeCoordinates_toFun, G.left_inv,
            show ∀ u, B.invFun 1 u =
              G.toFun 1 ((bandExchange (f₂ 1 0) yp δ).invFun 1 (G.invFun 1 u)) from fun _ => rfl])
      rw [e]
      have hN := hloop.right
      have hB := hbe'.left
      have univS : ∀ F₀ : PlaneMotion, F₀.SupportedIn univ := fun _ _ w hw =>
        absurd (mem_univ w) hw
      have ht := hshift hG₂ hfix₂ (h0 1)
      have hend : ∀ {H : PlaneMotion}, IsTracks univ P' H.tracks → ∀ q ∈ P', H.toFun 1 q = q :=
        fun hH q hq => hH.ends q hq 1 (by simp)
      have h₁ := ht.changeCoordinates (univS B) (hend hB)
      have h₂ := ht.changeCoordinates (univS (narrowTwist.trans wideTwist.symm)) (hend hN)
      refine (TrackGroup.mk_eq_mk (hS := subset_univ P') h₁ h₂).1 ?_
      rw [TrackGroup.mk_changeCoordinates ht hB (univS _) (univS _) h₁,
        TrackGroup.mk_changeCoordinates ht hN (univS _) (univS _) h₂,
        (TrackGroup.mk_eq_mk (hS := subset_univ P') hB hN).2 (hbe'.trans hloop)]
    have hinner : Homotopic univ P'
        (((G₁'.changeCoordinates (stemDrop yp).symm).trans
          ((G₂.changeCoordinates (stemDrop yp).symm).changeCoordinates
            (bandExchange (f₂ 1 0) yp δ))).changeCoordinates G).tracks
        ((G₁'.changeCoordinates stageShift).trans
          ((G₂.changeCoordinates stageShift).changeCoordinates
            (narrowTwist.trans wideTwist.symm))).tracks := by
      rw [show ∀ A B : PlaneMotion, (A.trans B).changeCoordinates G =
          (A.changeCoordinates G).trans (B.changeCoordinates G) from fun A B =>
        PlaneMotion.eq_of_toFun_eq (funext fun z => funext fun w => by
          simp [PlaneMotion.changeCoordinates_toFun, PlaneMotion.trans_toFun, G.left_inv]),
        hlayer hG₁']
      have ht := hshift hG₁' hfix₁' h0'
      have hone : ∀ q ∈ P', (G₁'.changeCoordinates stageShift).toFun 1 q = q := fun q hq =>
        ht.ends q hq 1 (by simp)
      refine ((Homotopic.of_eq (ht.concat hseen.left (a := 1 / 2) (by norm_num))
        fun q hq => (PlaneMotion.tracks_trans _ _ (hone q hq)).symm).symm.trans
        ((Homotopic.of_eq ht (fun _ _ => rfl)).concat hseen (by norm_num))).trans
        (Homotopic.of_eq (ht.concat hseen.right (by norm_num))
          fun q hq => (PlaneMotion.tracks_trans _ _ (hone q hq)).symm)
    have hwideImg : wideTwist.toFun 1 '' P' = P' := (image_congr hwideP).trans (image_id' _)
    have hwide := hinner.mapTracks wideTwist
    rw [hwideImg, image_univ,
      show range (wideTwist.toFun 1) = univ from wideTwist.endHomeomorph.surjective.range_eq]
      at hwide
    have hfinP : (G.toFun 1 '' R ∪ G.toFun 1 '' Q).Finite := by
      rw [← image_union]
      exact hfin.image _
    have key := (hwide.trans (hom _ _ hR' hQ' hfinP)).mapTracks G'.symm
    have hback : G'.symm.toFun 1 '' P' = P := by
      rw [← hwideImg, ← hGP, image_image, image_image]
      refine (image_congr fun w _ => ?_).trans (image_id' _)
      rw [PlaneMotion.symm_toFun_one]
      exact G'.injective 1
        ((G'.right_inv 1 _).trans (PlaneMotion.trans_toFun_one G wideTwist w).symm)
    rw [hback, image_univ,
      show range (G'.symm.toFun 1) = univ from G'.symm.endHomeomorph.surjective.range_eq] at key
    refine (Homotopic.of_eq key.left fun q _ => funext fun z => ?_).symm.trans key
    have hGi : G'.toFun 1 = fun w => wideTwist.toFun 1 (G.toFun 1 w) :=
      funext fun w => PlaneMotion.trans_toFun_one _ _ w
    simp only [PlaneMotion.mapTracks, hinv, PlaneMotion.tracks, PlaneMotion.symm_toFun_one]
    refine G'.injective 1 ?_
    rw [G'.right_inv, hGi]
    simp [PlaneMotion.changeCoordinates_toFun, G.left_inv, wideTwist.left_inv]
  obtain ⟨C'', hC'', hR₂⟩ := hreal F₂ C' hC'c hsupp hside hfix hclass
  obtain ⟨T', v', hT', hdeg'⟩ := hR₂.exists_changeCoordinates G' hf' hm' hf'2
    fun a ha b hb => hG'box a ha b (abs_le.1 hb)
  rw [hG'image] at hT'
  have hwin' : stageWindow (m + 1) ⊆ G'.toFun 1 '' C'' := fun w hw =>
    ⟨_, hC'' ⟨w, hw, rfl⟩, G'.right_inv 1 w⟩
  have htoFun : (F₂.changeCoordinates G').toFun = F.toFun := by
    funext z w
    simp only [hF₂, PlaneMotion.changeCoordinates_toFun, hinv, G'.right_inv,
      PlaneMotion.symm_toFun_one]
  rw [PlaneMotion.eq_of_toFun_eq htoFun] at hT'
  exact ⟨T', v', f', _, by rw [hdeg', hdeg], hleaf', hwin', hT'⟩
end Canon.Clasper
