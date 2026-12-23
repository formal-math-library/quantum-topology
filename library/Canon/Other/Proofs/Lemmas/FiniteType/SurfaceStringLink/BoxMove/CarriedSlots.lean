import Canon.Other.Proofs.Lemmas.Analysis.PointMoves
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.EventTracks

/-!
# A braid carried past several strands

A braid is carried past further strands one at a time. The tracks of the word obtained are
homotopic to those of the braid in a band sheared past the further strands, which stand still.

## Main definitions

* `Canon.PlaneMotion.IsCarried`: a word made by carrying past strands one at a time;
* `Canon.PlaneMotion.shear`: the shearing of the plane along the imaginary axis.

## Main results

* `Canon.PlaneMotion.IsCarried.exists_homotopic_shear`
-/

noncomputable section

open Set Function Filter
open scoped ContDiff
open Real (smoothTransition)

namespace Canon.PlaneMotion

open BraidWord (Layer invWord)
open BraidWord.Layer

variable {n M : ℕ} {t : BraidWord n} {ι : Fin n → Fin M} {W : BraidWord M}

/-- The word `W` carries `t` past further strands one at a time, and the strands of `t` are at the
positions `ι`. -/
inductive IsCarried (t : BraidWord n) : ∀ {M : ℕ}, (Fin n → Fin M) → BraidWord M → Prop
  /-- The word itself. -/
  | base : IsCarried t id t
  /-- A further strand at the position `k`, passed on the side `s`. -/
  | carry {M : ℕ} {ι : Fin n → Fin M} {W : BraidWord M} (hW : IsCarried t ι W) (k : Fin (M + 1))
      (s : Bool) : IsCarried t (k.succAbove ∘ ι) (carriedWord k s W)

/-- A carried pure braid is pure. -/
theorem IsCarried.toPerm_eq_one (hW : IsCarried t ι W)
    (ht : BraidGroup.toPerm (BraidGroup.ofWord t) = 1) :
    BraidGroup.toPerm (BraidGroup.ofWord W) = 1 := by
  induction hW with
  | base => exact ht
  | carry hW k s ih =>
    rw [braid_carriedWord, map_mul, map_mul, map_inv, BraidGroup.toPerm_inclusion _ _ ih, mul_one,
      mul_inv_cancel]

/-- A word carried past strands is not empty when the word is not. -/
theorem IsCarried.ne_nil (hW : IsCarried t ι W) (ht : t ≠ []) : W ≠ [] := by
  induction hW with
  | base => exact ht
  | carry hW k s ih => simp [carriedWord, ih]

/-- A carried word keeps the order of the strands. -/
theorem IsCarried.strictMono (hW : IsCarried t ι W) : StrictMono ι := by
  induction hW with
  | base => exact strictMono_id
  | carry hW k s ih => exact (Fin.strictMono_succAbove k).comp ih

/-- The shearing of the plane with the stretches `F` and `E` and the shift `H`. -/
def shear (F H : ℝ → ℝ) (E : ℝ) (w : ℂ) : ℂ := ⟨F w.re, E * w.im + H w.re⟩

/-- A shearing is injective. -/
theorem shear_injective {F H : ℝ → ℝ} {E : ℝ} (hF : Injective F) (hE : E ≠ 0) :
    Injective (shear F H E) := fun w w' e => by
  simp only [shear, Complex.mk.injEq] at e
  have hre := hF e.1
  rw [hre, add_left_inj] at e
  exact Complex.ext hre (mul_left_cancel₀ hE e.2)

/-- A shearing is smooth. -/
theorem contDiff_shear {F H : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H) (E : ℝ) :
    ContDiff ℝ ∞ (shear F H E) :=
  Complex.equivRealProdCLM.symm.contDiff.comp ((hF.comp Complex.reCLM.contDiff).prodMk
    ((contDiff_const.mul Complex.imCLM.contDiff).add (hH.comp Complex.reCLM.contDiff)))

/-- The tracks of `t` sheared to the positions `ι`, the other strands standing still. -/
def shearedTracks (ι : Fin n → Fin M) (F H : ℝ → ℝ) (E : ℝ) (γ : ℂ → ℝ → ℂ) : ℂ → ℝ → ℂ :=
  slotTracks (Function.extend ι (fun p z => shear F H E (γ (slotPoint p) z))
    fun q _ => slotPoint q)

/-- A carried word moves as the braid in a band sheared past the further strands, which stand
still outside it. -/
theorem IsCarried.exists_homotopic_shear (hW : IsCarried t ι W)
    (ht : BraidGroup.toPerm (BraidGroup.ofWord t) = 1) (htn : t ≠ []) :
    ∃ F H : ℝ → ℝ, ∃ E ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ H ∧ (∀ x, 0 < deriv F x) ∧
      (∀ᶠ x in atTop, F x = x ∧ H x = 0) ∧
      MapsTo F (Icc 0 (n + 1)) (Icc 0 (M + 1)) ∧ (∀ x, E + |H x| ≤ 1) ∧
      (∀ p : Fin n, F ((p : ℕ) + 1) = (ι p : ℕ) + 1 ∧ H ((p : ℕ) + 1) = 0) ∧
      (∀ q : Fin M, q ∉ range ι → ∀ x, F x = (q : ℕ) + 1 → 4 * E < |H x|) ∧
      Homotopic (rect M) (slots M) (layerTracks (ofWord W))
        (shearedTracks ι F H E (layerTracks (ofWord t))) := by
  induction hW with
  | base =>
    refine ⟨id, fun _ => 0, 1, ⟨one_pos, le_rfl⟩, contDiff_id, contDiff_const, fun x => by simp,
      Eventually.of_forall fun x => ⟨rfl, rfl⟩, mapsTo_id _, fun x => by simp, fun p => ⟨rfl, rfl⟩,
      fun q hq => absurd ⟨q, rfl⟩ hq,
      Homotopic.of_eq (isTracks_layerTracks (by rw [bottom_ofWord, ht, inv_one])
        (isSigned_ofWord t)) ?_⟩
    rintro _ ⟨p, rfl⟩
    funext z
    rw [shearedTracks, slotTracks_slotPoint]
    rw [show p = id p from rfl, injective_id.extend_apply, id_eq]
    simp [shear]
  | @carry M ι W hW k s ih =>
    obtain ⟨F, H, E, hE, hFs, hHs, hFd, hFev, hFmap, hH, hFH, hfar, hhom⟩ := ih
    obtain ⟨f, hfs, hfd, hfout, hfp⟩ := exists_move_tuple (p := (0 : ℝ)) (q := M + 2)
      (t := fun p : Fin M => (p : ℕ) + 1) (w := fun p : Fin M => ((k.succAbove p : ℕ) : ℝ) + 1)
      (fun a b hab => by simpa using hab)
      (fun a b hab => by simpa using Fin.strictMono_succAbove k hab)
      (fun p => ⟨by positivity, by
        have : ((p : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast p.isLt
        linarith⟩)
      (fun p => ⟨by positivity, by
        have : ((k.succAbove p : ℕ) : ℝ) + 1 ≤ M + 1 := by exact_mod_cast (k.succAbove p).isLt
        linarith⟩)
    have hfm : StrictMono f := strictMono_of_deriv_pos hfd
    have hf0 : f 0 = 0 := hfout 0 fun hm => hm.1.false
    have hfM : ∀ x, x ≤ (M : ℝ) + 1 → f x ≤ M + 2 := fun x hx => by
      rw [← hfout (M + 2) fun hm => hm.2.false]
      exact hfm.monotone (by linarith)
    set h : ℝ → ℝ := fun x =>
      -(crossingSign s / 4) * smoothTransition (2 - 8 * (x - ((k : ℕ) + 1)) ^ 2)
    have hhs : ContDiff ℝ ∞ h := contDiff_const.mul (smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))))
    have hhk : h ((k : ℕ) + 1) = -(crossingSign s / 4) := by
      simp [h, smoothTransition.one_of_one_le]
    have hh0 : ∀ p : Fin M, h ((k.succAbove p : ℕ) + 1) = 0 := fun p => by
      have hne : (k.succAbove p : ℕ) ≠ k := fun e => Fin.succAbove_ne k p (Fin.ext e)
      have h1 : (1 : ℝ) ≤ (((k.succAbove p : ℕ) : ℝ) - (k : ℕ)) ^ 2 := by
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · have : ((k.succAbove p : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hlt
          nlinarith
        · have : ((k : ℕ) : ℝ) + 1 ≤ (k.succAbove p : ℕ) := by exact_mod_cast hlt
          nlinarith
      simp only [h]
      rw [smoothTransition.zero_of_nonpos (by ring_nf at h1 ⊢; linarith), mul_zero]
    have habs : |crossingSign s| = 1 := by cases s <;> simp [crossingSign]
    have hh : ∀ x, |h x| ≤ 1 / 4 := fun x => by
      simp only [h]
      rw [abs_mul, abs_neg, abs_div, habs, abs_of_nonneg (smoothTransition.nonneg _)]
      norm_num
      exact smoothTransition.le_one _
    set G : ℂ → ℂ := fun w => ⟨f w.re, 1 / 40 * w.im + h (f w.re)⟩
    have hGs : ContDiff ℝ ∞ G := Complex.equivRealProdCLM.symm.contDiff.comp
      ((hfs.comp Complex.reCLM.contDiff).prodMk ((contDiff_const.mul Complex.imCLM.contDiff).add
        (hhs.comp (hfs.comp Complex.reCLM.contDiff))))
    have hGrect : MapsTo G (rect M) (rect (M + 1)) := fun w hw => by
      obtain ⟨⟨a, b⟩, c, d⟩ := hw
      refine ⟨⟨hf0 ▸ hfm.monotone a, by push_cast; linarith [hfM _ b]⟩, ?_, ?_⟩ <;>
        simp only [G] <;>
        linarith [(abs_le.1 (hh (f w.re))).1, (abs_le.1 (hh (f w.re))).2]
    have hGinj : Injective G := fun w w' e => by
      simp only [G, Complex.mk.injEq] at e
      have hre := hfm.injective e.1
      rw [hre, add_left_inj] at e
      exact Complex.ext hre (mul_left_cancel₀ (by norm_num) e.2)
    have hGslot : ∀ p : Fin M, G (slotPoint p) = slotPoint (k.succAbove p : ℕ) := fun p => by
      simp [G, slotPoint, hfp, hh0]
    have hGk : ∀ w ∈ rect M, G w ≠ slotPoint (k : ℕ) := fun w hw e => by
      simp only [G, slotPoint, Complex.mk.injEq] at e
      rw [e.1, hhk] at e
      obtain ⟨-, c, d⟩ := hw
      cases s <;> simp [crossingSign] at e <;> linarith
    -- a homotopy of tracks is carried into the band beside the strand that stands still
    let J : (ℂ → ℝ → ℂ) → ℂ → ℝ → ℂ := fun γ => slotTracks
      (Fin.insertNth (α := fun _ => ℝ → ℂ) k (fun _ => slotPoint k)
        fun p z => G (γ (slotPoint p) z))
    have hJ : ∀ {γ}, IsTracks (rect M) (slots M) γ →
        IsTracks (rect (M + 1)) (slots (M + 1)) (J γ) := fun {γ} hγ => by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro _ ⟨j, rfl⟩
        simp only [J, slotTracks_slotPoint]
        rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨p, rfl⟩
        · simp only [Fin.insertNth_apply_same]; exact contDiff_const
        · simp only [Fin.insertNth_apply_succAbove]
          exact hGs.comp (hγ.contDiff _ ⟨p, rfl⟩)
      · rintro _ ⟨j, rfl⟩ z hz
        simp only [J, slotTracks_slotPoint]
        rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨p, rfl⟩
        · simp only [Fin.insertNth_apply_same]
        · simp only [Fin.insertNth_apply_succAbove]
          rw [hγ.ends _ ⟨p, rfl⟩ z hz, hGslot]
      · rintro _ ⟨j, rfl⟩ z
        simp only [J, slotTracks_slotPoint]
        rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨p, rfl⟩
        · simp only [Fin.insertNth_apply_same]; exact slots_subset ⟨j, rfl⟩
        · simp only [Fin.insertNth_apply_succAbove]
          exact hGrect (hγ.mem _ ⟨p, rfl⟩ z)
      · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ z e
        simp only [J, slotTracks_slotPoint] at e
        rcases Fin.eq_self_or_eq_succAbove k i with hi | ⟨p, hi⟩ <;>
          rcases Fin.eq_self_or_eq_succAbove k j with hj | ⟨p', hj⟩ <;> rw [hi, hj] at e ⊢ <;>
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at e
        · exact absurd e.symm (hGk _ (hγ.mem _ ⟨p', rfl⟩ z))
        · exact absurd e (hGk _ (hγ.mem _ ⟨p, rfl⟩ z))
        · rw [Fin.ext (slotPoint_injective
            (hγ.injective _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ z (hGinj e)))]
    have hJhom : Homotopic (rect (M + 1)) (slots (M + 1)) (J (layerTracks (ofWord W)))
        (J (shearedTracks ι F H E (layerTracks (ofWord t)))) := by
      refine Relation.TransGen.lift J (fun γ δ => ?_) _ _ hhom
      rintro ⟨Γ, hsm, hΓ, h₀, h₁⟩
      refine ⟨fun u => J (Γ u), ?_, fun u => hJ (hΓ u), ?_, ?_⟩ <;> rintro _ ⟨j, rfl⟩
      · simp only [J, slotTracks_slotPoint]
        rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨p, rfl⟩
        · simp only [Fin.insertNth_apply_same]; exact contDiff_const
        · simp only [Fin.insertNth_apply_succAbove]
          exact hGs.comp (hsm _ ⟨p, rfl⟩)
      all_goals
        simp only [J, slotTracks_slotPoint]
        rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨p, rfl⟩
        · simp only [Fin.insertNth_apply_same]
        · simp only [Fin.insertNth_apply_succAbove]
          first | rw [h₀ _ ⟨p, rfl⟩] | rw [h₁ _ ⟨p, rfl⟩]
    have hside : crossingSign s * h ((k : ℕ) + 1) < -(1 / 40 / 2) := by
      rw [hhk, mul_neg, ← mul_div_assoc, crossingSign_mul_self]
      norm_num
    have hcar := homotopic_carriedWord k s (hW.toPerm_eq_one ht) (hW.ne_nil htn) hfm hfs hhs
      hfp hh0 (ε := 1 / 40) ⟨by norm_num, by norm_num⟩
      (fun x => (hh x).trans (by norm_num)) hside
    refine ⟨f ∘ F, fun x => 1 / 40 * H x + h (f (F x)), 1 / 40 * E,
      ⟨by linarith [hE.1], by linarith [hE.2]⟩, hfs.comp hFs,
      (contDiff_const.mul hHs).add (hhs.comp (hfs.comp hFs)), fun x => ?_, ?_, fun x hx => ?_,
      fun x => ?_, fun p => ?_, fun q hq x hx => ?_, ?_⟩
    · rw [((hfs.differentiable (by simp) _).hasDerivAt.comp x
        (hFs.differentiable (by simp) x).hasDerivAt).deriv]
      exact mul_pos (hfd _) (hFd x)
    · filter_upwards [hFev, eventually_ge_atTop ((M : ℝ) + 2),
        eventually_ge_atTop (((k : ℕ) : ℝ) + 3)] with x ⟨e1, e2⟩ hxM hxk
      have hfx : f x = x := hfout x fun hm => by linarith [hm.2]
      simp only [comp_apply, e1, e2, hfx, h, mul_zero, zero_add, true_and]
      rw [smoothTransition.zero_of_nonpos (by nlinarith), mul_zero]
    · obtain ⟨h1, h2⟩ := hFmap hx
      exact ⟨hf0 ▸ hfm.monotone h1, by push_cast; simp only [comp_apply]; linarith [hfM _ h2]⟩
    · have h1 := abs_add_le (1 / 40 * H x) (h (f (F x)))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 40)] at h1
      linarith [hH x, hh (f (F x))]
    · obtain ⟨e1, e2⟩ := hFH p
      simp only [comp_apply]
      rw [e1, hfp, e2]
      simp [hh0]
    · simp only [comp_apply] at hx ⊢
      rcases Fin.eq_self_or_eq_succAbove k q with rfl | ⟨j, rfl⟩
      · rw [hx, hhk]
        have hHx : |H x| ≤ 1 := by linarith [hH x, hE.1]
        rw [abs_le] at hHx
        have hE1 := hE.2
        cases s <;> simp [crossingSign]
        · rw [lt_abs]; left; linarith
        · rw [lt_abs]; right; linarith
      · have hFx : F x = (j : ℕ) + 1 := hfm.injective (by rw [hx, hfp])
        have hj : j ∉ range ι := fun ⟨p, hp⟩ => hq ⟨p, by simp [hp]⟩
        rw [hx, hh0, add_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 40)]
        linarith [hfar j hj x hFx]
    · refine hcar.trans ?_
      have hbent : bentTracks k f h (1 / 40) W = J (layerTracks (ofWord W)) := rfl
      rw [hbent]
      refine hJhom.trans (Homotopic.of_eq hJhom.right ?_)
      rintro _ ⟨j, rfl⟩
      funext z
      simp only [J, shearedTracks, slotTracks_slotPoint]
      rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨q, rfl⟩
      · rw [Fin.insertNth_apply_same,
          extend_apply' (f := j.succAbove ∘ ι) _ _ _ (fun ⟨p, hp⟩ => Fin.succAbove_ne j (ι p) hp)]
      · rw [Fin.insertNth_apply_succAbove]
        have hinj := hW.strictMono.injective
        by_cases hq : ∃ p, ι p = q
        · obtain ⟨p, rfl⟩ := hq
          rw [show k.succAbove (ι p) = (k.succAbove ∘ ι) p from rfl,
            (Fin.succAbove_right_injective.comp hinj).extend_apply, hinj.extend_apply]
          simp only [G, shear, Complex.mk.injEq, comp_apply, true_and]
          ring
        · rw [extend_apply' (f := k.succAbove ∘ ι) _ _ _
              (fun ⟨p, hp⟩ => hq ⟨p, Fin.succAbove_right_injective hp⟩),
            extend_apply' _ _ _ hq]
          exact hGslot q

end Canon.PlaneMotion
