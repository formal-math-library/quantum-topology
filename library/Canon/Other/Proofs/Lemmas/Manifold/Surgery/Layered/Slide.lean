import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Crossing.Step
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Linearise

/-!
# A letter slides over the next one

The layered link of a word does not change, up to Kirby equivalence, when a letter passes above
the next one and is twisted along it: one band slide at each crossing of the two cores.

## Main results

* `LayerCollar.equivalent_slide`
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]

namespace SignedBand.Crossings

variable {a b : SignedBand F} (C : Crossings a b)

/-- The twist along the crossed band shears a crossing. -/
theorem map_twist_time (l : Fin C.num) (n : ℤ) (p : ℝ) :
    (a.map b.twist).band (C.time l p + n, 0) =
      b.band (C.place l + (b.sign : ℤ) * Band.step p, p) := by
  show Band.twist b.band (b.sign : ℤ) (a.band (C.time l p + n, 0)) = _
  rw [C.band_time_add, Band.twist_apply b.isAnnularBand]
  rfl

omit [T2Space F] in
/-- Off the middle of the crossed band the twist along it fixes everything. -/
theorem twist_eq_self (b : SignedBand F) (n : ℤ) {x : F}
    (h : x ∉ b.band '' (univ ×ˢ Icc (-1) 1)) : Band.twist b.band n x = x := by
  by_cases hx : x ∈ range b.band
  · obtain ⟨q, rfl⟩ := hx
    exact Band.twist_apply_of_notMem_Icc b.isAnnularBand n fun hq =>
      h ⟨q, ⟨trivial, by linarith [hq.1], by linarith [hq.2]⟩, rfl⟩
  · exact Band.twist_of_notMem hx n

theorem map_twist_out {t : ℝ} (h : a.band (t, 0) ∉ b.band '' (univ ×ˢ Icc (-1) 1)) :
    (a.map b.twist).band (t, 0) = a.band (t, 0) := twist_eq_self b _ h

theorem fderiv_map_twist_out (c : LayerCollar F) (z : ℝ) {t : ℝ}
    (h : a.band (t, 0) ∉ b.band '' (univ ×ˢ Icc (-1) 1)) :
    fderiv ℝ (c.thickBand (a.map b.twist) z) ((t, 0), 0) =
      fderiv ℝ (c.thickBand a z) ((t, 0), 0) := by
  refine EventuallyEq.fderiv_eq ?_
  filter_upwards [((isClosed_middle b 1).isOpen_compl.preimage
    (a.isAnnularBand.contMDiff.continuous.comp continuous_fst)).mem_nhds
      (show ((t, (0 : ℝ)), (0 : ℝ)) ∈ _ from h)] with q hq
  exact congrArg (fun x => c.toFun (x, z + q.2)) (twist_eq_self b _ hq)

/-- At a crossing the twisted band meets the crossed one after the shear, and the level field
points along it. -/
theorem fderiv_map_twist_time (c : LayerCollar F) {l : Fin C.num} {n : ℤ} {p : ℝ} (hp : |p| ≤ 2)
    {z z' y' : ℝ} (hz : z = z' + y') :
    fderiv ℝ (c.thickBand (a.map b.twist) z) ((C.time l p + n, 0), 0)
        (C.levelTurn c 1 (C.time l p + n)) =
      fderiv ℝ (c.thickBand b z') ((C.place l + (b.sign : ℤ) * Band.step p, p), y')
        ((((b.sign : ℤ) : ℝ), 0), 0) := by
  obtain ⟨h1, h2⟩ := c.parts_eq_of_fderiv_eq (C.band_time_add l p n)
    (show (0 : ℝ) + 0 = 0 + 0 from rfl) (C.fderiv_levelTurn_one c hp (z := 0) (z' := 0) (y' := 0)
      (by ring))
  refine c.fderiv_eq_of_parts_eq (C.map_twist_time l n p) (by rw [add_zero, hz]) ?_ h2
  set q : ℝ × ℝ := (C.place l, p)
  have hb := b.isAnnularBand.contMDiff.mdifferentiable (by simp)
  have hT := b.twist.mdifferentiable (by simp)
  have hS : HasFDerivAt (Band.shear (b.sign : ℤ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ +
          (((b.sign : ℤ) : ℝ) * deriv Band.step p) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    by
      have hd : HasDerivAt (fun y => ((b.sign : ℤ) : ℝ) * Band.step y)
          (((b.sign : ℤ) : ℝ) * deriv Band.step p) q.2 :=
        ((Band.contDiff_step.differentiable (by simp) p).hasDerivAt).const_mul _
      exact ((hasFDerivAt_fst (p := q)).add
        (hd.comp_hasFDerivAt q (hasFDerivAt_snd (p := q)))).prodMk
        (hasFDerivAt_snd (p := q))
  have hA : differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (a.map b.twist).band (C.time l p + n, 0) =
      (differential (𝓡 2) (𝓡 2) b.twist (a.band (C.time l p + n, 0))).comp
        (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) a.band (C.time l p + n, 0)) :=
    mfderiv_comp _ (hT _) (a.isAnnularBand.contMDiff.mdifferentiableAt (by simp))
  have hB : (differential (𝓡 2) (𝓡 2) b.twist (b.band q)).comp
        (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band q) =
      (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band (Band.shear (b.sign : ℤ) q)).comp
        (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Band.shear (b.sign : ℤ)) q) := by
    refine (mfderiv_comp q (hT _) (hb _)).symm.trans ?_
    rw [show (⇑b.twist ∘ b.band) = b.band ∘ Band.shear (b.sign : ℤ) from
      funext fun x => Band.twist_apply b.isAnnularBand _ x]
    exact mfderiv_comp q (hb _) hS.differentiableAt.mdifferentiableAt
  rw [hA, ContinuousLinearMap.comp_apply, h1, C.band_time_add]
  refine (DFunLike.congr_fun hB (((b.sign : ℤ) : ℝ), (0 : ℝ))).trans ?_
  show differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band _ (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) _ q _) = _
  simp only [differential, mfderiv_eq_fderiv, hS.fderiv]
  simp [Band.shear, q]

end SignedBand.Crossings

namespace LayerCollar

variable (c : LayerCollar F) (u v : List (SignedBand F)) {a b : SignedBand F}
  {C : SignedBand.Crossings a b} {η : ℝ} (hη : 0 < η) (hη' : 11 * η ≤ 1)

omit [T2Space F] in
private theorem turn_eq_angle (ε : ℤˣ) (t : ℝ) :
    turn ε t = ((0, cos (2 * π * (-((ε : ℤ) : ℝ) * t))), sin (2 * π * (-((ε : ℤ) : ℝ) * t))) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [turn]

omit [T2Space F] in
private theorem raisedStage_upper (m k : ℕ) (t : ℝ) :
    (C.raisedStage hη hη' m).upperCurve c k t = c.thickBand b ((k : ℝ) + 1) ((t, 0), 0) ∧
      (C.raisedStage hη hη' m).upperFraming c k t =
        fderiv ℝ (c.thickBand b ((k : ℝ) + 1)) ((t, 0), 0) (turn b.sign t) := by
  simp [SignedBand.Crossings.Stage.upperCurve, SignedBand.Crossings.Stage.upperFraming,
    SignedBand.Crossings.raisedStage, SignedBand.Crossings.stepStage,
    SignedBand.Crossings.sidedStage, SignedBand.Crossings.windowAngle, turn_eq_angle]

omit [T2Space F] in
private theorem getElem_word (u v : List (SignedBand F)) (x y : SignedBand F) :
    (∀ h : u.length < (u ++ x :: y :: v).length, (u ++ x :: y :: v)[u.length] = x) ∧
      (∀ h : u.length + 1 < (u ++ x :: y :: v).length, (u ++ x :: y :: v)[u.length + 1] = y) ∧
      ∀ (x' y' : SignedBand F) (i : ℕ) (h : i < (u ++ x :: y :: v).length)
        (h' : i < (u ++ x' :: y' :: v).length), i ≠ u.length → i ≠ u.length + 1 →
          (u ++ x' :: y' :: v)[i] = (u ++ x :: y :: v)[i] := by
  refine ⟨fun h => by simp, fun h => by simp [List.getElem_append_right],
    fun x' y' i h h' h0 h1 => ?_⟩
  rcases Nat.lt_or_ge i u.length with hi | hi
  · simp [List.getElem_append_left hi]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    simp [List.getElem_append_right]

/-- The layered link before the slide is the stage with no crossing raised, up to isotopy. -/
private theorem isIsotopic_raisedStage_zero :
    (c.layeredLink (u ++ a :: b :: v)).IsIsotopic (c.stageLink u v (C.raisedStage hη hη' 0)) := by
  obtain ⟨hwa, hwb, -⟩ := getElem_word u v a b
  set W := u ++ a :: b :: v with hW
  set S := C.raisedStage hη hη' 0 with hS
  have hh : ∀ l p, S.height l p = -1 ∧ S.shift l p = 0 := fun l p => by
    simp [hS, SignedBand.Crossings.raisedStage, SignedBand.Crossings.stepStage,
      SignedBand.Crossings.sidedStage, SignedBand.Crossings.stepHeight,
      SignedBand.Crossings.pathHeight]
  have hlow : ∀ t, S.lowerCurve c u.length t = c.thickBand a u.length ((t, 0), 0) ∧
      S.lowerFraming c u.length t =
        fderiv ℝ (c.thickBand a u.length) ((t, 0), 0) (C.levelTurn c 1 t) := fun t => by
    simp only [SignedBand.Crossings.Stage.lowerCurve, SignedBand.Crossings.Stage.lowerFraming]
    rcases C.near_or_out 1 t with ⟨l, p, n, rfl, hp⟩ | h
    · rw [C.patch_time l n hp, C.patch_time l n hp, (hh l p).1, (hh l p).2, mul_zero, add_zero]
      refine ⟨?_, (C.fderiv_levelTurn_one c (by linarith) (by ring)).symm⟩
      simp [thickBand, C.band_time_add]
    · rw [C.patch_eq_right fun l n p => C.lt_abs_of_out h l n p,
        C.patch_eq_right fun l n p => C.lt_abs_of_out h l n p]
      exact ⟨rfl, rfl⟩
  refine ⟨finCongr rfl, c.isIsotopicVia_of_graphs
    (L := c.layeredLink W) (L' := c.stageLink u v S) (finCongr rfl)
    (fun i : Fin W.length => W[i]) (fun i _ _ => ((i : ℕ) : ℝ))
    (fun i r => if (i : ℕ) = u.length then C.levelTurn c r else turn (W[(i : ℕ)]'i.isLt).sign)
    (fun _ => contDiff_const) (fun _ _ _ => rfl) (fun i => ?_) (fun i r => ?_) (fun i r t => ?_)
    (fun i r t h => absurd (deriv_const t _) h)
    (fun r i j s t hij h => absurd (Fin.ext (Nat.cast_injective h)) hij)
    (fun i t => rfl) (fun i t => ?_) (fun i t => ?_) fun i t => ?_⟩
  · split_ifs
    · exact C.contDiff_levelTurn c
    · exact ((contDiff_const.prodMk (contDiff_const.mul contDiff_snd).cos).prodMk
        (contDiff_const.mul (contDiff_const.mul contDiff_snd).sin))
  · split_ifs
    · exact C.periodic_levelTurn c r
    · intro t; simp [turn, mul_add]
  · split_ifs
    · exact C.levelTurn_ne c r t
    · have := sin_sq_add_cos_sq (2 * π * t)
      by_contra h
      simp [turn] at h
      rw [h.1, h.2] at this
      norm_num at this
  · split_ifs with hi
    · rw [C.levelTurn_zero]
      show fderiv ℝ (c.thickBand (W[(i : ℕ)]'i.isLt) ((i : ℕ) : ℝ)) ((t, 0), 0)
          (turn (W[(i : ℕ)]'i.isLt).sign t) =
        fderiv ℝ (c.thickBand (W[(i : ℕ)]'i.isLt) ((i : ℕ) : ℝ)) ((t, 0), 0) (turn a.sign t)
      simp only [hi, hwa]
    · rfl
  · show (if (i : ℕ) = u.length then S.lowerCurve c u.length
      else if (i : ℕ) = u.length + 1 then S.upperCurve c u.length
      else (c.layeredLink W).curve i) t = c.thickBand (W[(i : ℕ)]'i.isLt) (i : ℕ) ((t, 0), 0)
    split_ifs with hi hi'
    · simp only [hi, hwa]
      exact (hlow t).1
    · simp only [hi', hwb, hS, (c.raisedStage_upper hη hη' 0 u.length t).1, Nat.cast_add,
        Nat.cast_one]
    · rfl
  · show (if (i : ℕ) = u.length then S.lowerFraming c u.length
      else if (i : ℕ) = u.length + 1 then S.upperFraming c u.length
      else (c.layeredLink W).framing i) t = fderiv ℝ (c.thickBand (W[(i : ℕ)]'i.isLt) (i : ℕ))
        ((t, 0), 0) ((if (i : ℕ) = u.length then C.levelTurn c 1
          else turn (W[(i : ℕ)]'i.isLt).sign) t)
    split_ifs with hi hi'
    · simp only [hi, hwa]
      exact (hlow t).2
    · simp only [hi', hwb, hS, (c.raisedStage_upper hη hη' 0 u.length t).2, Nat.cast_add,
        Nat.cast_one]
    · rfl

/-- The height of the lower core over the upper band once all crossings are raised. -/
private def raisedHeight (C : SignedBand.Crossings a b) (η : ℝ) : ℝ → ℝ :=
  C.patch 1 (fun _ p => SignedBand.Crossings.pathHeight η 0 0 1 p) fun _ => -1

include hη in
omit [T2Space F] in
private theorem raised_agree {p : ℝ} (hη' : 11 * η ≤ 1) (h : 1 < |p|) :
    SignedBand.Crossings.pathHeight η 0 0 1 p = -1 :=
  SignedBand.Crossings.pathHeight_out hη (by linarith)

include hη hη' in
omit [T2Space F] in
private theorem raisedHeight_mem (t : ℝ) :
    raisedHeight C η t ∈ Ico (-1 : ℝ) 1 := by
  rcases C.near_or_out 1 t with ⟨l, p, n, rfl, hp⟩ | h
  · rw [raisedHeight, C.patch_time l n hp]
    exact SignedBand.Crossings.pathHeight_mem hη hη' le_rfl le_rfl zero_le_one (by norm_num) le_rfl
  · rw [raisedHeight, C.patch_eq_right fun l n p => C.lt_abs_of_out h l n p]
    norm_num

include hη in
private theorem raisedHeight_sep {s t : ℝ}
    (h : (a.map b.twist).band (s, 0) = b.band (t, 0)) : 0 < raisedHeight C η s := by
  rcases C.near_or_out 1 s with ⟨l, p, n, rfl, hp⟩ | hs
  · rw [C.map_twist_time] at h
    obtain rfl : p = 0 := (b.isAnnularBand.injective_mod _ _ h).1
    rw [raisedHeight, C.patch_time l n hp,
      SignedBand.Crossings.pathHeight_mid hη (by simp; positivity)]
    linarith
  · rw [SignedBand.Crossings.map_twist_out hs] at h
    exact absurd ⟨(t, 0), ⟨trivial, by norm_num⟩, h.symm⟩ hs

include hη hη' in
/-- The stage with all crossings raised is the layered link after the slide, up to isotopy. -/
private theorem isIsotopic_raisedStage_num :
    (c.stageLink u v (C.raisedStage hη hη' C.num)).IsIsotopic
      (c.layeredLink (u ++ b :: a.map b.twist :: v)) := by
  set R := C.raisedStage hη hη' C.num with hR
  set S := smoothTransition
  have hRh : ∀ l p, R.height l p = SignedBand.Crossings.pathHeight η 0 0 1 p := fun l p => by
    simp [hR, SignedBand.Crossings.raisedStage, SignedBand.Crossings.stepStage,
      SignedBand.Crossings.sidedStage, SignedBand.Crossings.stepHeight, l.isLt.ne]
  have hRs : ∀ l p, R.shift l p = LayerCrossing.riseShift η p := fun l p => by
    simp [hR, SignedBand.Crossings.raisedStage, SignedBand.Crossings.stepStage,
      SignedBand.Crossings.sidedStage]
  -- all crossings spread at once
  have hout : ∀ p, 1 < |p| → ∃ m : ℤ, LayerCrossing.riseShift η p = m ∧ Band.step p = m := by
    intro p hp
    rcases le_abs.1 hp.le with h | h
    · refine ⟨1, ?_, ?_⟩
      · have : 1 ≤ p / η := by rw [le_div_iff₀ hη]; linarith
        rw [LayerCrossing.riseShift, smoothTransition.one_of_one_le (by linarith)]; simp
      · rw [Band.step, smoothTransition.one_of_one_le (by linarith)]; simp
    · refine ⟨0, ?_, ?_⟩
      · have : p / η ≤ -1 := by rw [div_le_iff₀ hη]; linarith
        rw [LayerCrossing.riseShift, smoothTransition.zero_of_nonpos (by linarith)]; simp
      · rw [Band.step, smoothTransition.zero_of_nonpos (by linarith)]; simp
  have hsh : ∀ w, ContDiff ℝ ∞ fun p =>
    (1 - S w) * LayerCrossing.riseShift η p + S w * Band.step p :=
    fun w => (contDiff_const.mul LayerCrossing.contDiff_riseShift).add
      (contDiff_const.mul Band.contDiff_step)
  set spread : ℝ → C.Stage := fun w =>
    { R with
      shift := fun _ p => (1 - S w) * LayerCrossing.riseShift η p + S w * Band.step p
      contDiff_shift := fun _ => hsh w
      of_out := fun l p hp => by
        obtain ⟨m, h1, h2⟩ := hout p hp
        exact ⟨(R.of_out l p hp).1, m, by rw [h1, h2]; ring⟩
      apart := fun l l' p m hl e => absurd (C.place_injective l l' m (by linarith)) hl } with hsp
  have hA := c.isIsotopic_stageLink u v (S := spread)
    (fun l => ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
      (LayerCrossing.contDiff_riseShift.comp contDiff_snd)).add
      ((smoothTransition.contDiff.comp contDiff_fst).mul (Band.contDiff_step.comp contDiff_snd)))
    (fun l => (R.contDiff_height l).comp contDiff_snd) contDiff_const
    (R.contDiff_angle.comp contDiff_snd) contDiff_const
  rw [show c.stageLink u v (spread 0) = c.stageLink u v R from stageLink_congr c u v
    (funext fun l => funext fun p => by simp [hsp, S, smoothTransition.zero,
      hRs l p]) rfl rfl rfl rfl]
    at hA
  refine hA.trans ?_
  -- lift the twisted core and lower the other
  set a' := a.map b.twist with ha'
  set k := u.length
  obtain ⟨hwa, hwb, hwo⟩ := getElem_word u v a b
  obtain ⟨hvb, hva, -⟩ := getElem_word u v b a'
  set W := u ++ a :: b :: v with hW
  set W' := u ++ b :: a' :: v with hW'
  set i₀ : Fin W.length := ⟨k, by simp [hW, k]⟩
  set i₁ : Fin W.length := ⟨k + 1, by simp [hW, k]⟩
  set e : Fin W.length ≃ Fin W'.length := (Equiv.swap i₀ i₁).trans (finCongr (by simp [hW, hW']))
  have he : ∀ i : Fin W.length, ((e i : Fin W'.length) : ℕ) =
      if (i : ℕ) = k then k + 1 else if (i : ℕ) = k + 1 then k else i := fun i => by
    simp only [e, Equiv.trans_apply, finCongr_apply_coe, Equiv.swap_apply_def, Fin.ext_iff, i₀, i₁]
    split_ifs <;> simp
  have hband : ∀ i : Fin W.length, W'[((e i : Fin W'.length) : ℕ)]'(e i).isLt =
      if (i : ℕ) = k then a' else if (i : ℕ) = k + 1 then b else W[(i : ℕ)]'i.isLt := fun i => by
    simp only [he i]
    split_ifs with h h'
    · exact hva _
    · exact hvb _
    · exact hwo b a' i i.isLt _ h h'
  set Hm := raisedHeight C η with hHm
  have hHs : ContDiff ℝ ∞ Hm :=
    (C.contDiff_patch (E := ℝ) (f := fun _ _ p => SignedBand.Crossings.pathHeight η 0 0 1 p)
      (g := fun _ _ => (-1 : ℝ))
      (fun l => SignedBand.Crossings.contDiff_pathHeight.comp
        ((contDiff_const (c := ((0, 0, 1) : ℝ × ℝ × ℝ))).prodMk contDiff_snd)) contDiff_const
      fun _ l p n h _ => raised_agree hη hη' h).comp
        ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  have hlow : ∀ t, (spread 1).lowerCurve c k t = c.thickBand a' ((k : ℝ) + 1 + Hm t) ((t, 0), 0) ∧
      (spread 1).lowerFraming c k t =
        fderiv ℝ (c.thickBand a' ((k : ℝ) + 1 + Hm t)) ((t, 0), 0) (C.levelTurn c 1 t) :=
          fun t => by
    simp only [SignedBand.Crossings.Stage.lowerCurve, SignedBand.Crossings.Stage.lowerFraming,
      hHm, raisedHeight]
    rcases C.near_or_out 1 t with ⟨l, p, n, rfl, hp⟩ | h
    · simp only [C.patch_time l n hp]
      rw [show (spread 1).height l p = SignedBand.Crossings.pathHeight η 0 0 1 p from hRh l p,
        show (spread 1).shift l p = Band.step p by simp [hsp, S, smoothTransition.one]]
      refine ⟨?_, (C.fderiv_map_twist_time c (by linarith) rfl).symm⟩
      simp [thickBand, ha', C.map_twist_time]
    · have hne := fun l n p => C.lt_abs_of_out h l n p
      rw [C.patch_eq_right hne, C.patch_eq_right hne, C.patch_eq_right hne,
        show (k : ℝ) + 1 + -1 = k by ring]
      refine ⟨?_, ?_⟩
      · simp [thickBand, ha', SignedBand.Crossings.map_twist_out h]
      · rw [ha', SignedBand.Crossings.fderiv_map_twist_out c k h]
  have hS0 : ∀ x, 0 ≤ S x ∧ S x ≤ 1 := fun x => ⟨smoothTransition.nonneg x,
    smoothTransition.le_one x⟩
  set ζ : Fin W.length → ℝ → ℝ → ℝ := fun i r t =>
    if (i : ℕ) = k then (k : ℝ) + 1 + (1 - S (2 * r)) * Hm t
    else if (i : ℕ) = k + 1 then (k : ℝ) + 1 - S (2 * r) else ((i : ℕ) : ℝ) with hζ
  set A : Fin W.length → SignedBand F := fun i =>
    W'[((e i : Fin W'.length) : ℕ)]'(e i).isLt with hAd
  set fld : Fin W.length → ℝ → ℝ → (ℝ × ℝ) × ℝ := fun i r =>
    if (i : ℕ) = k then C.levelTurn c (1 - S (2 * r - 1)) else turn (A i).sign with hfld
  have hAa : ∀ i : Fin W.length, (i : ℕ) = k → A i = a' := fun i h =>
    (hband i).trans (if_pos h)
  have hAb : ∀ i : Fin W.length, (i : ℕ) = k + 1 → A i = b := fun i h =>
    (hband i).trans (by rw [if_neg (by omega), if_pos h])
  have hAo : ∀ i : Fin W.length, (i : ℕ) ≠ k → (i : ℕ) ≠ k + 1 → A i = W[(i : ℕ)]'i.isLt :=
    fun i h h' => (hband i).trans (by rw [if_neg h, if_neg h'])
  refine ⟨e, c.isIsotopicVia_of_graphs (L := c.stageLink u v (spread 1)) (L' := c.layeredLink W')
    e A ζ fld (fun i => ?_) (fun i r => ?_) (fun i => ?_) (fun i r => ?_) (fun i r t => ?_)
    (fun i r t hd => ?_) (fun r i j s t hij hz hp => ?_) (fun i t => ?_) (fun i t => ?_)
    (fun i t => ?_) fun i t => ?_⟩
  · have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ => S (2 * q.1) :=
      smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)
    simp only [hζ]
    split_ifs
    exacts [contDiff_const.add ((contDiff_const.sub hr).mul (hHs.comp contDiff_snd)),
      contDiff_const.sub hr, contDiff_const]
  · intro t
    simp only [hζ]
    split_ifs
    · rw [show Hm (t + 1) = Hm t from C.periodic_patch (fun _ => rfl) t]
    all_goals rfl
  · simp only [hfld]
    split_ifs
    · exact (C.contDiff_levelTurn c).comp ((contDiff_const.sub (smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const))).prodMk contDiff_snd)
    · exact ((contDiff_const.prodMk (contDiff_const.mul contDiff_snd).cos).prodMk
        (contDiff_const.mul (contDiff_const.mul contDiff_snd).sin))
  · simp only [hfld]
    split_ifs
    · exact C.periodic_levelTurn c _
    · intro t; simp [turn, mul_add]
  · simp only [hfld]
    split_ifs
    · exact C.levelTurn_ne c _ t
    · have := sin_sq_add_cos_sq (2 * π * t)
      by_contra h
      simp [turn] at h
      rw [h.1, h.2] at this
      norm_num at this
  · simp only [hfld, hζ] at hd ⊢
    split_ifs at hd ⊢ with hi hi'
    · rcases le_or_gt (1 : ℝ) (2 * r) with hr | hr
      · simp [S, smoothTransition.one_of_one_le hr] at hd
      · rw [show S (2 * r - 1) = 0 from smoothTransition.zero_of_nonpos (by linarith), sub_zero]
        rcases C.near_or_out 1 t with ⟨l, p, n, rfl, hp⟩ | h
        · rw [C.levelTurn_one c (show |p| ≤ 2 by linarith)]
          exact (C.differential_along c l p).2
        · refine absurd
            (EventuallyEq.deriv_eq (f := fun _ : ℝ => (k : ℝ) + 1 + (1 - S (2 * r)) * -1) ?_
            |>.trans (deriv_const _ _)) hd
          filter_upwards
            [C.eventuallyEq_right (f := fun _ p => SignedBand.Crossings.pathHeight η 0 0 1 p)
            (g := fun _ => (-1 : ℝ)) h] with x hx
          rw [show Hm x = -1 from hx]
    all_goals exact absurd (deriv_const t _) hd
  · -- the cores keep apart
    have hwin : ∀ x, (k : ℝ) ≤ (k : ℝ) + 1 + (1 - S (2 * r)) * Hm x ∧
        (k : ℝ) + 1 + (1 - S (2 * r)) * Hm x < (k : ℝ) + 2 := fun x => by
      have h := raisedHeight_mem (C := C) hη hη' x
      have := hS0 (2 * r)
      constructor <;> nlinarith [h.1, h.2]
    have hoth : ∀ (j : Fin W.length) {x : ℝ}, (j : ℕ) ≠ k → (j : ℕ) ≠ k + 1 →
        (k : ℝ) ≤ x → x < (k : ℝ) + 2 → x ≠ ((j : ℕ) : ℝ) := by
      intro j x h0 h1 hx hx' he
      rw [he] at hx hx'
      have : k ≤ (j : ℕ) ∧ (j : ℕ) < k + 2 := ⟨by exact_mod_cast hx, by exact_mod_cast hx'⟩
      omega
    have hsep : ∀ x y, a'.band (x, 0) = b.band (y, 0) →
        (k : ℝ) + 1 + (1 - S (2 * r)) * Hm x ≠ (k : ℝ) + 1 - S (2 * r) := fun x y hxy he => by
      have h := raisedHeight_sep (C := C) hη hxy
      rcases (hS0 (2 * r)).2.eq_or_lt with h1 | h1
      · rw [h1] at he; linarith
      · nlinarith [mul_pos (sub_pos.2 h1) h, (hS0 (2 * r)).1]
    simp only [hζ] at hz
    have hij' : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    have := hS0 (2 * r)
    split_ifs at hz with hi hj hj' hi' hj hj' hj hj'
    all_goals first
      | omega
      | exact hoth j (by omega) (by omega) (hwin s).1 (hwin s).2 hz
      | exact hoth i (by omega) (by omega) (hwin t).1 (hwin t).2 hz.symm
      | exact hoth j (by omega) (by omega) (by linarith) (by linarith) hz
      | exact hoth i (by omega) (by omega) (by linarith) (by linarith) hz.symm
      | (rw [hAa i hi, hAb j (by assumption)] at hp; exact hsep s t hp hz)
      | (rw [hAa j (by assumption), hAb i (by assumption)] at hp; exact hsep t s hp.symm hz.symm)
      | exact hij' (by exact_mod_cast hz)
  · show (if (i : ℕ) = k then (spread 1).lowerCurve c k
      else if (i : ℕ) = k + 1 then (spread 1).upperCurve c k
      else (c.layeredLink W).curve i) t = c.thickBand (A i) (ζ i 0 t) ((t, 0), 0)
    simp only [hζ, S, mul_zero, smoothTransition.zero, sub_zero, one_mul]
    split_ifs with hi hi'
    · rw [hAa i hi]; exact (hlow t).1
    · rw [hAb i hi']; exact (c.raisedStage_upper (C := C) hη hη' C.num k t).1
    · rw [hAo i hi hi']; rfl
  · show (if (i : ℕ) = k then (spread 1).lowerFraming c k
      else if (i : ℕ) = k + 1 then (spread 1).upperFraming c k
      else (c.layeredLink W).framing i) t =
        fderiv ℝ (c.thickBand (A i) (ζ i 0 t)) ((t, 0), 0) (fld i 0 t)
    simp only [hζ, hfld, S, smoothTransition.zero_of_nonpos (show (0 : ℝ) - 1 ≤ 0 by norm_num),
      mul_zero, smoothTransition.zero, sub_zero, one_mul]
    split_ifs with hi hi'
    · rw [hAa i hi]; exact (hlow t).2
    · rw [hAb i hi']; exact (c.raisedStage_upper (C := C) hη hη' C.num k t).2
    · rw [hAo i hi hi']; rfl
  · show c.thickBand (A i) ((e i : Fin W'.length) : ℕ) ((t, 0), 0) =
      c.thickBand (A i) (ζ i 1 t) ((t, 0), 0)
    simp only [hζ, S, mul_one, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num),
      sub_self,
      zero_mul, add_zero, he i, add_sub_cancel_right]
    split_ifs <;> simp
  · show fderiv ℝ (c.thickBand (A i) ((e i : Fin W'.length) : ℕ)) ((t, 0), 0) (turn (A i).sign t) =
      fderiv ℝ (c.thickBand (A i) (ζ i 1 t)) ((t, 0), 0) (fld i 1 t)
    simp only [hζ, hfld, S, mul_one, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num),
      show smoothTransition (2 - 1) = 1 by norm_num [smoothTransition.one], sub_self,
      zero_mul, add_zero, he i, add_sub_cancel_right, C.levelTurn_zero]
    split_ifs with hi hi'
    · simp [hAa i hi, ha', SignedBand.map]
    all_goals simp

/-- A letter may slide over the next one: it comes to lie above, twisted along it. -/
theorem equivalent_slide [IsManifold (𝓡 2) ∞ F] (o : ManifoldOrientation (𝓡 2) F)
    (u v : List (SignedBand F)) (a b : SignedBand F) :
    c.Equivalent (u ++ a :: b :: v) (u ++ b :: a.map b.twist :: v) := by
  obtain ⟨b', ⟨C⟩, e₁, e₂⟩ := c.exists_crossings o u v a b
  obtain ⟨c', R, hR, hiso, hlin⟩ := c.exists_linearise b' ((u.length : ℝ) + 1)
  have heq : ∀ w w', c'.Equivalent w w' → c.Equivalent w w' := fun w w' h =>
    .trans _ _ _ (.rel _ _ (.inl (hiso w).isIsotopicUnoriented))
      (.trans _ _ _ h (.symm _ _ (.rel _ _ (.inl (hiso w').isIsotopicUnoriented))))
  refine e₁.trans _ _ _ (.trans _ _ _ (heq _ _ ?_) (.symm _ _ e₂))
  set η := min (R / 8) (1 / 11)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hη' : 11 * η ≤ 1 := by linarith [min_le_right (R / 8) (1 / 11 : ℝ)]
  have hsteps : ∀ m ≤ C.num, (c'.stageLink u v (C.raisedStage hη hη' 0)).IsKirbyEquivalent
      (c'.stageLink u v (C.raisedStage hη hη' m)) := by
    intro m hm
    induction m with
    | zero => exact .refl _
    | succ m ih =>
      exact .trans _ _ _ (ih (by omega)) (c'.isKirbyEquivalent_raisedStage u v hη hη'
        (by linarith [min_le_left (R / 8) (1 / 11 : ℝ)]) hlin (by omega))
  exact .trans _ _ _
    (.rel _ _ (.inl (c'.isIsotopic_raisedStage_zero u v hη hη').isIsotopicUnoriented))
    (.trans _ _ _ (hsteps C.num le_rfl)
      (.rel _ _ (.inl (c'.isIsotopic_raisedStage_num u v hη hη').isIsotopicUnoriented)))

end LayerCollar

end Canon
