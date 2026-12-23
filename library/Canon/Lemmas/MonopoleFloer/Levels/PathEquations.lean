/-
Monopole equations on moving cylinders with the one-forms of a path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.NearTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Paths
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The equations of a path of data

The perturbations of the two ends of a moving cylinder act far out.  Between them stand the
one-forms of the path of data.  The weights are smooth and have the sum one, so that the
perturbation is near these forms if those of the ends are.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_isOver_form`: the equations.
-/

open MonopoleFloer Set Manifold
open Real (smoothTransition)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V} {s s' : V} {L : TimeLine s s'}

/-- The perturbation on a neck in terms of one pair on a slice. -/
private theorem term_eq (N : (P.line L).Neck) {β : ℝ → ℝ} {v : ℝ × Y → PairSpace} {x : ℝ × Y}
    (hx : x ∈ N.map.target) {z : MonopoleFloer.Field N.datum.Slice}
    (hz : N.slice v (N.map.symm x).1 = z) : N.term β v x = β (N.map.symm x).1 •
      N.datum.pathEquiv (0, fun _ => N.datum.perturbation z) (N.map.symm x) :=
  (if_pos hx).trans (congrArg (_ • ·)
    (N.datum.pathEquiv_congr rfl (congrArg N.datum.perturbation hz)))

/-- The perturbation of a half of the moving cylinder. -/
private theorem term_lineMap {t : V} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : IsTame (P.datum t).isLocalFrameOn (P.datum t).field q) {ε R : ℝ} (hε : ε * ε = 1)
    {I : Set ℝ} (h1 h2 h3) {v : ℝ × Y → PairSpace} (x : ℝ × Y) :
    (SpincBundle.Neck.mk (S := P.line L) ((P.datum t).perturb hq) I (lineMap Y ε R) h1 h2 h3).term
      (fun t => smoothTransition (ε * t - 1)) v x = smoothTransition (ε * x.1 - R - 1) •
        ((P.comp L.contDiff).datum 0).pathEquiv
          (0, fun _ => q ((P.comp L.contDiff).slice v x.1)) x := by
  have h4 : x ∈ (lineMap Y ε R).target ↔ R < ε * x.1 := by
    refine (and_iff_right (mem_univ x)).trans ?_
    show 0 < ε * (x.1 + -(ε * R)) ↔ _
    rw [mul_add, mul_neg, ← mul_assoc, hε, one_mul, ← sub_eq_add_neg, sub_pos]
  by_cases hx : x ∈ (lineMap Y ε R).target
  · let N := SpincBundle.Neck.mk (S := P.line L) ((P.datum t).perturb hq) I _ h1 h2 h3
    have h5 := pathEquiv_datum (P := P.comp L.contDiff) (Q := P) rfl t 0
    have h6 : N.slice v (x.1 + -(ε * R)) = (P.comp L.contDiff).slice v x.1 := by
      refine (N.time_slice_eq (c := fun _ => (((P.comp L.contDiff).datum 0).pathEquiv.symm v).1 x.1)
        (z := fun _ => (P.comp L.contDiff).slice v x.1) fun y => ?_).2
      have h7 : N.map (x.1 + -(ε * R), y) = (x.1, y) := Prod.ext (neg_add_cancel_right _ _) rfl
      refine (congrArg v h7).trans ((congrFun (((P.comp L.contDiff).datum
        0).pathEquiv.apply_symm_apply v) (x.1, y)).symm.trans ?_)
      refine (SliceDatum.pathEquiv_congr _ (b := (fun _ => _, fun _ => _)) rfl rfl).trans ?_
      exact congrArg (fun e => e (fun _ => (((P.comp L.contDiff).datum 0).pathEquiv.symm v).1 x.1,
        fun _ => (P.comp L.contDiff).slice v x.1) (x.1, y)) h5.symm
    refine (term_eq N (β := fun t => smoothTransition (ε * t - 1)) hx h6).trans
      (congrArg₂ (· • ·) (congrArg smoothTransition ?_)
        (congrArg (fun e => e (0, fun _ => q ((P.comp L.contDiff).slice v x.1)) x) h5))
    show ε * (x.1 + -(ε * R)) - 1 = ε * x.1 - R - 1
    linear_combination -R * hε
  · refine (if_neg hx).trans ?_
    rw [smoothTransition.zero_of_nonpos (by linarith [not_lt.1 (mt h4.2 hx)]), zero_smul]

omit [ConnectedSpace Y] in
/-- Convex combinations of the one-form of the path and a pair near it. -/
theorem isNearForm_smul {t : V} {ρ a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {x y : MonopoleFloer.Field Y}
    (hy : IsSmoothField y) (h : P.IsNearForm t ρ x y) :
    P.IsNearForm t ρ x (a • y + (1 - a) • (P.form t, 0)) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have h1 := P.isSmoothField_form t
  have h2 : a • y + (1 - a) • (P.form t, 0) - (P.form t, 0) = a • (y - (P.form t, 0)) := by
    module
  have h3 := fieldNorm_smul (P.isLocalFrameOn t) 0 (x := y - (P.form t, 0))
    ⟨hy.1.sub h1.1, hy.2.sub h1.2⟩ a
  rw [abs_of_nonneg ha.1] at h3
  exact ((congrArg (fieldNorm (P.frame t) 0) h2).trans h3).trans_le
    ((mul_le_of_le_one_left (Real.sqrt_nonneg _) ha.2).trans h)

variable (P) in
/-- **The equations of a path of data.**  Between the perturbations of the ends stand the one-forms
of the path. -/
theorem exists_isOver_form (L : TimeLine s s')
    {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
    {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'} (hr d hr' d') {ρ : ℝ} {m : ℕ}
    (hn : ∀ x, IsSmoothField x → P.IsNearForm s ρ x (q x))
    (hn' : ∀ x, IsSmoothField x → P.IsNearForm s' ρ x (q' x)) {c : Fin m → ℝ}
    (hc : ∀ a b, (∀ i, c i + 1 < a ∨ b < c i) → ∀ τ ∈ Icc a b, L.toFun τ = L.toFun a) :
    ∃ C : (P.line L).Family Unit, C.metric () = 1 ∧
      C.IsOver (P.ends (hq := hq) (hq' := hq') L hr d hr' d') ∧
      (∀ j, ∃ k, C.neckTerm j = (P.ends (hq := hq) (hq' := hq') L hr d hr' d').endTerm k) ∧
      C.form () = ((P.comp L.contDiff).datum 0).pathEquiv (0, fun τ =>
        ((1 - smoothTransition (-τ - L.bound - 1) - smoothTransition (τ - L.bound - 1)) •
          P.form (L.toFun τ), 0)) ∧
      P.IsNearTerm L q q' ρ (m + 2) (C.term ()) ∧
      ∀ x ∈ C.core, (P.ends (hq := hq) (hq' := hq') L hr d hr' d').time x ≤ 2 := by
  set W := P.ends (hq := hq) (hq' := hq') L hr d hr' d'
  set φ : ℝ → ℝ := fun τ =>
    1 - smoothTransition (-τ - L.bound - 1) - smoothTransition (τ - L.bound - 1)
  obtain ⟨C₀, h0, hG, -, hk⟩ := SpincBundle.Ends.exists_isOver W Unit (G := 1)
    (fun _ => Matrix.PosDef.one) fun _ _ => .of_forall fun _ => rfl
  have hR := L.one_le_bound
  have hφ : ContDiff ℝ ∞ φ := (contDiff_const.sub (smoothTransition.contDiff.comp
    (by fun_prop))).sub (smoothTransition.contDiff.comp (by fun_prop))
  have hl₀ {τ : ℝ} (hτ : -L.bound - 1 ≤ τ) : smoothTransition (-τ - L.bound - 1) = 0 :=
    smoothTransition.zero_of_nonpos (by linarith)
  have hl₁ {τ : ℝ} (hτ : τ ≤ -L.bound - 2) : smoothTransition (-τ - L.bound - 1) = 1 :=
    smoothTransition.one_of_one_le (by linarith)
  have hr₀ {τ : ℝ} (hτ : τ ≤ L.bound + 1) : smoothTransition (τ - L.bound - 1) = 0 :=
    smoothTransition.zero_of_nonpos (sub_nonpos.2 (sub_le_iff_le_add'.2 hτ))
  have hr₁ {τ : ℝ} (hτ : L.bound + 2 ≤ τ) : smoothTransition (τ - L.bound - 1) = 1 :=
    smoothTransition.one_of_one_le (by linarith)
  have hφl {τ : ℝ} (hτ : τ ≤ -L.bound - 2) : φ τ = 0 := by
    simp only [φ]
    rw [hl₁ hτ, hr₀ (by linarith), sub_self, sub_zero]
  have hφr {τ : ℝ} (hτ : L.bound + 2 ≤ τ) : φ τ = 0 := by
    simp only [φ]
    rw [hl₀ (by linarith), hr₁ hτ, sub_zero, sub_self]
  have hη := P.isForm_form L hφ (.intro (isCompact_Icc (a := -L.bound - 2)
    (b := L.bound + 2)) fun τ hτ => ((not_and_or.1 hτ).imp not_le.1 not_le.1).elim
      (fun h => hφl h.le) fun h => hφr h.le)
  have h1 (x : ℝ × Y) (hx : 2 < W.time x) : φ x.1 = 0 := by
    obtain ⟨k | k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (two_pos.trans hx)
    · have h2 : 2 < -1 * p.1 := hx.trans_eq (W.isEndSystem.apply_map (.inl k) p hp)
      refine hφl (show p.1 + -1 * L.bound ≤ _ from ?_)
      linarith
    · have h2 : 2 < 1 * p.1 := hx.trans_eq (W.isEndSystem.apply_map (.inr k) p hp)
      refine hφr (show _ ≤ p.1 + 1 * L.bound from ?_)
      linarith
  let C : (P.line L).Family Unit :=
    { C₀ with
      core := {x | W.time x ≤ 2}
      isCompact_core := W.isEndSystem.isCompact_le 2
      metric_eq_one := fun l x _ => congrArg (fun G => G.toFun x) (hG l)
      form := fun _ => ((P.comp L.contDiff).datum 0).pathEquiv
        (0, fun τ => (φ τ • P.form (L.toFun τ), 0))
      contMDiffOn_form := fun k => (hη.isSmooth k).comp contMDiffOn_snd fun _ hz => hz.2
      isForm := fun _ => hη.eq_zero
      form_eq_zero := fun _ x hx => by
        refine (SliceDatum.pathEquiv_congr _ (a := (0, fun τ => (φ τ • P.form (L.toFun τ), 0)))
          (b := 0) rfl (Prod.ext ?_ rfl)).trans
            (congrFun (map_zero ((P.comp L.contDiff).datum 0).pathLinear) x)
        exact (congrArg (· • P.form (L.toFun x.1)) (h1 x (not_le.1 hx))).trans (zero_smul ℝ _)
      support_subset := fun _ => .inr fun _ _ => rfl }
  have hC : C.IsOver W := ⟨h0.posDef, h0.exists_endTerm, h0.isInner, h0.disjoint⟩
  refine ⟨C, hG (), hC, hk, rfl, ?_, fun _ => id⟩
  set p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y := fun τ x =>
    smoothTransition (-τ - L.bound - 1) • q x + smoothTransition (τ - L.bound - 1) • q' x +
      φ τ • (P.form (L.toFun τ), 0)
  have h2 (v : ℝ × Y → PairSpace) : C.term () v = ((P.comp L.contDiff).datum 0).pathEquiv
      (0, fun τ => p τ ((P.comp L.contDiff).slice v τ)) := by
    funext x
    set y := (P.comp L.contDiff).slice v x.1
    let F : MonopoleFloer.Field Y →ₗ[ℝ] PairSpace := .proj x ∘ₗ
      ((P.comp L.contDiff).datum 0).pathLinear.toLinearMap ∘ₗ .inr ℝ _ _ ∘ₗ .pi fun _ => .id
    have hF (z : ℝ → MonopoleFloer.Field Y) :
        ((P.comp L.contDiff).datum 0).pathEquiv (0, z) x = F (z x.1) :=
      SliceDatum.pathEquiv_congr _ rfl rfl
    refine (hC.term_eq (fun m hm => absurd (hk m) (not_exists.2 hm)) v x).trans ?_
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    have h3 : (SpincBundle.Ends.endTerm W (.inl ())).term
        (SpincBundle.Ends.endTerm W (.inl ())).weight v x =
          smoothTransition (-1 * x.1 - L.bound - 1) • F (q y) :=
      term_lineMap hq (by norm_num) _ _ _ x
    have h4 : (SpincBundle.Ends.endTerm W (.inr ())).term
        (SpincBundle.Ends.endTerm W (.inr ())).weight v x =
          smoothTransition (1 * x.1 - L.bound - 1) • F (q' y) :=
      term_lineMap hq' (by norm_num) _ _ _ x
    refine (congrArg₂ (fun a b => C.form () x + (a + b)) h3 h4).trans ?_
    rw [hF, show C.form () x = F (φ x.1 • P.form (L.toFun x.1), 0) from hF _]
    have h5 : (φ x.1 • P.form (L.toFun x.1), 0) =
      φ x.1 • ((P.form (L.toFun x.1), 0) : MonopoleFloer.Field Y) := Prod.ext rfl (smul_zero _).symm
    simp only [p, h5, map_add, map_smul, neg_one_mul, one_mul]
    abel
  have hpl {τ : ℝ} (hτ : τ ≤ -L.bound - 2) : p τ = q := funext fun x => by
    simp only [p]
    rw [hl₁ hτ, hr₀ (by linarith), hφl hτ, one_smul, zero_smul, zero_smul, add_zero, add_zero]
  have hpr {τ : ℝ} (hτ : L.bound + 2 ≤ τ) : p τ = q' := funext fun x => by
    simp only [p]
    rw [hl₀ (by linarith), hr₁ hτ, hφr hτ, one_smul, zero_smul, zero_smul, zero_add, add_zero]
  have hpm {τ : ℝ} (hτ : -L.bound - 1 ≤ τ) (hτ' : τ ≤ L.bound + 1) :
      p τ = fun _ => (P.form (L.toFun τ), 0) := funext fun x => by
    simp only [p, φ]
    rw [hl₀ hτ, hr₀ hτ', zero_smul, zero_smul, sub_zero, sub_zero, one_smul, zero_add, zero_add]
  refine ⟨p, fun v _ => h2 v, fun τ x hx => ?_, Fin.append c ![-L.bound - 2, L.bound + 1],
    fun a ha => ⟨hq, fun τ hτ => ?_⟩, fun b hb => ⟨hq', fun τ hτ => ?_⟩, fun a b hab hi => ?_⟩
  · rcases lt_or_ge τ (-L.bound) with hτ | hτ
    · have h3 := isNearForm_smul ⟨smoothTransition.nonneg (-τ - L.bound - 1),
        smoothTransition.le_one _⟩ (isSmoothField_apply hq.smooth hx) (hn x hx)
      simp only [p, φ]
      rwa [L.eq_left τ hτ, hr₀ (τ := τ) (by linarith), zero_smul, add_zero, sub_zero]
    rcases lt_or_ge L.bound τ with hτ' | hτ'
    · have h3 := isNearForm_smul ⟨smoothTransition.nonneg (τ - L.bound - 1),
        smoothTransition.le_one _⟩ (isSmoothField_apply hq'.smooth hx) (hn' x hx)
      simp only [p, φ]
      rwa [L.eq_right τ hτ', hl₀ (τ := τ) (by linarith), zero_smul, zero_add, sub_zero]
    · let : MeasurableSpace Y := borel Y
      have : BorelSpace Y := ⟨rfl⟩
      have h3 := (Real.sqrt_nonneg _).trans (hn 0 ⟨contMDiff_const, contMDiff_const⟩)
      have h4 := fieldNorm_smul (P.isLocalFrameOn (L.toFun τ)) 0 hx 0
      rw [zero_smul, abs_zero, zero_mul] at h4
      rw [hpm (sub_le_iff_le_add.2 (le_add_of_le_of_nonneg hτ zero_le_one))
          (le_add_of_le_of_nonneg hτ' zero_le_one)]
      exact ((congrArg (fieldNorm (P.frame (L.toFun τ)) 0) (sub_self _)).trans h4).trans_le
        (mul_nonneg (nonneg_of_mul_nonneg_left h3 (by positivity)) (by positivity))
  · have h3 : a < -L.bound - 2 := by simpa using ha (Fin.natAdd m 0)
    exact ⟨L.eq_left τ ((mem_Iic.1 hτ).trans_lt (h3.trans_le (sub_le_self _ zero_le_two))), hpl
        ((mem_Iic.1 hτ).trans h3.le)⟩
  · have h3 : L.bound + 1 + 1 < b := by simpa using hb (Fin.natAdd m 1)
    exact ⟨L.eq_right τ (by linarith [mem_Ici.1 hτ]), hpr (by linarith [mem_Ici.1 hτ])⟩
  · have h3 : -L.bound - 2 + 1 < a ∨ b < -L.bound - 2 := by simpa using hi (Fin.natAdd m 0)
    have h4 : L.bound + 1 + 1 < a ∨ b < L.bound + 1 := by simpa using hi (Fin.natAdd m 1)
    rcases h3 with h3 | h3
    · rcases h4 with h4 | h4
      · exact ⟨s', q', hq', fun τ hτ =>
          ⟨L.eq_right τ (by linarith [hτ.1]), hpr (by linarith [hτ.1])⟩⟩
      · refine ⟨L.toFun a, fun _ => (P.form (L.toFun a), 0), P.isTame _, fun τ hτ => ?_⟩
        have h5 := hc a b (fun i => by simpa using hi (Fin.castAdd 2 i)) τ hτ
        exact ⟨h5, (hpm (by linarith [hτ.1]) (hτ.2.trans h4.le)).trans (by rw [h5])⟩
    · exact ⟨s, q, hq, fun τ hτ => ⟨L.eq_left τ (by linarith [hτ.2]), hpl (hτ.2.trans h3.le)⟩⟩

end FurtherProofs.MonopoleKnot.DataPath
