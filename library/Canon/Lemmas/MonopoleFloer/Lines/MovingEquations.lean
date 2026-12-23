/-
Monopole equations on moving cylinders between changed data are near those of the path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.PathEquations
import Canon.Lemmas.MonopoleFloer.Lines.MovingJoints
import Canon.Lemmas.MonopoleFloer.Lines.NearChanges
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.WeightedEquation

/-!
# Equations on moving cylinders

On a moving cylinder over a path of data the perturbations of changed data act with weights.  In the
place of what is missing the one-forms of the path act.  If the changes are near these forms, then
the equations are near those of the path.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.term_equation`: the perturbations.
* `FurtherProofs.MonopoleKnot.DataPath.isNearTerm_equation`: moving cylinders.
* `FurtherProofs.MonopoleKnot.DataPath.isNearTerm_joint`: joined moving cylinders.
* `FurtherProofs.MonopoleKnot.DataPath.isNearTerm_cylinder`: constant cylinders.
-/

open Filter Manifold MonopoleFloer Set
open Real (smoothTransition)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

/-- The function `f` changes during intervals of length one only, which begin at the times `c i`. -/
private def Rests {X : Type*} {n : ℕ} (c : Fin n → ℝ) (f : ℝ → X) : Prop :=
  ∀ a b, (∀ i, c i + 1 < a ∨ b < c i) → ∀ τ ∈ Icc a b, f τ = f a

private theorem Rests.append {X X' : Type*} {n n' : ℕ} {c : Fin n → ℝ} {c' : Fin n' → ℝ}
    {f : ℝ → X} {f' : ℝ → X'} (h : Rests c f) (h' : Rests c' f') :
    Rests (Fin.append c c') fun τ => (f τ, f' τ) := fun a b hab τ hτ =>
  Prod.ext (h a b (fun i => by simpa using hab (Fin.castAdd n' i)) τ hτ)
    (h' a b (fun i => by simpa using hab (Fin.natAdd n i)) τ hτ)

private theorem rests_of_eq {X : Type*} {f : ℝ → X} {R : ℝ} {x x' : X} (h : ∀ τ ≤ R, f τ = x)
    (h' : ∀ τ ≥ R + 1, f τ = x') : Rests (fun _ : Fin 1 => R) f := fun _ _ hab τ hτ =>
  (hab 0).elim (fun h1 => (h' τ (h1.le.trans hτ.1)).trans (h' _ h1.le).symm) fun h1 =>
    (h τ (hτ.2.trans h1.le)).trans (h _ ((hτ.1.trans hτ.2).trans h1.le)).symm

private theorem rests_smoothTransition (R : ℝ) :
    Rests (fun _ : Fin 1 => R) fun τ => smoothTransition (τ - R) :=
  rests_of_eq (fun _ hτ => smoothTransition.zero_of_nonpos (sub_nonpos.2 hτ))
    fun _ hτ => smoothTransition.one_of_one_le (le_sub_iff_add_le'.2 hτ)

private theorem rests_smoothTransition_neg (R : ℝ) :
    Rests (fun _ : Fin 1 => R - 1) fun τ => smoothTransition (R - τ) :=
  rests_of_eq (fun _ hτ => smoothTransition.one_of_one_le (le_sub_comm.1 hτ))
    fun _ hτ => smoothTransition.zero_of_nonpos
      (sub_nonpos.2 ((sub_add_cancel R 1).symm.trans_le hτ))

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V} {s s' s'' : V} {L : TimeLine s s'}
  {ρ : ℝ} {n : ℕ}

/-- The value of a path of pairs at a point. -/
private def value (P : DataPath Y V) (L : TimeLine s s') (x : ℝ × Y) :
    MonopoleFloer.Field Y →ₗ[ℝ] PairSpace :=
  .proj x ∘ₗ ((P.comp L.contDiff).datum 0).pathLinear.toLinearMap ∘ₗ .inr ℝ _ _ ∘ₗ .pi fun _ => .id

private theorem pathEquiv_eq_value (z : ℝ → MonopoleFloer.Field Y) (x : ℝ × Y) :
    ((P.comp L.contDiff).datum 0).pathEquiv (0, z) x = value P L x (z x.1) :=
  SliceDatum.pathEquiv_congr _ rfl rfl

/-- Maps near the one-forms of the path act with weights, each of them at one time.  In the place of
what is missing the one-forms act. -/
private theorem isNearTerm_of_weights {κ : Type*} [Fintype κ] {u : κ → V}
    {q : κ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {α : κ → ℝ → ℝ}
    (hq : ∀ k, letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      IsTame (P.datum (u k)).isLocalFrameOn (P.datum (u k)).field (q k))
    (hn : ∀ k x, IsSmoothField x → P.IsNearForm (u k) ρ x (q k x))
    (hα : ∀ k τ, α k τ ∈ Icc (0 : ℝ) 1) (hu : ∀ k τ, α k τ ≠ 0 → L.toFun τ = u k)
    (hd : ∀ τ k l, α k τ ≠ 0 → α l τ ≠ 0 → k = l) {k₀ k₁ : κ} (h₀ : ∀ᶠ τ in atBot, α k₀ τ = 1)
    (h₁ : ∀ᶠ τ in atTop, α k₁ τ = 1) {c : Fin n → ℝ}
    (hc : ∀ a b, (∀ i, c i + 1 < a ∨ b < c i) → ∀ τ ∈ Icc a b,
      (L.toFun τ, fun k => α k τ) = (L.toFun a, fun k => α k a))
    {T : (ℝ × Y → PairSpace) → ℝ × Y → PairSpace}
    (hT : ∀ v x, T v x = value P L x (P.form (L.toFun x.1), 0) + ∑ k, α k x.1 •
      (value P L x (q k ((P.comp L.contDiff).slice v x.1)) - value P L x (P.form (u k), 0))) :
    P.IsNearTerm L (q k₀) (q k₁) ρ n T := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  set p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y := fun τ x =>
    (P.form (L.toFun τ), 0) + ∑ k, α k τ • (q k x - (P.form (u k), 0))
  have hp₀ {τ : ℝ} (h : ∀ k, α k τ = 0) : p τ = fun _ => (P.form (L.toFun τ), 0) :=
    funext fun x => by simp [p, h]
  have hp {τ : ℝ} {k : κ} (hk : α k τ ≠ 0) :
      p τ = fun x => α k τ • q k x + (1 - α k τ) • (P.form (u k), 0) := funext fun x => by
    simp only [p]
    rw [Finset.sum_eq_single k (fun l _ hl => ?_) fun h => absurd (Finset.mem_univ k) h, hu k τ hk]
    · module
    · rw [not_not.1 fun h => hl (hd τ l k h hk), zero_smul]
  have hpc {a τ : ℝ} (h : (L.toFun τ, fun k => α k τ) = (L.toFun a, fun k => α k a)) :
      p τ = p a := funext fun x => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [p, show L.toFun τ = L.toFun a from h1,
      fun k => show α k τ = α k a from congrFun h2 k]
  have h1 {τ : ℝ} {k : κ} (hk : α k τ = 1) : L.toFun τ = u k ∧ p τ = q k :=
    ⟨hu k τ (hk ▸ one_ne_zero), (hp (hk ▸ one_ne_zero)).trans (funext fun x => by simp [hk])⟩
  have h2 {k : κ} {t : V} {I : Set ℝ} (hI : I.Nonempty)
      (h : ∀ τ ∈ I, ∃ a, α k a = 1 ∧ L.toFun a = t ∧
        (L.toFun τ, fun k => α k τ) = (L.toFun a, fun k => α k a)) :
      P.IsRest L.toFun p t (q k) I := by
    refine ⟨?_, fun τ hτ => ?_⟩
    · obtain ⟨τ, hτ⟩ := hI
      obtain ⟨a, ha, ha', -⟩ := h τ hτ
      obtain rfl : t = u k := ha'.symm.trans (h1 ha).1
      exact hq k
    · obtain ⟨a, ha, ha', h3⟩ := h τ hτ
      exact ⟨(congrArg Prod.fst h3).trans ha', (hpc h3).trans (h1 ha).2⟩
  have hpT (v : ℝ × Y → PairSpace) : T v = ((P.comp L.contDiff).datum 0).pathEquiv
      (0, fun τ => p τ ((P.comp L.contDiff).slice v τ)) := funext fun x => by
    rw [hT, pathEquiv_eq_value]
    simp only [p, map_add, map_sum, map_smul, map_sub]
  refine ⟨p, fun v _ => hpT v, fun τ x hx => ?_, c, fun a ha => h2 nonempty_Iic fun τ hτ => ?_,
    fun b hb => h2 nonempty_Ici fun τ hτ => ?_, fun a b hab hi => ?_⟩
  · by_cases h : ∀ k, α k τ = 0
    · have h3 := (Real.sqrt_nonneg _).trans (hn k₀ 0 ⟨contMDiff_const, contMDiff_const⟩)
      have h4 := fieldNorm_smul (P.isLocalFrameOn (L.toFun τ)) 0 hx 0
      rw [zero_smul, abs_zero, zero_mul] at h4
      rw [hp₀ h]
      exact ((congrArg (fieldNorm (P.frame (L.toFun τ)) 0) (sub_self _)).trans h4).trans_le
        (mul_nonneg (nonneg_of_mul_nonneg_left h3 (by positivity)) (by positivity))
    · obtain ⟨k, hk⟩ := not_forall.1 h
      rw [hp hk, hu k τ hk]
      exact isNearForm_smul (hα k τ) (isSmoothField_apply (hq k).smooth hx) (hn k x hx)
  · obtain ⟨a₀, h3, h4, h5⟩ := (h₀.and ((eventually_le_atBot τ).and
      (eventually_lt_atBot (-L.bound)))).exists
    exact ⟨a₀, h3, L.eq_left _ h5, hc a₀ a (fun i => .inr (ha i)) τ ⟨h4, hτ⟩⟩
  · obtain ⟨b₀, h3, h4, h5⟩ := (h₁.and ((eventually_ge_atTop τ).and
      (eventually_gt_atTop L.bound))).exists
    have h6 := hc b b₀ fun i => .inl (hb i)
    exact ⟨b₀, h3, L.eq_right _ h5, (h6 τ ⟨hτ, h4⟩).trans (h6 b₀ ⟨hτ.trans h4, le_rfl⟩).symm⟩
  · have h3 (τ) (hτ : τ ∈ Icc a b) := hc a b hi τ hτ
    refine ⟨L.toFun a, p a, ?_, fun τ hτ => ⟨congrArg Prod.fst (h3 τ hτ), hpc (h3 τ hτ)⟩⟩
    by_cases h : ∀ k, α k a = 0
    · exact hp₀ h ▸ P.isTame _
    · obtain ⟨k, hk⟩ := not_forall.1 h
      rw [hp hk, hu k a hk]
      exact isTame_add (P.datum (u k)).contMDiff_field (P.datum (u k)).field_ne_zero
        ((hq k).smul _) ((P.isTame (u k)).smul _)

private theorem term_map (N : (P.line L).Neck) (β : ℝ → ℝ) {v : ℝ × Y → PairSpace}
    {p : ℝ × N.datum.Slice} (hp : p ∈ N.map.source) {z : MonopoleFloer.Field N.datum.Slice}
    (hz : N.slice v p.1 = z) : N.term β v (N.map p) =
      β p.1 • N.datum.pathEquiv (0, fun _ => N.datum.perturbation z) p := by
  refine (if_pos (N.map.map_source hp)).trans ?_
  rw [N.map.left_inv hp]
  exact congrArg (β p.1 • ·) (N.datum.pathEquiv_congr rfl (congrArg N.datum.perturbation hz))

/-- The perturbation on a neck whose coordinates are moved in time. -/
private theorem term_translation {u : V} {a : ℝ} {c : (P.datum u).Change} {I : Set ℝ}
    {j : OpenPartialHomeomorph (ℝ × Y) (ℝ × Y)} (h1 h2 h3)
    (hj : ∀ t ∈ I, ∀ y, j (t, y) = (t + a, y)) {β : ℝ → ℝ} (hβ : ∀ t ∉ I, β t = 0)
    (v : ℝ × Y → PairSpace) (x : ℝ × Y) :
    (SpincBundle.Neck.mk (S := P.line L) c.datum I j h1 h2 h3).term β v x =
      β (x.1 - a) • value P L x (c.perturbation ((P.comp L.contDiff).slice v x.1)) := by
  let N := SpincBundle.Neck.mk (S := P.line L) c.datum I j h1 h2 h3
  by_cases hx : x.1 - a ∈ I
  · have h4 : (x.1 - a, x.2) ∈ j.source := h1 ▸ ⟨hx, trivial⟩
    have h5 (y : Y) : j (x.1 - a, y) = (x.1, y) :=
      (hj _ hx y).trans (Prod.ext (sub_add_cancel _ _) rfl)
    have h6 := pathEquiv_datum (P := P.comp L.contDiff) (Q := P) rfl u 0
    have h7 : N.slice v (x.1 - a) = (P.comp L.contDiff).slice v x.1 := by
      refine (N.time_slice_eq (c := fun _ => (((P.comp L.contDiff).datum 0).pathEquiv.symm v).1 x.1)
        (z := fun _ => (P.comp L.contDiff).slice v x.1) fun y => ?_).2
      refine (congrArg v (h5 y)).trans ((congrFun (((P.comp L.contDiff).datum
        0).pathEquiv.apply_symm_apply v) (x.1, y)).symm.trans ?_)
      refine (SliceDatum.pathEquiv_congr _ (b := (fun _ => _, fun _ => _)) rfl rfl).trans ?_
      exact congrArg (fun e => e (fun _ => (((P.comp L.contDiff).datum 0).pathEquiv.symm v).1 x.1,
        fun _ => (P.comp L.contDiff).slice v x.1) (x.1, y)) h6.symm
    refine (congrArg (N.term β v) (h5 x.2)).symm.trans ((term_map N β h4 h7).trans
      (congrArg (β (x.1 - a) • ·) ?_))
    exact congrArg (fun e => e (0, fun _ => c.perturbation ((P.comp L.contDiff).slice v x.1)) x) h6
  · have h4 : x ∉ j.target := fun h => by
      have h5 := h1 ▸ j.map_target h
      have h6 := congrArg Prod.fst ((hj _ h5.1 _).symm.trans (j.right_inv h))
      exact hx (eq_sub_of_add_eq h6 ▸ h5.1)
    exact (if_neg h4).trans (by rw [hβ _ hx, zero_smul])

/-- The equation of a moving cylinder. -/
private theorem equation_apply (c : (P.datum s).Change) (c' : (P.datum s').Change)
    (v : ℝ × Y → PairSpace) (x : ℝ × Y) : (((P.toLine L).change c c').equation 1).term v x =
      value P L x (P.form (L.toFun x.1), 0) + (smoothTransition (-(L.bound + 21) - x.1) •
        (value P L x (c.perturbation ((P.comp L.contDiff).slice v x.1)) -
          value P L x (P.form s, 0)) + smoothTransition (x.1 - (L.bound + 21)) •
            (value P L x (c'.perturbation ((P.comp L.contDiff).slice v x.1)) -
              value P L x (P.form s', 0))) := by
  set W := (P.toLine L).change c c'
  have h1 : (W.ends.endTerm (.inl ())).term (W.ends.endTerm (.inl ())).weight v x =
      smoothTransition (-1 * (x.1 - -(L.bound + 20)) - 1) •
        value P L x (c.perturbation ((P.comp L.contDiff).slice v x.1)) :=
    term_translation (c := c) (a := -(L.bound + 20)) (j := W.ends.map (.inl ())) _ _ _
      (fun t _ y => Prod.ext (show t + -1 * 20 + -1 * L.bound = t + -(L.bound + 20) by ring) rfl)
      (fun t ht => smoothTransition.zero_of_nonpos (show -1 * t - 1 ≤ 0 from
        (sub_nonpos.2 ((not_lt.1 ht).trans zero_le_one)))) v x
  have h2 : (W.ends.endTerm (.inr ())).term (W.ends.endTerm (.inr ())).weight v x =
      smoothTransition (1 * (x.1 - (L.bound + 20)) - 1) •
        value P L x (c'.perturbation ((P.comp L.contDiff).slice v x.1)) :=
    term_translation (c := c') (a := L.bound + 20) (j := W.ends.map (.inr ())) _ _ _
      (fun t _ y => Prod.ext (show t + 1 * 20 + 1 * L.bound = t + (L.bound + 20) by ring) rfl)
      (fun t ht => smoothTransition.zero_of_nonpos (show 1 * t - 1 ≤ 0 from
        (sub_nonpos.2 ((not_lt.1 ht).trans zero_le_one)))) v x
  have h3 : W.base x = L.baseWeight x.1 • value P L x (P.form (L.toFun x.1), 0) := by
    refine (pathEquiv_eq_value _ x).trans ?_
    rw [← map_smul]
    exact congrArg _ (Prod.ext rfl (smul_zero _).symm)
  have h4 : (W.equation 1).term v x = (W.ends.endTerm (.inl ())).term
      (W.ends.endTerm (.inl ())).weight v x + (W.ends.endTerm (.inr ())).term
        (W.ends.endTerm (.inr ())).weight v x + W.base x := by
    refine congrArg (· + W.base x) ?_
    show (∑ k, (W.ends.endTerm k).term (W.ends.endTerm k).weight v) x = _
    rw [Finset.sum_apply, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
  have h5 : smoothTransition (-(L.bound + 21) - x.1) • value P L x (P.form (L.toFun x.1), 0) =
      smoothTransition (-(L.bound + 21) - x.1) • value P L x (P.form s, 0) := by
    rcases le_or_gt (-(L.bound + 21) - x.1) 0 with h | h
    · rw [smoothTransition.zero_of_nonpos h, zero_smul, zero_smul]
    · rw [L.eq_left _ (by linarith)]
  have h6 : smoothTransition (x.1 - (L.bound + 21)) • value P L x (P.form (L.toFun x.1), 0) =
      smoothTransition (x.1 - (L.bound + 21)) • value P L x (P.form s', 0) := by
    rcases le_or_gt (x.1 - (L.bound + 21)) 0 with h | h
    · rw [smoothTransition.zero_of_nonpos h, zero_smul, zero_smul]
    · rw [L.eq_right _ (by linarith)]
  rw [h4, h1, h2, h3, TimeLine.baseWeight,
    show -1 * (x.1 - -(L.bound + 20)) - 1 = -(L.bound + 21) - x.1 by ring,
    show 1 * (x.1 - (L.bound + 20)) - 1 = x.1 - (L.bound + 21) by ring,
    show -x.1 - L.bound - 21 = -(L.bound + 21) - x.1 by ring,
    show x.1 - L.bound - 21 = x.1 - (L.bound + 21) by ring, sub_smul, sub_smul, one_smul, h5, h6,
    smul_sub, smul_sub]
  abel

/-- **The perturbations on a moving cylinder** are given by maps of pairs on the slices. -/
theorem term_equation {c : (P.datum s).Change} {c' : (P.datum s').Change}
    {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : c.perturbation = q)
    (hq' : c'.perturbation = q') {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hp : ∀ τ x, p τ x = (P.form (L.toFun τ), 0) +
      (smoothTransition (-(L.bound + 21) - τ) • (q x - (P.form s, 0)) +
        smoothTransition (τ - (L.bound + 21)) • (q' x - (P.form s', 0)))) (v : ℝ × Y → PairSpace) :
    (((P.toLine L).change c c').equation 1).term v = ((P.comp L.contDiff).datum 0).pathEquiv
      (0, fun τ => p τ ((P.comp L.contDiff).slice v τ)) := by
  refine funext fun x => (equation_apply c c' v x).trans (Eq.trans ?_ (pathEquiv_eq_value _ x).symm)
  simp only [hp, map_add, map_smul, map_sub, hq, hq']

private theorem pos_of_smoothTransition_ne_zero {t : ℝ} (h : smoothTransition t ≠ 0) : 0 < t :=
  not_le.1 (mt smoothTransition.zero_of_nonpos h)

variable {t : V} {ρ' : ℝ} {m m' : ℕ} {L' : TimeLine s' s''} {c : (P.datum s).Change}
  {c' : (P.datum s').Change} {c'' : (P.datum s'').Change}

/-- **Equations on moving cylinders** are near those of the path. -/
theorem isNearTerm_equation (hL : L.IsSlow t ρ' m) (h : P.IsNearChange ρ c)
    (h' : P.IsNearChange ρ c') : P.IsNearTerm L c.perturbation c'.perturbation ρ (m + 2)
      (((P.toLine L).change c c').equation 1).term := by
  have h0 := L.one_le_bound
  obtain ⟨a, ha⟩ := hL.exists_eq
  have h1 := (Rests.append ha (rests_smoothTransition_neg (-(L.bound + 21)))).append
    (rests_smoothTransition (L.bound + 21))
  refine isNearTerm_of_weights (Y := Y) (κ := Unit ⊕ Unit) (u := Sum.elim (fun _ => s) fun _ => s')
    (q := Sum.elim (fun _ => c.perturbation) fun _ => c'.perturbation)
    (α := Sum.elim (fun _ τ => smoothTransition (-(L.bound + 21) - τ))
      fun _ τ => smoothTransition (τ - (L.bound + 21))) (k₀ := .inl ()) (k₁ := .inr ())
    (c := Fin.append (Fin.append a fun _ : Fin 1 => -(L.bound + 21) - 1)
      fun _ : Fin 1 => L.bound + 21)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun b b' hb τ hτ => ?_) fun v x => ?_
  · rintro (k | k)
    exacts [c.isTame, c'.isTame]
  · rintro (k | k)
    exacts [h, h']
  · rintro (k | k) τ
    all_goals exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  · rintro (k | k) τ hτ <;> have h2 := pos_of_smoothTransition_ne_zero hτ
    exacts [L.eq_left τ (by linarith), L.eq_right τ (by linarith)]
  · rintro τ (k | k) (l | l) hk hl <;> have h2 := pos_of_smoothTransition_ne_zero hk <;>
      have h3 := pos_of_smoothTransition_ne_zero hl
    exacts [rfl, by linarith, by linarith, rfl]
  · exact (eventually_le_atBot (-(L.bound + 22))).mono fun τ hτ =>
      smoothTransition.one_of_one_le (by linarith)
  · exact (eventually_ge_atTop (L.bound + 22)).mono fun τ hτ =>
      smoothTransition.one_of_one_le (by linarith)
  · have h2 := h1 b b' hb τ hτ
    refine Prod.ext (congrArg (fun p => p.1.1) h2) (funext ?_)
    rintro (k | k)
    exacts [congrArg (fun p => p.1.2) h2, congrArg Prod.snd h2]
  · rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    exact equation_apply c c' v x

/-- The equation of joined moving cylinders. -/
private theorem joint_equation_apply {r : ℝ} (hr : 0 < r) (c : (P.datum s).Change)
    (c' : (P.datum s').Change) (c'' : (P.datum s'').Change)
    (hc : IsTame c'.datum.isLocalFrameOn c'.datum.field fun _ => (P.form s', 0)) {β : ℝ → ℝ}
    (hβ : ∀ t ∉ Ioo 0 (2 * r + 6), β t = 0) (v : ℝ × Y → PairSpace) (x : ℝ × Y) :
    (((P.joint L L' hr).change c c' c'').equation hc β).term v x =
      (((P.toLine (L.joint L' hr)).change c c'').equation 1).term v x +
        β (x.1 - (L.bound - L'.bound - r - 3)) • (value P (L.joint L' hr) x
          (c'.perturbation ((P.comp (L.joint L' hr).contDiff).slice v x.1)) -
            value P (L.joint L' hr) x (P.form s', 0)) := by
  set J := (P.joint L L' hr).change c c' c''
  have h0 (t) (ht : t ∉ Ioo 0 (2 * r + 6)) : J.weight 0 0 t = 0 := by
    have h1 : J.weight 0 0 t = smoothTransition (t - 1) * smoothTransition (2 * r + 5 - t) := by
      simp only [SliceDatum.Line.Joint.weight, sub_zero, one_mul, zero_mul, add_zero]
      rfl
    rw [h1]
    rcases not_and_or.1 ht with h | h
    · rw [smoothTransition.zero_of_nonpos (x := t - 1) (by linarith [not_lt.1 h]), zero_mul]
    · rw [smoothTransition.zero_of_nonpos (x := 2 * r + 5 - t) (by linarith [not_lt.1 h]), mul_zero]
  have h1 : J.middle.term β v x = β (x.1 - (L.bound - L'.bound - r - 3)) •
      value P (L.joint L' hr) x (c'.perturbation ((P.comp (L.joint L' hr).contDiff).slice v x.1)) :=
    term_translation (c := c') (j := J.middle.map) _ _ _
      (fun t ht y => P.joint_middle L L' hr c c' c'' ht y) hβ v x
  have h2 {w : ℝ → ℝ} (hw : ∀ t ∉ Ioo 0 (2 * r + 6), w t = 0) : (J.middle.perturb hc).term w v x =
      w (x.1 - (L.bound - L'.bound - r - 3)) • value P (L.joint L' hr) x (P.form s', 0) :=
    term_translation (c := { c' with perturbation := fun _ => (P.form s', 0), isTame := hc })
      (j := J.middle.map) _ _ _ (fun t ht y => P.joint_middle L L' hr c c' c'' ht y) hw v x
  have h3 : J.middle.term 0 v x = 0 := (J.middle.term_eq_smul 0 v x).trans (zero_smul ..)
  refine Eq.trans (show _ = (J.line.equation 1).term v x + J.middle.term β v x +
    (J.middle.perturb hc).term (fun t => J.weight 0 0 t - β t) v x from rfl) (Eq.trans ?_
      (congrArg (· + _) (congrFun₂ (congrArg Equation.term (P.equation_joint L L' hr c c' c'' hc))
        v x)))
  refine Eq.trans ?_ (show (J.line.equation 1).term v x + J.middle.term 0 v x +
    (J.middle.perturb hc).term (fun t => J.weight 0 0 t - 0) v x + _ = _ from rfl)
  rw [h1, h3, h2 fun t ht => by rw [h0 t ht, hβ t ht, sub_zero],
    h2 fun t ht => by rw [h0 t ht, sub_zero]]
  module

/-- **Equations on joined moving cylinders** are near those of the path. -/
theorem isNearTerm_joint (hL : L.IsSlow t ρ' m) (hL' : L'.IsSlow t ρ' m') {r : ℝ} (hr : 0 < r)
    (h : P.IsNearChange ρ c) (h' : P.IsNearChange ρ c') (h'' : P.IsNearChange ρ c'')
    (hc : IsTame c'.datum.isLocalFrameOn c'.datum.field fun _ => (P.form s', 0)) {a u : ℝ}
    (ha : 0 ≤ a) (hu : u ∈ Icc (0 : ℝ) 1) :
    let J := (P.joint L L' hr).change c c' c''
    P.IsNearTerm (L.joint L' hr) c.perturbation c''.perturbation ρ (m + m' + 5)
      (J.equation hc (J.weight a u)).term := by
  intro J
  have h0 := L.one_le_bound
  have h0' := L'.one_le_bound
  set K := L.joint L' hr with hK
  have hKb : K.bound = L.bound + L'.bound + r + 23 := rfl
  set d := L.bound - L'.bound - r - 3 with hd
  obtain ⟨e, he⟩ := (hL.joint hr hL').exists_eq
  have h1 := (((((Rests.append he (rests_smoothTransition_neg (-(K.bound + 21)))).append
    (rests_smoothTransition (K.bound + 21))).append (rests_smoothTransition (d + 1))).append
      (rests_smoothTransition_neg (2 * r + 5 + d))).append
        (rests_smoothTransition_neg (2 * r + 5 - a + d)))
  have hI (t : ℝ) : smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg t, smoothTransition.le_one t⟩
  have hw (τ : ℝ) : J.weight a u (τ - d) = smoothTransition (τ - (d + 1)) *
      ((1 - u) * smoothTransition (2 * r + 5 + d - τ) +
        u * smoothTransition (2 * r + 5 - a + d - τ)) := by
    show smoothTransition (τ - d - 1) * ((1 - u) * smoothTransition (2 * r + 5 - (τ - d)) +
      u * smoothTransition (2 * r + 5 - a - (τ - d))) = _
    rw [show τ - d - 1 = τ - (d + 1) by ring, show 2 * r + 5 - (τ - d) = 2 * r + 5 + d - τ by ring,
      show 2 * r + 5 - a - (τ - d) = 2 * r + 5 - a + d - τ by ring]
  have hw0 {t : ℝ} (ht : J.weight a u t ≠ 0) : t ∈ Ioo 1 (2 * r + 5) := by
    by_contra h
    refine ht (show smoothTransition (t - 1) * ((1 - u) * smoothTransition (2 * r + 5 - t) +
      u * smoothTransition (2 * r + 5 - a - t)) = 0 from ?_)
    rcases not_and_or.1 h with h | h
    · rw [smoothTransition.zero_of_nonpos (x := t - 1) (by linarith [not_lt.1 h]), zero_mul]
    · rw [smoothTransition.zero_of_nonpos (x := 2 * r + 5 - t) (by linarith [not_lt.1 h]),
        smoothTransition.zero_of_nonpos (x := 2 * r + 5 - a - t) (by linarith [not_lt.1 h]),
        mul_zero, mul_zero, add_zero, mul_zero]
  refine isNearTerm_of_weights (Y := Y) (κ := Option (Unit ⊕ Unit))
    (u := fun k => k.elim s' (Sum.elim (fun _ => s) fun _ => s''))
    (q := fun k => k.elim c'.perturbation
      (Sum.elim (fun _ => c.perturbation) fun _ => c''.perturbation))
    (α := fun k => k.elim (fun τ => J.weight a u (τ - d))
      (Sum.elim (fun _ τ => smoothTransition (-(K.bound + 21) - τ))
        fun _ τ => smoothTransition (τ - (K.bound + 21)))) (k₀ := some (.inl ()))
    (k₁ := some (.inr ()))
    (c := Fin.append (Fin.append (Fin.append (Fin.append (Fin.append e
      fun _ : Fin 1 => -(K.bound + 21) - 1) fun _ : Fin 1 => K.bound + 21)
        fun _ : Fin 1 => d + 1) fun _ : Fin 1 => 2 * r + 5 + d - 1)
          fun _ : Fin 1 => 2 * r + 5 - a + d - 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun b b' hb τ hτ => ?_) fun v x => ?_
  · rintro (_ | k | k)
    exacts [c'.isTame, c.isTame, c''.isTame]
  · rintro (_ | k | k)
    exacts [h', h, h'']
  · rintro (_ | k | k) τ
    · have h2 := convex_Icc (0 : ℝ) 1 (hI (2 * r + 5 + d - τ)) (hI (2 * r + 5 - a + d - τ))
        (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
      exact mem_of_eq_of_mem (hw τ)
        ⟨mul_nonneg (hI _).1 h2.1, mul_le_one₀ (hI _).2 h2.1 h2.2⟩
    exacts [hI _, hI _]
  · rintro (_ | k | k) τ hτ
    · have h2 := hw0 hτ
      exact sub_add_cancel τ d ▸ L.joint_apply L' hr ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · exact K.eq_left τ (by linarith [pos_of_smoothTransition_ne_zero hτ])
    · exact K.eq_right τ (by linarith [pos_of_smoothTransition_ne_zero hτ])
  · have h2 {τ : ℝ} (hτ : J.weight a u (τ - d) ≠ 0) : -(K.bound + 21) < τ ∧ τ < K.bound + 21 := by
      have h2 := hw0 hτ
      constructor <;> linarith [h2.1, h2.2]
    rintro τ (_ | k | k) (_ | l | l) hk hl
    · rfl
    · linarith [(h2 hk).1, pos_of_smoothTransition_ne_zero hl]
    · linarith [(h2 hk).2, pos_of_smoothTransition_ne_zero hl]
    · linarith [(h2 hl).1, pos_of_smoothTransition_ne_zero hk]
    · rfl
    · linarith [pos_of_smoothTransition_ne_zero hk, pos_of_smoothTransition_ne_zero hl]
    · linarith [(h2 hl).2, pos_of_smoothTransition_ne_zero hk]
    · linarith [pos_of_smoothTransition_ne_zero hk, pos_of_smoothTransition_ne_zero hl]
    · rfl
  · exact (eventually_le_atBot (-(K.bound + 22))).mono fun τ hτ =>
      smoothTransition.one_of_one_le (by linarith)
  · exact (eventually_ge_atTop (K.bound + 22)).mono fun τ hτ =>
      smoothTransition.one_of_one_le (by linarith)
  · have h2 := h1 b b' hb τ hτ
    refine Prod.ext (congrArg (fun p => p.1.1.1.1.1) h2) (funext ?_)
    rintro (_ | k | k)
    · refine (hw τ).trans (Eq.trans ?_ (hw b).symm)
      exact congrArg (fun p => p.1.1.2 * ((1 - u) * p.1.2 + u * p.2)) h2
    · exact congrArg (fun p => p.1.1.1.1.2) h2
    · exact congrArg (fun p => p.1.1.1.2) h2
  · rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    refine (joint_equation_apply hr c c' c'' hc (fun t ht => not_not.1 fun h => ht ?_) v x).trans
      ((congrArg (· + _) (equation_apply c c'' v x)).trans
        ((add_assoc _ _ _).trans (congrArg _ (add_comm _ _))))
    exact ⟨by linarith [(hw0 h).1], by linarith [(hw0 h).2]⟩

/-- **Equations on constant cylinders** are near those of the path. -/
theorem isNearTerm_cylinder {L : TimeLine s s} (hL : ∀ τ, L.toFun τ = s) (h : P.IsNearChange ρ c)
    (hc : IsTame c.datum.isLocalFrameOn c.datum.field fun _ => (P.form s, 0))
    (hW : ((P.toLine L).change c c).ends.IsCylinder fun _ => OpenPartialHomeomorph.refl (ℝ × Y))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) (hγ1 : ∀ t, γ t ∈ Icc 0 1) {R : ℝ}
    (hγR : ∀ t, R < |t| → γ t = 1) (hn : 2 * R ≤ n) :
    P.IsNearTerm L c.perturbation c.perturbation ρ n (hW.equation (D := c.datum) hc γ).term := by
  have h1 {t : ℝ} (ht : R ≤ |t|) : γ t = 1 := by
    refine closure_minimal (s := {t | R < |t|}) (t := {t | γ t = 1}) hγR
      (isClosed_eq hγ.continuous continuous_const) ?_
    rcases le_total 0 t with h0 | h0
    · refine closure_mono (s := Ioi t) (fun x hx => ?_) ((closure_Ioi t).symm ▸ self_mem_Ici)
      exact ht.trans_lt ((abs_of_nonneg h0).trans_lt (lt_of_lt_of_le hx (le_abs_self x)))
    · refine closure_mono (s := Iio t) (fun x hx => ?_) ((closure_Iio t).symm ▸ self_mem_Iic)
      exact ht.trans_lt ((abs_of_nonpos h0).trans_lt ((neg_lt_neg hx).trans_le (neg_le_abs x)))
  have h2 {a b : ℝ} (hab : ∀ i : Fin n, i - R + 1 < a ∨ b < i - R) {τ : ℝ} (hτ : τ ∈ Icc a b) :
      γ τ = 1 := by
    refine h1 (not_lt.1 fun h2 => ?_)
    obtain ⟨h3, h4⟩ := abs_lt.1 h2
    have h5 : 0 ≤ τ + R := by linarith
    have h6 := Nat.floor_le h5
    have h7 := Nat.lt_floor_add_one (τ + R)
    rcases hab ⟨⌊τ + R⌋₊, (Nat.floor_lt h5).2 (by linarith)⟩ with h8 | h8
    · linarith [hτ.1]
    · linarith [hτ.2]
  refine isNearTerm_of_weights (Y := Y) (κ := Unit) (u := fun _ => s) (q := fun _ => c.perturbation)
    (α := fun _ => γ) (k₀ := ()) (k₁ := ()) (c := fun i => i - R) (fun _ => c.isTame) (fun _ => h)
    (fun _ => hγ1) (fun _ τ _ => hL τ) (fun _ _ _ _ _ => rfl) ?_ ?_ (fun a b hab τ hτ => ?_)
    fun v x => ?_
  · exact (eventually_lt_atBot (-|R|)).mono fun τ hτ =>
      hγR τ ((le_abs_self R).trans_lt ((lt_neg.2 hτ).trans_le (neg_le_abs τ)))
  · exact (eventually_gt_atTop |R|).mono fun τ hτ =>
      hγR τ ((le_abs_self R).trans_lt (hτ.trans_le (le_abs_self τ)))
  · exact Prod.ext ((hL τ).trans (hL a).symm)
      (funext fun _ => (h2 hab hτ).trans (h2 hab ⟨le_rfl, hτ.1.trans hτ.2⟩).symm)
  · have h3 : (hW.neck ()).term γ v x =
        γ (x.1 - 0) • value P L x (c.perturbation ((P.comp L.contDiff).slice v x.1)) :=
      term_translation (c := c) (I := univ) (j := .refl (ℝ × Y)) _ _ _
        (fun t _ y => Prod.ext (add_zero t).symm rfl) (fun t ht => absurd trivial ht) v x
    have h4 : ((hW.neck ()).perturb hc).term (fun t => 1 - γ t) v x =
        (1 - γ (x.1 - 0)) • value P L x (P.form s, 0) :=
      term_translation (c := { c with perturbation := fun _ => (P.form s, 0), isTame := hc })
        (I := univ) (j := .refl (ℝ × Y)) _ _ _ (fun t _ y => Prod.ext (add_zero t).symm rfl)
        (fun t ht => absurd trivial ht) v x
    refine (congrArg₂ (· + ·) h3 h4).trans ?_
    rw [Fintype.sum_unique, sub_zero, hL]
    module

end FurtherProofs.MonopoleKnot.DataPath
