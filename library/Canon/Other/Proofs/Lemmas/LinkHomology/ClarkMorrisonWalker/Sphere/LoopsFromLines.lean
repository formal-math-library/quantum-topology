import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.Lassos
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode

/-!
# Where the vertical lines are forgotten every loop is

A smooth loop about a link in general position is pushed off the vertical lines over the double
points. Then at every time one of the closings is clear, those that are clear agree, and being
forgotten does not change along the loop, which at first is at rest.

## Main results

* `Link.exists_pushed_off_lines`;
* `ClarkMorrisonWalker.isForgotten_of_lineLoops`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology Real
open Real (smoothTransition sin cos)

namespace Canon

open SphereTurn SphereIsotopy

namespace Link

variable {A : Link}

/-- The finitely many points of the plane over which two parts of the link lie. -/
theorem IsGeneric.finite_doubleImages (hA : A.IsGeneric) :
    {q | ∃ i t j t', A.shadow i t = q ∧ A.shadow j t' = q ∧
      ¬(i = j ∧ ∃ k : ℤ, t' = t + k)}.Finite := by
  refine (hA.finite_doublePoints.image fun p => A.shadow p.1 p.2).subset ?_
  rintro q ⟨i, t, j, t', rfl, e, hne⟩
  have hf : ∀ (i : Fin A.numComponents) (t : ℝ), A.shadow i (Int.fract t) = A.shadow i t :=
    fun i t => by
      rw [show Int.fract t = t + ((-⌊t⌋ : ℤ) : ℝ) by push_cast; simp [Int.fract, sub_eq_add_neg]]
      exact A.shadow_add_int i t _
  refine ⟨(i, Int.fract t), ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (j, Int.fract t'),
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩, hf i t⟩
  · rintro ⟨rfl, k, hk⟩
    refine hne ⟨rfl, ⌊t'⌋ - ⌊t⌋ - k, ?_⟩
    simp only [Int.fract] at hk
    push_cast
    linarith
  · simp only [hf, e]

/-- A smooth loop off the link is moved off finitely many vertical lines. -/
theorem exists_pushed_off_lines {Q : Set (ℝ × ℝ)} (hQ : Q.Finite)
    {p : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hp : (SphereIsotopy.refl A.toSphereLink).IsPolePath p) :
    ∃ Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 4), Continuous (uncurry Γ) ∧ Γ 0 = p ∧
      (∀ x ∈ Icc (0 : ℝ) 1, A.IsLoopOff (Γ x)) ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, Γ 1 s ≠ pole ∧ horizPart (Γ 1 s) ∉ Q := by
  have hγ := isLoopOff_of_isPolePath hp
  obtain ⟨δ, hδ, hδ1, hne⟩ := hγ.exists_margin
  let Q' := insert ((0 : ℝ), (0 : ℝ)) Q
  have : Finite Q' := (hQ.insert _).to_subtype
  let G : Q' → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun d z =>
    (bump z.2.2)⁻¹ • (z.1 • vertPoint d z.2.1 - p z.2.2)
  let S : Set (ℝ × ℝ × ℝ) := {z | z.2.2 ∈ Ioo 0 1}
  have hdim : ∀ d, dimH (G d '' S) ≤ 3 := fun d => by
    refine (dimH_image_le_of_locally_lipschitzOn fun z hz => ?_).trans ?_
    · have hc : ContDiffAt ℝ ∞ (G d) z :=
        ((contDiff_bump.comp (contDiff_snd.comp contDiff_snd)).contDiffAt.inv
          (bump_pos hz.1 hz.2).ne').smul ((contDiff_fst.smul (contDiff_vertPoint.comp
            ((contDiff_const (c := (d : ℝ × ℝ))).prodMk (contDiff_fst.comp contDiff_snd)))).sub
              (hp.smooth.comp (contDiff_snd.comp contDiff_snd))).contDiffAt
      obtain ⟨C, u, hu, hlip⟩ := (hc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
        ).exists_lipschitzOnWith
      exact ⟨C, u, nhdsWithin_le_nhds hu, hlip⟩
    · refine (dimH_mono (subset_univ _)).trans (le_of_eq ?_)
      rw [Real.dimH_univ_eq_finrank]
      simp [Module.finrank_prod]
  obtain ⟨v, hv, hvd⟩ := (dense_compl_of_dimH_lt_finrank (s := ⋃ d, G d '' S) (by
    rw [dimH_iUnion, finrank_euclideanSpace_fin]
    exact (iSup_le hdim).trans_lt (by norm_num))).exists_dist_lt 0 (ε := δ / 4) (by linarith)
  rw [dist_zero_left] at hvd
  have hsize : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s, ‖(x * bump s) • v‖ < δ / 4 := fun x hx s => by
    have hb : 0 ≤ bump s := mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
    have hb1 : bump s ≤ 1 := mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
      (smoothTransition.le_one _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.1 hb)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ hx.2 hb hb1)).trans_lt hvd
  let c : ℝ → ℝ := fun x => projIcc (0 : ℝ) 1 zero_le_one x
  have hcI : ∀ x, c x ∈ Icc (0 : ℝ) 1 := fun x => Subtype.coe_prop _
  have hcx : ∀ x ∈ Icc (0 : ℝ) 1, c x = x := fun x hx => by
    simp only [c, projIcc_of_mem zero_le_one hx]
  let V : ℝ → ℝ → EuclideanSpace ℝ (Fin 4) := fun x s => p s + (c x * bump s) • v
  have hV : ∀ x s, ‖V x s - p s‖ < δ / 4 := fun x s => by
    simpa [V] using hsize _ (hcI x) s
  have hV0 : ∀ x s, V x s ≠ 0 := fun x s e => by
    have := hV x s
    rw [e, zero_sub, norm_neg, hp.norm_eq] at this
    linarith
  refine ⟨fun x s => unitVector (V x s), ?_, ?_, fun x hx => ?_, fun s hs => ?_⟩
  · refine continuous_unitVector ((hp.smooth.continuous.comp continuous_snd).add ?_)
      fun z => hV0 z.1 z.2
    exact (((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).mul
      (contDiff_bump.continuous.comp continuous_snd)).smul continuous_const
  · funext s
    simp [V, hcx 0, unitVector_of_norm_eq_one, hp.norm_eq]
  · refine ⟨?_, fun s => norm_unitVector (hV0 x s), fun s hs => ?_, fun s hs => ?_,
      fun i s t e => ?_⟩
    · exact continuous_unitVector (hp.smooth.continuous.add ((continuous_const.mul
        contDiff_bump.continuous).smul continuous_const)) fun s => hV0 x s
    · simp [V, bump_of_nonpos hs, hp.eq_of_nonpos s hs, unitVector_of_norm_eq_one norm_pole]
    · simp [V, bump_of_one_le hs, hp.eq_of_one_le s hs, unitVector_of_norm_eq_one norm_pole]
    · have h₁ := hne i s t
      rw [e] at h₁
      linarith [norm_unitVector_sub_le (hp.norm_eq s) ((hV x s).trans (by linarith)), hV x s]
  · -- a hit would put `v` in the small set
    have key : ∀ d : Q', ∀ θ, unitVector (V 1 s) ≠ vertPoint d θ := fun d θ e => by
      refine hv (mem_iUnion.2 ⟨d, (‖V 1 s‖, θ, s), hs, ?_⟩)
      simp only [G]
      rw [← e, unitVector, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hV0 1 s)), one_smul]
      simp [V, hcx 1, smul_smul, inv_mul_cancel₀ (bump_pos hs.1 hs.2).ne']
    have hn := norm_unitVector (hV0 1 s)
    have hpole : unitVector (V 1 s) ≠ pole := fun e =>
      key ⟨_, mem_insert _ _⟩ 0 (e.trans (vertPoint_of_sin_eq_zero Real.sin_zero).symm)
    exact ⟨hpole, fun hq =>
      key ⟨_, mem_insert_of_mem _ hq⟩ _ (vertPoint_horizPart hn hpole).symm⟩

end Link

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {u : Rˣ}
  {hsq : ∀ X : DrawnDiagram, IsSquareZero R u X.diagram}
  {cls : ∀ X Y : DrawnDiagram, (X.link ⟶ Y.link) →
    (X.disorientedKh (hsq X) ⟶ Y.disorientedKh (hsq Y))}
  {A : Link}

/-- Where the vertical lines off a link in general position are forgotten every loop is. -/
theorem isForgotten_of_lineLoops (hF : IsMovieFunctor hsq cls) (hA : A.IsGeneric)
    (hlines : ∀ q, (∀ i t, A.shadow i t ≠ q) → IsForgotten cls A (lineLoop q))
    {p : ℝ → EuclideanSpace ℝ (Fin 4)} (hp : (SphereIsotopy.refl A.toSphereLink).IsPolePath p) :
    IsForgotten cls A p := by
  obtain ⟨Γ, hΓc, hΓ0, hΓ, hoff⟩ := Link.exists_pushed_off_lines hA.finite_doubleImages hp
  rw [← hΓ0, isForgotten_iff_of_family hΓc hΓ]
  have hγ := hΓ 1 (right_mem_Icc.2 zero_le_one)
  set γ := Γ 1
  obtain ⟨c, hc0, hc1, hc⟩ := A.exists_height_bound
  -- the three ways of closing up
  let D : Option Bool → Set (EuclideanSpace ℝ (Fin 4)) := fun k =>
    k.elim {x | c < x 3} fun _ => {x | x 3 ≠ 1}
  let C : Option Bool → EuclideanSpace ℝ (Fin 4) → ℝ → EuclideanSpace ℝ (Fin 4) := fun k =>
    k.elim capClosing fun b => vertClosing (if b then π else 0)
  have hC : ∀ k, Link.IsClosingRule (D k) (C k) := fun k => by
    rcases k with _ | b
    · exact isClosingRule_capClosing hc0
    · exact isClosingRule_vertClosing (by cases b <;> simp)
  let T : Option Bool → ℝ → Prop := fun k s =>
    IsForgotten cls A (lasso γ s fun ρ => C k (γ s) (stopped ρ))
  -- clear closings agree
  have hcap : ∀ s, 0 ≤ s → c < γ s 3 → A.IsClear (D none) (C none) (γ s) := fun s _ h =>
    ⟨h, fun ρ hρ i t e => (hc i t).not_gt (e ▸ lt_unitVector_combination_apply_three hρ
      (hγ.norm_eq s).le norm_pole.le hc0 h (by simpa [pole] using hc1))⟩
  have agree : ∀ s, 0 ≤ s → ∀ k k', A.IsClear (D k) (C k) (γ s) →
      A.IsClear (D k') (C k') (γ s) → (T k s ↔ T k' s) := by
    intro s hs
    have hud : ∀ b b', A.IsClear (D (some b)) (C (some b)) (γ s) →
        A.IsClear (D (some b')) (C (some b')) (γ s) → (T (some b) s ↔ T (some b') s) := by
      rintro (_ | _) (_ | _) h h'
      · rfl
      · exact isForgotten_lasso_up_iff_down hF hlines hγ hs h h'
      · exact (isForgotten_lasso_up_iff_down hF hlines hγ hs h' h).symm
      · rfl
    have hcv : ∀ b, A.IsClear (D none) (C none) (γ s) →
        A.IsClear (D (some b)) (C (some b)) (γ s) → (T none s ↔ T (some b) s) := fun b h h' => by
      have hθ := vertAngle_mem (γ s)
      obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Bool, ∀ ρ ∈ Icc (0 : ℝ) 1,
          sin ((1 - ρ) * vertAngle (γ s) + ρ * if b₀ then π else 0) ^ 2 ≤
            sin (vertAngle (γ s)) ^ 2 := by
        rcases le_total (vertAngle (γ s)) (π / 2) with hle | hle
        · refine ⟨false, fun ρ hρ => ?_⟩
          have h0 : 0 ≤ (1 - ρ) * vertAngle (γ s) := mul_nonneg (sub_nonneg.2 hρ.2) hθ.1.le
          have h1 : (1 - ρ) * vertAngle (γ s) ≤ vertAngle (γ s) :=
            mul_le_of_le_one_left hθ.1.le (by linarith [hρ.1])
          simp only [Bool.false_eq_true, if_false, mul_zero, add_zero]
          exact pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi h0 (h1.trans hθ.2.le))
            (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle h1) 2
        · refine ⟨true, fun ρ hρ => ?_⟩
          set φ := (1 - ρ) * vertAngle (γ s) + ρ * π
          have h0 : vertAngle (γ s) ≤ φ := by
            nlinarith [mul_nonneg hρ.1 (sub_nonneg.2 hθ.2.le)]
          have h1 : φ ≤ π := by nlinarith [mul_nonneg (sub_nonneg.2 hρ.2) (sub_nonneg.2 hθ.2.le)]
          simp only [if_true]
          rw [← Real.sin_pi_sub φ, ← Real.sin_pi_sub (vertAngle (γ s))]
          exact pow_le_pow_left₀
            (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.1]))
            (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
              (by linarith)) 2
      obtain ⟨hcl, hiff⟩ := isForgotten_lasso_cap_iff (cls := cls) hγ hc0 hc hs h.1 h'.1
        (e := if b₀ then π else 0) (by cases b₀ <;> simp) hb₀
      exact hiff.trans (hud b₀ b hcl h')
    rintro (_ | b) (_ | b') h h'
    exacts [Iff.rfl, hcv b' h h', (hcv b h' h).symm, hud b b' h h']
  -- some closing is clear
  have hex : ∀ s ∈ Icc (0 : ℝ) 1, ∃ k, A.IsClear (D k) (C k) (γ s) := by
    intro s hs
    rcases lt_or_ge c (γ s 3) with h | h
    · exact ⟨none, hcap s hs.1 h⟩
    have hs' : s ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨hs.1.lt_of_ne ?_, hs.2.lt_of_ne ?_⟩ <;> rintro rfl
      · exact h.not_gt (by simpa [hγ.eq_of_nonpos 0 le_rfl, pole] using hc1)
      · exact h.not_gt (by simpa [hγ.eq_of_one_le 1 le_rfl, pole] using hc1)
    obtain ⟨hne, hq⟩ := hoff s hs'
    have h3 : γ s 3 ≠ 1 := (h.trans_lt hc1).ne
    by_contra hcon
    simp only [not_exists] at hcon
    have hhit : ∀ b : Bool, ∃ ρ ∈ Icc (0 : ℝ) 1, ∃ i t, A.toSphereLink.curve i t =
        vertClosing (if b then π else 0) (γ s) ρ := fun b => by
      by_contra hb
      simp only [not_exists, not_and] at hb
      exact hcon (some b) ⟨h3, hb⟩
    obtain ⟨ρ₀, hρ₀, i, t, e₀⟩ := hhit false
    obtain ⟨ρ₁, hρ₁, j, t', e₁⟩ := hhit true
    simp only [Bool.false_eq_true, if_false, if_true, vertClosing] at e₀ e₁
    have hsh : ∀ (i : Fin A.numComponents) t θ,
        A.toSphereLink.curve i t = vertPoint (horizPart (γ s)) θ →
          A.shadow i t = horizPart (γ s) := fun i t θ e => by
      by_contra hd
      exact toSphereThree_ne_vertPoint (p := A.curve i t) hd θ e
    by_cases hd : i = j ∧ ∃ k : ℤ, t' = t + k
    swap
    · exact hq ⟨i, t, j, t', hsh i t _ e₀, hsh j t' _ e₁, hd⟩
    obtain ⟨rfl, k, rfl⟩ := hd
    rw [← (A.toSphereLink.periodic i).int_mul k t, mul_one] at e₀
    -- both rays meet the same point, so it is the point of the loop
    have hθ := vertAngle_mem (γ s)
    set θ := vertAngle (γ s)
    set φ := vertAngle (A.toSphereLink.curve i (t + k))
    have hangle : ∀ θ' : ℝ, θ' ∈ Icc 0 π →
        A.toSphereLink.curve i (t + k) = vertPoint (horizPart (γ s)) θ' → θ' = φ :=
        fun θ' hθ' e' => by
      have hn := A.avoidsPole_toSphereLink i (t + k)
      have hsin : 0 < sin θ' := (Real.sin_nonneg_of_nonneg_of_le_pi hθ'.1 hθ'.2).lt_of_ne'
        fun h0 => hn (e'.trans (vertPoint_of_sin_eq_zero h0))
      have hpos : θ' ∈ Ioo 0 π :=
        ⟨hθ'.1.lt_of_ne' fun h0 => by simp [h0] at hsin, hθ'.2.lt_of_ne fun h0 => by
          simp [h0] at hsin⟩
      simp only [φ, e', vertAngle, vertPoint, homPoint_eq_toSphereThree hsin.ne']
      rw [show ∀ P : EuclideanSpace ℝ (Fin 3),
          (toSphereThree P).1 2 / (1 - (toSphereThree P).1 3) = P 2 from fun P => by
        have h0 := (sqLength_add_one_pos P).ne'
        have h3 : 1 - (toSphereThree P).1 3 = 2 / (sqLength P + 1) := by
          simp [toSphereThree, SphereThree.mk']
          field_simp
          ring
        rw [h3]
        simp [toSphereThree, SphereThree.mk']
        field_simp]
      have ht : Real.tan (π / 2 - θ') = cos θ' / sin θ' := by
        rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
      have ha := Real.arctan_tan (x := π / 2 - θ') (by linarith [hpos.2]) (by linarith [hpos.1])
      rw [ht] at ha
      simp only [vertVector, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
      rw [inv_mul_eq_div, ha]
      ring
    have h₀ := hangle ((1 - ρ₀) * θ) ⟨mul_nonneg (sub_nonneg.2 hρ₀.2) hθ.1.le,
      (mul_le_of_le_one_left hθ.1.le (by linarith [hρ₀.1])).trans hθ.2.le⟩ (by simpa using e₀)
    have h₁ := hangle ((1 - ρ₁) * θ + ρ₁ * π)
      ⟨add_nonneg (mul_nonneg (sub_nonneg.2 hρ₁.2) hθ.1.le) (mul_nonneg hρ₁.1 Real.pi_pos.le),
        by nlinarith [mul_nonneg (sub_nonneg.2 hρ₁.2) (sub_nonneg.2 hθ.2.le)]⟩ e₁
    have hρ : ρ₁ = 0 := by
      nlinarith [mul_nonneg hρ₀.1 hθ.1.le, mul_nonneg hρ₁.1 (sub_nonneg.2 hθ.2.le), hθ.2]
    refine hγ.ne_curve i s (t + k) ?_
    rw [e₁, hρ, sub_zero, one_mul, zero_mul, add_zero, vertPoint_horizPart (hγ.norm_eq s) hne]
  -- being forgotten is constant along the loop
  let P : Icc (0 : ℝ) 1 → Prop := fun s => ∀ k, A.IsClear (D k) (C k) (γ s) → T k s
  have hP : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq P).2 fun s₀ => ?_
    obtain ⟨k₀, hk₀⟩ := hex s₀ s₀.2
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (eventually_isForgotten_lasso_iff (cls := cls) hγ (hC k₀) s₀.2.1 hk₀)] with s hs
    obtain ⟨hk, hiff⟩ := hs s.2.1
    refine propext ⟨fun H k h => ?_, fun H k h => ?_⟩
    · exact (agree s₀ s₀.2.1 k₀ k hk₀ h).1 (hiff.1 (H k₀ hk))
    · exact (agree s s.2.1 k₀ k hk h).1 (hiff.2 (H k₀ hk₀))
  have h₀ : A.IsClear (D none) (C none) (γ 0) :=
    hcap 0 le_rfl (by simpa [hγ.eq_of_nonpos 0 le_rfl, pole] using hc1)
  have hP₀ : P ⟨0, by simp⟩ := fun k h => (agree 0 le_rfl none k h₀ h).1 <| by
    suffices e : (lasso γ 0 fun ρ => capClosing (γ 0) (stopped ρ)) = fun _ => pole by
      simp only [T, C, Option.elim, e]
      exact isForgotten_const hF A
    funext τ
    simp only [lasso, capClosing, mul_zero, hγ.eq_of_nonpos 0 le_rfl, ← add_smul, sub_add_cancel,
      one_smul, unitVector_of_norm_eq_one norm_pole, ite_self]
  have hP₁ : P ⟨1, by simp⟩ := hP.apply_eq_of_preconnectedSpace ⟨0, by simp⟩ ⟨1, by simp⟩ ▸ hP₀
  have h₁ : A.IsClear (D none) (C none) (γ 1) :=
    hcap 1 zero_le_one (by simpa [hγ.eq_of_one_le 1 le_rfl, pole] using hc1)
  refine (isForgotten_double_iff hγ).1 ?_
  convert hP₁ none h₁ using 2
  rename_i τ
  simp only [C, Option.elim, lasso, mul_one]
  split_ifs with hτ
  · rfl
  · simp only [capClosing, hγ.eq_of_one_le 1 le_rfl, hγ.eq_of_one_le (2 * τ) (by linarith),
      ← add_smul, sub_add_cancel, one_smul, unitVector_of_norm_eq_one norm_pole]

end ClarkMorrisonWalker

end Canon

end
