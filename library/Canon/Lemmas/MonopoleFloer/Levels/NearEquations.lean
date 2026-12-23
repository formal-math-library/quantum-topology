/-
Degrees and values of the limits of monopoles on moving cylinders near one time.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LineDimension
import Canon.Lemmas.MonopoleFloer.Levels.LineFamily
import Canon.Lemmas.MonopoleFloer.Levels.Rise
import Canon.Lemmas.MonopoleFloer.Lines.Moving

/-!
# Limits of solutions of near equations

Let the equations on a moving cylinder be near those of one time of a path of data, and let them
change only during a bounded number of intervals of length one.  Then the functional hardly grows
from one limit of a solution to the other one, however long the cylinder rests in between.  The
dimension of the solution is the difference of the degrees of its limits.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_value_le_add`: the values.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_isNext_of_isShift`,
  `FurtherProofs.MonopoleKnot.DataPath.exists_forall_isNext`: the limits of solutions.
-/

open scoped ContDiff Manifold
open Set MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open SpincBundle.Continuation

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- **The value hardly grows** from one limit of a solution to the other one. -/
theorem exists_forall_value_le_add (t : V) (n : ℕ) {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ {s s'}
    (L : TimeLine s s'), (∀ τ, ‖L.toFun τ - t‖ ≤ ρ ∧ ‖deriv L.toFun τ‖ ≤ ρ) →
      ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change}
        {W : (P.line L).Cobordism (fun _ : Unit => c.datum) fun _ : Unit => c'.datum},
        ((P.toLine L).change c c').cylinders.IsShift W → ∀ {T},
        P.IsNearTerm L c.perturbation c'.perturbation ρ n T → ∀ {v x},
          (P.line L).theory.IsField v → (∀ z, (P.line L).theory.equation 1 v z + T v z = 0) →
          SpincBundle.IsAsymptotic W.toEnd v x → (∀ k, IsSmoothField (x k)) →
            c'.datum.value (x (.inr ())) 0 ≤ c.datum.value (x (.inl ())) 0 + η := by
  set ε := η / (3 * 2 ^ n)
  have hε : 0 < ε := by positivity
  obtain ⟨ρ₁, hρ₁, h₁⟩ := P.exists_forall_hasDerivAt_le t hε
  obtain ⟨ρ₂, hρ₂, h₂⟩ := P.exists_forall_functional_le t hε
  obtain ⟨ρ₃, hρ₃, h₃⟩ := P.exists_forall_value_le t hε
  refine ⟨min ρ₁ (min ρ₂ ρ₃), by positivity, ?_⟩
  intro s s' L hL e e' W hW T ⟨p, hp, hpn, c, hc, hc', hcc⟩ v x hv hvz hvW hx
  have hvs : (P.comp L.contDiff).IsLineSolution p v := ⟨hv, fun z => hp v hv ▸ hvz z⟩
  have hn {ρ : ℝ} (hρ : min ρ₁ (min ρ₂ ρ₃) ≤ ρ) (τ : ℝ) : ‖L.toFun τ - t‖ ≤ ρ ∧
      ‖deriv L.toFun τ‖ ≤ ρ ∧ ∀ x, IsSmoothField x → P.IsNearForm (L.toFun τ) ρ x (p τ x) :=
    ⟨(hL τ).1.trans hρ, (hL τ).2.trans hρ,
      fun x hx => (hpn τ x hx).trans (mul_le_mul_of_nonneg_right hρ (by positivity))⟩
  set F := fun τ => (P.datum t).functional
    (P.transfer (L.toFun τ) t ((P.comp L.contDiff).slice v τ))
  have hF (τ : ℝ) : ∃ c ≤ ε, HasDerivAt F c τ := by
    obtain ⟨h4, h5, h6⟩ := hn (min_le_left _ _) τ
    obtain ⟨c, h7, h8⟩ := h₁ L.contDiff hvs τ h4 h5 (h6 _ (hvs.isSmoothField_slice τ))
    exact ⟨c, h7.trans (sub_le_self _ (by positivity)), h8⟩
  choose F' hF' hFF' using hF
  have h4 (a b : ℝ) (hab : a ≤ b) (hb : b ≤ a + 2) : F b ≤ F a + 2 * ε := by
    have h5 := image_sub_le_mul_sub_of_deriv_le (fun τ => (hFF' τ).differentiableAt)
      (fun τ => (hFF' τ).deriv.trans_le (hF' τ)) hab
    nlinarith
  have h5 (a b : ℝ) (hab : a ≤ b) (hi : ∀ i, c i + 1 < a ∨ b < c i) : F b ≤ F a + ε := by
    obtain ⟨u, r, hr⟩ := hcc a b hab hi
    obtain ⟨ha, ha'⟩ := hr.2 a ⟨le_rfl, hab⟩
    obtain ⟨h6, -, h7⟩ := hn ((min_le_right _ _).trans (min_le_left _ _)) a
    have h8 := h₂ L.contDiff hvs hab (ha ▸ h6) (ha ▸ ha' ▸ h7) hr
    simp only [F, ha, (hr.2 b ⟨hab, le_rfl⟩).1]
    exact h8
  obtain ⟨m, hm⟩ := (Set.finite_range fun i => |c i|).bddAbove
  have h6 (i : Fin n) := abs_le.1 (hm ⟨i, rfl⟩)
  have h7 := le_add_of_forall_le hε.le h4 h5 Finset.univ (-|m| - 1) (|m| + 2)
    (by linarith [abs_nonneg m]) (by simp)
  have h8 := hc (-|m| - 1) fun i => by linarith [h6 i, le_abs_self m]
  have h9 := hc' (|m| + 2) fun i => by linarith [h6 i, le_abs_self m]
  obtain ⟨ha, ha'⟩ := h8.2 _ self_mem_Iic
  obtain ⟨hb, hb'⟩ := h9.2 _ self_mem_Ici
  have h10 := hn ((min_le_right _ _).trans (min_le_right _ _)) (-|m| - 1)
  have h11 := hn ((min_le_right _ _).trans (min_le_right _ _)) (|m| + 2)
  rw [ha, ha'] at h10
  rw [hb, hb'] at h11
  have hvW' := hW.symm.isAsymptotic hvW
  obtain ⟨h12, h13⟩ := h₃ L.contDiff hvs e.isTame e'.isTame h10.1 h10.2.2 h8 h11.1 h11.2.2 h9
    L.one_le_bound
    (fun τ hτ => congrArg P.frame (L.eq_left τ hτ))
    (fun τ hτ => congrArg P.frame (L.eq_right τ hτ)) (hx (.inl ())) (hx (.inr ()))
    ⟨hvW'.1, Sum.rec
      (fun _ => (hvW'.2 (.inl ())).imp fun _ h => h.imp fun _ h => ⟨h.1, ⟨h.2.1, h.2.2⟩⟩)
      fun _ => (hvW'.2 (.inr ())).imp fun _ h => h.imp fun _ h => ⟨h.1, ⟨h.2.1, h.2.2⟩⟩⟩
  have h14 : 3 * 2 ^ n * ε = η := mul_div_cancel₀ η (by positivity)
  simp only [F, ha, hb, Finset.card_univ, Fintype.card_fin] at h7
  simp only [SliceDatum.value] at h12 h13
  change ((P.datum s').perturb e'.isTame).functional (x (.inr ())) -
      ((P.datum s').perturb e'.isTame).functional 0 + _ ≤
    ((P.datum s).perturb e.isTame).functional (x (.inl ())) -
      ((P.datum s).perturb e.isTame).functional 0 + _ + η
  linarith

/-- **Near equations.**  On a moving cylinder whose equations are near those of one time, the values
of the limits of a solution hardly grow, and the dimension is the difference of the degrees.  The
data may have any perturbations and allowed pairs, and the ends may begin at other times. -/
theorem exists_forall_isNext_of_isShift (t : V) (n : ℕ) {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ {s s'}
    (L : TimeLine s s'), (∀ τ, ‖L.toFun τ - t‖ ≤ ρ ∧ ‖deriv L.toFun τ‖ ≤ ρ) →
      ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change} {hr : c.datum.IsRegular} {d}
        {hr' : c'.datum.IsRegular} {d'}
        {W : (P.line L).Continuation (hr.counted d) (hr'.counted d')},
        ((P.toLine L).change c c').cylinders.IsShift W → ∀ {Q : (P.line L).Family Unit},
        Q.metric () = 1 → Q.IsCylindrical W →
        P.IsNearTerm L c.perturbation c'.perturbation ρ n (Q.term ()) → ∀ {a b v} {j : ℤ},
          v ∈ withLimits (SpincBundle.Ends.toEnd W) (limits a b) →
          (Q.problem fun _ _ => ()).IsSolution ((), v) →
          (Q.problem fun _ _ => ()).HasDimension ((), v) (-j) →
            c.datum.IsNext c'.datum j η a b := by
  obtain ⟨ρ, hρ, h₀⟩ := P.exists_forall_value_le_add t n hη
  refine ⟨ρ, hρ, ?_⟩
  intro s s' L hL e e' hr d hr' d' W hW Q hQ1 hQ hT a b v j hv hz hd
  have hN := isRegular_slices (N := hr.counted d) (N' := hr'.counted d')
  obtain ⟨R, -, hR⟩ := hQ.hasEnds.isAdapted.exists_equation_eq W.isEndSystem
  obtain ⟨w, hw, r, δ, hδ, h⟩ := exists_isAsymptotic_of_mem_withLimits W.isEndSystem hN
    hz.isField.1 hv (R := R) fun k t y ht => by
      have h1 := hR k () v _ y hz.isField.1 ht
      rw [← mul_assoc, (SpincBundle.Ends.toEnd W k).sign_mul_self, one_mul] at h1
      exact h1.symm.trans (congrFun hz.equation_eq_zero _)
  obtain ⟨x, hx, hxw⟩ := h (.inl ())
  obtain ⟨y, hy, hyw⟩ := h (.inr ())
  have hx' := (hN (.inl ())).isNondegenerate hx.isMonopole
  have hy' := (hN (.inr ())).isNondegenerate hy.isMonopole
  have hC := (P.line L).theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const
  have hwv : SpincBundle.IsAsymptotic (SpincBundle.Ends.toEnd W) w (fun
      | .inl _ => x
      | .inr _ => y) :=
    ⟨IsGaugeEquivalent.isSmooth hw hz.isField.1, by
      rintro (_ | _)
      exacts [⟨r, δ, hδ, hxw⟩, ⟨r, δ, hδ, hyw⟩]⟩
  have hwf : (P.line L).theory.IsField w := ⟨hwv.1, SpincBundle.exists_norm_le_of_isAsymptotic
    W.isEndSystem hwv.1 (Sum.rec (fun _ => hx'.1.smooth) fun _ => hy'.1.smooth) hwv.2⟩
  have hwz := (Q.isGaugeInvariant_problem hC).equation_eq_zero hz hw
  obtain ⟨k, hk⟩ := SliceDatum.exists_hasFlow (D := e.datum)
    (SliceDatum.zeroPart_mem_symmOps hx'.1.smooth)
  obtain ⟨k', hk'⟩ := SliceDatum.exists_hasFlow (D := e'.datum)
    (SliceDatum.zeroPart_mem_symmOps hy'.1.smooth)
  have hjk : k' = k + j := by
    obtain ⟨L₁, hL₁, -, h4⟩ := (P.comp L.contDiff).hasDimension_of_isShift (Q := P) rfl
      L.one_le_bound (fun τ hτ => congrArg P.frame (L.eq_left τ hτ))
      (fun τ hτ => congrArg P.frame (L.eq_right τ hτ)) hW hQ hC hx' hy' hk hk' (l := ()) hwv
    obtain ⟨L₂, hL₂, -, h5⟩ :=
      (Q.isGaugeInvariant_problem hC).hasDimension hz.isField hwf hw hd
    rw [hL₁.eq hL₂, h5] at h4
    linarith
  have h1 := h₀ L hL hW hT hwf (fun z => hQ1 ▸ congrFun hwz z) hwv
    (Sum.rec (fun _ => hx'.1.smooth) fun _ => hy'.1.smooth)
  exact ⟨⟨x, hx.isGenerator⟩, ⟨y, hy.isGenerator⟩, k,
    (SliceDatum.Monopole.isRepresentedBy _).eq hx, (SliceDatum.Monopole.isRepresentedBy _).eq hy,
    hk, hjk ▸ hk', h1⟩

/-- **Near equations** with the ends of the moving cylinder. -/
theorem exists_forall_isNext (t : V) (n : ℕ) {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ {s s'}
    (L : TimeLine s s'), (∀ τ, ‖L.toFun τ - t‖ ≤ ρ ∧ ‖deriv L.toFun τ‖ ≤ ρ) →
      ∀ {q q'} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
        {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'} hr d hr' d'
        {Q : (P.line L).Family Unit}, Q.metric () = 1 →
        Q.IsCylindrical (P.ends (hq := hq) (hq' := hq') L hr d hr' d') →
        P.IsNearTerm L q q' ρ n (Q.term ()) → ∀ {a b v} {j : ℤ},
          v ∈ withLimits (SpincBundle.Ends.toEnd (P.ends L hr d hr' d')) (limits a b) →
          (Q.problem fun _ _ => ()).IsSolution ((), v) →
          (Q.problem fun _ _ => ()).HasDimension ((), v) (-j) →
            (P.counted hr d).IsNext (P.counted hr' d').toSliceDatum j η a b := by
  obtain ⟨ρ, hρ, h⟩ := P.exists_forall_isNext_of_isShift t n hη
  refine ⟨ρ, hρ, fun {s s'} L hL {q q' hq hq'} hr d hr' d' {Q} hQ1 hQ hT {a b v j} hv hz hd => ?_⟩
  exact h L hL (c := ⟨q, hq, (P.datum s).allowed, (P.datum s).gaugeField_mem⟩)
    (c' := ⟨q', hq', (P.datum s').allowed, (P.datum s').gaugeField_mem⟩) (hr := hr) (d := d)
    (hr' := hr') (d' := d') (W := P.ends L hr d hr' d') ⟨fun _ => 0, 0, fun k p _ => by
      rw [mul_zero, add_zero]
      rcases k with k | k <;> rfl⟩ hQ1 hQ hT hv hz hd

end FurtherProofs.MonopoleKnot.DataPath
