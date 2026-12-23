/-
Monopoles on slowly moving cylinders are flows of bounded energy.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LineEnergy
import Canon.Lemmas.MonopoleFloer.Lines.MovingFrames

/-!
# Monopoles on slowly moving cylinders

Let a cylinder move slowly near one time of a path of data, with perturbations near those of the
path.  Then the monopoles with limits on it are flows, up to gauge transformations.  Their energy is
bounded by the difference of the values of the limits, however long the cylinder rests in between.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_isLineFlow_of_pos`,
  `FurtherProofs.MonopoleKnot.DataPath.exists_forall_isLineFlow`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot SpincBundle.Continuation

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- **Monopoles on slowly moving cylinders** near one time are equivalent to flows.  Their energy is
bounded by the difference of the values of their limits, up to a small number. -/
theorem exists_forall_isLineFlow_of_pos [MeasurableSpace Y] [BorelSpace Y] (t : V) (n : ℕ) {η : ℝ}
    (hη : 0 < η) : ∃ ρ > 0, ∀ {s s'} {L : TimeLine s s'},
      (∀ τ, ‖L.toFun τ - t‖ ≤ ρ ∧ ‖deriv L.toFun τ‖ ≤ ρ) →
      ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change} {hr : c.datum.IsRegular} {d}
        {hr' : c'.datum.IsRegular} {d'}
        {W : (P.line L).Continuation (hr.counted d) (hr'.counted d')},
        ((P.toLine L).change c c').cylinders.IsShift W → ∀ {Q : (P.line L).Family Unit},
        Q.metric () = 1 → Q.IsCylindrical W →
        P.IsNearTerm L c.perturbation c'.perturbation ρ n (Q.term ()) →
        ∀ {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y},
        (∀ v, (P.line L).theory.IsField v → Q.term () v = ((P.comp L.contDiff).datum 0).pathEquiv
          (0, fun r => p r ((P.comp L.contDiff).slice v r))) → ∀ {g g' v} {j : ℤ},
          v ∈ withLimits (SpincBundle.Ends.toEnd W) (limits g g') →
          (Q.problem fun _ _ => ()).IsSolution ((), v) →
          (Q.problem fun _ _ => ()).HasDimension ((), v) (-j) →
          ∃ z x y, (P.line L).theory.IsGaugeEquivalent v ((P.datum 0).pathEquiv (0, z)) ∧
            (P.comp L.contDiff).IsLineFlow p univ z ∧
            TendsToField (P.frame s) atBot z x ∧ TendsToField (P.frame s') atTop z y ∧
            g.IsRepresentedBy x ∧ g'.IsRepresentedBy y ∧
            (∀ k, c.datum.HasDegree x k → c'.datum.HasDegree y (k + j)) ∧
            ∀ a b, a ≤ b → ∫ r in a..b, fieldNorm (P.frame t) 0
              (timeDeriv 1 (fun r => P.transfer (L.toFun r) t (z r)) r) ^ 2 ≤
                64 * (c.datum.value x 0 - c'.datum.value y 0) + η := by
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  let : MeasurableSpace Y := borel Y
  set ε : ℝ := η / 64 / (3 * 2 ^ n)
  have hε : 0 < ε := by positivity
  obtain ⟨ρ₁, hρ₁, h₁⟩ := P.exists_forall_hasDerivAt_le_sub t hε
  obtain ⟨ρ₂, hρ₂, h₂⟩ := P.exists_forall_energy_le t hε
  obtain ⟨ρ₃, hρ₃, h₃⟩ := P.exists_forall_value_le t hε
  refine ⟨min ρ₁ (min ρ₂ ρ₃), by positivity, ?_⟩
  intro s s' L hL e e' hr d hr' d' W hW Q hQ1 hQ hT p hp g g' v j hv hz hd
  obtain ⟨x, hx⟩ := g.exists_isRepresentedBy
  obtain ⟨w, y, hvw, hw, h0, hwx, hwy, hy, hwv, hj⟩ :=
    exists_isLineSolution_of_isShift hW hQ1 hQ hp hv hz hx
  have hw0 : (P.datum 0).pathEquiv (0, (P.comp L.contDiff).slice w) = w := by
    have h1 := (P.comp L.contDiff).pathEquiv_datum (Q := P) rfl 0 0
    have h2 : ((P.comp L.contDiff).datum 0).pathEquiv.symm w =
      (0, (P.comp L.contDiff).slice w) := Prod.ext h0 rfl
    exact (congrFun (congrArg DFunLike.coe h1) _).trans
      (((P.comp L.contDiff).datum 0).pathEquiv.symm_apply_eq.1 h2).symm
  refine ⟨_, x, y, hw0.symm ▸ hvw, hw.isLineFlow h0, hwx, hwy, hx, hy, fun k => hj hd, ?_⟩
  obtain ⟨q, hq, hqn, l, hl, hl', hll⟩ := hT
  replace hw : (P.comp L.contDiff).IsLineSolution q w := ⟨hw.isField, fun u => by
    have h4 := hw.equation_eq_zero u
    rwa [← hp w hw.isField, hq w hw.isField] at h4⟩
  have hn {ρ : ℝ} (hρ : min ρ₁ (min ρ₂ ρ₃) ≤ ρ) (τ : ℝ) : ‖L.toFun τ - t‖ ≤ ρ ∧
      ‖deriv L.toFun τ‖ ≤ ρ ∧ ∀ x, IsSmoothField x → P.IsNearForm (L.toFun τ) ρ x (q τ x) :=
    ⟨(hL τ).1.trans hρ, (hL τ).2.trans hρ,
      fun x hx => (hqn τ x hx).trans (mul_le_mul_of_nonneg_right hρ (by positivity))⟩
  set z := (P.comp L.contDiff).slice w
  set F := fun τ => (P.datum t).functional (P.transfer (L.toFun τ) t (z τ))
  set E := fun τ => fieldNorm (P.frame t) 0
    (timeDeriv 1 (fun r => P.transfer (L.toFun r) t (z r)) τ) ^ 2
  have hEc : Continuous E := hw.continuous_fieldNorm_sq t
  have hE0 (τ : ℝ) : 0 ≤ E τ := sq_nonneg _
  -- the functional and the energy
  set f := fun τ => F τ + (∫ r in (0 : ℝ)..τ, E r) / 64 with hf
  have h4 (a b : ℝ) (hab : a ≤ b) (hb : b ≤ a + 2) : f b ≤ f a + 2 * ε := by
    have h5 := le_add_mul_of_hasDerivAt (f := f) (C := ε) hab fun τ _ => by
      obtain ⟨h5, h6, h7⟩ := hn (min_le_left _ _) τ
      obtain ⟨r, hr, h8⟩ := h₁ L.contDiff hw h0 τ h5 h6 (h7 _ (hw.isSmoothField_slice τ))
      have h9 : r + E τ / 16 ≤ ε := le_sub_iff_add_le.1 hr
      exact ⟨r + E τ / 64, by linarith [hE0 τ],
        h8.add ((hEc.integral_hasStrictDerivAt 0 τ).hasDerivAt.div_const 64)⟩
    nlinarith
  have hI (a b : ℝ) : (∫ r in (0 : ℝ)..b, E r) - ∫ r in (0 : ℝ)..a, E r = ∫ r in a..b, E r :=
    intervalIntegral.integral_interval_sub_left (hEc.intervalIntegrable _ _)
      (hEc.intervalIntegrable _ _)
  have h5 (a b : ℝ) (hab : a ≤ b) (hi : ∀ i, l i + 1 < a ∨ b < l i) : f b ≤ f a + ε := by
    obtain ⟨u, r, hr⟩ := hll a b hab hi
    obtain ⟨ha, ha'⟩ := hr.2 a ⟨le_rfl, hab⟩
    obtain ⟨h6, -, h7⟩ := hn ((min_le_right _ _).trans (min_le_left _ _)) a
    have h8 := h₂ L.contDiff hw h0 hab (ha ▸ h6) (ha ▸ ha' ▸ h7) hr
    have h9 : ∫ r in a..b, E r ≤ 64 * (F a - F b + ε) := by
      simp only [F, ha, (hr.2 b ⟨hab, le_rfl⟩).1]
      exact h8
    have h10 := hI a b
    simp only [hf]
    linarith
  intro a b hab
  obtain ⟨m, hm⟩ := (Set.finite_range fun i => |l i|).bddAbove
  have h6 (i : Fin n) := abs_le.1 (hm ⟨i, rfl⟩)
  obtain ⟨a', haa, ham⟩ : ∃ a' ≤ a, a' ≤ -|m| - 1 := ⟨_, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨b', hbb, hbm⟩ : ∃ b' ≥ b, |m| + 2 ≤ b' := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have h7 := le_add_of_forall_le hε.le h4 h5 Finset.univ a' b' (haa.trans (hab.trans hbb)) (by simp)
  have h8 := hl a' fun i => by linarith [h6 i, le_abs_self m]
  have h9 := hl' b' fun i => by linarith [h6 i, le_abs_self m]
  obtain ⟨ha, ha'⟩ := h8.2 _ self_mem_Iic
  obtain ⟨hb, hb'⟩ := h9.2 _ self_mem_Ici
  have h10 := hn ((min_le_right _ _).trans (min_le_right _ _)) a'
  have h11 := hn ((min_le_right _ _).trans (min_le_right _ _)) b'
  rw [ha, ha'] at h10
  rw [hb, hb'] at h11
  obtain ⟨h12, h13⟩ := h₃ L.contDiff hw e.isTame e'.isTame h10.1 h10.2.2 h8 h11.1 h11.2.2 h9
    L.one_le_bound (fun τ hτ => congrArg P.frame (L.eq_left τ hτ))
    (fun τ hτ => congrArg P.frame (L.eq_right τ hτ)) hx.isMonopole.smooth hy.isMonopole.smooth
    ⟨hwv.1, Sum.rec
      (fun _ => (hwv.2 (.inl ())).imp fun _ h => h.imp fun _ h => ⟨h.1, ⟨h.2.1, h.2.2⟩⟩)
      fun _ => (hwv.2 (.inr ())).imp fun _ h => h.imp fun _ h => ⟨h.1, ⟨h.2.1, h.2.2⟩⟩⟩
  have h14 : ∫ r in a..b, E r ≤ ∫ r in a'..b', E r :=
    intervalIntegral.integral_mono_interval haa hab hbb (ae_of_all _ hE0)
      (hEc.intervalIntegrable _ _)
  have h15 := hI a' b'
  have h16 : 3 * 2 ^ n * ε = η / 64 := mul_div_cancel₀ _ (by positivity)
  simp only [hf, F, ha, hb, Finset.card_univ, Fintype.card_fin] at h7
  simp only [SliceDatum.value] at h12 h13
  refine h14.trans ?_
  change _ ≤ 64 * (((P.datum s).perturb e.isTame).functional x -
    ((P.datum s).perturb e.isTame).functional 0 + _ -
      (((P.datum s').perturb e'.isTame).functional y -
        ((P.datum s').perturb e'.isTame).functional 0 + _)) + η
  linarith

/-- **Monopoles on slowly moving cylinders** near one time are flows.  Their energy is bounded by
the difference of the values of their limits. -/
theorem exists_forall_isLineFlow [MeasurableSpace Y] [BorelSpace Y] (t : V) (n : ℕ) :
    ∃ ρ > 0, ∀ {s s'} {L : TimeLine s s'}, L.bound = 1 → L.IsSlow t ρ 1 →
      ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change} {hr : c.datum.IsRegular} {d}
        {hr' : c'.datum.IsRegular} {d'}
        {W : (P.line L).Continuation (hr.counted d) (hr'.counted d')},
        ((P.toLine L).change c c').cylinders.IsShift W → ∀ {Q : (P.line L).Family Unit},
        Q.metric () = 1 → Q.IsCylindrical W →
        P.IsNearTerm L c.perturbation c'.perturbation ρ n (Q.term ()) →
        ∀ {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y},
        (∀ v, (P.line L).theory.IsField v → Q.term () v = ((P.comp L.contDiff).datum 0).pathEquiv
          (0, fun r => p r ((P.comp L.contDiff).slice v r))) → ∀ {g g' v} {j : ℤ},
          v ∈ withLimits (SpincBundle.Ends.toEnd W)
            (limits g g') →
          (Q.problem fun _ _ => ()).IsSolution ((), v) →
          (Q.problem fun _ _ => ()).HasDimension ((), v) (-j) →
          ∃ z x y, (P.comp L.contDiff).IsLineFlow p univ z ∧
            TendsToField (P.frame s) atBot z x ∧ TendsToField (P.frame s') atTop z y ∧
            g.IsRepresentedBy x ∧ g'.IsRepresentedBy y ∧
            (∀ k, c.datum.HasDegree x k → c'.datum.HasDegree y (k + j)) ∧
            ∀ a b, a ≤ b → ∫ r in a..b, fieldNorm (P.frame t) 0
              (timeDeriv 1 (fun r => P.transfer (L.toFun r) t (z r)) r) ^ 2 ≤
                64 * (c.datum.value x 0 - c'.datum.value y 0) + 64 := by
  obtain ⟨ρ, hρ, h⟩ := P.exists_forall_isLineFlow_of_pos t n (show (0 : ℝ) < 64 by norm_num)
  refine ⟨ρ, hρ, ?_⟩
  intro s s' L _ hL c c' hr d hr' d' W hW Q hQ1 hQ hT p hp g g' v j hv hz hd
  obtain ⟨z, x, y, -, h⟩ :=
    h (fun τ => ⟨hL.norm_sub_le τ, hL.norm_deriv_le τ⟩) hW hQ1 hQ hT hp hv hz hd
  exact ⟨z, x, y, h⟩

end FurtherProofs.MonopoleKnot.DataPath
