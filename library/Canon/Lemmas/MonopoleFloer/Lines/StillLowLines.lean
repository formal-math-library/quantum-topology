/-
Equations near a moving one-form keep the monopoles of small values on still cylinders.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LowLines
import Canon.Lemmas.MonopoleFloer.Lines.NearPaths
import Canon.Lemmas.MonopoleFloer.Lines.RegionMaps
import Canon.Lemmas.MonopoleFloer.Lines.StillTrajectories

/-!
# Data of small values on still cylinders

In a torsion class the monopoles of values below those of the reducible zeros are the generators of
a regular datum. We consider the cylinder over one datum, with equations near those of an exact
one-form that moves for a bounded time. Its primitives bound the growth of the values along the
trajectories, so the solutions lead from such monopoles to such monopoles.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.HasTimes.keepsAllowed_of_subset`
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_keepsPairs`
-/

open Filter Manifold MonopoleFloer Set
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

/-- **Pairs of small values are kept on still cylinders** if the value does not rise too much along
the trajectories. -/
theorem HasTimes.keepsAllowed_of_subset {P : DataPath Y} {s : ℝ} {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {b : ℝ}
    {X X' : (P.datum s).LabelledDatum lab b} {a a' : ℝ}
    (hX : X.allowed ⊆ ((P.datum s).lowChange X.isTame a).allowed)
    (hX' : ((P.datum s).lowChange X'.isTame a').allowed ⊆ X'.allowed)
    {W : (P.still s).Continuation X.counted X'.counted} {r r' : ℝ} (hW : HasTimes W r r')
    {F : (P.still s).Family Unit} {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hF : IsEquationOf F () p)
    (hle : HasFlatConnection (P.datum s).isLocalFrameOn (P.datum s).field → ∀ {x y z},
      IsFlowOn (P.datum s).isLocalFrameOn (P.datum s).field p univ z → IsSmoothField x →
      IsSmoothField y → TendsToField (P.datum s).frame atBot z x →
      TendsToField (P.datum s).frame atTop z y →
        perturbedValue (P.datum s).isLocalFrameOn (P.datum s).field X'.perturbation y ≤
          perturbedValue (P.datum s).isLocalFrameOn (P.datum s).field X.perturbation x +
            (a' - a)) : F.KeepsAllowed W := by
  borelize Y
  have h1 : F.KeepsAllowed (((P.restPath s).toLine (.rest le_rfl)).change
      (((P.restPath s).datum 0).lowChange X.isTame a)
      (((P.restPath s).datum 0).lowChange X'.isTame a')).ends := by
    refine DataPath.keepsAllowed_lowChange (P := P.restPath s) (s := 0) (s' := 0)
      (L := .rest le_rfl) (fun t => rfl) X.isTame X'.isTame (Q := F) hF.metric_eq_one (p := p)
      (fun v _ => ?_) hle
    rw [hF.term_eq v, ← P.pathEquiv_datum
      (Q := (P.restPath s).comp (TimeLine.rest le_rfl).contDiff) rfl 0 s]
    rfl
  intro l v x hv hvx hx hax
  have h2 := (hW.isShift (hasTimes_stillEnds le_rfl)).isAsymptotic hvx
  have h3 := h1 l v (Sum.rec (fun _ => x (.inl ())) fun _ => x (.inr ())) hv ?_ ?_ ?_
  · rintro (⟨⟩ | ⟨⟩)
    exacts [hax (.inl ()) (by norm_num), hX' (h3 (.inr ()))]
  · refine ⟨h2.1, ?_⟩
    rintro (⟨⟩ | ⟨⟩)
    exacts [(h2.2 (.inl ())).imp fun _ => .imp fun _ h => ⟨h.1, h.2.1, h.2.2⟩,
      (h2.2 (.inr ())).imp fun _ => .imp fun _ h => ⟨h.1, h.2.1, h.2.2⟩]
  · rintro (⟨⟩ | ⟨⟩)
    exacts [hx (.inl ()), hx (.inr ())]
  · rintro (⟨⟩ | ⟨⟩) hk
    exacts [hX (hax (.inl ()) (by norm_num)), (zero_lt_one.not_gt hk).elim]

/-- **Near equations on still cylinders keep the pairs of small values**, if in torsion classes the
bound grows with the path of the one-forms. -/
theorem exists_forall_keepsPairs (P : DataPath Y) (hP : ∀ t, P.frame t = P.frame 0) :
    ∃ C₀ > 0, ∀ (s K : ℝ) (N : ℕ) {η : ℝ}, 0 < η → ∃ ρ > 0, ∀ {ξ : ℝ → Y → Fin 3 → ℝ} {S C : ℝ},
      IsSmoothFunctionFamily ξ → (∀ t ≤ -S, ξ t = ξ (-S)) → (∀ t ≥ S, ξ t = ξ S) → C₀ ≤ C →
      (∀ t y k, |exactForm (P.datum s).isLocalFrameOn (ξ t) y k| ≤ K) →
      ∀ {p}, (P.datum s).IsNearPath (fun t => exactForm (P.datum s).isLocalFrameOn (ξ t)) ρ N p →
      let u t := fieldNorm (P.datum s).frame 0 (timeDeriv 1 (fun t => (ξ t, 0)) t)
      ∀ {Λ : Type} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {b : ℝ}
        {X X' : (P.datum s).LabelledDatum lab b} {a a' : ℝ},
      X.allowed ⊆ ((P.datum s).lowChange X.isTame a).allowed →
      ((P.datum s).lowChange X'.isTame a').allowed ⊆ X'.allowed →
      (∀ᶠ t in atBot, p t = X.perturbation) → (∀ᶠ t in atTop, p t = X'.perturbation) →
      (HasFlatConnection (P.datum s).isLocalFrameOn (P.datum s).field →
        a + (∫ t, u t * (3 * u t + fieldNorm (P.datum s).frame 0
          (exactForm (P.datum s).isLocalFrameOn (ξ t), 0) + C)) + η ≤ a') →
      KeepsPairs X X' p := by
  borelize Y
  obtain ⟨C₀, hC₀, h0⟩ := exists_fieldInner_timeDeriv_le (he := (P.datum 0).isLocalFrameOn)
    (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero
  refine ⟨C₀, hC₀, fun s K N {η} hη => ?_⟩
  have he := (P.datum s).isLocalFrameOn
  have h := (datum_congr (P := P) rfl (hP s) fun {e} he u => ∀ l w : ℝ → Y → Fin 3 → ℝ,
    IsSmoothFunctionFamily l → (∀ t k y, frameCurl he (fun k y => l t y k) k y = w t y k) →
      ∀ t x, IsSmoothField x →
        let L := fieldNorm e 0 (timeDeriv 1 (fun t => (l t, 0)) t)
        fieldInner e x (timeDeriv 1 (fun t => (w t, 0)) t) ≤
          3 * L ^ 2 + L * (fieldNorm e 0 (w t, 0) + C₀) +
            fieldNorm e 0 (gradient he u (fun _ => (w t, 0)) x) ^ 2 / 16).mpr fun _ _ => h0
  obtain ⟨ρ, hρ, h'⟩ := exists_forall_perturbedValue_le (he := he) (P.datum s).contMDiff_field
    (P.datum s).field_ne_zero K N hη
  refine ⟨ρ, hρ, fun {ξ S C} hξ hS hS' hC hK {p} hp => ?_⟩
  intro u Λ A lab b X X' a a' hX hX' hpX hpX' ha W r r' hW F hF
  refine hW.keepsAllowed_of_subset hX hX' hF fun hf {x y z} hz hx hy hzx hzy => ?_
  let w (t : ℝ) : (P.datum s).Slice → Fin 3 → ℝ := exactForm he (ξ t)
  have hw : IsSmoothFunctionFamily w := SeibergWitten.LargeField.isSmoothFunctionFamily_frameCurl hξ
  have h1 {f : ℝ → Y → Fin 3 → ℝ} (hf : IsSmoothFunctionFamily f) :
      IsSmoothFamily fun t => ((f t, 0) : MonopoleFloer.Field Y) := ⟨hf, contMDiff_const⟩
  have hu1 : Continuous u := continuous_fieldNorm_family (he := he)
    (MonopoleFloer.isSmoothFamily_timeDeriv (h1 hξ) 1) 0
  have hw1 := continuous_fieldNorm_family (he := he) (h1 hw) 0
  have hu2 (t : ℝ) : 0 ≤ u t := Real.sqrt_nonneg _
  have hw2 (t : ℝ) : 0 ≤ fieldNorm (P.datum s).frame 0 (w t, 0) := Real.sqrt_nonneg _
  have h3 {a : ℝ} (ha : 0 ≤ a) (b c : ℝ) :
      3 * a ^ 2 + a * (b + C₀) + c ≤ a * (3 * a + b + C) + c := by
    nlinarith [mul_le_mul_of_nonneg_left hC ha]
  have h2 := h' hw
    (fun t => isTame_exactPerturbation (hξ.comp (contMDiff_const.prodMk contMDiff_id))) hK
    hp.fieldNorm_sub_le hp.exists_eq
    (M := fun t => u t * (3 * u t + fieldNorm (P.datum s).frame 0 (w t, 0) + C)) ?_
    (fun t => mul_nonneg (hu2 t) (by linarith [hu2 t, hw2 t]))
    (fun t x hx => (h ξ w hξ (fun _ _ _ => rfl) t x hx).trans (h3 (hu2 t) _ _))
    X.isTame X'.isTame hpX hpX' hz hx hy hzx hzy
  · have ha := ha hf
    change a + (∫ t, u t * (3 * u t + fieldNorm (P.datum s).frame 0 (w t, 0) + C)) + η ≤ a' at ha
    linarith
  · refine (hu1.mul (((continuous_const.mul hu1).add hw1).add continuous_const)
      ).integrable_of_hasCompactSupport (.intro (isCompact_Icc (a := -S) (b := S)) fun t ht => ?_)
    have h3 : ∀ᶠ r in 𝓝 t, ξ r = ξ t := by
      rcases lt_or_ge t (-S) with h3 | h3
      · filter_upwards [eventually_lt_nhds h3] with r hr
        rw [hS r hr.le, hS t h3.le]
      · have h4 : S < t := not_le.1 fun h4 => ht ⟨h3, h4⟩
        filter_upwards [eventually_gt_nhds h4] with r hr
        rw [hS' r hr.le, hS' t h4.le]
    have h4 : timeDeriv 1 (fun t => ((ξ t, 0) : MonopoleFloer.Field Y)) t = 0 := by
      refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
      · have h5 : (fun r => ξ r y) =ᶠ[𝓝 t] fun _ => ξ t y := h3.mono fun r hr => congrFun hr y
        simp [timeDeriv, h5.deriv_eq]
      · simp [timeDeriv]
    exact mul_eq_zero_of_left ((congrArg (fieldNorm (P.datum s).frame 0) h4).trans
      (fieldNorm_zero_right 0)) _

end FurtherProofs.MonopoleKnot.DataPath
