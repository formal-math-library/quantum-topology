/-
The labels of limits of trajectories of monopole Floer theory.
-/
import Canon.Lemmas.MonopoleFloer.Lines.PersistingLabels

/-!
# Labels of limits of trajectories

Trajectories for perturbations which converge have limits, but energy may be left at their ends.  If
the labels do not rise along the trajectories for the limit of the perturbations, the labels of the
limit lie between those of the trajectories.

## Main results

* `FurtherProofs.MonopoleKnot.KeepsLabels.exists_eventually_atBot`: early labels.
* `FurtherProofs.MonopoleKnot.KeepsLabels.eventually_le_of_atTop`: late labels.
* `FurtherProofs.MonopoleKnot.KeepsLabels.exists_frequently_mem_const`: the labels of long
  trajectories for perturbations which do not move.
-/

open Filter MeasureTheory MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {q₀ : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hq : IsTameFamily he u ⊤ fun n _ => q n) (hq₀ : IsTame he u q₀)
  (hlim : ∀ x, IsSmoothField x → Tendsto (fun n => fieldNorm e 0 (q n x - q₀ x)) atTop (𝓝 0))
  {Λ : Type*} [Preorder Λ] {lab : Λ → Set (MonopoleFloer.Field Y)} (hlab : IsLabelling he u lab)
  {N : ℕ} {E : ℝ} (h : KeepsLabels he u lab (fun _ : Unit => q₀) (fun _ => 1) N 0 E)
  {z : ℕ → ℝ → MonopoleFloer.Field Y} {v : ℝ → MonopoleFloer.Field Y} {T : ℝ}
  (hv : IsSmoothFamily v) (hzv : TendsToPath e univ z v) {l : ℕ → Λ}

omit [CompactSpace Y] [T2Space Y] in
/-- One perturbation that does not move is a blend. -/
theorem isBlend_const (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsBlend e (fun _ : Unit => q) (fun _ => 1) N ρ fun _ => q :=
  isBlend_apply (q₀ := fun _ : Unit => q) le_rfl (fun _ => zero_le_one) hρ ()

include hu hu0 hq hq₀ hlim hlab h in
/-- The labels of long trajectories for perturbations which do not move. -/
theorem KeepsLabels.exists_frequently_mem_const {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop)
    {a b c : ℕ → ℝ}
    (hz : ∀ n, IsFlowOn he u (fun _ => q (ψ n)) (Icc (a n) (b n)) (z (ψ n)))
    (hE : ∀ n, ∫ t in a n..b n, fieldNorm e 0 (timeDeriv 1 (z (ψ n)) t) ^ 2 ≤ E)
    (hac : Tendsto (fun n => c n - a n) atTop atTop) (hcb : ∀ n, c n ≤ b n)
    (hl : ∀ n, ∀ t ∈ Icc (a n) (c n), z (ψ n) t ∈ lab (l n)) :
    ∃ C, ∀ K ≥ C, ∃ᶠ n in atTop, ∃ m ≤ l n, z (ψ n) (b n - K) ∈ lab m :=
  h.exists_frequently_mem hu hu0 (q := fun n _ => q (ψ n)) (fun _ => hq.comp hψ) (fun _ => hq₀)
    (fun _ x hx => (hlim x hx).comp hψ) (ρ := fun n : ℕ => 1 / ((n : ℝ) + 1))
    (fun _ => Nat.one_div_pos_of_nat) tendsto_one_div_add_atTop_nhds_zero_nat hlab
    (fun n => isBlend_const (q (ψ n)) Nat.one_div_pos_of_nat.le) hz hE hac hcb hl

include hu hu0 hq hq₀ hlim hlab h hv hzv

/-- **Early labels of limits.** -/
theorem KeepsLabels.exists_eventually_atBot (hz : ∀ n, IsFlowOn he u (fun _ => q n) (Iic T) (z n))
    (hE : ∀ n a b, a ≤ b → b ≤ T → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E)
    (hl : ∀ n, ∀ᶠ t in atBot, z n t ∈ lab (l n)) :
    ∃ m, (∀ᶠ t in atBot, v t ∈ lab m) ∧ ∀ᶠ n in atTop, m ≤ l n := by
  have hvz := hq.isFlowOn_of_tendsToPath he hu hu0 tendsto_id (p₀ := fun _ => q₀)
    (fun w hw => (isTameFamily_const he hu hu0 (m := 0) hq₀).smooth 0 w hw) (fun _ => hlim)
    ordConnected_Iic ⟨T, self_mem_Iic, T - 1, by simp, (sub_one_lt T).ne'⟩ (fun n => (hz n).1) hv
    (hzv.mono (subset_univ _)) fun t ht => .of_forall fun n => (hz n).2 t ht
  have hvE (a b : ℝ) (hab : a ≤ b) (hb : b ≤ T) :
      ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 v t) ^ 2 ≤ E := by
    refine (intervalIntegral.integral_mono_interval (sub_one_lt a).le hab le_rfl
      (ae_of_all _ fun _ => sq_nonneg _) (((continuous_fieldNorm_family he
        (MonopoleFloer.isSmoothFamily_timeDeriv hv 1) 0).pow 2).intervalIntegrable _ _)).trans ?_
    exact le_of_tendsto' (hzv.tendsto_energy he (fun n => (hz n).1) hv (mem_univ (a - 1))
      (mem_univ b) (by linarith)) fun n => hE n _ _ (by linarith) hb
  have key (φ : ℕ → ℕ) (hφ : StrictMono φ) :
      ∃ m, (∀ᶠ t in atBot, v t ∈ lab m) ∧ ∃ᶠ n in atTop, m ≤ l (φ n) := by
    have hφz := hzv.comp hφ.tendsto_atTop
    choose S hS using fun n => eventually_atBot.1 (hl (φ n))
    obtain ⟨C, hC⟩ := h.exists_frequently_mem_const hu hu0 hq hq₀ hlim hlab
      (l := fun n => l (φ n)) hφ.tendsto_atTop (a := fun n => min (S n) T - n) (b := fun _ => T)
      (c := fun n => min (S n) T) (fun n => (hz _).mono fun t ht => ht.2)
      (fun n => hE _ _ _ ((sub_le_self _ n.cast_nonneg).trans (min_le_right _ _)) le_rfl)
      (by simpa using tendsto_natCast_atTop_atTop (R := ℝ)) (fun n => min_le_right _ _)
      fun n t ht => hS n t (ht.2.trans (min_le_left _ _))
    have h1 (t : ℝ) (ht : t ≤ T - C) : ∃ᶠ n in atTop, ∃ m ≤ l (φ n), z (φ n) t ∈ lab m := by
      simpa using hC (T - t) (by linarith)
    obtain ⟨m, hm⟩ := h.exists_eventually_mem hu hu0 (fun _ => hq₀) hlab (isBlend_const q₀ le_rfl)
      hvz hvE ((eventually_le_atBot (T - C)).mono fun t ht k r hr => by
        obtain ⟨n, ⟨m, -, hn⟩, hn'⟩ := ((h1 t ht).and_eventually (hφz.eventually_fieldNorm_le he
          (fun n => (hz _).1) hv (mem_univ (t - 1)) (mem_univ (t + 1)) (by linarith) k
            (half_pos hr))).exists
        exact ⟨m, z (φ n) t, hn, isSmoothField_slice (hz _).1 t,
          (hn' t ⟨by linarith, by linarith⟩).trans_lt (half_lt_self hr)⟩)
    obtain ⟨t, ht, ht'⟩ := (hm.and (eventually_le_atBot (T - C))).exists
    refine ⟨m, hm, ((h1 t ht').and_eventually (hlab.eventually_forall_mem hφz (fun n => (hz _).1) hv
      (a := t) (b := t) fun s hs => le_antisymm hs.2 hs.1 ▸ ht)).mono ?_⟩
    rintro n ⟨⟨m', hm', h2⟩, h3⟩
    exact hlab.eq_of_mem (h3 t ⟨le_rfl, le_rfl⟩) h2 ▸ hm'
  obtain ⟨m, hm, -⟩ := key id strictMono_id
  refine ⟨m, hm, ?_⟩
  by_contra hcon
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  obtain ⟨m', hm', h2⟩ := key φ hφ
  obtain ⟨t, ht, ht'⟩ := (hm.and hm').exists
  obtain ⟨n, hn⟩ := h2.exists
  exact h1 n (hlab.eq_of_mem ht ht' ▸ hn)

/-- **Late labels of limits.** -/
theorem KeepsLabels.eventually_le_of_atTop (hz : ∀ n, IsFlowOn he u (fun _ => q n) (Ici T) (z n))
    (hE : ∀ n a b, a ≤ b → T ≤ a → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E)
    (hl : ∀ n, ∀ᶠ t in atTop, z n t ∈ lab (l n)) {m : Λ} (hm : ∀ᶠ t in atTop, v t ∈ lab m) :
    ∀ᶠ n in atTop, l n ≤ m := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hm.and (eventually_ge_atTop T))
  have hTR := (hR R le_rfl).2
  by_contra hcon
  have h1 (i : ℕ) := ((not_eventually.1 hcon).and_eventually ((hlab.eventually_forall_mem hzv
    (fun n => (hz n).1) hv (a := R) (b := R + i) fun t ht => (hR t ht.1).1).and
      (eventually_ge_atTop i))).exists
  choose ψ hψm hψz hψ using h1
  choose S hS using fun n => eventually_atTop.1 (hl n)
  obtain ⟨C, hC⟩ := h.exists_frequently_mem_const hu hu0 hq hq₀ hlim hlab (l := fun _ => m)
    (tendsto_atTop_mono hψ tendsto_id) (a := fun _ => R) (b := fun i => max (R + i) (S (ψ i) + i))
    (c := fun i => R + i) (fun i => (hz _).mono fun t ht => hTR.trans ht.1)
    (fun i => hE _ _ _ (le_max_of_le_left (by simp)) hTR)
    (by simpa using tendsto_natCast_atTop_atTop (R := ℝ)) (fun i => le_max_left _ _) hψz
  obtain ⟨i, ⟨m', hm', h1⟩, h2⟩ := ((hC C le_rfl).and_eventually
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop C)).exists
  refine hψm i (hlab.eq_of_mem h1 (hS _ _ ?_) ▸ hm')
  linarith [le_max_right (R + i) (S (ψ i) + i)]

end FurtherProofs.MonopoleKnot
