/-
At most one time escapes when less than two units of index are left.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.NoEscape
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SegmentIndex

/-!
# At most one escape below the index two

When moving trajectories have index at least one, paths with two autonomous ends and index less
than two, whose subsequences have limits of index at least zero, are slow far out except near one
sequence of times: two such sequences which separate would use two units of index.

## Main results

* `FarTopology.InstantonClosed.exists_subseq_slow_outside`.
-/

open Set Filter InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **At most one escape.**  Along a subsequence the velocity is uniformly small outside large
windows about `0` and about one sequence of times, which is `0` or goes to an infinity. -/
theorem exists_subseq_slow_outside [Finite (CriticalClass P π)] [Finite (CriticalClass P' π')]
    {f f' : Form M → ℝ} (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X →
      f (gaugeTransform e g X) = f X)
    (hinv' : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f' (gaugeTransform e' g X) = f' X)
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hone' : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P' π', ∀ w, IsFlowLine P' π' p q w →
      perturbedChernSimons P' π' q < perturbedChernSimons P' π' p →
        1 ≤ f' p - f' q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P' π' q))
    {R₀ N : ℝ} {A : ℕ → ℝ → Form M} {α β : ℕ → Form M}
    (hA : ∀ n, IsEndedSolution P π P' π' R₀ (α n) (β n) (A n))
    (hbefore : HasBubbleLimits P π A (fun n => (hA n).conn) fun _ => Iic (-R₀))
    (hafter : HasBubbleLimits P' π' A (fun n => (hA n).conn) fun _ => Ici R₀)
    (hα : ∀ n, IsConnection (α n)) (hβ : ∀ n, IsConnection (β n)) {a b : Form M}
    (ha : a ∈ criticalSet P π) (hb : b ∈ criticalSet P' π')
    (hαa : ∀ n, GaugeSpace.point (e := e) (α n) (hα n) = GaugeSpace.point a ha.1)
    (hβb : ∀ n, GaugeSpace.point (e := e') (β n) (hβ n) = GaugeSpace.point b hb.1)
    (hN : ∀ n, f a - f' b +
      8 * (perturbedChernSimons P π (α n) - perturbedChernSimons P' π' (β n)) ≤ N) (hN2 : N < 2)
    (hmid : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (χ : ℕ → ℕ) (p q : Form M) (w : ℝ → Form M)
      (hw : IsEndedSolution P π P' π' R₀ p q w) (R L : ℝ), StrictMono χ ∧ 0 ≤ L ∧
      p ∈ criticalSet P π ∧ q ∈ criticalSet P' π' ∧
      0 ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q) ∧
      IsOuterLimit P π P' π' (fun k => A (φ (χ k))) (fun _ => (hA _).conn) w hw.conn R L) :
    ∃ (φ : ℕ → ℕ) (c : ℕ → ℝ), StrictMono φ ∧
      ((∀ n, c n = 0) ∨ Tendsto c atTop atBot ∨ Tendsto c atTop atTop) ∧
      ∀ ε > 0, ∃ T : ℝ, ∀ᶠ n in atTop,
        (∀ t ≤ -T, T ≤ |t - c n| → ∀ i x, ‖vectorField P π (A (φ n) t) i x‖ ≤ ε) ∧
        ∀ t ≥ T, T ≤ |t - c n| → ∀ i x, ‖vectorField P' π' (A (φ n) t) i x‖ ≤ ε := by
  by_cases hall : ∀ ε > 0, ∃ T : ℝ, ∀ᶠ n in atTop,
      (∀ t ≤ -T, ∀ i x, ‖vectorField P π (A n t) i x‖ ≤ ε) ∧
      ∀ t ≥ T, ∀ i x, ‖vectorField P' π' (A n t) i x‖ ≤ ε
  · exact ⟨id, fun _ => 0, strictMono_id, Or.inl fun _ => rfl, fun ε hε => (hall ε hε).imp
      fun T hT => hT.mono fun n hn => ⟨fun t ht _ => hn.1 t ht, fun t ht _ => hn.2 t ht⟩⟩
  push Not at hall
  obtain ⟨ε₀, hε₀, hall⟩ := hall
  -- a first sequence of fast times
  obtain ⟨φ₀, hφ₀, hbad⟩ := extraction_forall_of_frequently fun k : ℕ => hall k
  have hbad₀ : ∀ k : ℕ, ∃ s : ℝ, (k : ℝ) ≤ |s| ∧
      ((s ≤ 0 ∧ ∃ i x, ε₀ < ‖vectorField P π (A (φ₀ k) s) i x‖) ∨
        (0 ≤ s ∧ ∃ i x, ε₀ < ‖vectorField P' π' (A (φ₀ k) s) i x‖)) := fun k => by
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    by_cases h : ∀ t ≤ -(k : ℝ), ∀ i x, ‖vectorField P π (A (φ₀ k) t) i x‖ ≤ ε₀
    · obtain ⟨t, ht, i, x, htx⟩ := hbad k h
      exact ⟨t, ht.trans (le_abs_self t), Or.inr ⟨hk0.trans ht, i, x, htx⟩⟩
    · push Not at h
      obtain ⟨t, ht, i, x, htx⟩ := h
      exact ⟨t, (le_neg.1 ht).trans (neg_le_abs t), Or.inl ⟨by linarith, i, x, htx⟩⟩
  choose s hs hs' using hbad₀
  obtain ⟨φ, c, hφ, hc, hc'⟩ : ∃ (φ : ℕ → ℕ) (c : ℕ → ℝ), StrictMono φ ∧
      (∀ k : ℕ, (k : ℝ) ≤ |c k|) ∧
      ((∀ k, c k ≤ 0 ∧ ∃ i x, ε₀ < ‖vectorField P π (A (φ k) (c k)) i x‖) ∨
        ∀ k, 0 ≤ c k ∧ ∃ i x, ε₀ < ‖vectorField P' π' (A (φ k) (c k)) i x‖) := by
    by_cases hl : ∃ᶠ k in atTop,
        s k ≤ 0 ∧ ∃ i x, ε₀ < ‖vectorField P π (A (φ₀ k) (s k)) i x‖
    · obtain ⟨η, hη, hηs⟩ := extraction_of_frequently_atTop hl
      exact ⟨φ₀ ∘ η, s ∘ η, hφ₀.comp hη, fun k => le_trans (by exact_mod_cast hη.id_le k) (hs _),
        Or.inl hηs⟩
    · obtain ⟨η, hη, hηs⟩ := extraction_of_frequently_atTop
        ((not_frequently.1 hl).mono fun k hk => (hs' k).resolve_left hk).frequently
      exact ⟨φ₀ ∘ η, s ∘ η, hφ₀.comp hη, fun k => le_trans (by exact_mod_cast hη.id_le k) (hs _),
        Or.inr hηs⟩
  have hctop : Tendsto (fun k => |c k|) atTop atTop :=
    tendsto_atTop_mono hc tendsto_natCast_atTop_atTop
  refine ⟨φ, c, hφ, Or.inr ?_, fun ε hε => ?_⟩
  · rcases hc' with hc' | hc'
    · refine Or.inl (tendsto_neg_atTop_iff.1 (hctop.congr fun k => ?_))
      exact abs_of_nonpos (hc' k).1
    · exact Or.inr (hctop.congr fun k => abs_of_nonneg (hc' k).1)
  -- a second one would use a second unit of index
  by_contra! hne
  obtain ⟨χ₀, hχ₀, hbad'⟩ := extraction_forall_of_frequently fun k : ℕ => hne k
  have hbad₁ : ∀ k : ℕ, ∃ r : ℝ, (k : ℝ) ≤ |r| ∧ (k : ℝ) ≤ |r - c (χ₀ k)| ∧
      ((r ≤ 0 ∧ ∃ i x, ε < ‖vectorField P π (A (φ (χ₀ k)) r) i x‖) ∨
        (0 ≤ r ∧ ∃ i x, ε < ‖vectorField P' π' (A (φ (χ₀ k)) r) i x‖)) := fun k => by
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    by_cases h : ∀ t ≤ -(k : ℝ), (k : ℝ) ≤ |t - c (χ₀ k)| →
        ∀ i x, ‖vectorField P π (A (φ (χ₀ k)) t) i x‖ ≤ ε
    · obtain ⟨t, ht, htc, i, x, htx⟩ := hbad' k h
      exact ⟨t, ht.trans (le_abs_self t), htc, Or.inr ⟨hk0.trans ht, i, x, htx⟩⟩
    · push Not at h
      obtain ⟨t, ht, htc, i, x, htx⟩ := h
      exact ⟨t, (le_neg.1 ht).trans (neg_le_abs t), htc, Or.inl ⟨by linarith, i, x, htx⟩⟩
  choose r hr hrc hr' using hbad₁
  obtain ⟨χ, p, q, w, hw, R, L, hχ, hL, hp, hq, hpq, hl⟩ := hmid (φ ∘ χ₀) (hφ.comp hχ₀)
  set ψ := fun k => φ (χ₀ (χ k)) with hψdef
  have hψ : StrictMono ψ := hφ.comp (hχ₀.comp hχ)
  have hG : Tendsto (fun k => min |c (χ₀ (χ k))| |r (χ k)|) atTop atTop :=
    tendsto_atTop_mono (fun k => le_min
      (le_trans (by exact_mod_cast (hχ₀.comp hχ).id_le k) (hc _))
      (le_trans (by exact_mod_cast hχ.id_le k) (hr _))) tendsto_natCast_atTop_atTop
  obtain ⟨θ, cl, u, d, x, y, hθ, hin, h1, h2, h3, h4, hx, hy, hmargin, hsum⟩ :=
    exists_continuation_segments (A := fun k => A (ψ k)) (fun k => hA _) (fun k => hα _)
      (fun k => hβ _) ha.1 hb.1 (fun k => hαa _) (fun k => hβb _) hp.1 hq.1 hw hl
      (E := (N + f' b - f a) / 8) (fun k => by linarith [hN (ψ k)]) hG
      (fun k => max |c (χ₀ (χ k))| |r (χ k)|)
  have hψθ := hψ.comp hθ
  have hsegl := isSegmentSeq_of_solution (P := P) (π := π) (A := fun k => A (ψ (θ k)))
    (fun k => (hA _).smooth) (fun k => (hA _).conn) (fun k => (hin k).1) fun k t ht =>
      (hA _).flow_left t (by linarith [ht.2, (hin k).2.1])
  have hsegr := isSegmentSeq_of_solution (P := P') (π := π') (A := fun k => A (ψ (θ k)))
    (fun k => (hA _).smooth) (fun k => (hA _).conn) (fun k => (hin k).2.2) fun k t ht =>
      (hA _).flow_right t (by linarith [ht.1, (hin k).2.1])
  have hliml : HasBubbleLimits P π (fun k => A (ψ (θ k))) (fun k => (hA _).conn)
      fun k => Icc (cl k) (-u k) :=
    hbefore.comp hψθ fun k t ht => show t ≤ -R₀ by linarith [ht.2, (hin k).2.1]
  have hlimr : HasBubbleLimits P' π' (fun k => A (ψ (θ k))) (fun k => (hA _).conn)
      fun k => Icc (u k) (d k) :=
    hafter.comp hψθ fun k t ht => show R₀ ≤ t by linarith [ht.1, (hin k).2.1]
  -- each fast time is deep in its segment
  have hdeep : ∀ τ : ℕ → ℝ,
      (∀ k, min |c (χ₀ (χ k))| |r (χ k)| ≤ |τ k| ∧ |τ k| ≤ max |c (χ₀ (χ k))| |r (χ k)|) →
      ∀ η : ℕ → ℕ, StrictMono η → ((∀ k, τ (θ (η k)) ≤ 0) →
          Tendsto (fun k => τ (θ (η k)) - cl (η k)) atTop atTop ∧
            Tendsto (fun k => -u (η k) - τ (θ (η k))) atTop atTop) ∧
        ((∀ k, 0 ≤ τ (θ (η k))) → Tendsto (fun k => τ (θ (η k)) - u (η k)) atTop atTop ∧
            Tendsto (fun k => d (η k) - τ (θ (η k))) atTop atTop) := by
    refine fun τ hτ η hη => ⟨fun hsgn => ?_, fun hsgn => ?_⟩ <;> constructor <;>
      refine tendsto_atTop.2 fun R' =>
        (hη.tendsto_atTop.eventually (hmargin R')).mono fun k hk => ?_
    all_goals
      have h5 := hτ (θ (η k))
      first
      | rw [abs_of_nonpos (hsgn k)] at h5
      | rw [abs_of_nonneg (hsgn k)] at h5
      linarith [hk.1, hk.2.1, hk.2.2, h5.1, h5.2]
  have hdc := hdeep (fun k => c (χ₀ (χ k))) fun k => ⟨min_le_left _ _, le_max_left _ _⟩
  have hdr := hdeep (fun k => r (χ k)) fun k => ⟨min_le_right _ _, le_max_right _ _⟩
  have hsep : Tendsto (fun k => |r (χ (θ k)) - c (χ₀ (χ (θ k)))|) atTop atTop :=
    tendsto_atTop_mono (fun k => le_trans (by exact_mod_cast (hχ.comp hθ).id_le k) (hrc _))
      tendsto_natCast_atTop_atTop
  have hpos := fun p hp q hq w hw hlt => zero_le_one.trans (hone p hp q hq w hw hlt)
  have hpos' := fun p hp q hq w hw hlt => zero_le_one.trans (hone' p hp q hq w hw hlt)
  have hl0 := nonneg_of_isSettled hinv hpos hsegl hliml ha hp h1 h2 hx
  have hr0 := nonneg_of_isSettled hinv' hpos' hsegr hlimr hq hb h3 h4 hy
  set ε₁ := min ε₀ ε
  have hε₁ : 0 < ε₁ := lt_min hε₀ hε
  have hlt₀ : ∀ {v : ℝ}, ε₀ < v → ε₁ < v := fun h => (min_le_left _ _).trans_lt h
  have hlt : ∀ {v : ℝ}, ε < v → ε₁ < v := fun h => (min_le_right _ _).trans_lt h
  -- the index of a segment with one or two fast times
  have honeL : ∀ η : ℕ → ℕ, StrictMono η → ∀ τ : ℕ → ℝ,
      Tendsto (fun k => τ k - cl (η k)) atTop atTop →
      Tendsto (fun k => -u (η k) - τ k) atTop atTop →
      (∀ k, ∃ i z, ε₁ < ‖vectorField P π (A (ψ (θ (η k))) (τ k)) i z‖) →
      1 ≤ f a - f p + 8 * x := fun η hη τ ht ht' hbad =>
    one_le_of_velocity hinv hone
      (hsegl.comp η (fun _ => le_rfl) (fun k => hsegl.le (η k)) fun _ => le_rfl)
      (hliml.comp hη fun _ => subset_rfl) (hx.comp hη.tendsto_atTop) (hp := ha) (hq := hp)
      (h1.comp hη) (h2.comp hη) ht ht' hε₁ hbad
  have honeR : ∀ η : ℕ → ℕ, StrictMono η → ∀ τ : ℕ → ℝ,
      Tendsto (fun k => τ k - u (η k)) atTop atTop →
      Tendsto (fun k => d (η k) - τ k) atTop atTop →
      (∀ k, ∃ i z, ε₁ < ‖vectorField P' π' (A (ψ (θ (η k))) (τ k)) i z‖) →
      1 ≤ f' q - f' b + 8 * y := fun η hη τ ht ht' hbad =>
    one_le_of_velocity hinv' hone'
      (hsegr.comp η (fun _ => le_rfl) (fun k => hsegr.le (η k)) fun _ => le_rfl)
      (hlimr.comp hη fun _ => subset_rfl) (hy.comp hη.tendsto_atTop) (hp := hq) (hq := hb)
      (h3.comp hη) (h4.comp hη) ht ht' hε₁ hbad
  -- the order of two fast times in one segment
  have horder : ∀ η : ℕ → ℕ, StrictMono η → ∃ ι : ℕ → ℕ, StrictMono ι ∧
      (Tendsto (fun k => r (χ (θ (η (ι k)))) - c (χ₀ (χ (θ (η (ι k)))))) atTop atTop ∨
        Tendsto (fun k => c (χ₀ (χ (θ (η (ι k))))) - r (χ (θ (η (ι k))))) atTop atTop) := by
    intro η hη
    by_cases h : ∃ᶠ k in atTop, c (χ₀ (χ (θ (η k)))) ≤ r (χ (θ (η k)))
    · obtain ⟨ι, hι, hι'⟩ := extraction_of_frequently_atTop h
      exact ⟨ι, hι, Or.inl ((hsep.comp (hη.comp hι).tendsto_atTop).congr fun k =>
        abs_of_nonneg (sub_nonneg.2 (hι' k)))⟩
    · obtain ⟨ι, hι, hι'⟩ := extraction_of_frequently_atTop (not_frequently.1 h).frequently
      exact ⟨ι, hι, Or.inr ((hsep.comp (hη.comp hι).tendsto_atTop).congr fun k => by
        rw [Function.comp_apply, Function.comp_apply, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 (not_le.1 (hι' k)).le)])⟩
  have hrside : ∃ η : ℕ → ℕ, StrictMono η ∧
      ((∀ k, r (χ (θ (η k))) ≤ 0 ∧
          ∃ i z, ε₁ < ‖vectorField P π (A (ψ (θ (η k))) (r (χ (θ (η k))))) i z‖) ∨
        ∀ k, 0 ≤ r (χ (θ (η k))) ∧
          ∃ i z, ε₁ < ‖vectorField P' π' (A (ψ (θ (η k))) (r (χ (θ (η k))))) i z‖) := by
    by_cases h : ∃ᶠ k in atTop, r (χ (θ k)) ≤ 0 ∧
        ∃ i z, ε < ‖vectorField P π (A (ψ (θ k)) (r (χ (θ k)))) i z‖
    · obtain ⟨η, hη, hη'⟩ := extraction_of_frequently_atTop h
      exact ⟨η, hη, Or.inl fun k => (hη' k).imp_right fun ⟨i, z, h⟩ => ⟨i, z, hlt h⟩⟩
    · obtain ⟨η, hη, hη'⟩ := extraction_of_frequently_atTop
        ((not_frequently.1 h).mono fun k hk => (hr' (χ (θ k))).resolve_left hk).frequently
      exact ⟨η, hη, Or.inr fun k => (hη' k).imp_right fun ⟨i, z, h⟩ => ⟨i, z, hlt h⟩⟩
  obtain ⟨η, hη, hside⟩ := hrside
  rcases hc' with hc' | hc' <;> rcases hside with hside | hside
  · obtain ⟨ι, hι, ho⟩ := horder η hη
    have hκ := hη.comp hι
    obtain ⟨t1, t2⟩ := (hdc (η ∘ ι) hκ).1 fun k => (hc' _).1
    obtain ⟨t3, t4⟩ := (hdr (η ∘ ι) hκ).1 fun k => (hside (ι k)).1
    have b1 := fun k => (hc' (χ₀ (χ (θ (η (ι k)))))).2.imp fun i => Exists.imp fun z => hlt₀
    have b2 := fun k => (hside (ι k)).2
    have hs₁ := hsegl.comp (η ∘ ι) (fun _ => le_rfl) (fun k => hsegl.le _) fun _ => le_rfl
    have hl₁ := hliml.comp hκ fun _ => subset_rfl
    rcases ho with ho | ho
    · linarith [two_le_of_velocity hinv hone hs₁ hl₁ (hx.comp hκ.tendsto_atTop) (hp := ha)
        (hq := hp) (h1.comp hκ) (h2.comp hκ) t1 t4 ho hε₁ b1 b2]
    · linarith [two_le_of_velocity hinv hone hs₁ hl₁ (hx.comp hκ.tendsto_atTop) (hp := ha)
        (hq := hp) (h1.comp hκ) (h2.comp hκ) t3 t2 ho hε₁ b2 b1]
  · obtain ⟨t1, t2⟩ := (hdc η hη).1 fun k => (hc' _).1
    obtain ⟨t3, t4⟩ := (hdr η hη).2 fun k => (hside k).1
    linarith [honeL η hη _ t1 t2 fun k => (hc' _).2.imp fun i => Exists.imp fun z => hlt₀,
      honeR η hη _ t3 t4 fun k => (hside k).2]
  · obtain ⟨t1, t2⟩ := (hdc η hη).2 fun k => (hc' _).1
    obtain ⟨t3, t4⟩ := (hdr η hη).1 fun k => (hside k).1
    linarith [honeR η hη _ t1 t2 fun k => (hc' _).2.imp fun i => Exists.imp fun z => hlt₀,
      honeL η hη _ t3 t4 fun k => (hside k).2]
  · obtain ⟨ι, hι, ho⟩ := horder η hη
    have hκ := hη.comp hι
    obtain ⟨t1, t2⟩ := (hdc (η ∘ ι) hκ).2 fun k => (hc' _).1
    obtain ⟨t3, t4⟩ := (hdr (η ∘ ι) hκ).2 fun k => (hside (ι k)).1
    have b1 := fun k => (hc' (χ₀ (χ (θ (η (ι k)))))).2.imp fun i => Exists.imp fun z => hlt₀
    have b2 := fun k => (hside (ι k)).2
    have hs₁ := hsegr.comp (η ∘ ι) (fun _ => le_rfl) (fun k => hsegr.le _) fun _ => le_rfl
    have hl₁ := hlimr.comp hκ fun _ => subset_rfl
    rcases ho with ho | ho
    · linarith [two_le_of_velocity hinv' hone' hs₁ hl₁ (hy.comp hκ.tendsto_atTop) (hp := hq)
        (hq := hb) (h3.comp hκ) (h4.comp hκ) t1 t4 ho hε₁ b1 b2]
    · linarith [two_le_of_velocity hinv' hone' hs₁ hl₁ (hy.comp hκ.tendsto_atTop) (hp := hq)
        (hq := hb) (h3.comp hκ) (h4.comp hκ) t3 t2 ho hε₁ b2 b1]

end FarTopology.InstantonClosed

end
