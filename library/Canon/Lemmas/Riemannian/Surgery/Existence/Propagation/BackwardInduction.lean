/-
Backward induction along blow-up sequences.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Backward
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.BackwardBound
import Canon.Lemmas.Riemannian.Surgery.Existence.Trajectory

/-!
# Backward induction

Rescaled histories with base points have a subsequence along which, at every time `T` back and at
every bounded distance, the curvature along the trajectories is bounded by one number `B(T)` times
the scale, provided that a subsequence of every subsequence is so bounded at the last time, that a
bound at one time extends backwards by a time that depends on the bound alone, and that the
histories that are so bounded before `T` have limit flows on `(-T, 0]`. The limit has curvature
bounded uniformly in time, so the induction does not stop: a subsequence that can nearly not be
refined to last longer still lasts for ever.

* `Riemannian.Surgery.exists_subseq_forall_of_step`: continuation along subsequences.
* `Riemannian.Surgery.IsBoundedBack`: the induction hypothesis.
* `Riemannian.Surgery.exists_subseq_isBoundedBack`: the induction.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open KappaSolutions (HasNonnegSectionalCurvature)

universe u

/-- **Continuation along subsequences.** -/
theorem exists_subseq_forall_of_step {P : (ℕ → ℕ) → ℝ → Prop}
    (hmono : ∀ (φ : ℕ → ℕ) {a b : ℝ}, a ≤ b → P φ b → P φ a)
    (hsub : ∀ φ ψ σ : ℕ → ℕ, Tendsto σ atTop atTop → (∀ᶠ k in atTop, ψ k = φ (σ k)) →
      ∀ T, P φ T → P ψ T)
    (hbase : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ σ : ℕ → ℕ, StrictMono σ ∧ P (φ ∘ σ) 0)
    (hstep : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ T, 0 ≤ T → P φ 0 → (∀ T' < T, P φ T') →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ T' > T, P (φ ∘ σ) T') :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ T, P φ T := by
  -- one refinement: a subsequence on which the condition goes almost as far as possible
  have hnext : ∀ (j : ℕ) (φ : ℕ → ℕ), StrictMono φ → ∃ σ t, StrictMono σ ∧ 0 ≤ t ∧ P (φ ∘ σ) t ∧
      ((j : ℝ) ≤ t ∨ ∀ σ' : ℕ → ℕ, StrictMono σ' → ∀ T, P (φ ∘ σ') T → T ≤ t + 1 / (j + 1)) := by
    intro j φ hφ
    obtain ⟨σ₀, hσ₀, h0⟩ := hbase φ hφ
    by_cases hfar : ∃ σ, StrictMono σ ∧ P (φ ∘ σ) j
    · obtain ⟨σ, hσ, h⟩ := hfar
      exact ⟨σ, j, hσ, j.cast_nonneg, h, Or.inl le_rfl⟩
    · set S := {T | ∃ σ, StrictMono σ ∧ P (φ ∘ σ) T}
      have hS : BddAbove S := ⟨j, fun T ⟨σ, hσ, h⟩ => le_of_not_ge fun hle =>
        hfar ⟨σ, hσ, hmono _ hle h⟩⟩
      have h0S : (0 : ℝ) ∈ S := ⟨σ₀, hσ₀, h0⟩
      obtain ⟨t, ⟨σ, hσ, h⟩, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩
        (sub_lt_self (sSup S) (show (0 : ℝ) < 1 / (j + 1) by positivity))
      rcases le_total 0 t with ht | ht
      · exact ⟨σ, t, hσ, ht, h, Or.inr fun σ' hσ' T hT =>
          (le_csSup hS ⟨σ', hσ', hT⟩).trans (by linarith)⟩
      · exact ⟨σ₀, 0, hσ₀, le_rfl, h0, Or.inr fun σ' hσ' T hT =>
          (le_csSup hS ⟨σ', hσ', hT⟩).trans (by linarith)⟩
  choose! σ t hσ ht0 hP hbest using hnext
  let Θ : ℕ → ℕ → ℕ := fun j => Nat.rec id (fun i φ => φ ∘ σ i φ) j
  have hΘ : ∀ j, StrictMono (Θ j) := fun j => by
    induction j with
    | zero => exact strictMono_id
    | succ j ih => exact ih.comp (hσ j _ ih)
  have hrefine : ∀ m j, m ≤ j → ∀ i, ∃ i', i ≤ i' ∧ Θ j i = Θ m i' := by
    intro m j hmj
    induction j, hmj using Nat.le_induction with
    | base => exact fun i => ⟨i, le_rfl, rfl⟩
    | succ j _ ih =>
      intro i
      obtain ⟨i', hi', he⟩ := ih (σ j (Θ j) i)
      exact ⟨i', ((hσ j _ (hΘ j)).id_le i).trans hi', he⟩
  set d : ℕ → ℕ := fun j => Θ j j
  have hd : StrictMono d := strictMono_nat_of_lt_succ fun j => by
    show Θ j j < Θ j (σ j (Θ j) (j + 1))
    exact hΘ j (j.lt_succ_self.trans_le ((hσ j _ (hΘ j)).id_le _))
  choose! τ hτle hτ using hrefine
  have hPd : ∀ j, P d (t j (Θ j)) := fun j => by
    refine hsub _ d (fun k => τ (j + 1) k k) ?_ ?_ _ (hP j _ (hΘ j))
    · exact tendsto_atTop_mono' atTop ((eventually_ge_atTop (j + 1)).mono fun k hk =>
        hτle _ _ hk k) tendsto_id
    · exact (eventually_ge_atTop (j + 1)).mono fun k hk => hτ _ _ hk k
  refine ⟨d, hd, fun T => by_contra fun hT => ?_⟩
  set U := {T | P d T}
  have hU : BddAbove U := ⟨T, fun T' hT' => le_of_not_ge fun h => hT (hmono d h hT')⟩
  have htle : ∀ j, t j (Θ j) ≤ sSup U := fun j => le_csSup hU (hPd j)
  have h0 : 0 ≤ sSup U := (ht0 0 _ (hΘ 0)).trans (htle 0)
  obtain ⟨ρ, hρ, T', hT', hP'⟩ := hstep d hd _ h0 (hmono d (ht0 0 _ (hΘ 0)) (hPd 0))
    fun T' hT' => by
      obtain ⟨u, hu, hlt⟩ := exists_lt_of_lt_csSup ⟨_, hPd 0⟩ hT'
      exact hmono d hlt.le hu
  obtain ⟨j, hj⟩ := exists_nat_gt (max (sSup U) (1 / (T' - sSup U)))
  have hj1 : 1 / ((j : ℝ) + 1) < T' - sSup U := by
    have hpos : 0 < T' - sSup U := sub_pos.2 hT'
    have := (le_max_right (sSup U) _).trans_lt hj
    rw [div_lt_iff₀ hpos] at this
    rw [div_lt_iff₀ (by positivity)]
    linarith
  rcases hbest j _ (hΘ j) with hbig | hbest'
  · linarith [htle j, (le_max_left _ (1 / (T' - sSup U))).trans_lt hj]
  · have hk : ∀ k, j ≤ ρ (k + j) := fun k => (Nat.le_add_left _ _).trans (hρ.id_le _)
    have hmono' : StrictMono fun k => τ j (ρ (k + j)) (ρ (k + j)) := fun a b hab => by
      refine (hΘ j).lt_iff_lt.1 ?_
      rw [← hτ j _ (hk a) _, ← hτ j _ (hk b) _]
      exact hd (hρ (Nat.add_lt_add_right hab j))
    have := hbest' _ hmono' T' (hsub (d ∘ ρ) _ (fun k => k + j) (tendsto_add_atTop_nat j)
      (Eventually.of_forall fun k => (hτ j _ (hk k) _).symm) T' hP')
    linarith [htle j]

section Induction

variable {S : ℕ → Stage.{u}} (H : ∀ k, History (S k)) (x : ∀ k, (S k).space.carrier) (Q : ℕ → ℝ)

/-- Along the subsequence `φ` the curvature over the time `T / Q` back is at most one multiple of
`Q` at every bounded distance on the scale `Q` from the base points. -/
def IsBoundedBack (φ : ℕ → ℕ) (T : ℝ) : Prop :=
  ∃ B : ℝ, ∀ A : ℝ, ∀ᶠ k in atTop,
    ∀ w ∈ Riemannian.ball ((S (φ k)).metric (S (φ k)).finish) (x (φ k)) (A / √(Q (φ k))),
      (H (φ k)).ScalLEBack ((S (φ k)).finish - T / Q (φ k)) (fun _ => B * Q (φ k)) w

variable {H x Q}

/-- A bound back to a time holds back to every later time. -/
theorem IsBoundedBack.mono (hQ : ∀ k, 0 < Q k) {φ : ℕ → ℕ} {T T' : ℝ} (hT : T ≤ T')
    (h : IsBoundedBack H x Q φ T') : IsBoundedBack H x Q φ T :=
  h.imp fun _ hB A => (hB A).mono fun k hk w hw => (hk w hw).mono_time
    (sub_le_sub_left ((div_le_div_iff_of_pos_right (hQ (φ k))).2 hT) _)

/-- A bound along a sequence passes to its subsequences. -/
theorem IsBoundedBack.comp {φ ψ σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (he : ∀ᶠ k in atTop, ψ k = φ (σ k)) {T : ℝ} (h : IsBoundedBack H x Q φ T) :
    IsBoundedBack H x Q ψ T := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun A => ?_⟩
  have key : ∀ a b : ℕ, a = b →
      (∀ w ∈ Riemannian.ball ((S b).metric (S b).finish) (x b) (A / √(Q b)),
        (H b).ScalLEBack ((S b).finish - T / Q b) (fun _ => B * Q b) w) →
      ∀ w ∈ Riemannian.ball ((S a).metric (S a).finish) (x a) (A / √(Q a)),
        (H a).ScalLEBack ((S a).finish - T / Q a) (fun _ => B * Q a) w := by
    rintro a _ rfl h
    exact h
  exact ((hσ.eventually (hB A)).and he).mono fun k hk => key _ _ hk.2 hk.1

/-- **Backward induction.** The hypotheses: a bound at the last time along a subsequence of every
subsequence; a step, of a length that depends on the bound alone; limit flows, with the bound at
bounded distance, the separating sets and the bounds of `R` on compact intervals of times, whose
curvature bounds the sequence at each time. -/
theorem exists_subseq_isBoundedBack (hQ : ∀ k, 0 < Q k)
    (hbase : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ σ, StrictMono σ ∧ IsBoundedBack H x Q (φ ∘ σ) 0)
    (hback : ∀ B : ℝ, ∃ η > 0, ∀ φ : ℕ → ℕ, StrictMono φ → ∀ T, 0 ≤ T →
      IsBoundedBack H x Q φ T →
      (∀ A : ℝ, ∀ᶠ k in atTop,
        ∀ w ∈ Riemannian.ball ((S (φ k)).metric (S (φ k)).finish) (x (φ k)) (A / √(Q (φ k))),
          (H (φ k)).scalBack ((S (φ k)).finish - T / Q (φ k)) w ≤ B * Q (φ k)) →
      IsBoundedBack H x Q φ (T + η))
    (hlimit : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ T, 0 < T → (∀ T' < T, IsBoundedBack H x Q φ T') →
      ∃ (σ : ℕ → ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : PreconnectedSpace M)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
        (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
          (fun y : M => TangentSpace (𝓡 3) y)) (c Q₀ : ℝ) (K : ℝ → ℝ → ℝ),
        StrictMono σ ∧ IsRicciFlowOn g (Ioc (-T) 0) ∧ (∀ t ∈ Ioc (-T) 0, IsComplete (g t)) ∧
        (∀ t ∈ Ioc (-T) 0, HasNonnegSectionalCurvature (g t)) ∧
        (∀ T' < T, ∃ B, ∀ t ∈ Icc (-T') 0, ∀ y, Global.scal (g t) y ≤ B) ∧
        (∀ t ∈ Ioc (-T) 0, ∀ y A B', Global.scal (g t) y ≤ B' →
          ∀ z ∈ Riemannian.ball (g t) y A, Global.scal (g t) z ≤ K B' A) ∧
        (NoncompactSpace M → ∀ t ∈ Ioc (-T) 0, ∀ y, Q₀ ≤ Global.scal (g t) y →
          ∃ (U A A' : Set M) (δ : ℝ), IsOpen A ∧ IsOpen A' ∧ Disjoint A A' ∧ A ∪ A' = Uᶜ ∧
          δ ≤ c / √(Global.scal (g t) y) ∧ (∀ p ∈ U, ∀ q ∈ U, q ∈ Riemannian.ball (g t) p δ) ∧
          (∃ q ∈ U, y ∈ Riemannian.ball (g t) q (c / √(Global.scal (g t) y))) ∧
          (∃ a ∈ A, ∀ q ∈ U, a ∉ Riemannian.ball (g t) q (2 * δ)) ∧
          ∃ b ∈ A', ∀ q ∈ U, b ∉ Riemannian.ball (g t) q (2 * δ)) ∧
        ∀ B, (∀ t ∈ Ioc (-T) 0, ∀ y, Global.scal (g t) y ≤ B) → ∀ T' ∈ Ico 0 T, ∀ A : ℝ,
          ∀ᶠ k in atTop, ∀ w ∈ Riemannian.ball ((S (φ (σ k))).metric (S (φ (σ k))).finish)
              (x (φ (σ k))) (A / √(Q (φ (σ k)))),
            (H (φ (σ k))).scalBack ((S (φ (σ k))).finish - T' / Q (φ (σ k))) w ≤
              (B + 1) * Q (φ (σ k))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ T, IsBoundedBack H x Q φ T := by
  refine exists_subseq_forall_of_step (fun φ {a b} hab h => h.mono hQ hab)
    (fun φ ψ σ hσ he T h => h.comp hσ he) hbase fun φ hφ T hT h0 hT' => ?_
  rcases hT.eq_or_lt with rfl | hTpos
  · obtain ⟨B, hB⟩ := h0
    obtain ⟨η, hη, hstep⟩ := hback B
    refine ⟨id, strictMono_id, η, hη, ?_⟩
    have := hstep φ hφ 0 le_rfl ⟨B, hB⟩ fun A => (hB A).mono fun k hk w hw => by
      rw [zero_div, sub_zero, History.scalBack_of_start_le (S (φ k)).start_lt_finish.le]
      exact (hk w hw).scal_le (by rw [zero_div, sub_zero])
    rwa [zero_add] at this
  obtain ⟨σ, M, _, _, _, _, _, g, c, Q₀, K, hσ, hg, hc, hnn, hbdd, hK, hsep, hread⟩ :=
    hlimit φ hφ T hTpos hT'
  obtain ⟨B, hB⟩ := exists_scal_le_of_limitFlow hTpos hg hc hnn hbdd c Q₀ K hK hsep
  obtain ⟨η, hη, hstep⟩ := hback (B + 1)
  have hT₁ : max 0 (T - η / 2) < T := max_lt hTpos (by linarith)
  refine ⟨σ, hσ, max 0 (T - η / 2) + η, by linarith [le_max_right 0 (T - η / 2)], ?_⟩
  exact hstep (φ ∘ σ) (hφ.comp hσ) _ (le_max_left _ _)
    ((hT' _ hT₁).comp hσ.tendsto_atTop (Eventually.of_forall fun _ => rfl))
    (hread B hB _ ⟨le_max_left _ _, hT₁⟩)

end Induction

end Riemannian.Surgery
