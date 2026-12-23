/-
Where the way through copies stops, its fields agree with the aligned field or with the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BaseFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BentNecks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeUnit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MiddleWay
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideExchange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnWay

/-!
# The stops of the way through copies

Before and after the copies, the way of one turn about a handle has the two-form of the aligned
field near the zeros. Elsewhere the aligned field has the one-form of the plug. So two of the three
fields agree at each point, if they are written in the frame of the way.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnWay.exchangeUnit_eq_or`
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {G : ExactField o}

/-- In the core of a handle a field with bent necks has the one-form of the aligned field. -/
private theorem HasBentNecks.form_handle (h : N.HasBentNecks G)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    (hB0 : H.radius 0 < B) {i : Fin g ⊕ Fin g} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ ball 0 (H.radius 0)) : G.form (N.handle i q) = N.form (N.handle i q) := by
  refine h.form_eq _ fun j p hp ht hqp => handle_notMem_sleeve (N := N) (j := j) hB0 i hq ?_
  have h0 : 0 ≤ p.2 := by linarith [ht.1]
  exact subset_closure ⟨_, ⟨mem_ball_zero_iff.2 (hB p (by linarith) ⟨h0, ht.2⟩), fun h1 =>
    (mem_ball_zero_iff.1 h1).not_ge ((H.strictMono_radius.monotone h0).trans
      (H.radius_le_norm_neckPoint p.1 h0))⟩, hqp.symm⟩

variable {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g} {ζ : ℝ}
  {G₀ G₁ : ExactField o} {Θ : Fin 3 → ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K K' : ℝ × ℝ → ExactField o}

/-- **Before and after the copies** the field of the way or that of the plug has the direction of
the aligned field, in the frame of the way. -/
theorem IsTurnWay.exchangeUnit_eq_or [T2Space M] (h : N.IsTurnWay y x j ζ G G₀ G₁ Θ K K')
    (h₁ : N.HasBentNecks G₁)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B) {u : ℝ}
    (hu : u = 3 ∨ u = 4) (z : M) :
    N.exchangeUnit (K (u, 0)).field z = N.exchangeUnit (N.inFrame (K (u, 0))).field z ∨
      N.exchangeUnit (F.inFrame (K (u, 0))).field z =
        N.exchangeUnit (N.inFrame (K (u, 0))).field z := by
  have hE := h.isSlide_out.isFlat
  have hB0 : H.radius 0 < B := (H.radius_le_norm_neckPoint 0 le_rfl).trans_lt
    (hB (0, 0) (by simp) ⟨le_rfl, by linarith [hE.one_le, hE.lt, hE.le_sub]⟩)
  have hs (i : Fin g ⊕ Fin g) : (N.handle i).source = ball 0 B := (N.isScaled i).source_eq
  have hc := H.le_radius 0 le_rfl
  suffices h1 : (K (u, 0)).field z = (N.inFrame (K (u, 0))).field z ∨
      (F.inFrame (K (u, 0))).field z = (N.inFrame (K (u, 0))).field z from
    h1.imp (fun h2 => by rw [exchangeUnit, exchangeUnit, h2]) fun h2 => by
      rw [exchangeUnit, exchangeUnit, h2]
  by_cases hz : z ∈ ⋃ i, N.handle i '' closedBall 0 H.core
  swap
  · have h2 : IsClosed (⋃ i, N.handle i '' closedBall 0 H.core) :=
      isClosed_iUnion_of_finite fun i => ((isCompact_closedBall 0 _).image_of_continuousOn
        ((N.handle i).continuousOn.mono
          (hs i ▸ closedBall_subset_ball (hc.trans_lt hB0)))).isClosed
    refine .inr (ExactField.field_eq_of_eventually ?_ fun _ => rfl)
    filter_upwards [h2.isOpen_compl.mem_nhds hz] with p hp
    exact (N.form_eq p fun i hi => hp (mem_iUnion.2 ⟨i, hi⟩)).symm
  obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hz
  left
  -- nothing but a full turn happens near the zeros
  have hU : IsOpen (N.handle i '' ball 0 (H.radius 0)) :=
    (N.handle i).isOpen_image_of_subset_source isOpen_ball (hs i ▸ ball_subset_ball hB0.le)
  have hrest {z : M} (hz : z ∈ N.handle i '' ball 0 (H.radius 0)) :
      Θ 0 1 z = z ∧ Θ 1 1 z = z := by
    obtain ⟨p, hp, rfl⟩ := hz
    obtain rfl | hij := eq_or_ne i j
    · refine ⟨(h.isFullTurn.turn_handle 1 p hp).trans (congrArg _ ?_),
        h.isFullTurn.slide_handle p hp⟩
      ext k
      fin_cases k <;> simp
    · have h3 := h.isFullTurn.eq_self (N.handle i p) fun h3 =>
        disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source
          (hs i ▸ ball_subset_ball hB0.le hp))) (.inl h3)
      exact ⟨h3.1 1, h3.2⟩
  have hpull {Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hΨ : ∀ z ∈ N.handle i '' ball 0 (H.radius 0), Ψ z = z)
      (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) {z : M}
      (hz : z ∈ N.handle i '' ball 0 (H.radius 0)) : pullback (𝓡 3) (𝓡 3) Ψ α z = α z :=
    (pullback_eq_of_eventuallyEq (g := fun y => y) _ (eventually_of_mem (hU.mem_nhds hz) hΨ)).trans
      (pullback_id_at _ z)
  have h2 {z : M} (hz : z ∈ N.handle i '' ball 0 (H.radius 0)) :
      (K (3, 0)).form z = (K (0, 0)).form z := by
    have h3 := h.isCopyWay.form_slide 2 (by norm_num)
    rw [show (2 : ℝ) - 1 = 1 by norm_num] at h3
    rw [h.isCopyWay.form_third 3 (by norm_num), ← h.isCopyWay.form_first 1 le_rfl, ← h3,
      hpull (fun z hz => (hrest hz).2) _ hz]
  have h3 {z : M} (hz : z ∈ N.handle i '' ball 0 (H.radius 0)) :
      (K (u, 0)).form z = (K (0, 0)).form z := by
    obtain rfl | rfl := hu
    · exact h2 hz
    · have h3 := h.isCopyWay.isCopy 3 (by norm_num)
      rw [show (4 : ℝ) - 3 = 1 by norm_num] at h3
      refine Eq.trans ?_ ((hpull (fun z hz => (hrest hz).1) _ hz).trans (h2 hz))
      ext v
      rw [pullback_apply, ← show (fun _ => v 0) = v from
        funext fun i => congrArg v (Subsingleton.elim 0 i)]
      exact (h3.form_apply z (v 0)).symm
  have h4 : EqOn (K (u, 0)).field (N.inFrame (K (u, 0))).field
      (N.handle i '' ball 0 (H.radius 0)) := fun z hz => by
    have h5 : extDeriv (𝓡 3) (K (u, 0)).form z = extDeriv (𝓡 3) N.form z := by
      rw [extDeriv_congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hz) fun _ => h3),
        (ExactField.field_eq_iff (h.isCopyWay.start 0).1).1 (h.isCopyWay.start 0).2]
      refine extDeriv_congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hz) ?_)
      rintro _ ⟨p, hp, rfl⟩
      exact h₁.form_handle hB hB0 hp
    funext k
    rw [ExactField.field_apply, h5]
    rfl
  refine h4.closure (K (u, 0)).contMDiff.continuous (N.inFrame (K (u, 0))).contMDiff.continuous ?_
  have h5 := closure_ball (0 : EuclideanSpace ℝ (Fin 3)) (H.radius_pos le_rfl).ne'
  exact ContinuousOn.image_closure ((N.handle i).continuousOn.mono
    (h5 ▸ hs i ▸ closedBall_subset_ball hB0)) ⟨q, h5 ▸ closedBall_subset_closedBall hc hq, rfl⟩

end SeibergWitten.HeegaardPlug.AlignedField
