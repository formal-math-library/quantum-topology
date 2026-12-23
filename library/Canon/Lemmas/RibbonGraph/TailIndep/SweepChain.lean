/-
The cuts at the two ends of a generic sweep have the same value.
-/
import Canon.Lemmas.Analysis.EventChain
import Canon.Lemmas.RibbonGraph.EvalLaws.FootWord
import Canon.Lemmas.RibbonGraph.TailIndep.SameVal
import Canon.Lemmas.RibbonGraph.TailIndep.SweepSystem

/-!
# The chain of a generic sweep

The systems of tails of a sweep with a small squeeze factor `μ₀` are separated at the times
that are farther than a multiple of `μ₀` from the times of the events of the sweep, and across
every event the cuts along the systems keep their value with plugs, between the two ends of a
window around the time of the event whose width is a multiple of `μ₀`. The windows of the
finitely many events of a generic sweep are then disjoint for small `μ₀`; between them the cuts
are isotopic, and the values are compared through the ends of the windows.

## Main results

* `RibbonGraphB.Diagram.TailSystem.Sweep.exists_forall_cutsSameVal`: the cuts along the systems
  at the two ends of a generic sweep have the same value with plugs, for all small squeeze
  factors, if the systems are separated away from the events and the cuts on the two sides of
  every event have the same value.
-/

open CategoryTheory MonoidalCategory Set Autonomous Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {D : Diagram A B}

namespace TailSystem

namespace Sweep

variable {τ : D.TailSystem} {c : Fin D.graph.coupons} (S : τ.Sweep c)

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The feet of the systems of a sweep are the feet of the system of tails. -/
theorem footLeft_system (μ₀ s : ℝ) (c' : Fin D.graph.coupons) :
    (S.system μ₀ s).footLeft c' = τ.footLeft c' := by
  simp only [footLeft, system_shift, system_column, system_halfWidth]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The feet of the systems of a sweep are the feet of the system of tails. -/
theorem footRight_system (μ₀ s : ℝ) (c' : Fin D.graph.coupons) :
    (S.system μ₀ s).footRight c' = τ.footRight c' := by
  simp only [footRight, system_shift, system_column, system_halfWidth]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The systems of a sweep have their feet on the right of the bottom of the diagram if the
system of tails has. -/
theorem isRightFooted_system (h : τ.IsRightFooted) (μ₀ s : ℝ) :
    (S.system μ₀ s).IsRightFooted := fun a ha c' => by
  rw [S.footLeft_system]
  exact h a ha c'

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The feet of the systems of a sweep are in the order of the feet of the system of tails. -/
theorem isFootOrder_system {σ : List (Fin D.graph.coupons)} (h : τ.IsFootOrder σ) (μ₀ s : ℝ) :
    (S.system μ₀ s).IsFootOrder σ :=
  ⟨h.1, h.2.imp fun {c₁ c₂} h12 => by rwa [S.footRight_system, S.footLeft_system]⟩

variable {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **The chain of a generic sweep.** Let the feet of a system of tails lie on the right of the
bottom of the diagram, in the order `σ` of the coupons, and let a sweep of one of its tails be
generic with respect to a family of curves. Suppose that for all small squeeze factors `μ₀` the
systems of the sweep are separated at the times at distance at least `cO * μ₀` from the times
of the events, and that for every event and every bound `cmin` there is a factor `κ ≥ cmin` such
that, for all small `μ₀`, the cuts along the systems of the times `κ * μ₀` before and after the
event have the same value with plugs. Then for all small squeeze factors the systems at the
times `0` and `1` are separated and their cuts have the same value with plugs. -/
theorem exists_forall_cutsSameVal {ι : Type*} {ρ : ι → ℝ → ℝ × ℝ × ℝ} {e : ι → ℝ}
    (hgen : S.IsGeneric ρ e) {σ : List (Fin D.graph.coupons)} (hσ : τ.IsFootOrder σ)
    (hrf : τ.IsRightFooted) (hA : A.IsCentred) (hB : B.IsCentred)
    (hoff : ∃ cO > 0, ∃ ε > 0, ∀ μ₀ ∈ Ioc 0 ε, ∀ s : ℝ,
      (∀ i p, S.IsEvent ρ e i p → cO * μ₀ ≤ |s - p.1|) → (S.system μ₀ s).IsSeparated)
    (hev : ∀ i p, S.IsEvent ρ e i p → ∀ cmin : ℝ, ∃ κ ≥ cmin, ∃ ε > 0, ∀ μ₀ ∈ Ioc 0 ε,
      ∀ (h₁ : (S.system μ₀ (p.1 - κ * μ₀)).IsSeparated)
        (h₂ : (S.system μ₀ (p.1 + κ * μ₀)).IsSeparated)
        (q : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)),
        CutsSameVal hθ q σ (S.system μ₀ (p.1 - κ * μ₀)) (S.system μ₀ (p.1 + κ * μ₀))
          ((S.system μ₀ (p.1 - κ * μ₀)).bottom h₁) ((S.system μ₀ (p.1 + κ * μ₀)).bottom h₂)) :
    ∃ ε > 0, ∀ μ₀ ∈ Ioc 0 ε, ∃ (h₀ : (S.system μ₀ 0).IsSeparated)
      (h₁ : (S.system μ₀ 1).IsSeparated),
      ∀ q : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c),
        CutsSameVal hθ q σ (S.system μ₀ 0) (S.system μ₀ 1) ((S.system μ₀ 0).bottom h₀)
          ((S.system μ₀ 1).bottom h₁) := by
  classical
  obtain ⟨cO, hcO, ε₀, hε₀, hoff⟩ := hoff
  -- the times of the events
  set T : Finset ℝ := hgen.finite.toFinset.image fun x => x.2.1 with hT
  have hmemT : ∀ i p, S.IsEvent ρ e i p → p.1 ∈ T := fun i p hip =>
    Finset.mem_image.2 ⟨(i, p), hgen.finite.mem_toFinset.2 hip, rfl⟩
  have hT01 : ∀ t ∈ T, t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
    exact hgen.time_mem x.1 x.2 (hgen.finite.mem_toFinset.1 hx)
  -- the windows of the events
  have hwin : ∀ t : ℝ, ∃ κ ε : ℝ, t ∈ T → cO + 1 ≤ κ ∧ 0 < ε ∧ ∀ μ₀ ∈ Ioc 0 ε,
      ∀ (h₁ : (S.system μ₀ (t - κ * μ₀)).IsSeparated)
        (h₂ : (S.system μ₀ (t + κ * μ₀)).IsSeparated)
        (q : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)),
        CutsSameVal hθ q σ (S.system μ₀ (t - κ * μ₀)) (S.system μ₀ (t + κ * μ₀))
          ((S.system μ₀ (t - κ * μ₀)).bottom h₁) ((S.system μ₀ (t + κ * μ₀)).bottom h₂) := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨κ, hκ, ε, hε, h⟩ :=
        hev x.1 x.2 (hgen.finite.mem_toFinset.1 hx) (cO + 1)
      exact ⟨κ, ε, fun _ => ⟨hκ, hε, h⟩⟩
    · exact ⟨0, 0, fun h => absurd h ht⟩
  choose κ εT hκ using hwin
  -- the squeeze factors for which the windows are disjoint
  have e1 : ∀ᶠ μ₀ in 𝓝[>] (0 : ℝ), μ₀ ∈ Ioc 0 ε₀ := Ioc_mem_nhdsGT hε₀
  have hc : ∀ k : ℝ, Tendsto (fun μ₀ : ℝ => k * μ₀) (𝓝[>] 0) (𝓝 0) := fun k => by
    have h : Continuous fun μ₀ : ℝ => k * μ₀ := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have e2 : ∀ᶠ μ₀ in 𝓝[>] (0 : ℝ), ∀ t ∈ T,
      μ₀ ∈ Ioc 0 (εT t) ∧ 0 ≤ t - κ t * μ₀ ∧ t + κ t * μ₀ ≤ 1 := by
    refine (eventually_all_finset T).2 fun t ht => ?_
    filter_upwards [Ioc_mem_nhdsGT (hκ t ht).2.1,
      (hc (κ t)).eventually (Iio_mem_nhds (hT01 t ht).1),
      (hc (κ t)).eventually (Iio_mem_nhds (sub_pos.2 (hT01 t ht).2))] with μ₀ h1 h2 h3
    have h2' : κ t * μ₀ < t := h2
    have h3' : κ t * μ₀ < 1 - t := h3
    exact ⟨h1, by linarith, by linarith⟩
  have e3 : ∀ᶠ μ₀ in 𝓝[>] (0 : ℝ), ∀ t ∈ T, ∀ t' ∈ T, t < t' →
      t + κ t * μ₀ ≤ t' - κ t' * μ₀ := by
    refine (eventually_all_finset T).2 fun t _ => (eventually_all_finset T).2 fun t' _ => ?_
    by_cases htt : t < t'
    · filter_upwards [(hc (κ t + κ t')).eventually (Iio_mem_nhds (sub_pos.2 htt))] with μ₀ h _
      have h' : (κ t + κ t') * μ₀ < t' - t := h
      rw [add_mul] at h'
      linarith
    · exact Eventually.of_forall fun μ₀ h => absurd h htt
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (e1.and (e2.and e3))
  refine ⟨ε, hε, fun μ₀ hμ => ?_⟩
  obtain ⟨hμ0, hμT, hμd⟩ := hsub hμ
  have hμpos : 0 < μ₀ := hμ.1
  have hκpos : ∀ t ∈ T, cO * μ₀ + μ₀ ≤ κ t * μ₀ := fun t ht => by
    have := mul_le_mul_of_nonneg_right (hκ t ht).1 hμpos.le
    linarith
  -- the systems are separated away from the times of the events
  have hsep : ∀ s : ℝ, (∀ t ∈ T, cO * μ₀ ≤ |s - t|) → (S.system μ₀ s).IsSeparated :=
    fun s hs => hoff μ₀ hμ0 s fun i p hip => hs p.1 (hmemT i p hip)
  -- a time with every window on its left or on its right, up to `μ₀`, is far from the events
  have hfar : ∀ s s' y : ℝ, (∀ t ∈ T, s' ≤ t - κ t * μ₀ ∨ t + κ t * μ₀ ≤ s) →
      s - μ₀ ≤ y → y ≤ s' + μ₀ → ∀ t ∈ T, cO * μ₀ ≤ |y - t| := fun s s' y h hy hy' t ht => by
    rcases h t ht with h | h
    · exact le_trans (by linarith [hκpos t ht]) (neg_le_abs _)
    · exact le_trans (by linarith [hκpos t ht]) (le_abs_self _)
  have hends : ∀ t ∈ T, ∀ y : ℝ, y = t - κ t * μ₀ ∨ y = t + κ t * μ₀ →
      ∀ t' ∈ T, cO * μ₀ ≤ |y - t'| := fun t ht y hy t' ht' => by
    have hc0 : 0 < cO * μ₀ := mul_pos hcO hμpos
    rcases lt_trichotomy t' t with h | rfl | h
    · have := hμd t' ht' t ht h
      refine le_trans ?_ (le_abs_self _)
      rcases hy with rfl | rfl <;> linarith [hκpos t ht, hκpos t' ht']
    · rcases hy with rfl | rfl
      · exact le_trans (by linarith [hκpos t' ht]) (neg_le_abs _)
      · exact le_trans (by linarith [hκpos t' ht]) (le_abs_self _)
    · have := hμd t ht t' ht' h
      refine le_trans ?_ (neg_le_abs _)
      rcases hy with rfl | rfl <;> linarith [hκpos t ht, hκpos t' ht']
  have h0 : (S.system μ₀ 0).IsSeparated := hsep 0 fun t ht => by
    refine le_trans ?_ (neg_le_abs _)
    linarith [(hμT t ht).2.1, hκpos t ht]
  have h1 : (S.system μ₀ 1).IsSeparated := hsep 1 fun t ht => by
    refine le_trans ?_ (le_abs_self _)
    linarith [(hμT t ht).2.2, hκpos t ht]
  refine ⟨h0, h1, ?_⟩
  refine rel_of_windows (a := 0) (b := 1) (G := {s | (S.system μ₀ s).IsSeparated})
    (R := fun s s' => ∀ (h : (S.system μ₀ s).IsSeparated) (h' : (S.system μ₀ s').IsSeparated)
      (q : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)),
      CutsSameVal hθ q σ (S.system μ₀ s) (S.system μ₀ s') ((S.system μ₀ s).bottom h)
        ((S.system μ₀ s').bottom h')) T (fun t => κ t * μ₀) ?_ ?_ ?_ ?_ ?_ ?_ ?_ zero_le_one
    h0 h1
  · exact fun x y z hy hxy hyz h h' q => (hxy h hy q).trans (hyz hy h' q)
      (isCentred_bottom hy hA) (TailSystem.colWord_eq (S.system μ₀ y)
        (S.isFootOrder_system hσ μ₀ y) (S.isRightFooted_system hrf μ₀ y) rfl)
      hy.exists_forall_cut
  · exact fun t ht => by linarith [hκpos t ht, mul_pos hcO hμpos]
  · exact fun t ht => (hμT t ht).2
  · exact hμd
  · exact fun t ht => ⟨hsep _ (hends t ht _ (Or.inl rfl)), hsep _ (hends t ht _ (Or.inr rfl))⟩
  · exact fun t ht h h' q => (hκ t ht).2.2 μ₀ (hμT t ht).1 h h' q
  · intro s s' _ hss' _ hfree h h' q
    have hsepI : ∀ y ∈ Ioo (s - μ₀) (s' + μ₀), (S.system μ₀ y).IsSeparated := fun y hy =>
      hsep y (hfar s s' y hfree hy.1.le hy.2.le)
    exact (S.cutsIsotopic_system hsepI hA hB (s := s) (s' := s') ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩).cutsSameVal

end Sweep

end TailSystem

end Diagram

end RibbonGraphB

end
