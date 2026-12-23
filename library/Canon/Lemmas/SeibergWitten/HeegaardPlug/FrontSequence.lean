/-
Fronts of the collars that shrink with the handles of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Coordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExactField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsFront
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandlePlace
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Shrinking
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniformProduct
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Fronts that shrink with the handles

The handles of a thinning sequence of fields shrink to the zeros. So the pages can be ended at times
that tend to those of the zeros, in sets that shrink with the handles.

## Main result

* `SeibergWitten.HeegaardPlug.IsThinning.exists_isFront`
-/

open Complex Filter HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- For properties `P m n` that hold for large `n`, there is a sequence `m n` that tends to infinity
such that `P (m n) n` holds for large `n`. -/
private theorem exists_tendsto_of_forall_eventually {P : ℕ → ℕ → Prop}
    (h : ∀ m, ∀ᶠ n in atTop, P m n) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ᶠ n in atTop, P (m n) n := by
  classical
  choose N hN using fun m => eventually_atTop.1 (h m)
  refine ⟨fun n => Nat.findGreatest (fun m => N m ≤ n) n, tendsto_atTop.2 fun K => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (max K (N K))] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact hN _ n (Nat.findGreatest_spec (P := fun m => N m ≤ n) (Nat.zero_le n) hn)

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L}

/-- All fields have the same zeros. -/
theorem IsThinning.field_eq_zero (hF : IsThinning F) {x : M} (hx : (F 0).field x = 0) (n : ℕ) :
    (F n).field x = 0 := by
  have h1 (u v : TangentSpace (𝓡 3) x) : extDeriv (𝓡 3) (F 0).form x ![u, v] = 0 := by
    rw [← (F 0).vector_coord x u, ← (F 0).vector_coord x v]
    refine ((F 0).extDeriv_apply x _ _).trans ?_
    rw [hx, zero_dotProduct]
  funext k
  rw [(F n).field_apply, hF.form_eq, h1]
  rfl

/-- The zeros are not visible. -/
theorem IsThinning.notMem_visible (hF : IsThinning F) {x : M} (hx : (F 0).field x = 0) :
    x ∉ (F 0).visible := by
  intro h
  obtain ⟨n, hn⟩ := ((hF.eventually_notMem_handles x h).curry.mono fun n hn =>
    hn.self_of_nhds).exists
  have h1 := (F n).dotProduct_self x hn
  rw [hF.field_eq_zero hx n, zero_dotProduct] at h1
  exact zero_ne_one h1

/-- The pages at times between those of the handles do not meet the closed neighbourhoods. -/
theorem IsShrinking.eventually_page_notMem {A₀ : ℕ → Set M} (hA₀ : IsShrinking F A₀)
    (hT : 6 < T) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ q ∈ (F 0).page.source,
      q.2 ∈ Ioo (1 + ε) (2 - ε) → (F 0).page q ∉ A₀ n := by
  filter_upwards [hA₀.eventually_time _ (lt_min hε one_pos)] with n hn q hq hq2 hA
  obtain ⟨t, ht, h1⟩ := hn _ hA
  rw [(F 0).winding_page q hq] at h1
  have h2 : |t - 1| < ε ∧ |t - 1| < 1 ∨ |t - 2| < ε ∧ |t - 2| < 1 :=
    ht.imp lt_min_iff.1 lt_min_iff.1
  have h3 : |q.2 - t| < T := by
    rw [abs_lt]
    rcases h2 with h2 | h2 <;> have h4 := abs_lt.1 h2.2 <;> constructor <;>
      linarith [hq2.1, hq2.2]
  have h4 := eq_of_exp_eq (by linarith) h3 (h' := 0) (h1.trans (by rw [ofReal_zero, zero_add]))
  rw [← h4] at h2
  rcases h2 with h2 | h2 <;> linarith [hq2.1, hq2.2, abs_lt.1 h2.1]

variable [CompactSpace S] [T2Space M] [CompactSpace M]

/-- **Fronts that shrink with the handles**: the times at which the pages end tend to `1` and `2`,
and the fronts tend to the zeros. -/
theorem IsThinning.exists_isFront (hF : IsThinning F) (hD : IsPlugDiagram a b c T) {A₀ : ℕ → Set M}
    (hA₀ : IsShrinking F A₀) {w δ R₀ : ℝ} (hw : 0 < w) (hδ : 0 < δ) (hR₀ : 0 < R₀)
    {P : Fin g ⊕ Fin g → ℂ → S}
    (hP : ∀ j, (F 0).HasCollar (zeroSign j) w δ R₀ (Sum.elim (F 0).lower (F 0).upper j)
      (range (Sum.elim a b j)) (P j)) :
    ∃ (A : ℕ → Set M) (ε δ₁ δ' R' : ℕ → ℝ), IsShrinking F A ∧ (∀ n, A₀ n ⊆ A n) ∧
      (∀ n, 0 < ε n ∧ 0 < δ₁ n ∧ δ' n ∈ Ioc 0 δ ∧ R' n ∈ Ioc 0 R₀) ∧
        (Tendsto ε atTop (𝓝 0) ∧ Tendsto δ₁ atTop (𝓝 0) ∧ Tendsto δ' atTop (𝓝 0) ∧
          Tendsto R' atTop (𝓝 0)) ∧ ∀ᶠ n in atTop, 8 * δ₁ n ≤ ε n ∧
          (∀ q ∈ (F 0).page.source, q.2 ∈ Ioo (1 + ε n) (2 - ε n) → (F 0).page q ∉ A n) ∧
          (∀ q ∈ (F 0).page.source, q.2 ∈ Ioo (1 + ε n / 2) (2 - ε n / 2) →
            (F 0).page q ∉ A₀ n ∧ (F n).IsProductAt (F 0).height (F 0).page q) ∧
          ∀ j, (F 0).IsFront (A n) (zeroSign j) w (δ' n) (R' n) (δ₁ n)
            (3 / 2 - zeroSign j * (1 / 2 - ε n)) (Sum.elim (F 0).lower (F 0).upper j) (P j) := by
  let := Manifold.metrizableSpace (𝓡 3) M
  let := TopologicalSpace.metrizableSpaceMetric M
  let z (j : Fin g ⊕ Fin g) : M := Sum.elim (F 0).lower (F 0).upper j 0
  let s (m : ℕ) : ℝ := 1 / (m + 1)
  have hs (m : ℕ) : 0 < s m := Nat.one_div_pos_of_nat
  have hs0 : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let W (m : ℕ) : Set M := ⋃ j, ball (z j) (s m)
  have hW (m : ℕ) (j : Fin g ⊕ Fin g) : W m ∈ 𝓝 (Sum.elim (F 0).lower (F 0).upper j 0) :=
    mem_of_superset (ball_mem_nhds _ (hs m)) (subset_iUnion (fun j => ball (z j) (s m)) j)
  choose ε hε δ₁ hδ₁ hεδ δ' hδ' R' hR' A hAW hA hAt hAp hAF using fun m =>
    (F 0).exists_isFront hD hw (lt_min hδ (hs m)) (lt_min hR₀ (hs m))
      (fun j => (hP j).mono (min_le_left _ _) (min_le_left _ _)) (hW m) (hs m)
  obtain ⟨m, hm, hQ⟩ := exists_tendsto_of_forall_eventually fun m =>
    (hA₀.eventually_page_notMem hD.lt (half_pos (hε m).1)).and
      (hF.eventually_isProductAt hD (half_pos (hε m).1))
  have hm0 {x : ℕ → ℝ} (h0 : ∀ m, 0 < x m) (h : ∀ m, x m ≤ s m) :
      Tendsto (fun n => x (m n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (h0 _).le) (fun n => h _) (hs0.comp hm)
  refine ⟨fun n => A₀ n ∪ A (m n), fun n => ε (m n), fun n => δ₁ (m n), fun n => δ' (m n),
    fun n => R' (m n), ⟨fun n => (hA₀.isClosed n).union (hA _), fun n =>
      (hA₀.handles_subset n).trans (interior_mono subset_union_left), fun x hx => ?_,
      fun r hr => ?_⟩, fun n => subset_union_left, fun n => ⟨(hε _).1, hδ₁ _,
        Ioc_subset_Ioc_right (min_le_left _ _) (hδ' _),
        Ioc_subset_Ioc_right (min_le_left _ _) (hR' _)⟩,
    ⟨hm0 (fun m => (hε m).1) fun m => (hε m).2.le, hm0 hδ₁ fun m => ?_,
      hm0 (fun m => (hδ' m).1) fun m => (hδ' m).2.trans (min_le_right _ _),
      hm0 (fun m => (hR' m).1) fun m => (hR' m).2.trans (min_le_right _ _)⟩, ?_⟩
  · have h1 (j : Fin g ⊕ Fin g) : ∀ᶠ p in atTop ×ˢ 𝓝 x, p.2 ∉ ball (z j) (s (m p.1)) := by
      have h2 : (F 0).field (z j) = 0 := by
        obtain i | i := j
        exacts [((F 0).isFlatZero_lower i).field_zero, ((F 0).isFlatZero_upper i).field_zero]
      have h3 : 0 < dist x (z j) := dist_pos.2 fun h => hF.notMem_visible h2 (h ▸ hx)
      have h4 : Tendsto (fun p : ℕ × M => dist p.2 (z j)) (atTop ×ˢ 𝓝 x) (𝓝 (dist x (z j))) :=
        tendsto_snd.dist tendsto_const_nhds
      filter_upwards [((hs0.comp hm).comp tendsto_fst).eventually_lt h4 h3] with p hp h
      exact (mem_ball.1 h).not_gt hp
    filter_upwards [hA₀.eventually_notMem x hx, eventually_all.2 h1] with p hp1 hp2 hp
    refine hp.elim hp1 fun hp => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hAW _ hp)
    exact hp2 j hj
  · filter_upwards [hA₀.eventually_time r hr, (hs0.comp hm).eventually_lt_const hr]
      with n h1 h2 x hx
    refine hx.elim (h1 x) fun hx => ?_
    obtain ⟨t, ht, h3⟩ := hAt _ x hx
    exact ⟨t, ht.imp (fun h => h.trans h2) fun h => h.trans h2, h3⟩
  · linarith [hεδ m, hδ₁ m, (hε m).2]
  · filter_upwards [hQ] with n hn
    refine ⟨hεδ _, fun q hq hq2 hqA => ?_, fun q hq hq2 => ⟨hn.1 q hq hq2, hn.2 q hq hq2⟩,
      fun j => ⟨(hAF (m n) j).exists_page_eq, fun z R t hR hz ht h h0 =>
        interior_mono subset_union_right ((hAF (m n) j).mem_interior z R t hR hz ht h h0)⟩⟩
    have h0 := (hε (m n)).1
    exact hqA.elim (hn.1 q hq ⟨by linarith [hq2.1], by linarith [hq2.2]⟩) (hAp _ q hq hq2)

end SeibergWitten.HeegaardPlug
