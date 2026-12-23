/-
The limit flows that the backward induction asks for.
-/
import Canon.Lemmas.Riemannian.Geometrisation.CoveringMetric
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedScalBound
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.NeckNearby
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.SliceTransfer
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.CanonicalScaling
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.CoverSolution
import Canon.Lemmas.Riemannian.Surgery.Necks.CoverSeparators

/-!
# The limit flows of bounded blow-ups

Rescaled histories that are bounded back to every time before `T` have a subsequence tending to a
flow on `(-T, 0]`. Curvature is bounded at bounded distance in it as in the slices. If it is not
compact, the canonical neighbourhoods near the trajectories of the base points give necks at the
images of the points of large curvature, hence separating sets in the universal covering; so the
covering, or the compact limit itself, is a flow of the kind that the backward induction asks for.

* `Riemannian.Surgery.exists_cover_family`: the universal covering of a family of metrics.
* `Riemannian.Surgery.exists_separators_of_isCanonicalAt`: the separating sets.
* `Riemannian.Surgery.exists_limitFlow_of_isBoundedBack`: the flows.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)
open KappaSolutions (HasNonnegSectionalCurvature)

universe u

/-- The universal covering of a connected manifold with a family of metrics, complete at the time
zero, carries the family pulled back. -/
theorem exists_cover_family {X : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (Space 3) X] [IsManifold (𝓡 3) ∞ X]
    (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : X => TangentSpace (𝓡 3) x))
    (hc : IsComplete (g 0)) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : ChartedSpace (Space 3) Y) (_ : IsManifold (𝓡 3) ∞ Y)
      (h : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : Y => TangentSpace (𝓡 3) x))
      (q : Y → X), SimplyConnectedSpace Y ∧ IsCoveringMap q ∧ Surjective q ∧
        ∀ t, IsPullbackMetric (g t) (h t) q := by
  obtain ⟨Y, _, _, _, h₀, q, _, hY, hqs, hqc, -, hq₀, -⟩ :=
    exists_simplyConnected_cover_metric (g 0) hc
  have hqd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q := fun x => by
    let L : Space 3 →L[ℝ] Space 3 := mfderiv (𝓡 3) (𝓡 3) q x
    have hinj : Injective (mfderiv (𝓡 3) (𝓡 3) q x) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      by_contra hne
      refine (h₀.pos x v hne).ne' ?_
      rw [hq₀, hv, map_zero]
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun z => hqs.contMDiffAt)
      ⟨hinj, LinearMap.surjective_of_injective (f := L.toLinearMap) hinj⟩
  obtain ⟨h, hh⟩ := KappaSolutions.exists_isPullbackMetric (g := g) hqd
  exact ⟨Y, inferInstance, inferInstance, inferInstance, h, q, hY, hqc.isCoveringMap,
    hqc.surjective, hh⟩

/-- **Separating sets from canonical neighbourhoods.** Over a point with `R > 0` of a complete
non-compact limit whose images eventually have canonical neighbourhoods there is, in a simply
connected covering, a separating set of size `c / √R` with deep points on both sides. -/
theorem exists_separators_of_isCanonicalAt :
    ∃ ε₀ > (0 : ℝ), ∀ C : ℝ, ∃ c > (0 : ℝ), ∀ {M : ℕ → Type u}
      [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)] [∀ i, ChartedSpace (Space 3) (M i)]
      [∀ i, IsManifold (𝓡 3) ∞ (M i)]
      {g : ∀ i, ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : M i => TangentSpace (𝓡 3) x)} {x : ∀ i, M i}
      {X : Type} [TopologicalSpace X] [T2Space X] [PreconnectedSpace X] [NoncompactSpace X]
      [ChartedSpace (Space 3) X] [IsManifold (𝓡 3) ∞ X]
      {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : X => TangentSpace (𝓡 3) x)}
      {p : X} {F : ∀ i, X → M i}, IsPointedLimit atTop g x h p F → IsComplete h →
      ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [SimplyConnectedSpace Y]
        [ChartedSpace (Space 3) Y] [IsManifold (𝓡 3) ∞ Y]
        {hY : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : Y => TangentSpace (𝓡 3) x)}
        {q : Y → X}, IsPullbackMetric h hY q → IsCoveringMap q → ∀ {ε : ℝ}, ε ≤ ε₀ → ∀ (y : Y),
        0 < Global.scal h (q y) → (∀ᶠ i in atTop, IsCanonicalAt (g i) ε C (F i (q y))) →
        ∃ (U A A' : Set Y) (δ : ℝ), IsOpen A ∧ IsOpen A' ∧ Disjoint A A' ∧ A ∪ A' = Uᶜ ∧
          δ ≤ c / √(Global.scal hY y) ∧
          (∀ a ∈ U, ∀ b ∈ U, b ∈ Riemannian.ball hY a δ) ∧
          (∃ a ∈ U, y ∈ Riemannian.ball hY a (c / √(Global.scal hY y))) ∧
          (∃ a ∈ A, ∀ b ∈ U, a ∉ Riemannian.ball hY b (2 * δ)) ∧
          ∃ a ∈ A', ∀ b ∈ U, a ∉ Riemannian.ball hY b (2 * δ) := by
  obtain ⟨ε₁, hε₁, hneck⟩ := exists_neck_nearby_of_isCanonicalAt.{u, 0, 0}
  obtain ⟨ε₂, hε₂, hsep⟩ := exists_separators_of_frequently_isNeck.{u, 0, 0, 0}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun C => ?_⟩
  obtain ⟨c, hc0, hsep⟩ := hsep (|C| + 2) (by linarith [abs_nonneg C])
  refine ⟨c, hc0, ?_⟩
  intro M _ _ _ _ g x X _ _ _ _ _ _ h p F hF hc Y _ _ _ _ _ hY q hq hqc ε hε y hR hcan
  obtain ⟨m, hm, hd⟩ := exists_metricSpace h
  let _ : MetricSpace X := m.replaceTopology hm.symm
  have : ProperSpace X := properSpace_of_isComplete h hc hd
  have h1 := hsep (hY := hY) (q := q) hF hd hq hqc (hε.trans (min_le_right _ _)) y hR
    (hneck hF hd (hε.trans (min_le_left _ _)) (q y) hR hcan).frequently
  simp only [hq.scal_eq] at h1 ⊢
  exact h1

/-- **The limit flows of bounded blow-ups.** The hypotheses: the rescaled balls are not collapsed
near the trajectories of the base points and points with `R ≥ 4 Q` have canonical neighbourhoods
there, while `R` along them is bounded; curvature is bounded at bounded distance in slices. -/
theorem exists_limitFlow_of_isBoundedBack :
    ∃ ε₀ > (0 : ℝ), ∀ ε ≤ ε₀, ∀ C : ℝ, ∀ {P : ℕ → SurgeryParams} {S : ℕ → Stage.{u}}
      {H : ∀ k, History (S k)} {x : ∀ k, (S k).space.carrier} {Q : ℕ → ℝ} {κ : ℝ},
      (∀ k, (H k).IsBubblingOff (P k)) → (∀ k, 0 < Q k) →
      Tendsto (fun k => Q k * (S k).finish) atTop atTop → 0 < κ →
      (∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ᶠ k in atTop, ∀ s,
        (S k).finish - A / Q k ≤ s → s ≤ (S k).finish →
        (H k).ScalLEBack s (fun _ => B * Q k) (x k) →
        (H k).ForallBack (fun S' t y => ∀ z ∈ Riemannian.ball (S'.metric t) y (A / √(Q k)),
          ∀ r, 0 < r → r * √(Q k) ≤ A → S'.IsNoncollapsedAt κ t z r) s (x k)) →
      (∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ᶠ k in atTop, ∀ s,
        (S k).finish - A / Q k ≤ s → s ≤ (S k).finish →
        (H k).ScalLEBack s (fun _ => B * Q k) (x k) →
        (H k).ForallBack (fun S' t y => S'.start < t →
          ∀ z ∈ Riemannian.ball (S'.metric t) y (A / √(Q k)),
            4 * Q k ≤ Global.scal (S'.metric t) z → IsCanonicalAt (S'.metric t) ε C z) s (x k)) →
      ∀ {K : ℝ → ℝ → ℝ},
      (∀ A B' : ℝ, ∀ φ : ℕ → ℕ, StrictMono φ → ∀ T, (∀ T' < T, IsBoundedBack H x Q φ T') →
        ∀ t ∈ Ioc (-T) 0, ∀ (S' : ℕ → Stage.{u}) (y : ∀ i, (S' i).space.carrier),
          IsSliceBack P H x Q φ t S' y → IsCoveredSlice P H x Q φ t S' y → ∀ D : ℝ,
          ∀ᶠ i in atTop,
            ∀ w ∈ Riemannian.ball ((S' i).metric ((S (φ i)).finish + t / Q (φ i))) (y i)
                (D / √(Q (φ i))),
              Global.scal ((S' i).metric ((S (φ i)).finish + t / Q (φ i))) w ≤ B' * Q (φ i) →
              ∀ z ∈ Riemannian.ball ((S' i).metric ((S (φ i)).finish + t / Q (φ i))) w
                  (A / √(Q (φ i))),
                Global.scal ((S' i).metric ((S (φ i)).finish + t / Q (φ i))) z ≤
                  K B' A * Q (φ i)) →
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ T, 0 < T → (∀ T' < T, IsBoundedBack H x Q φ T') →
      ∃ (σ : ℕ → ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : PreconnectedSpace M)
        (_ : ChartedSpace (Space 3) M) (_ : IsManifold (𝓡 3) ∞ M)
        (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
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
              (B + 1) * Q (φ (σ k)) := by
  obtain ⟨ε₀, hε₀, hsep⟩ := exists_separators_of_isCanonicalAt.{u}
  refine ⟨ε₀, hε₀, fun ε hε C => ?_⟩
  obtain ⟨c, -, hsep⟩ := hsep C
  intro P S H x Q κ hH hQ0 hQ hκ hnc hcan K hK φ hφ T hT hT'
  have hφt := hφ.tendsto_atTop
  -- balls at the last times are not collapsed
  have hnc₀ : ∀ a : ℝ, 0 < a → ∀ᶠ k in atTop, ∀ z ∈ Riemannian.ball
      ((S (φ k)).metric (S (φ k)).finish) (x (φ k)) (a / √(Q (φ k))), ∀ r, 0 < r →
        r * √(Q (φ k)) ≤ a → (S (φ k)).IsNoncollapsedAt κ (S (φ k)).finish z r := by
    intro a _
    obtain ⟨A', haA, -, hev⟩ := IsSliceBack.eventually_of_forallBack hnc hQ0 hφt
      (hT' (T / 2) (by linarith)) (t := 0) ⟨by linarith, le_rfl⟩
      (P := P) (S' := fun i => S (φ i)) (y := fun i => x (φ i))
      (Eventually.of_forall fun i => ⟨by simpa using (S (φ i)).start_lt_finish, by simp, H (φ i),
        hH _, fun _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩) a
    filter_upwards [hev] with i hi z hz r hr hra
    have hz' := ball_subset_ball (div_le_div_of_nonneg_right haA (Real.sqrt_nonneg (Q (φ i)))) hz
    simpa using hi z (by simpa using hz') r hr (hra.trans haA)
  obtain ⟨ψ, X, iM, iC, iI, gX, p, F, U, τ, A, Φ, hψ, hprop, hconn, hgX, hl0, hsl, hFU, hex, hτ,
      hdata⟩ := exists_limitFlow_of_histories (I := Ioc (-T) 0) (fun k => hH (φ k)) (hQ.comp hφt) hκ
    hnc₀ ordConnected_Ioc ⟨by linarith, le_rfl⟩ (fun t ht => ht.2)
    (fun t ht => ⟨(-T + t) / 2, ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩,
      by linarith [ht.1]⟩)
    (fun t ht a _ => by
      obtain ⟨B, hB⟩ := hT' (-t) (by linarith [ht.1])
      exact ⟨B, by simpa only [neg_div, sub_neg_eq_add] using hB a⟩)
  have hψt := hψ.tendsto_atTop
  have h0 : (0 : ℝ) ∈ Ioc (-T) 0 := ⟨by linarith, le_rfl⟩
  have hτ' : ∀ t ∈ Ioc (-T) 0, ∀ᶠ i in atTop, t ∈ Icc (-τ i) 0 ∧ -τ i < t := fun t ht =>
    (hτ _ (show (-T + t) / 2 ∈ Ioc (-T) 0 from
      ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩)).mono fun i hi =>
      ⟨⟨by linarith [ht.1], ht.2⟩, by linarith [ht.1]⟩
  have hbounded : ∀ T' < T, IsBoundedBack H x Q (φ ∘ ψ) T' := fun T' h =>
    (hT' T' h).comp hψt (Eventually.of_forall fun _ => rfl)
  have hslice : ∀ t ∈ Ioc (-T) 0, IsSliceBack P H x Q (φ ∘ ψ) t (fun i => A i t)
      (fun i => Φ i t (x (φ (ψ i)))) := fun t ht => by
    filter_upwards [hτ' t ht] with i hi
    obtain ⟨hxU, -, -, hA, -⟩ := hdata i
    obtain ⟨hmem, hstart, H', hH', h1, h2, h3, -⟩ := hA t hi.1
    exact ⟨hstart hi.2, hmem.2, H', hH', h1, fun q r hr => h2 q _ hxU r hr,
      fun B r hr => h3 B _ hxU r hr⟩
  -- the slices consist of trajectories
  have hcov : ∀ t ∈ Ioc (-T) 0, IsCoveredSlice P H x Q (φ ∘ ψ) t (fun i => A i t)
      (fun i => Φ i t (x (φ (ψ i)))) := fun t ht D => by
    obtain ⟨K₁, hK₁, hev⟩ := (hsl t ht).2.2.exhausts D
    obtain ⟨R, hR⟩ := hl0.exists_image_subset_ball (hsl 0 h0).1 hK₁
    refine ⟨R, ?_⟩
    filter_upwards [hev, hR, hτ' t ht] with i hsub hRi hi
    obtain ⟨-, -, -, hA, -⟩ := hdata i
    obtain ⟨-, -, H', hH', -, h2, h3, h4⟩ := hA t hi.1
    refine ⟨H', hH', fun z hz => ?_⟩
    have hQi : 0 < Q (φ (ψ i)) := hQ0 _
    simp only [Function.comp_apply] at hz hsub hRi ⊢
    rw [← ball_scaleMetric_eq _ hQi] at hz
    obtain ⟨v, hv, rfl⟩ := hsub hz
    have hb := hRi ⟨v, hv, rfl⟩
    rw [ball_scaleMetric_eq _ hQi] at hb
    exact ⟨F i v, hb, fun q r hr => h2 q _ (hFU i v) r hr,
      fun B r hr => h3 B _ (hFU i v) r hr, fun r hr => h4 _ (hFU i v) r hr⟩
  -- bounds back bound the limit
  have hbdd : ∀ T' < T, ∃ B, ∀ t ∈ Icc (-T') 0, ∀ y, Global.scal (gX t) y ≤ B := fun T' hT'T => by
    obtain ⟨T'', h1, h2⟩ := exists_between (max_lt hT'T hT)
    obtain ⟨B, hB⟩ := hbounded T'' h2
    refine ⟨B + 1, fun t ht y => ?_⟩
    have htI : t ∈ Ioc (-T) 0 := ⟨by linarith [ht.1], ht.2⟩
    refine scal_le_of_isPointedLimit (H := H) (φ := φ ∘ ψ) hQ0 hl0 (hsl 0 h0).1
      (T' := T'') (by linarith [ht.1, (le_max_left T' 0).trans_lt h1]) (hsl t htI).2.2
      (A := fun i => A i t) (Φ := fun i => Φ i t) ?_ hB y
    filter_upwards [hτ' t htI] with i hi
    obtain ⟨hmem, -, H', -, -, -, h3, -⟩ := (hdata i).2.2.2.1 t hi.1
    exact ⟨hmem, H', fun y B r hr => h3 B _ (hFU i y) r hr⟩
  -- bounded curvature at bounded distance
  have hKX : ∀ t ∈ Ioc (-T) 0, ∀ y A' B', Global.scal (gX t) y ≤ B' →
      ∀ z ∈ Riemannian.ball (gX t) y A', Global.scal (gX t) z ≤ K (B' + 1) (2 * A') := by
    intro t ht
    refine (hsl t ht).2.2.scal_le_of_bounded_distance (hsl t ht).1 fun D A' B' => ?_
    filter_upwards
      [hK A' B' (φ ∘ ψ) (hφ.comp hψ) T hbounded t ht _ _ (hslice t ht) (hcov t ht) D]
      with i hi w hw hwB z hz
    have hQi : 0 < Q (φ (ψ i)) := hQ0 _
    simp only [Function.comp_apply] at hi hw hwB hz ⊢
    rw [ball_scaleMetric_eq _ hQi] at hw hz
    rw [Global.scal_scaleMetric hQi, inv_mul_le_iff₀ hQi, mul_comm] at hwB ⊢
    exact hi w hw hwB z hz
  -- the bound of the limit bounds the sequence
  have hread : ∀ B, (∀ t ∈ Ioc (-T) 0, ∀ y, Global.scal (gX t) y ≤ B) → ∀ T' ∈ Ico 0 T, ∀ a : ℝ,
      ∀ᶠ k in atTop, ∀ w ∈ Riemannian.ball ((S (φ (ψ k))).metric (S (φ (ψ k))).finish)
          (x (φ (ψ k))) (a / √(Q (φ (ψ k)))),
        (H (φ (ψ k))).scalBack ((S (φ (ψ k))).finish - T' / Q (φ (ψ k))) w ≤
          (B + 1) * Q (φ (ψ k)) := by
    intro B hB T' hT'T a
    have ht : -T' ∈ Ioc (-T) 0 := ⟨by linarith [hT'T.2], by linarith [hT'T.1]⟩
    obtain ⟨K₀, hK₀, hev⟩ := hl0.exhausts a
    filter_upwards [hev, hex a, hτ' _ ht,
      (hsl _ ht).2.2.eventually_abs_scal_sub_lt hK₀ one_pos] with i hsub hexi hti hsc w hw
    have hQi : 0 < Q (φ (ψ i)) := hQ0 _
    obtain ⟨y, hy, hFy⟩ := hsub (by
      rw [ball_scaleMetric_eq _ hQi]
      exact hw)
    obtain ⟨-, -, -, hA, hval⟩ := hdata i
    have hu : ∀ u : ℝ, ((S (φ (ψ i))).finish + u / Q (φ (ψ i)) - (S (φ (ψ i))).finish) *
        Q (φ (ψ i)) = u := fun u => by
      rw [add_sub_cancel_left, div_mul_cancel₀ u hQi.ne']
    have h1 := History.ScalLEBack.scalBack_le
      (t := (S (φ (ψ i))).finish + -T' / Q (φ (ψ i))) (hH _)
      ((hval w (hexi hw) fun r => Global.scal
        ((A i ((r - (S (φ (ψ i))).finish) * Q (φ (ψ i)))).metric r)
        (Φ i ((r - (S (φ (ψ i))).finish) * Q (φ (ψ i))) w)).2 fun u _ => by
          rw [hu u])
      ⟨by
        have := div_le_div_of_nonneg_right hti.1.1 hQi.le
        rw [neg_div] at this
        linarith, by linarith [div_nonpos_of_nonpos_of_nonneg ht.2 hQi.le]⟩
    rw [hu] at h1
    have h2 := (abs_lt.1 (hsc y hy)).2
    simp only [Function.comp_apply, hFy, Global.scal_scaleMetric hQi] at h2
    rw [show (S (φ (ψ i))).finish - T' / Q (φ (ψ i)) =
      (S (φ (ψ i))).finish + -T' / Q (φ (ψ i)) by ring]
    refine h1.trans ?_
    have h3 := hB _ ht y
    rw [mul_comm, ← inv_mul_le_iff₀ hQi]
    linarith
  by_cases hX : CompactSpace X
  · exact ⟨ψ, X, inferInstance, inferInstance, inferInstance, iC, iI, gX, c, 5,
      fun B' a => K (B' + 1) (2 * a), hψ, hgX, fun t ht => (hsl t ht).1,
      fun t ht => (hsl t ht).2.1, hbdd, hKX, fun h => (h.noncompact_univ isCompact_univ).elim,
      hread⟩
  have : NoncompactSpace X := not_compactSpace_iff.1 hX
  obtain ⟨Y, _, _, _, hY, q, _, hqc, hqs, hh⟩ := exists_cover_family gX (hsl 0 h0).1
  refine ⟨ψ, Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hY, c, 5,
    fun B' a => K (B' + 1) (2 * a), hψ, hgX.of_isPullbackMetric hh,
    fun t ht => (hh t).isComplete hqc (hsl t ht).1,
    fun t ht => (hh t).hasNonnegSectionalCurvature (hsl t ht).2.1, fun T' h => ?_, ?_, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := hbdd T' h
    exact ⟨B, fun t ht y => ((hh t).scal_eq y).trans_le (hB t ht _)⟩
  · intro t ht y a B' hy z hz
    rw [(hh t).scal_eq] at hy ⊢
    exact hKX t ht _ a B' hy _ (((hh t).riemannianEDist_map_le y z).trans_lt hz)
  · intro _ t ht y hy
    rw [(hh t).scal_eq] at hy
    refine hsep (hsl t ht).2.2 (hsl t ht).1 (hh t) hqc hε y (by linarith) ?_
    obtain ⟨R, hR⟩ := (hsl t ht).2.2.exists_image_subset_ball (hsl t ht).1
      (isCompact_singleton (x := q y))
    obtain ⟨T', hT'1, hT'2⟩ := exists_between (show -t < T by linarith [ht.1])
    obtain ⟨A', hRA, -, hev⟩ := (hslice t ht).eventually_of_forallBack hcan hQ0
      (hφ.comp hψ).tendsto_atTop (hbounded T' hT'2) ⟨by linarith, ht.2⟩ R
    filter_upwards [hR, hev, hτ' t ht,
      (hsl t ht).2.2.eventually_abs_scal_sub_lt (isCompact_singleton (x := q y)) one_pos]
      with i hRi hi hti hsc
    have hQi : 0 < Q (φ (ψ i)) := hQ0 _
    simp only [Function.comp_apply] at hi hRi hsc ⊢
    have h4 := (abs_lt.1 (hsc _ rfl)).1
    have hb := hRi ⟨_, rfl, rfl⟩
    rw [ball_scaleMetric_eq _ hQi] at hb
    rw [Global.scal_scaleMetric hQi] at h4
    have h5 : 4 * Q (φ (ψ i)) ≤ Global.scal
        ((A i t).metric ((S (φ (ψ i))).finish + t / Q (φ (ψ i)))) (Φ i t (F i (q y))) := by
      rw [mul_comm, ← le_inv_mul_iff₀ hQi]
      linarith
    have hcanon := hi (((hdata i).2.2.2.1 t hti.1).2.1 hti.2) _
      (ball_subset_ball (div_le_div_of_nonneg_right hRA (Real.sqrt_nonneg _)) hb) h5
    rw [← Global.scaleMetric_inv ((A i t).metric _) hQi] at hcanon
    exact hcanon.of_scaleMetric (inv_pos.2 hQi)
  · intro B hB
    refine hread B fun t ht z => ?_
    obtain ⟨y, rfl⟩ := hqs z
    exact ((hh t).scal_eq y).ge.trans (hB t ht y)

end Riemannian.Surgery

end
