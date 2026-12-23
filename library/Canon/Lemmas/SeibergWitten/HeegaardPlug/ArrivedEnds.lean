/-
The ends with which monopoles arrive at a stop.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangePair
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OwnEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyMeans
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCutoff

/-!
# The ends that arrive at a stop

The signs of static monopoles are compared along paths of fields, which have stops. At a stop a
monopole that comes from another one meets the reference monopoles. We describe what is known of it:
in a gauge it is near an explicit pair along a static holomorphic curve.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.IsArrivedEnd`: ends near a static curve.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.mem_closure_exchangeRoom`: the closure of the room around
  the exchange of two copies.
* `SeibergWitten.HeegaardPlug.AlignedField.IsOwnEnd.areOpposite`: the frame of the data.
-/

open Filter FloerAnalysis Manifold Metric MonopoleFloer Real FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot Set SeibergWitten.VortexSurface UniformSpace
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

section Room

variable {w d : ℝ}

/-- In a handle the set where the function is one is the closure of its inner points. -/
private theorem FineScale.mem_closure_interior (s : FineScale w d) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : s.roomPart p = 1) : p ∈ closure (interior {p | s.roomPart p = 1}) := by
  have h0 (x : ℝ) := smoothTransition.nonneg x
  have h1 (x : ℝ) := smoothTransition.le_one x
  have h2 {x : ℝ} : smoothTransition x = 1 ↔ 1 ≤ x :=
    ⟨fun h => not_lt.1 fun h' => (smoothTransition.lt_one_of_lt_one h').ne h,
      smoothTransition.one_of_one_le⟩
  have h3 {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) : x * y = 1 ↔ x = 1 ∧ y = 1 :=
    ⟨fun h => ⟨by nlinarith [hx.1, hx.2, hy.1, hy.2], by nlinarith [hx.1, hx.2, hy.1, hy.2]⟩,
      fun h => by rw [h.1, h.2, one_mul]⟩
  have h4 : {p | s.roomPart p = 1} = {p : EuclideanSpace ℝ (Fin 3) | p 0 ∈
      Icc (-5 / 16) (s.right + 3 / 4 * s.room + 1 / 8)} ∩ {p | p 1 ^ 2 + p 2 ^ 2 ≤ 3 / 128} := by
    ext p
    simp only [roomPart, mem_ofPred_eq, mem_inter_iff, mem_Icc]
    rw [h3 ⟨mul_nonneg (h0 _) (h0 _), mul_le_one₀ (h1 _) (h0 _) (h1 _)⟩ ⟨h0 _, h1 _⟩,
      h3 ⟨h0 _, h1 _⟩ ⟨h0 _, h1 _⟩, h2, h2, h2]
    constructor
    · rintro ⟨⟨h5, h6⟩, h7⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h5, h6⟩, h7⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have h5 : Convex ℝ {p : EuclideanSpace ℝ (Fin 3) | s.roomPart p = 1} := by
    rw [h4]
    have h5 (i : Fin 3) : ConvexOn ℝ univ fun p : EuclideanSpace ℝ (Fin 3) => p i ^ 2 :=
      (even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap (EuclideanSpace.proj i).toLinearMap
    refine ((convex_Icc _ _).is_linear_preimage ⟨fun _ _ => rfl, fun _ _ => rfl⟩).inter ?_
    simpa using ((h5 1).add (h5 2)).convex_le (3 / 128)
  have h6 : (interior {p | s.roomPart p = 1}).Nonempty := ⟨0, mem_interior_iff_mem_nhds.2 <|
    s.eventually_roomPart_eq_one ⟨by norm_num, by
      have := s.right_pos
      have := s.nine_le_room
      simp only [PiLp.zero_apply]
      linarith⟩ (by norm_num)⟩
  rw [h5.closure_interior_eq_closure_of_nonempty_interior h6]
  exact subset_closure hp

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- Points of a handle where the function is one are limits of points in the exchange room. -/
theorem AlignedField.mem_closure_exchangeRoom (N : AlignedField F A H P ν ε δ μ B)
    (s : FineScale w d) (hB : s.right + s.room ≤ B) (j : Fin g ⊕ Fin g)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : s.roomPart p = 1) :
    N.handle j p ∈ closure (N.exchangeRoom s) := by
  have h1 {q : EuclideanSpace ℝ (Fin 3)} (hq : s.roomPart q = 1) : q ∈ ball 0 B :=
    ball_subset_ball hB (s.roomBox_subset (s.tsupport_roomPart_subset
      (subset_tsupport _ (hq.trans_ne one_ne_zero))))
  have h2 {q : EuclideanSpace ℝ (Fin 3)} (hq : s.roomPart q = 1) : q ∈ (N.handle j).source :=
    (N.isScaled j).source_eq ▸ h1 hq
  refine closure_mono ?_ (((N.handle j).continuousAt (h2 hp)).continuousWithinAt.mem_closure_image
    (s.mem_closure_interior hp))
  rintro _ ⟨q, hq, rfl⟩
  have h3 : q ∈ {p | s.roomPart p = 1} := interior_subset hq
  rw [exchangeRoom, mem_interior_iff_mem_nhds, ← (N.handle j).map_nhds_eq (h2 h3), mem_map]
  filter_upwards [mem_interior_iff_mem_nhds.1 hq] with q' hq'
  exact (N.roomCutoff_handle s j (h1 hq')).trans hq'

end Room

namespace AlignedField

variable {Y : Type} {S : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) Y} {ι : S → Y}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set Y} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} (N : AlignedField F A H P ν ε δ μ B)

variable {N} in
/-- The frame of the field of such an end is opposite to that of the data. -/
theorem IsOwnEnd.areOpposite {m : Y → Fin 3 → ℝ} {r : ℝ} {G : ExactField o} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} {v : V} {β : (Q.datum v).ZeroTerm}
    {y : MonopoleFloer.Field Y} {x : (Q.datum v).Limit} {H₁ : Type} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    {e : MovedEnd H₁ (Completion (SmoothSection (Q.datum v).pairs))}
    (h : N.IsOwnEnd m r G β y x e) (hm : Q.direction = m) :
    AreOpposite (Y := Y) G.frame (Q.datum v).frame (fun q => G.vector (m q) q) (Q.datum v).field
      0 0 where
  frame := h.frame_eq
  field := funext fun (q : Y) => by
    change ∑ k, Q.direction q k • Q.frame v k q = -∑ k, m q k • G.frame k q
    simp [h.frame_eq, hm]
  perturbation _ := Prod.ext (neg_neg 0).symm neg_zero.symm

variable [MeasurableSpace Y] [BorelSpace Y] (s : FineScale w d)

/-- **An end that arrives at a stop with the static curve `X`.** In a gauge `γ`, which is one where
two copies exchange their fields, its monopole `y` is near an explicit pair `(A, φ)` along `X`. In
the exchange this is the pair of `N`. The coupling is that of `X`, up to `C / √r`. -/
structure IsArrivedEnd (m : Y → Fin 3 → ℝ) (r C δ₁ : ℝ) (G : ExactField o) (Z : StripSize g)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} {v : V}
    (β : (Q.datum v).ZeroTerm) (X : WideCurve Y g) (y : MonopoleFloer.Field Y)
    (x : (Q.datum v).Limit) (e : MovedEnd (IntervalFunctions g Z.α Z.β)
      (Completion (SmoothSection (Q.datum v).pairs))) : Prop extends N.IsOwnEnd m r G β y x e where
  exists_gauge : ∃ γ ∈ gaugeGroup Y, (∀ q ∈ N.exchangeRoom s, γ q = 1) ∧
    ∃ y₁ : MonopoleFloer.Field Y, gaugeField G.isFrame (fun q => G.vector (m q) q) γ y₁ = y ∧
    (∃ (A φ : Y → ℍ[ℝ]) (V : Y → SpinorPair), IsNearbyMean G.frame (1 / 64) δ₁ √r A φ V y₁ ∧
      X.IsNear G.isFrame (fun q => G.vector (m q) q) (1 / 2) vortexProfile δ₁ √r (fun _ => A)
        (fun _ => φ) ∧
      ∀ j p, s.roomPart p = 1 → (A (N.handle j p), φ (N.handle j p)) =
        N.exchangePair s vortexProfile j.isLeft (m (N.handle j 0)) √r p) ∧
    ∃ s₁ : CoupledEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection (Q.datum v).pairs)),
      s₁.β₁ = e.β₁ ∧ s₁.β₂ = e.β₂ ∧
      X.IsStaticEnd G.isFrame (fun q => G.vector (m q) q) Z vortexProfile Z.cutoff √r
        (fun q => imQ (y₁.1 q)) y₁.2
        (fun V => (Q.datum v).oppositePath γ (turnBack (fun _ => N.exchangeUnit G.field)
          (N.exchangeUnit (N.inFrame G).field) 1 V)) (oppositeOperator ((Q.datum v).green β)) s₁ ∧
      ‖e.n - s₁.n‖ ≤ C / √r ∧ ‖e.n' - s₁.n'‖ ≤ C / √r

end AlignedField

end SeibergWitten.HeegaardPlug
