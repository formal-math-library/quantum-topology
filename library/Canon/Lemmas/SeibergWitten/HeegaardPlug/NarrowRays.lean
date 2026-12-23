/-
The exchange of two copies of a plug takes place near the rays of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayCurves
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveExchange

/-!
# Curves near the rays of the handles

The holomorphic curves in a plug with functions on a wide strip go along the rays of the handles. In
a narrow tube about such a curve the fields are exchanged near the rays only.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_mem_tube`: the places of the exchange.
-/

open Manifold Metric SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ}

/-- **In a narrow tube** about a curve over the rays the fields are exchanged near the rays only,
where functions on the wide strip have values. For this the tube over a closed set `C` has to be in
an open set `O`, which depends on the radius `r` about the rays only. -/
theorem AlignedField.exists_mem_tube (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d)
    (hε : 0 < ε) (hB : s.right + s.room ≤ B) {r : ℝ} (hr : 0 < r) :
    ∃ C O : Set M, IsClosed C ∧ IsOpen O ∧ C ⊆ O ∧
      ∀ {Z : StripSize g} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
        {u : (y : M) → TangentSpace (𝓡 3) y} {X : WideCurve M g}, N.IsRayCurve s Z he u X →
      (∀ t y, ‖X.σ t y‖ < X.d → X.σ (X.foot (t, y)).1 (X.foot (t, y)).2 = 0 ∧
        ((X.foot (t, y)).2 ∈ C → y ∈ O)) →
      ∀ (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)}, p ∈ ball 0 (s.right + s.room) →
        ∀ t, ‖X.σ t (N.handle j p)‖ < X.d → X.IsOverStrip Z (X.foot (t, N.handle j p)) →
          Real.cos (N.exchangeAngle s (N.handle j p)) ≠ 0 →
            p 0 ∈ Icc (s.strip - 4) (s.right + 3 / 4 * s.room) ∧ p 1 ^ 2 + p 2 ^ 2 ≤ r ^ 2 := by
  set D : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 (s.right + s.room)
  set K : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | s.strip - 4 * (1 - 2 * ε) ≤ p 0 ∧ p 1 = 0 ∧ p 2 = 0}
  set U : Set (EuclideanSpace ℝ (Fin 3)) := {p | s.strip - 4 < p 0 ∧ p 1 ^ 2 + p 2 ^ 2 < r ^ 2}
  have hs (j : Fin g ⊕ Fin g) : D ⊆ (N.handle j).source :=
    (N.isScaled j).source_eq ▸ ball_subset_ball hB
  have hc (i : Fin 3) : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i := by fun_prop
  have hK : IsClosed K := (isClosed_le continuous_const (hc 0)).inter
    ((isClosed_eq (hc 1) continuous_const).inter (isClosed_eq (hc 2) continuous_const))
  have hU : IsOpen U := (isOpen_lt continuous_const (hc 0)).inter
    (isOpen_lt (((hc 1).pow 2).add ((hc 2).pow 2)) continuous_const)
  have hKU : K ⊆ U := fun p hp => ⟨by linarith [hp.1], by simpa [hp.2.1, hp.2.2] using pow_pos hr 2⟩
  have ho {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V) :
      IsOpen (⋃ j, N.handle j '' (D ∩ V)) :=
    isOpen_iUnion fun j => (N.handle j).isOpen_image_of_subset_source (isOpen_ball.inter hV)
      (inter_subset_left.trans (hs j))
  have hi {i j : Fin g ⊕ Fin g} {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ D)
      (hq : q ∈ (N.handle j).source) (hpq : N.handle i p = N.handle j q) : p = q := by
    obtain rfl | hij := eq_or_ne i j
    · exact (N.handle i).injOn (hs i hp) hq hpq
    · exact (disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source (hs i hp)))
        (.inl (hpq ▸ (N.handle j).map_source hq))).elim
  refine ⟨(⋃ j, N.handle j '' (D ∩ Kᶜ))ᶜ, (tsupport fun y => Real.cos (N.exchangeAngle s y))ᶜ ∪
    ⋃ j, N.handle j '' (D ∩ U), (ho hK.isOpen_compl).isClosed_compl,
    (isClosed_tsupport _).isOpen_compl.union (ho hU),
    fun y hy => or_iff_not_imp_left.2 fun hy' => ?_,
    fun {Z e he u X} h hX j p hp t ht hZ hcos => ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (N.tsupport_cos_exchangeAngle_subset s hB (not_not.1 hy'))
    have h2 := (N.core (s.right + s.room) j).map_target hj
    rw [N.source_core hB] at h2
    have h3 : N.handle j ((N.core (s.right + s.room) j).symm y) = y :=
      (N.core (s.right + s.room) j).right_inv hj
    exact mem_iUnion.2 ⟨j, _, ⟨h2, hKU (by_contra fun h4 =>
      hy (mem_iUnion.2 ⟨j, _, ⟨h2, h4⟩, h3⟩))⟩, h3⟩
  · obtain ⟨h2, h3⟩ := hX t _ ht
    obtain ⟨i, b, h4, h5⟩ := hZ
    obtain h6 | h6 := h3 fun h6 => by
      obtain ⟨k, q, hq, h7⟩ := mem_iUnion.1 h6
      obtain ⟨x, r', hr', h8⟩ | ⟨h8, -⟩ := h.cases h2 h4 ⟨_, h5⟩
      · have h9 : 0 < r' := by
          linarith [hr'.1, s.hasLongRay.one_le, s.nine_le_room,
            show s.strip = s.start + 5 * s.room / 8 from rfl]
        obtain rfl := hi hq.1 (N.axis_mem_source (edgeHandle i x)
          (abs_lt.2 ⟨by linarith [s.right_pos, s.room_pos], hr'.2.trans_le hB⟩)) (h7.trans h8.symm)
        exact hq.2 ⟨hr'.1.le, rfl, rfl⟩
      · exact h8 k ⟨q, hq.1, h7⟩
    · exact (h6 (subset_tsupport _ hcos)).elim
    · obtain ⟨k, q, hq, h7⟩ := mem_iUnion.1 h6
      obtain rfl := hi hq.1 (hs j hp) h7
      refine ⟨⟨hq.2.1.le, ?_⟩, hq.2.2.le⟩
      rw [N.exchangeAngle_handle s j (ball_subset_ball hB hp)] at hcos
      refine (s.mem_of_mem_tsupport (subset_tsupport _ fun h8 => hcos ?_)).1.2
      rw [h8, sub_zero, mul_one, Real.cos_pi_div_two]

end SeibergWitten.HeegaardPlug
