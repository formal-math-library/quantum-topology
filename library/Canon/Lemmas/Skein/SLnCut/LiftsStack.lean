/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.Lifts
import Canon.Lemmas.SLnSkein.Union

/-!
# The lifts of two webs at separated heights

Let a web `W` be the union of a web `W₁` at positive heights and a web `W₂` at negative heights,
both with lifts along a cut map.  Then the lifts of `W` are the unions of a lift of `W₁` and a
lift of `W₂`, each union is a stack, and so the sum of the classes of the lifts of `W` is the
product of the two sums.

## Main statements

* `Skein.IsCutMap.lifts_nonempty_of_union`: the union has lifts.
* `Skein.IsCutMap.finsum_lifts_mk_union`: the sum over its lifts is the product of the sums.
-/

open scoped Manifold ContDiff
open Set

universe u

noncomputable section

namespace Skein

namespace FramedWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ}

/-- The points of a union of webs are the points of the webs. -/
theorem carrier_union {U U₁ U₂ : FramedWeb I S n} (h : U.frames = U₁.frames ∪ U₂.frames) :
    U.carrier = U₁.carrier ∪ U₂.carrier := by
  simp only [carrier, h, image_union]

end FramedWeb

namespace IsCutMap

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {pr : S₀ → S} {A : Set S} {n : ℕ}
  {W₁ W₂ W : FramedWeb (𝓡∂ 2) S n}

/-- The union of lifts of two webs at separated heights is a lift of the union. -/
theorem exists_lift_union (hj : IsCutMap pr A) (h₁ : ∀ z ∈ W₁.carrier, 0 < z.2)
    (h₂ : ∀ z ∈ W₂.carrier, z.2 < 0) (hf : W.frames = W₁.frames ∪ W₂.frames)
    (hv : W.vertices = W₁.vertices ∪ W₂.vertices)
    (hs : ∀ k, W.states k = W₁.states k ∪ W₂.states k)
    {V₁ V₂ : FramedWeb (𝓡∂ 2) S₀ n} (hV₁ : V₁ ∈ W₁.lifts pr) (hV₂ : V₂ ∈ W₂.lifts pr) :
    ∃ V ∈ W.lifts pr, V.frames = V₁.frames ∪ V₂.frames ∧
      V.vertices = V₁.vertices ∪ V₂.vertices ∧ ∀ k, V.states k = V₁.states k ∪ V₂.states k := by
  obtain ⟨V, hVf, hVv, hVs⟩ := FramedWeb.exists_union (U₁ := V₁) (U₂ := V₂)
    (fun z hz => h₁ (Prod.map pr id z) ((hj.mem_carrier_of_mem_lifts hV₁).1 hz))
    (fun z hz => h₂ (Prod.map pr id z) ((hj.mem_carrier_of_mem_lifts hV₂).1 hz))
  refine ⟨V, ⟨by rw [hVf, hV₁.1, hV₂.1, hf, preimage_union],
    by rw [hVv, hV₁.2.1, hV₂.2.1, hv, preimage_union], fun k p hp => ?_,
    fun k x y t hxy => ?_⟩, hVf, hVv, hVs⟩
  · rw [hVs, hs, mem_union, mem_union]
    exact or_congr (hV₁.2.2.1 k p hp) (hV₂.2.2.1 k p hp)
  · rw [hVs, mem_union, mem_union]
    exact or_congr (hV₁.2.2.2 k x y t hxy) (hV₂.2.2.2 k x y t hxy)

/-- The union of two webs with lifts, at separated heights, has lifts. -/
theorem lifts_nonempty_of_union (hj : IsCutMap pr A) (h₁ : ∀ z ∈ W₁.carrier, 0 < z.2)
    (h₂ : ∀ z ∈ W₂.carrier, z.2 < 0) (hf : W.frames = W₁.frames ∪ W₂.frames)
    (hv : W.vertices = W₁.vertices ∪ W₂.vertices)
    (hs : ∀ k, W.states k = W₁.states k ∪ W₂.states k)
    (hne₁ : (W₁.lifts pr).Nonempty) (hne₂ : (W₂.lifts pr).Nonempty) :
    (W.lifts pr).Nonempty := by
  obtain ⟨V₁, hV₁⟩ := hne₁
  obtain ⟨V₂, hV₂⟩ := hne₂
  obtain ⟨V, hV, -⟩ := hj.exists_lift_union h₁ h₂ hf hv hs hV₁ hV₂
  exact ⟨V, hV⟩

/-- The states of a lift of a web `W` on the points over a part `U` of `W` whose states are those
of `W` on its points form a lift of `U`, if `U` has a lift. -/
theorem exists_lift_part (hj : IsCutMap pr A) {U : FramedWeb (𝓡∂ 2) S n}
    (hU : (U.lifts pr).Nonempty) (hsub : U.carrier ⊆ W.carrier)
    (hs : ∀ k, ∀ q ∈ U.carrier, q ∈ U.states k ↔ q ∈ W.states k)
    {V : FramedWeb (𝓡∂ 2) S₀ n} (hV : V ∈ W.lifts pr) :
    ∃ V' ∈ U.lifts pr, ∀ k p, p ∈ V'.states k ↔
      p ∈ V.states k ∧ Prod.map pr id p ∈ U.carrier := by
  obtain ⟨U₀, hU₀⟩ := hU
  obtain ⟨V', hf, hv, hst⟩ := U₀.exists_withStates
    (T := fun k => {p | p ∈ V.states k ∧ Prod.map pr id p ∈ U.carrier})
    (fun k p hp => ⟨(hj.mem_carrier_of_mem_lifts hU₀).2 hp.2, (V.states_subset hp.1).2⟩)
    (fun p hp hb => by
      have hpU := (hj.mem_carrier_of_mem_lifts hU₀).1 hp
      obtain ⟨k, hk, hku⟩ :=
        V.existsUnique_states ((hj.mem_carrier_of_mem_lifts hV).2 (hsub hpU)) hb
      exact ⟨k, ⟨hk, hpU⟩, fun k' hk' => hku k' hk'.1⟩)
  refine ⟨V', ⟨hf.trans hU₀.1, hv.trans hU₀.2.1, fun k p hp => ?_, fun k x y t hxy => ?_⟩,
    fun k p => by rw [hst]; rfl⟩
  · rw [hst]
    constructor
    · rintro ⟨hk, hpU⟩
      exact (hs k _ hpU).2 ((hV.2.2.1 k p hp).1 hk)
    · intro hk
      have hpU := (U.states_subset hk).1
      exact ⟨(hV.2.2.1 k p hp).2 ((hs k _ hpU).1 hk), hpU⟩
  · rw [hst]
    show (x, t) ∈ V.states k ∧ (pr x, t) ∈ U.carrier ↔ (y, t) ∈ V.states k ∧ (pr y, t) ∈ U.carrier
    rw [hV.2.2.2 k x y t hxy, hxy]

variable {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {R : Type*} [CommRing R] {v : Rˣ}

/-- **The lifts of a stack.**  The sum of the classes of the lifts of a union of two webs at
separated heights, both with lifts, is the product of the sums for the two webs. -/
theorem finsum_lifts_mk_union (hj : IsCutMap pr A) (h₁ : ∀ z ∈ W₁.carrier, 0 < z.2)
    (h₂ : ∀ z ∈ W₂.carrier, z.2 < 0) (hf : W.frames = W₁.frames ∪ W₂.frames)
    (hv : W.vertices = W₁.vertices ∪ W₂.vertices)
    (hs : ∀ k, W.states k = W₁.states k ∪ W₂.states k)
    (hne₁ : (W₁.lifts pr).Nonempty) (hne₂ : (W₂.lifts pr).Nonempty) :
    ∑ᶠ V ∈ W.lifts pr, StatedSLnSkein.mk o₀ R v V =
      (∑ᶠ V ∈ W₁.lifts pr, StatedSLnSkein.mk o₀ R v V) *
        ∑ᶠ V ∈ W₂.lifts pr, StatedSLnSkein.mk o₀ R v V := by
  classical
  have hsep : ∀ q ∈ W₁.carrier, q ∉ W₂.carrier := fun q hq hq' => lt_asymm (h₁ q hq) (h₂ q hq')
  have hcar : W.carrier = W₁.carrier ∪ W₂.carrier := FramedWeb.carrier_union hf
  choose U hU hUf hUv hUs using fun x : W₁.lifts pr × W₂.lifts pr =>
    hj.exists_lift_union h₁ h₂ hf hv hs x.1.2 x.2.2
  have hmk : ∀ x, StatedSLnSkein.mk o₀ R v (U x) =
      StatedSLnSkein.mk o₀ R v x.1.1 * StatedSLnSkein.mk o₀ R v x.2.1 := fun x =>
    ((map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel R (.inr (.inr (.inr ⟨x.1.1, x.2.1, U x,
      ⟨x.1.1, x.2.1, .refl _, .refl _,
        fun z hz => h₁ (Prod.map pr id z) ((hj.mem_carrier_of_mem_lifts x.1.2).1 hz),
        fun z hz => h₂ (Prod.map pr id z) ((hj.mem_carrier_of_mem_lifts x.2.2).1 hz),
        hUf x, hUv x, hUs x⟩, rfl, rfl⟩))))).symm
  let Φ : W₁.lifts pr × W₂.lifts pr → W.lifts pr := fun x => ⟨U x, hU x⟩
  have hΦ : Function.Bijective Φ := by
    constructor
    · intro x y hxy
      have he : U x = U y := congrArg Subtype.val hxy
      have hk : ∀ k p, p ∈ x.1.1.states k ∨ p ∈ x.2.1.states k ↔
          p ∈ y.1.1.states k ∨ p ∈ y.2.1.states k := fun k p => by
        rw [← mem_union, ← mem_union, ← hUs, ← hUs, he]
      refine Prod.ext (Subtype.ext (FramedWeb.ext (x.1.2.1.trans y.1.2.1.symm)
        (x.1.2.2.1.trans y.1.2.2.1.symm) ?_)) (Subtype.ext (FramedWeb.ext
        (x.2.2.1.trans y.2.2.1.symm) (x.2.2.2.1.trans y.2.2.2.1.symm) ?_)) <;>
        funext k <;> ext p <;> constructor <;> intro hp
      · exact ((hk k p).1 (Or.inl hp)).resolve_right fun h => hsep _
          ((hj.mem_carrier_of_mem_lifts x.1.2).1 (x.1.1.states_subset hp).1)
          ((hj.mem_carrier_of_mem_lifts y.2.2).1 (y.2.1.states_subset h).1)
      · exact ((hk k p).2 (Or.inl hp)).resolve_right fun h => hsep _
          ((hj.mem_carrier_of_mem_lifts y.1.2).1 (y.1.1.states_subset hp).1)
          ((hj.mem_carrier_of_mem_lifts x.2.2).1 (x.2.1.states_subset h).1)
      · exact ((hk k p).1 (Or.inr hp)).resolve_left fun h => hsep _
          ((hj.mem_carrier_of_mem_lifts y.1.2).1 (y.1.1.states_subset h).1)
          ((hj.mem_carrier_of_mem_lifts x.2.2).1 (x.2.1.states_subset hp).1)
      · exact ((hk k p).2 (Or.inr hp)).resolve_left fun h => hsep _
          ((hj.mem_carrier_of_mem_lifts x.1.2).1 (x.1.1.states_subset h).1)
          ((hj.mem_carrier_of_mem_lifts y.2.2).1 (y.2.1.states_subset hp).1)
    · rintro ⟨V, hV⟩
      obtain ⟨V₁, hV₁, hV₁s⟩ := hj.exists_lift_part hne₁ (hcar ▸ subset_union_left)
        (fun k q hq => by
          rw [hs, mem_union]
          exact ⟨Or.inl, fun h => h.resolve_right fun h' =>
            hsep q hq (W₂.states_subset h').1⟩) hV
      obtain ⟨V₂, hV₂, hV₂s⟩ := hj.exists_lift_part hne₂ (hcar ▸ subset_union_right)
        (fun k q hq => by
          rw [hs, mem_union]
          exact ⟨Or.inr, fun h => h.resolve_left fun h' =>
            hsep q (W₁.states_subset h').1 hq⟩) hV
      refine ⟨(⟨V₁, hV₁⟩, ⟨V₂, hV₂⟩), Subtype.ext (FramedWeb.ext ((hU _).1.trans hV.1.symm)
        ((hU _).2.1.trans hV.2.1.symm) ?_)⟩
      funext k
      ext p
      rw [hUs, mem_union]
      refine ⟨fun h => h.elim (fun h => ((hV₁s k p).1 h).1) (fun h => ((hV₂s k p).1 h).1),
        fun h => ?_⟩
      have hp := (hj.mem_carrier_of_mem_lifts hV).1 (V.states_subset h).1
      rw [hcar] at hp
      exact hp.imp (fun hp => (hV₁s k p).2 ⟨h, hp⟩) fun hp => (hV₂s k p).2 ⟨h, hp⟩
  have := (hj.finite_lifts W₁).fintype
  have := (hj.finite_lifts W₂).fintype
  have := (hj.finite_lifts W).fintype
  rw [← finsum_set_coe_eq_finsum_mem, ← finsum_set_coe_eq_finsum_mem,
    ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective Φ hΦ _ _ fun x => (hmk x).symm).symm

end IsCutMap

end Skein
