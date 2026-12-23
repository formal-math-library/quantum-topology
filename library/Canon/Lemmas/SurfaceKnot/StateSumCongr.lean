/-
The state sum at a time depends only on the surface of that time.
-/
import Canon.Lemmas.SurfaceKnot.Colouring

/-!
# The state sum depends only on the member of the family

Two families with the same member at two times have the same colourings, colours and state sums
there.

## Main results

* `SurfaceKnot.Family.stateSum_congr`: the state sums are equal.
-/

noncomputable section

open Set Filter Topology unitInterval Quandles

namespace SurfaceKnot

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} {e e' : Family A} {t t' R : ℝ}
  (h : e.toFun t = e'.toFun t') {X : Type*} [Quandle X]

include h

theorem surface_congr : e.surface t = e'.surface t' := by rw [surface, h]; rfl

theorem normal_congr (a : M) : e.normal t a = e'.normal t' a := by
  simp only [normal, shadowTangent, h]

theorem above_congr (a : M) : e.above t a = e'.above t' a := by
  simp only [above, shadow, level, h]

theorem triples_congr : e.triples t = e'.triples t' := by
  simp only [triples, IsMultiple, shadow, level, h]

theorem detour_congr (a : M) (R δ ε : ℝ) : e.detour t a R δ ε = e'.detour t' a R δ ε := by
  ext1 s
  have hh : e.detourHeight t a R s = e'.detourHeight t' a R s := by
    simp only [detourHeight, level, h]
  have hshift : ∀ x, e.detourShift t a δ ε x = e'.detourShift t' a δ ε x := fun x => by
    unfold detourShift
    by_cases hf : (e.above t a).Finite
    · have hf' : (e'.above t' a).Finite := above_congr h a ▸ hf
      rw [dif_pos hf, dif_pos hf']
      have hset : hf.toFinset = hf'.toFinset := Finset.ext fun d => by simp [above_congr h]
      rw [hset]
      exact Finset.sum_congr rfl fun d _ => by rw [normal_congr h, level, level, h]
    · have hf' : ¬ (e'.above t' a).Finite := above_congr h a ▸ hf
      rw [dif_neg hf, dif_neg hf']
  show lift _ _ = lift _ _
  rw [shadow, shadow, h, hshift, hh]

/-- The same legs, seen in the other family. -/
def congrLeg (γ : Leg (e.surface t) R) : Leg (e'.surface t') R :=
  ⟨γ.1, surface_congr h ▸ γ.2⟩

theorem joined_congrLeg {γ γ' : Leg (e.surface t) R} (hj : Joined γ γ') :
    Joined (congrLeg h γ) (congrLeg h γ') :=
  hj.map (Continuous.subtype_mk continuous_subtype_val fun γ => surface_congr h ▸ γ.2)

/-- A colouring, seen in the other family. -/
def Colouring.congr (K : e'.Colouring t' R X) : e.Colouring t R X where
  toFun γ := K.toFun (congrLeg h γ)
  joined _ _ hj := K.joined _ _ (joined_congrLeg h hj)
  meridian_rule a u hu := by
    have htan : A.tangent (e.toFun t) a = A.tangent (e'.toFun t') a := by rw [h]
    filter_upwards [K.meridian_rule a u (by rw [← htan]; exact hu)] with ε hε p q α β h₁ h₂ h₃
    have hc : ∀ {γ}, IsLeg (e.surface t) R γ → IsLeg (e'.surface t') R γ := fun hγ =>
      surface_congr h ▸ hγ
    have hpt : e'.toFun t' a = e.toFun t a := by rw [h]
    have hcast : e'.toFun t' a + ε • u = e.toFun t a + ε • u := by rw [hpt]
    have hmer : ∀ s, e'.meridian t' a u ε s = e.meridian t a u ε s := fun s => by
      simp [meridian, circleLoop, meridianPartner, h]
    have hseg : ∀ s, Path.segment (e'.toFun t' a) (e'.toFun t' a + ε • u) s =
        Path.segment (e.toFun t a) (e.toFun t a + ε • u) s := fun s => by
      simp [Path.segment, hpt]
    have E1 : ((α.cast rfl hcast).trans (β.cast hcast rfl)).toContinuousMap =
        (α.trans β).toContinuousMap := by
      ext1 s; simp [Path.trans_apply]
    have E2 : ((α.cast rfl hcast).trans ((e'.meridian t' a u ε).trans
        (β.cast hcast rfl))).toContinuousMap =
          (α.trans ((e.meridian t a u ε).trans β)).toContinuousMap := by
      ext1 s; simp [Path.trans_apply, hmer]
    have E3 : ((Path.segment (e'.toFun t' a) (e'.toFun t' a + ε • u)).trans
        (β.cast hcast rfl)).toContinuousMap =
          ((Path.segment (e.toFun t a) (e.toFun t a + ε • u)).trans β).toContinuousMap := by
      ext1 s; simp [Path.trans_apply, hseg]
    have key := @hε p q (α.cast rfl hcast) (β.cast hcast rfl) (E1 ▸ hc h₁) (E2 ▸ hc h₂)
      (E3 ▸ hc h₃)
    have hsub : ∀ {γ γ' : C(I, E4)} {hγ : IsLeg (e.surface t) R γ}
        {hγ' : IsLeg (e'.surface t') R γ'}, γ' = γ →
          K.toFun ⟨γ', hγ'⟩ = K.toFun (congrLeg h ⟨γ, hγ⟩) := fun he =>
      congrArg K.toFun (Subtype.ext he)
    rwa [hsub E1 (hγ := h₁), hsub E2 (hγ := h₂), hsub E3 (hγ := h₃)] at key

/-- The colourings of the two families correspond. -/
def colouringCongr : e'.Colouring t' R X ≃ e.Colouring t R X where
  toFun := Colouring.congr h
  invFun := Colouring.congr h.symm
  left_inv _ := rfl
  right_inv _ := rfl

theorem hasColour_congr (K : e'.Colouring t' R X) (a : M) :
    (Colouring.congr h K).HasColour a = K.HasColour a := by
  funext x
  refine propext (eventually_congr (.of_forall fun δ => eventually_congr (.of_forall fun ε => ?_)))
  constructor
  · rintro ⟨hl, hx⟩
    refine ⟨by rw [← detour_congr h, ← surface_congr h]; exact hl, ?_⟩
    rw [← hx]
    exact congrArg K.toFun (Subtype.ext (detour_congr h a R δ ε).symm)
  · rintro ⟨hl, hx⟩
    refine ⟨by rw [detour_congr h, surface_congr h]; exact hl, ?_⟩
    rw [← hx]
    exact congrArg K.toFun (Subtype.ext (detour_congr h a R δ ε))

variable [Nonempty X] {G : Type*} [CommGroup G] (θ : X → X → X → G)

/-- **The state sum depends only on the member.** -/
theorem stateSum_congr : e.stateSum θ t R = e'.stateSum θ t' R := by
  refine (finsum_eq_of_bijective (colouringCongr h) (Equiv.bijective _) fun K => ?_).symm
  rw [triples_congr h]
  congr 1
  refine finprod_mem_congr rfl fun p _ => ?_
  have hc : ∀ a, (colouringCongr h K).colour a = K.colour a := fun a =>
    congrArg Classical.epsilon (hasColour_congr h K a)
  simp only [tripleWeight, tripleSign, normal_congr h, hc]

end Family

end SurfaceKnot
