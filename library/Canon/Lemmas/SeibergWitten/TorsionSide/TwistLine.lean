/-
Values along the twists at one circle.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Centre

/-!
# Values along twists

The exterior of a link, an auxiliary knot and a circle is filled at the circle by no turn, one
turn and two turns, and then at the knot.  With signs coherent along the twists the three centred
values are in arithmetic progression: by the crossing identity each differs from the next by the
value of the longitudinal filling, which enters once.  Neither a band nor a gluing is needed.

## Main results

* `SeibergWitten.TorsionSide.Centring.value_progression`: the progression.
-/

open GroupRing AddMonoidAlgebra

noncomputable section

namespace SeibergWitten.TorsionSide

universe u v w

attribute [local instance] TorusSystem.addCommGroupH

namespace Centring

open SeibergWitten.TorsionSide.Valuation

variable {𝒯 : TorusSystem.{u, v, w}} (Θ : Centring 𝒯) (J : Valuation 𝒯) {Z : 𝒯.Piece}
  {π : 𝒯.H Z →+ ℤ × (ℤ × ℤ)}

/-- A filling along a slope shifts the centre of the link class. -/
theorem centre_slopeFilling {slope : ℤ × ℤ →+ ℤ} (S : SlopeFilling Z π slope) :
    Θ.centre S.piece S.meridianHom =
      Θ.centre Z ((AddMonoidHom.fst ℤ (ℤ × ℤ)).comp π) + 2 * S.fillingShift := by
  have h := Θ.centre_fill S.filling S.meridianHom
  rw [SlopeFilling.meridianHom, AddMonoidHom.comp_assoc, S.proj_comp,
    ← AddMonoidHom.comp_assoc] at h
  have hcore : ((AddMonoidHom.fst ℤ ℤ).comp S.proj) (𝒯.core S.filling) = 0 := by
    simp [S.proj_core]
  rw [show (AddMonoidHom.fst ℤ ℤ).comp ((AddMonoidHom.id ℤ).prodMap slope) =
    AddMonoidHom.fst ℤ (ℤ × ℤ) from rfl, hcore, add_zero] at h
  exact h.symm

/-- The signed translated series of a filling along a slope, by the centred value after the
auxiliary knot is filled. -/
private theorem doubledSeries_slopeFilling {slope : ℤ × ℤ →+ ℤ} (S : SlopeFilling Z π slope)
    {M : 𝒯.Piece} (f : 𝒯.Filling S.piece M) {c : 𝒯.H M →+ ℤ}
    (hc : c.comp (𝒯.fillIncl f) = S.meridianHom) {k : ℤ} (hk : c (𝒯.core f) = k) (s : ℤˣ) :
    HahnSeries.single (Θ.centre Z ((AddMonoidHom.fst ℤ (ℤ × ℤ)).comp π)) (1 : ℤ) *
        doubledSeries (seriesAction (single S.fillingShift (S.fillingSign : ℤ))
          (S.defect J 0)) =
      HahnSeries.single 0 ((S.fillingSign * 𝒯.fillSign f * s : ℤˣ) : ℤ) * factor k *
        (HahnSeries.single 0 (s : ℤ) * Θ.value J M c) := by
  have hadm : 𝒯.IsAdmissible S.piece S.meridianHom := by
    rw [show S.meridianHom = (sliceLevel 1 (0 : ℤ →+ ℤ)).comp S.proj from
      AddMonoidHom.ext fun x => by simp [SlopeFilling.meridianHom]]
    exact S.isAdmissible 1 0 (by simp)
  have h := value_of_fill (Z := Θ) (J := J) f c (by rwa [hc])
  rw [hc, hk, value, Θ.centre_slopeFilling S] at h
  rw [defect_zero, doubledSeries_seriesAction (J.isFiniteBelow_valueAlong hadm), doubleHom_single,
    ← mul_assoc, HahnSeries.single_mul_single, one_mul,
    show HahnSeries.single (Θ.centre Z ((AddMonoidHom.fst ℤ (ℤ × ℤ)).comp π) + 2 * S.fillingShift)
        (S.fillingSign : ℤ) = HahnSeries.single 0 (S.fillingSign : ℤ) * HahnSeries.single
          (Θ.centre Z ((AddMonoidHom.fst ℤ (ℤ × ℤ)).comp π) + 2 * S.fillingShift) (1 : ℤ) by
      rw [HahnSeries.single_mul_single, zero_add, mul_one],
    mul_assoc, h]
  have hs : HahnSeries.single (0 : ℤ) ((S.fillingSign * 𝒯.fillSign f * s : ℤˣ) : ℤ) *
      HahnSeries.single 0 (s : ℤ) =
        HahnSeries.single 0 (S.fillingSign : ℤ) * HahnSeries.single 0 (𝒯.fillSign f : ℤ) := by
    rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, ← Units.val_mul,
      ← Units.val_mul, mul_assoc _ s s, Int.units_mul_self, mul_one]
  linear_combination -(factor k * Θ.value J M c) * hs

/-- **Values along twists are in arithmetic progression.** -/
theorem value_progression (hZ : SlopeFilling.NearlyAdmissible π) (q : ℤ)
    (S₀ : SlopeFilling Z π (AddMonoidHom.snd ℤ ℤ))
    (S₁ : SlopeFilling Z π (AddMonoidHom.snd ℤ ℤ - q • AddMonoidHom.fst ℤ ℤ))
    (S₂ : SlopeFilling Z π (AddMonoidHom.snd ℤ ℤ - (2 * q) • AddMonoidHom.fst ℤ ℤ))
    (Sinf : SlopeFilling Z π (AddMonoidHom.fst ℤ ℤ)) {M₀ M₁ M₂ : 𝒯.Piece}
    (f₀ : 𝒯.Filling S₀.piece M₀) (f₁ : 𝒯.Filling S₁.piece M₁) (f₂ : 𝒯.Filling S₂.piece M₂)
    {c₀ : 𝒯.H M₀ →+ ℤ} {c₁ : 𝒯.H M₁ →+ ℤ} {c₂ : 𝒯.H M₂ →+ ℤ}
    (hc₀ : c₀.comp (𝒯.fillIncl f₀) = S₀.meridianHom)
    (hc₁ : c₁.comp (𝒯.fillIncl f₁) = S₁.meridianHom)
    (hc₂ : c₂.comp (𝒯.fillIncl f₂) = S₂.meridianHom) {k : ℤ} (hk : k ≠ 0)
    (hk₀ : c₀ (𝒯.core f₀) = k) (hk₁ : c₁ (𝒯.core f₁) = k) (hk₂ : c₂ (𝒯.core f₂) = k)
    {s₀ s₁ s₂ : ℤˣ}
    (hs₁ : S₁.fillingSign * 𝒯.fillSign f₁ * s₁ = S₀.fillingSign * 𝒯.fillSign f₀ * s₀)
    (hs₂ : S₂.fillingSign * 𝒯.fillSign f₂ * s₂ = S₀.fillingSign * 𝒯.fillSign f₀ * s₀) :
    HahnSeries.single 0 (s₀ : ℤ) * Θ.value J M₀ c₀ +
        HahnSeries.single 0 (s₂ : ℤ) * Θ.value J M₂ c₂ =
      HahnSeries.single 0 (s₁ : ℤ) * Θ.value J M₁ c₁ +
        HahnSeries.single 0 (s₁ : ℤ) * Θ.value J M₁ c₁ := by
  have hfin : ∀ {slope : ℤ × ℤ →+ ℤ} (S : SlopeFilling Z π slope),
      IsFiniteBelow (AddMonoidHom.id ℤ)
        (seriesAction (single S.fillingShift (S.fillingSign : ℤ)) (S.defect J 0)) :=
    fun S => by
      rw [defect_zero]
      refine (J.isFiniteBelow_valueAlong ?_).seriesAction _
      rw [show S.meridianHom = (sliceLevel 1 (0 : ℤ →+ ℤ)).comp S.proj from
        AddMonoidHom.ext fun x => by simp [SlopeFilling.meridianHom]]
      exact S.isAdmissible 1 0 (by simp)
  have key : seriesAction (single S₀.fillingShift (S₀.fillingSign : ℤ)) (S₀.defect J 0) +
      seriesAction (single S₂.fillingShift (S₂.fillingSign : ℤ)) (S₂.defect J 0) =
      seriesAction (single S₁.fillingShift (S₁.fillingSign : ℤ)) (S₁.defect J 0) +
        seriesAction (single S₁.fillingShift (S₁.fillingSign : ℤ)) (S₁.defect J 0) := by
    funext n
    simp only [Pi.add_apply, seriesAction_single]
    linear_combination defect_eq_sub_mul (J := J) (τ := 0) hZ (2 * q) S₀ S₂ Sinf n -
      2 * defect_eq_sub_mul (J := J) (τ := 0) hZ q S₀ S₁ Sinf n
  have hadd : ∀ {a b : ℤ → ℤ}, IsFiniteBelow (AddMonoidHom.id ℤ) a →
      IsFiniteBelow (AddMonoidHom.id ℤ) b →
        doubledSeries (a + b) = doubledSeries a + doubledSeries b := fun ha hb => by
    ext m
    rw [HahnSeries.coeff_add, coeff_doubledSeries (ha.add hb), coeff_doubledSeries ha,
      coeff_doubledSeries hb]
    split_ifs <;> simp
  have h := congrArg (fun x => HahnSeries.single
    (Θ.centre Z ((AddMonoidHom.fst ℤ (ℤ × ℤ)).comp π)) (1 : ℤ) * doubledSeries x) key
  simp only [hadd (hfin S₀) (hfin S₂), hadd (hfin S₁) (hfin S₁), mul_add,
    Θ.doubledSeries_slopeFilling J S₀ f₀ hc₀ hk₀ s₀,
    Θ.doubledSeries_slopeFilling J S₁ f₁ hc₁ hk₁ s₁,
    Θ.doubledSeries_slopeFilling J S₂ f₂ hc₂ hk₂ s₂, hs₁, hs₂] at h
  rw [← mul_add, ← mul_add] at h
  refine mul_left_cancel₀ (mul_ne_zero ?_ fun h0 => ?_) h
  · exact HahnSeries.single_ne_zero (Units.ne_zero _)
  · have := congrArg (fun s : LaurentSeries ℤ => s.coeff k) h0
    simp [factor, show k ≠ -k by omega] at this

end Centring

end SeibergWitten.TorsionSide

end
