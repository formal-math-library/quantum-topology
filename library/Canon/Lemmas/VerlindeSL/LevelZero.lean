/-
The theorem of Kazhdan and Wenzl for the Verlinde rings: the level zero and the conclusion.
-/
import Canon.Lemmas.FSymbol.GrothendieckRing
import Canon.Lemmas.KazhdanWenzl.ScalarEnd
import Canon.Lemmas.TensorCat.GrothendieckEquivalence
import Canon.Lemmas.TensorCat.TwistRigid
import Canon.Lemmas.VerlindeSL.LowestLevels
import Canon.Lemmas.TensorCat.CategorificationIff

/-!
# Categorifications of the Verlinde rings: the level zero and the conclusion

Two steps of the classification of the categorifications of the Grothendieck ring of the Verlinde
category `Ver q n` that do not depend on the structure of `Ver q n` at higher levels.

* `VerlindeSL.conclusion_of_isTensorEquivalent`: a tensor equivalence of a categorification `C`
  with the twist of `Ver q' n` by a carry cocycle gives the conclusion of the classification: the
  based ring isomorphism of the Grothendieck rings and a normalized cocycle.
* `VerlindeSL.Ver.nonempty_iso_unit_of_simple`: at level `0`, where `q ^ 2` has order `n`, every
  simple object of `Ver q n` is isomorphic to the unit object.
* `VerlindeSL.isTensorEquivalent_twist_of_level_zero`: at level `0` every categorification is
  tensor equivalent to every twist of `Ver q n`.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat QuantumGroup groupCohomology KazhdanWenzl

namespace VerlindeSL

variable {n : ℕ} [NeZero n]

/-- The conclusion of the theorem from an equivalence with a twist by a carry cocycle. -/
theorem conclusion_of_isTensorEquivalent {q : ℂˣ} {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C]
    (i : GrothendieckRing (Ver q n).1 ≃+* GrothendieckRing C)
    (hi : i '' GrothendieckRing.simpleClasses (Ver q n).1 = GrothendieckRing.simpleClasses C)
    (q' : ℂˣ) (hq' : IsOfFinOrder q') (hl' : n ≤ orderOf (q' ^ 2)) (ζ : ℂˣ) (hζ : ζ ^ n = 1)
    (h : IsTensorEquivalent ℂ C
      ((grading q' n).Twist (carryCocycle₃ n ζ) (isMulCocycle₃_carryCocycle₃ hζ)).1) :
    ∃ q' : ℂˣ, IsOfFinOrder q' ∧ n ≤ orderOf (q' ^ 2) ∧
      (∃ e : GrothendieckRing (Ver q n).1 ≃+* GrothendieckRing (Ver q' n).1,
        IsBasedRingIso (GrothendieckRing.simpleClasses (Ver q n).1)
          (GrothendieckRing.simpleClasses (Ver q' n).1) e) ∧
      ∃ (ω : Multiplicative (ZMod n) → Multiplicative (ZMod n) → Multiplicative (ZMod n) → ℂˣ)
        (hω : groupCohomology.IsNormalizedMulCocycle₃ ω),
        IsTensorEquivalent ℂ C ((grading q' n).Twist ω hω.1).1 := by
  obtain ⟨f, hf⟩ := h.exists_ringEquiv
  refine ⟨q', hq', hl', ⟨(i.trans f).trans (Grading.Twist.grothendieckRingEquiv (grading q' n)
    (carryCocycle₃ n ζ) (isMulCocycle₃_carryCocycle₃ hζ)).symm, ?_⟩,
    carryCocycle₃ n ζ, isNormalizedMulCocycle₃_carryCocycle₃ hζ, h⟩
  change _ '' _ = _
  have h3 := Grading.Twist.image_simpleClasses (k := ℂ) (grading q' n) (carryCocycle₃ n ζ)
    (isMulCocycle₃_carryCocycle₃ hζ)
  rw [← hi, Set.image_image] at hf
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : f (i x) ∈ GrothendieckRing.simpleClasses
        ((grading q' n).Twist (carryCocycle₃ n ζ) (isMulCocycle₃_carryCocycle₃ hζ)).1 := by
      rw [← hf]
      exact ⟨x, hx, rfl⟩
    rw [← h3] at hx'
    obtain ⟨y, hy, hy'⟩ := hx'
    have : (Grading.Twist.grothendieckRingEquiv (grading q' n) (carryCocycle₃ n ζ)
        (isMulCocycle₃_carryCocycle₃ hζ)).symm (f (i x)) = y := by
      rw [← hy', RingEquiv.symm_apply_apply]
    change (Grading.Twist.grothendieckRingEquiv (grading q' n) (carryCocycle₃ n ζ)
        (isMulCocycle₃_carryCocycle₃ hζ)).symm (f (i x)) ∈ _
    rw [this]
    exact hy
  · intro y hy
    have hy' : Grading.Twist.grothendieckRingEquiv (grading q' n) (carryCocycle₃ n ζ)
        (isMulCocycle₃_carryCocycle₃ hζ) y ∈ GrothendieckRing.simpleClasses
        ((grading q' n).Twist (carryCocycle₃ n ζ) (isMulCocycle₃_carryCocycle₃ hζ)).1 := by
      rw [← h3]
      exact ⟨y, hy, rfl⟩
    rw [← hf] at hy'
    obtain ⟨x, hx, hx'⟩ := hy'
    refine ⟨x, hx, ?_⟩
    change (Grading.Twist.grothendieckRingEquiv (grading q' n) (carryCocycle₃ n ζ)
        (isMulCocycle₃_carryCocycle₃ hζ)).symm (f (i x)) = y
    have hx'' : f (i x) = Grading.Twist.grothendieckRingEquiv (grading q' n) (carryCocycle₃ n ζ)
        (isMulCocycle₃_carryCocycle₃ hζ) y := hx'
    rw [hx'', RingEquiv.symm_apply_apply]

/-- At level `0`, where `q ^ 2` has order `n`, every simple object of the Verlinde category is
isomorphic to the unit object. -/
theorem Ver.nonempty_iso_unit_of_simple {q : ℂˣ} {n : ℕ} (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = n)
    (S : (Ver q n).1) (hS : Simple S) : Nonempty (S ≅ 𝟙_ (Ver q n).1) := by
  obtain ⟨m, b, rfl, ⟨hb⟩⟩ := Ver.exists_bicone_unit hn hl S
  have h1 : Simple (𝟙_ (Ver q n).1) := Ver.simple_unit
  have hex : ∃ j, b.ι j ≠ 0 := by
    by_contra hcon
    apply id_nonzero b.pt
    rw [← Limits.IsBilimit.total hb]
    exact Finset.sum_eq_zero fun j _ => by
      rw [not_exists_not.1 hcon j, Limits.comp_zero]
  obtain ⟨j, hj⟩ := hex
  have hlf : IsLocallyFinite ℂ (Ver q n).1 := Ver.isLocallyFinite
  have := IsLocallyFinite.hasKernels ℂ (Ver q n).1
  have := isIso_of_hom_simple hj
  exact ⟨(asIso (b.ι j)).symm⟩

/-- (S0) Level `0`: a fusion category that categorifies the Grothendieck ring of the Verlinde
category with `q ^ 2` of order `n` is tensor equivalent to every twist of that category. -/
theorem isTensorEquivalent_twist_of_level_zero (hn : 2 ≤ n) (q : ℂˣ) (hl : orderOf (q ^ 2) = n)
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [IsFusion ℂ C] (i : GrothendieckRing (Ver q n).1 ≃+* GrothendieckRing C)
    (hi : IsCategorification ℂ C (GrothendieckRing.simpleClasses (Ver q n).1) i)
    (ω : Multiplicative (ZMod n) → Multiplicative (ZMod n) → Multiplicative (ZMod n) → ℂˣ)
    (hω : IsMulCocycle₃B ω) :
    IsTensorEquivalent ℂ C ((grading q n).Twist ω hω).1 := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  have hss : IsSemisimple C := hi.isSemisimple
  have hVer := Ver.nonempty_iso_unit_of_simple hn hl
  have : IsFusion ℂ (Ver q n).1 := Ver.isFusion_of_orderOf_eq hn hl
  have : IsTensor ℂ ((grading q n).Twist ω hω).1 := Grading.Twist.isTensor _ ω hω
  have : IsSemisimple ((grading q n).Twist ω hω).1 := Grading.Twist.isSemisimple _ ω hω
  -- every simple object of `C` is isomorphic to the unit object
  have hC : ∀ S : C, Simple S → Nonempty (S ≅ 𝟙_ C) := by
    intro S hS
    have hmem : GrothendieckRing.mk S ∈ GrothendieckRing.simpleClasses C := ⟨S, hS, rfl⟩
    rw [← hi.image_eq] at hmem
    obtain ⟨x, ⟨S₀, hS₀, rfl⟩, hx⟩ := hmem
    obtain ⟨e⟩ := hVer S₀ hS₀
    have h1 : Simple (𝟙_ C) := simple_unit ℂ
    have hmk : (GrothendieckRing.mk S : GrothendieckRing C) = GrothendieckRing.mk (𝟙_ C) := by
      rw [← hx, GrothendieckRing.mk_eq_of_iso e, GrothendieckRing.mk_unit, map_one,
        GrothendieckRing.mk_unit]
    exact GrothendieckRing.nonempty_iso_of_mk_eq_of_simple (k := ℂ) hmk
  exact isTensorEquivalent_of_simple_iso_unit (k := ℂ) two_ne_zero hC
    (fun S hS => hVer S hS)

end VerlindeSL
