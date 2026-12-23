import Canon.Lemmas.SingularHomology.TorusMap

/-!
# A class of the second homology on which a self-map acts through another one

Let `S` and `Q` be commuting continuous self-maps of a space `X` and `τ : S¹ × S¹ → X` a map of
the torus with `S ∘ S ∘ τ = Q ∘ Q ∘ τ`.  On the image `c` of the fundamental class of the torus
the maps induced on the second homology then satisfy `S² c = Q² c`, so the class
`w = S c - Q c` satisfies `S w = -Q w`.  The cup functional of two maps `f₁ f₂ : X → S¹` that
are invariant under `Q` takes the same value on `c` and on `Q c`; if both are products along
`τ` and along `S ∘ τ` with different integers `deg α₁ deg β₂ - deg β₁ deg α₂`, its values on
`c` and `S c` differ, so `w` is not zero.

## Main result

* `AlgebraicTopology.exists_homologyTwo_map_eq_neg_map_of_torus`: a non-zero class `w` of the
  second homology with integer coefficients with `S w = -Q w`.
-/

open CategoryTheory

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- Let `S` and `Q` be commuting continuous self-maps of `X` and `τ` a map of the torus to `X`
with `S (S (τ p)) = Q (Q (τ p))` for all `p`.  Let `f₁ f₂ : X → S¹` be invariant under `Q` and
products `f_j (τ (s, t)) = α_j s * β_j t` along `τ` and `f_j (S (τ (s, t))) = α_j' s * β_j' t`
along `S ∘ τ`, with different integers `deg α₁ deg β₂ - deg β₁ deg α₂`.  Then the second singular
homology of `X` with integer coefficients has a non-zero class `w` with `S w = -Q w` for the
induced maps: the class `S c - Q c`, where `c` is the image of the fundamental class of the
torus. -/
theorem exists_homologyTwo_map_eq_neg_map_of_torus (S Q : C(X, X)) (τ : C(Circle × Circle, X))
    (f₁ f₂ : C(X, Circle)) (α₁ β₁ α₂ β₂ α₁' β₁' α₂' β₂' : C(Circle, Circle))
    (h₁ : ∀ s t, f₁ (τ (s, t)) = α₁ s * β₁ t) (h₂ : ∀ s t, f₂ (τ (s, t)) = α₂ s * β₂ t)
    (h₁' : ∀ s t, f₁ (S (τ (s, t))) = α₁' s * β₁' t)
    (h₂' : ∀ s t, f₂ (S (τ (s, t))) = α₂' s * β₂' t)
    (hQ₁ : ∀ x, f₁ (Q x) = f₁ x) (hQ₂ : ∀ x, f₂ (Q x) = f₂ x)
    (hSQ : ∀ x, S (Q x) = Q (S x)) (hsq : ∀ p, S (S (τ p)) = Q (Q (τ p)))
    (hdeg : Circle.degree α₁ * Circle.degree β₂ - Circle.degree β₁ * Circle.degree α₂ ≠
      Circle.degree α₁' * Circle.degree β₂' - Circle.degree β₁' * Circle.degree α₂') :
    ∃ w : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X),
      w ≠ 0 ∧
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom S)).hom w =
      -(((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom Q)).hom w := by
  obtain ⟨z, hz, -⟩ := exists_torus_cycle
  obtain ⟨Φ, hΦ⟩ := exists_circleCup_torus f₁ f₂
  -- the maps induced on the homology with coefficients in `ULift ℤ`
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  have hcomp : ∀ {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
      (g : C(B, C)) (f : C(A, B)) (c : H.obj (TopCat.of A)),
      (H.map (TopCat.ofHom (g.comp f))).hom c =
        (H.map (TopCat.ofHom g)).hom ((H.map (TopCat.ofHom f)).hom c) := by
    intro A B C _ _ _ g f c
    have h : TopCat.ofHom (g.comp f) = TopCat.ofHom f ≫ TopCat.ofHom g := rfl
    rw [h, Functor.map_comp]
    rfl
  let T := ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Circle))).homologyπ 2).hom z
  let c := (H.map (TopCat.ofHom τ)).hom T
  let S' := (H.map (TopCat.ofHom S)).hom
  let Q' := (H.map (TopCat.ofHom Q)).hom
  have hc : Φ c = 4 * Real.pi ^ 2 * ((Circle.degree α₁ * Circle.degree β₂ -
      Circle.degree β₁ * Circle.degree α₂ : ℤ) : ℝ) := hΦ z hz τ α₁ β₁ α₂ β₂ h₁ h₂
  have hSc : Φ (S' c) = 4 * Real.pi ^ 2 * ((Circle.degree α₁' * Circle.degree β₂' -
      Circle.degree β₁' * Circle.degree α₂' : ℤ) : ℝ) :=
    (congrArg Φ (hcomp S τ T)).symm.trans (hΦ z hz (S.comp τ) α₁' β₁' α₂' β₂' h₁' h₂')
  have hQc : Φ (Q' c) = 4 * Real.pi ^ 2 * ((Circle.degree α₁ * Circle.degree β₂ -
      Circle.degree β₁ * Circle.degree α₂ : ℤ) : ℝ) :=
    (congrArg Φ (hcomp Q τ T)).symm.trans (hΦ z hz (Q.comp τ) α₁ β₁ α₂ β₂
      (fun s t => (hQ₁ _).trans (h₁ s t)) (fun s t => (hQ₂ _).trans (h₂ s t)))
  have hSS : S' (S' c) = Q' (Q' c) := by
    have e : S.comp (S.comp τ) = Q.comp (Q.comp τ) := ContinuousMap.ext hsq
    have h := congrArg (fun k : C(Circle × Circle, X) => (H.map (TopCat.ofHom k)).hom T) e
    exact ((hcomp S τ T ▸ hcomp S (S.comp τ) T).symm.trans h).trans
      (hcomp Q τ T ▸ hcomp Q (Q.comp τ) T)
  have hSQ' : ∀ v, S' (Q' v) = Q' (S' v) := by
    intro v
    have e : S.comp Q = Q.comp S := ContinuousMap.ext hSQ
    have h := congrArg (fun k : C(X, X) => (H.map (TopCat.ofHom k)).hom v) e
    exact ((hcomp S Q v).symm.trans h).trans (hcomp Q S v)
  have hw : S' (S' c - Q' c) = -Q' (S' c - Q' c) := by
    rw [map_sub, map_sub, hSS, hSQ']
    abel
  have hne : S' c - Q' c ≠ 0 := by
    intro h0
    have h := congrArg Φ h0
    rw [map_sub, hSc, hQc, map_zero] at h
    have hpi := Real.pi_pos
    have h4 : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
    have h5 : (4 * Real.pi ^ 2 : ℝ) * ((Circle.degree α₁' * Circle.degree β₂' -
        Circle.degree β₁' * Circle.degree α₂' : ℤ) : ℝ) = 4 * Real.pi ^ 2 *
        ((Circle.degree α₁ * Circle.degree β₂ - Circle.degree β₁ * Circle.degree α₂ : ℤ) : ℝ) :=
      sub_eq_zero.1 h
    exact hdeg (by exact_mod_cast (mul_left_cancel₀ h4 h5).symm)
  refine ⟨(homologyTwoCoeff X).hom.hom (S' c - Q' c), fun h0 => hne ?_, ?_⟩
  · rw [← map_zero (homologyTwoCoeff X).hom.hom] at h0
    exact homologyTwoCoeff_injective X h0
  · rw [← homologyTwoCoeff_map, ← homologyTwoCoeff_map]
    show (homologyTwoCoeff X).hom.hom (S' (S' c - Q' c)) =
      -(homologyTwoCoeff X).hom.hom (Q' (S' c - Q' c))
    rw [hw, map_neg]

end AlgebraicTopology
