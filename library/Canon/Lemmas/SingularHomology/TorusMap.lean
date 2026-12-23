import Canon.Lemmas.SingularHomology.CircleCupCycles
import Canon.Lemmas.SingularHomology.TorusCycle

/-!
# Maps of the torus and the second homology of a space

Let `τ : S¹ × S¹ → X` be a continuous map and `f₁ f₂ : X → S¹` two continuous maps such that
along the torus each `f_j` is a product, `f_j (τ (s, t)) = α_j s * β_j t`, of a self-map of the
circle in each variable.  The cup product of `f₁` and `f₂`, a functional on the second homology
of `X`, takes on the image under `τ` of the fundamental class of the torus the value
`4 π² (deg α₁ deg β₂ - deg β₁ deg α₂)`.  So the second homology of `X` is not zero as soon as
this integer is not zero, and a continuous self-map of `X` moves a class of the second homology
as soon as it changes this integer.

## Main results

* `AlgebraicTopology.sum_circleCup_torusTriangle`: the cup product of two maps of product form
  on the fundamental cycle of the torus.
* `AlgebraicTopology.exists_circleCup_torus`: the value of the cup functional of `f₁`, `f₂` on
  the image of the fundamental class of the torus.
* `AlgebraicTopology.nontrivial_homologyTwo_of_torus`: the second homology with integer
  coefficients is not zero.
* `AlgebraicTopology.exists_homologyTwo_map_ne_of_torus`: a self-map moves a class.
-/

open CategoryTheory

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- The cup product of two maps of the torus to the circle on a triangle below a diagonal,
computed from lifts of the two maps that are sums of a function of each coordinate. -/
theorem circleCup_torusUpper_of_lift (g₁ g₂ : C(Circle × Circle, Circle)) {A₁ B₁ A₂ B₂ : ℝ → ℝ}
    (hA₁ : Continuous A₁) (hB₁ : Continuous B₁) (hA₂ : Continuous A₂) (hB₂ : Continuous B₂)
    (h₁ : ∀ s t : ℝ, Circle.exp (A₁ s + B₁ t) =
      g₁ (Circle.exp (Real.pi * s), Circle.exp (Real.pi * t)))
    (h₂ : ∀ s t : ℝ, Circle.exp (A₂ s + B₂ t) =
      g₂ (Circle.exp (Real.pi * s), Circle.exp (Real.pi * t)))
    (a b : ℝ) :
    circleCup g₁ g₂ (torusUpper a b) = (A₁ (a + 1) - A₁ a) * (B₂ (b + 1) - B₂ b) := by
  have h : ∀ k : Fin 3, Continuous fun x : stdSimplex ℝ (Fin 3) => x k := fun k =>
    (continuous_apply k).comp continuous_subtype_val
  rw [circleCup_eq g₁ g₂ (torusUpper a b) (θ₁ := fun x => A₁ (a + x 1 + x 2) + B₁ (b + x 2))
    (θ₂ := fun x => A₂ (a + x 1 + x 2) + B₂ (b + x 2))
    ((hA₁.comp ((continuous_const.add (h 1)).add (h 2))).add
      (hB₁.comp (continuous_const.add (h 2))))
    ((hA₂.comp ((continuous_const.add (h 1)).add (h 2))).add
      (hB₂.comp (continuous_const.add (h 2))))
    (fun x => h₁ (a + x 1 + x 2) (b + x 2)) (fun x => h₂ (a + x 1 + x 2) (b + x 2))]
  simp only [stdSimplex.vertex_coe, Pi.single_apply]
  simp

/-- The cup product of two maps of the torus to the circle on a triangle above a diagonal,
computed from lifts of the two maps that are sums of a function of each coordinate. -/
theorem circleCup_torusLower_of_lift (g₁ g₂ : C(Circle × Circle, Circle)) {A₁ B₁ A₂ B₂ : ℝ → ℝ}
    (hA₁ : Continuous A₁) (hB₁ : Continuous B₁) (hA₂ : Continuous A₂) (hB₂ : Continuous B₂)
    (h₁ : ∀ s t : ℝ, Circle.exp (A₁ s + B₁ t) =
      g₁ (Circle.exp (Real.pi * s), Circle.exp (Real.pi * t)))
    (h₂ : ∀ s t : ℝ, Circle.exp (A₂ s + B₂ t) =
      g₂ (Circle.exp (Real.pi * s), Circle.exp (Real.pi * t)))
    (a b : ℝ) :
    circleCup g₁ g₂ (torusLower a b) = (B₁ (b + 1) - B₁ b) * (A₂ (a + 1) - A₂ a) := by
  have h : ∀ k : Fin 3, Continuous fun x : stdSimplex ℝ (Fin 3) => x k := fun k =>
    (continuous_apply k).comp continuous_subtype_val
  rw [circleCup_eq g₁ g₂ (torusLower a b) (θ₁ := fun x => A₁ (a + x 2) + B₁ (b + x 1 + x 2))
    (θ₂ := fun x => A₂ (a + x 2) + B₂ (b + x 1 + x 2))
    ((hA₁.comp (continuous_const.add (h 2))).add
      (hB₁.comp ((continuous_const.add (h 1)).add (h 2))))
    ((hA₂.comp (continuous_const.add (h 2))).add
      (hB₂.comp ((continuous_const.add (h 1)).add (h 2))))
    (fun x => h₁ (a + x 2) (b + x 1 + x 2)) (fun x => h₂ (a + x 2) (b + x 1 + x 2))]
  simp only [stdSimplex.vertex_coe, Pi.single_apply]
  simp

/-- The cup product on the fundamental cycle of the torus of two maps to the circle that are
products `g_j (s, t) = α_j s * β_j t` of a self-map of the circle in each variable: it is
`4 π² (deg α₁ deg β₂ - deg β₁ deg α₂)`. -/
theorem sum_circleCup_torusTriangle (g₁ g₂ : C(Circle × Circle, Circle))
    (α₁ β₁ α₂ β₂ : C(Circle, Circle)) (h₁ : ∀ s t, g₁ (s, t) = α₁ s * β₁ t)
    (h₂ : ∀ s t, g₂ (s, t) = α₂ s * β₂ t) :
    ∑ i, (((torusSign i : ℤˣ) : ℤ) : ℝ) * circleCup g₁ g₂ (torusTriangle i) =
      4 * Real.pi ^ 2 * ((Circle.degree α₁ * Circle.degree β₂ -
        Circle.degree β₁ * Circle.degree α₂ : ℤ) : ℝ) := by
  obtain ⟨Fα₁, hα₁⟩ := Circle.exists_lift α₁
  obtain ⟨Fβ₁, hβ₁⟩ := Circle.exists_lift β₁
  obtain ⟨Fα₂, hα₂⟩ := Circle.exists_lift α₂
  obtain ⟨Fβ₂, hβ₂⟩ := Circle.exists_lift β₂
  have hc : ∀ F : C(ℝ, ℝ), Continuous fun s : ℝ => F (Real.pi * s) := fun F =>
    F.continuous.comp (continuous_const.mul continuous_id)
  have key₁ : ∀ s t : ℝ, Circle.exp (Fα₁ (Real.pi * s) + Fβ₁ (Real.pi * t)) =
      g₁ (Circle.exp (Real.pi * s), Circle.exp (Real.pi * t)) := fun s t => by
    rw [Circle.exp_add, hα₁, hβ₁, h₁]
  have key₂ : ∀ s t : ℝ, Circle.exp (Fα₂ (Real.pi * s) + Fβ₂ (Real.pi * t)) =
      g₂ (Circle.exp (Real.pi * s), Circle.exp (Real.pi * t)) := fun s t => by
    rw [Circle.exp_add, hα₂, hβ₂, h₂]
  have hper : ∀ (f : C(Circle, Circle)) (F : C(ℝ, ℝ)),
      (∀ t, Circle.exp (F t) = f (Circle.exp t)) →
      F (Real.pi * 2) - F (Real.pi * 0) = Circle.degree f * (2 * Real.pi) := fun f F hF => by
    have h := Circle.lift_add_two_pi F.continuous hF 0
    rw [zero_add] at h
    rw [mul_comm Real.pi 2, h, mul_zero]
    exact add_sub_cancel_left _ _
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, torusSign,
    torusTriangle, if_true, Bool.false_eq_true, if_false,
    circleCup_torusUpper_of_lift g₁ g₂ (hc Fα₁) (hc Fβ₁) (hc Fα₂) (hc Fβ₂) key₁ key₂,
    circleCup_torusLower_of_lift g₁ g₂ (hc Fα₁) (hc Fβ₁) (hc Fα₂) (hc Fβ₂) key₁ key₂]
  have e₁ := hper α₁ Fα₁ hα₁
  have e₂ := hper β₁ Fβ₁ hβ₁
  have e₃ := hper α₂ Fα₂ hα₂
  have e₄ := hper β₂ Fβ₂ hβ₂
  simp only [mul_zero] at e₁ e₂ e₃ e₄
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_add, mul_zero,
    mul_one, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul]
  have two : (1 : ℝ) + 1 = 2 := by norm_num
  rw [two]
  push_cast
  have d₁ : Fα₁ (Real.pi * 2) = Fα₁ 0 + Circle.degree α₁ * (2 * Real.pi) := le_antisymm
      (sub_le_iff_le_add'.1 e₁.le) (le_sub_iff_add_le'.1 e₁.ge)
  have d₂ : Fβ₁ (Real.pi * 2) = Fβ₁ 0 + Circle.degree β₁ * (2 * Real.pi) := le_antisymm
      (sub_le_iff_le_add'.1 e₂.le) (le_sub_iff_add_le'.1 e₂.ge)
  have d₃ : Fα₂ (Real.pi * 2) = Fα₂ 0 + Circle.degree α₂ * (2 * Real.pi) := le_antisymm
      (sub_le_iff_le_add'.1 e₃.le) (le_sub_iff_add_le'.1 e₃.ge)
  have d₄ : Fβ₂ (Real.pi * 2) = Fβ₂ 0 + Circle.degree β₂ * (2 * Real.pi) := le_antisymm
      (sub_le_iff_le_add'.1 e₄.le) (le_sub_iff_add_le'.1 e₄.ge)
  rw [d₁, d₂, d₃, d₄]
  ring

/-- The cup functional of two maps `f₁ f₂ : X → S¹` on the image of the fundamental class of the
torus under a map `τ` along which both are products, `f_j (τ (s, t)) = α_j s * β_j t`: the value
is `4 π² (deg α₁ deg β₂ - deg β₁ deg α₂)`.  The functional depends only on `f₁` and `f₂`. -/
theorem exists_circleCup_torus (f₁ f₂ : C(X, Circle)) :
    ∃ Φ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X) →ₗ[ℤ] ℝ,
      ∀ (z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Circle))).cycles 2),
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Circle))).iCycles 2).hom z =
            ∑ i, ((torusSign i : ℤˣ) : ℤ) • simplexChain (torusTriangle i) →
        ∀ (τ : C(Circle × Circle, X)) (α₁ β₁ α₂ β₂ : C(Circle, Circle)),
          (∀ s t, f₁ (τ (s, t)) = α₁ s * β₁ t) → (∀ s t, f₂ (τ (s, t)) = α₂ s * β₂ t) →
          Φ ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom τ)).hom
              (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
                  (TopCat.of (Circle × Circle))).homologyπ 2).hom z)) =
            4 * Real.pi ^ 2 * ((Circle.degree α₁ * Circle.degree β₂ -
              Circle.degree β₁ * Circle.degree α₂ : ℤ) : ℝ) := by
  obtain ⟨Φ, hΦ⟩ := exists_circleCup_homology f₁ f₂
  refine ⟨Φ, fun z hz τ α₁ β₁ α₂ β₂ h₁ h₂ => ?_⟩
  rw [circleCup_homology_map τ f₁ f₂ Φ hΦ z torusTriangle (fun i => ((torusSign i : ℤˣ) : ℤ)) hz]
  exact sum_circleCup_torusTriangle (f₁.comp τ) (f₂.comp τ) α₁ β₁ α₂ β₂ h₁ h₂

/-- The change of coefficients from `ULift ℤ` to `ℤ` on the second singular homology. -/
noncomputable def homologyTwoCoeff (X : Type) [TopologicalSpace X] :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X) ≅
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X) :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).mapIso
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso).app (TopCat.of X)

/-- The change of coefficients is injective. -/
theorem homologyTwoCoeff_injective (X : Type) [TopologicalSpace X] :
    Function.Injective (homologyTwoCoeff X).hom.hom :=
  (ModuleCat.mono_iff_injective (homologyTwoCoeff X).hom).1 inferInstance

/-- The change of coefficients commutes with the maps induced by continuous maps. -/
theorem homologyTwoCoeff_map {Y : Type} [TopologicalSpace Y] (f : C(X, Y))
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) :
    (homologyTwoCoeff Y).hom.hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom c) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom f)).hom ((homologyTwoCoeff X).hom.hom c) := by
  have h := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso.hom).naturality (TopCat.ofHom f)
  exact congrArg (fun k => k.hom c) h

/-- If along a map `τ` of the torus to `X` two maps `f₁ f₂ : X → S¹` are products
`f_j (τ (s, t)) = α_j s * β_j t` and the integer `deg α₁ deg β₂ - deg β₁ deg α₂` is not zero,
then the second singular homology of `X` with integer coefficients is not zero: the image of
the fundamental class of the torus is a non-zero class. -/
theorem nontrivial_homologyTwo_of_torus (τ : C(Circle × Circle, X)) (f₁ f₂ : C(X, Circle))
    (α₁ β₁ α₂ β₂ : C(Circle, Circle)) (h₁ : ∀ s t, f₁ (τ (s, t)) = α₁ s * β₁ t)
    (h₂ : ∀ s t, f₂ (τ (s, t)) = α₂ s * β₂ t)
    (hdeg : Circle.degree α₁ * Circle.degree β₂ - Circle.degree β₁ * Circle.degree α₂ ≠ 0) :
    Nontrivial (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) := by
  obtain ⟨z, hz, -⟩ := exists_torus_cycle
  obtain ⟨Φ, hΦ⟩ := exists_circleCup_torus f₁ f₂
  obtain ⟨c, hv⟩ : ∃ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X),
      Φ c = 4 * Real.pi ^ 2 * ((Circle.degree α₁ * Circle.degree β₂ -
        Circle.degree β₁ * Circle.degree α₂ : ℤ) : ℝ) :=
    ⟨_, hΦ z hz τ α₁ β₁ α₂ β₂ h₁ h₂⟩
  refine ⟨⟨(homologyTwoCoeff X).hom.hom c, 0, fun h0 => ?_⟩⟩
  rw [← map_zero (homologyTwoCoeff X).hom.hom] at h0
  rw [homologyTwoCoeff_injective X h0, map_zero] at hv
  have hpi := Real.pi_pos
  have hd : ((Circle.degree α₁ * Circle.degree β₂ - Circle.degree β₁ * Circle.degree α₂ : ℤ) : ℝ)
      ≠ 0 := Int.cast_ne_zero.2 hdeg
  exact mul_ne_zero (by positivity) hd hv.symm

/-- A continuous self-map `F` of `X` moves a class of the second singular homology of `X` with
integer coefficients, the image of the fundamental class of the torus under `τ`, as soon as two
maps `f₁ f₂ : X → S¹` are products along `τ` and along `F ∘ τ` with different integers
`deg α₁ deg β₂ - deg β₁ deg α₂`. -/
theorem exists_homologyTwo_map_ne_of_torus (F : C(X, X)) (τ : C(Circle × Circle, X))
    (f₁ f₂ : C(X, Circle)) (α₁ β₁ α₂ β₂ α₁' β₁' α₂' β₂' : C(Circle, Circle))
    (h₁ : ∀ s t, f₁ (τ (s, t)) = α₁ s * β₁ t) (h₂ : ∀ s t, f₂ (τ (s, t)) = α₂ s * β₂ t)
    (h₁' : ∀ s t, f₁ (F (τ (s, t))) = α₁' s * β₁' t)
    (h₂' : ∀ s t, f₂ (F (τ (s, t))) = α₂' s * β₂' t)
    (hdeg : Circle.degree α₁ * Circle.degree β₂ - Circle.degree β₁ * Circle.degree α₂ ≠
      Circle.degree α₁' * Circle.degree β₂' - Circle.degree β₁' * Circle.degree α₂') :
    ∃ v : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X),
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom F)).hom v ≠ v := by
  obtain ⟨z, hz, -⟩ := exists_torus_cycle
  obtain ⟨Φ, hΦ⟩ := exists_circleCup_torus f₁ f₂
  have hv := hΦ z hz τ α₁ β₁ α₂ β₂ h₁ h₂
  have hv' := hΦ z hz (F.comp τ) α₁' β₁' α₂' β₂' h₁' h₂'
  have hmap : ∀ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Circle)),
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (F.comp τ))).hom c =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom F)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom τ)).hom c) := by
    intro c
    have hcomp : TopCat.ofHom (F.comp τ) = TopCat.ofHom τ ≫ TopCat.ofHom F := rfl
    rw [hcomp, Functor.map_comp]
    rfl
  obtain ⟨c, hv, hv''⟩ : ∃ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X),
      Φ c = 4 * Real.pi ^ 2 * ((Circle.degree α₁ * Circle.degree β₂ -
        Circle.degree β₁ * Circle.degree α₂ : ℤ) : ℝ) ∧
      Φ ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom F)).hom c) =
        4 * Real.pi ^ 2 * ((Circle.degree α₁' * Circle.degree β₂' -
          Circle.degree β₁' * Circle.degree α₂' : ℤ) : ℝ) :=
    ⟨_, hv, (congrArg Φ (hmap _)).symm.trans hv'⟩
  refine ⟨(homologyTwoCoeff X).hom.hom c, fun h0 => ?_⟩
  rw [← homologyTwoCoeff_map] at h0
  have h1 := (congrArg Φ (homologyTwoCoeff_injective X h0)).symm.trans hv''
  have h2 := hv.symm.trans h1
  have hpi := Real.pi_pos
  have h4 : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  exact hdeg (by exact_mod_cast mul_left_cancel₀ h4 h2)

end AlgebraicTopology
