import Canon.Lemmas.MainEquivalence.DeepBundles.GlobalPoints
import Canon.Lemmas.MainEquivalence.DeepBundles.LogarithmicCoordinates
import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalPoint

/-!
# The universal twisted point near a bundle of a Levi subgroup

Let `P` be the attractor of a cocharacter of a torus in an affine group over a field of
characteristic zero, and `M` its Levi subgroup. Near a torsor under `M` for which the bundle of the
positive part of the Lie algebra has no global sections, there is a universal point of the twisted
unipotent radical on the overlap of two charts. It lives over a ring of polynomials, and its
variables have positive weights for the cocharacter.

## Main results

* `MainEquivalence.exists_forall_isUniversalPoint`
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra LanglandsSpectral PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace MainEquivalence

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {i : H →ₐc[k] L} {r : L →ₐc[k] H} {C : TwoChartCurve k}

/-- A bundle of coordinates of twisted points has no global sections if all twisted points over the
whole curve are trivial. -/
theorem TwistedCoordinates.sections_eq_bot (𝒞 : TwistedCoordinates i r) {R : Type u} [CommRing R]
    [Algebra k R] {E : TwoChartTorsor L C R}
    (h : ∀ {g₀ : twistedPoints i r E.P₀} {g₁ : twistedPoints i r E.P₁},
      mapTwisted E.ι₀ g₀ = mapTwisted E.ι₁ g₁ → g₀ = 1 ∧ g₁ = 1) (d : 𝒞.Level) :
    E.sections (𝒞.matrix d) 0 = ⊥ := by
  classical
  refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
  replace hv := LinearMap.mem_ker.1 hv
  rw [← TwoChartTorsor.cechBase_apply, cechBase_zero_apply, sub_eq_zero] at hv
  obtain ⟨g₀, h₀⟩ := (𝒞.isTriangular E.P₀).bijective.surjective (Pi.single d v.1)
  obtain ⟨g₁, h₁⟩ := (𝒞.isTriangular E.P₁).bijective.surjective (Pi.single d v.2)
  have h' : mapTwisted E.ι₀ g₀ = mapTwisted E.ι₁ g₁ :=
    (𝒞.isTriangular E.P).bijective.injective (funext fun e ↦ by
      rw [𝒞.coord_mapTwisted, 𝒞.coord_mapTwisted, h₀, h₁]
      by_cases he : e = d
      · subst he
        rw [Pi.single_eq_same, Pi.single_eq_same, hv]
      · rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne he, map_zero, map_zero])
  obtain ⟨rfl, rfl⟩ := h h'
  rw [(𝒞.isTriangular E.P₀).map_one] at h₀
  rw [(𝒞.isTriangular E.P₁).map_one] at h₁
  refine Prod.ext ((Eq.symm ?_).trans (congrFun h₀ d).symm)
    ((Eq.symm ?_).trans (congrFun h₁ d).symm)
  · exact Pi.single_eq_same (M := fun d ↦ E.P₀.rows (𝒞.matrix d)) d v.1
  · exact Pi.single_eq_same (M := fun d ↦ E.P₁.rows (𝒞.matrix d)) d v.2

/-- **Universal twisted points near a bundle without global sections**: near a point where the
bundles of coordinates have no global sections there is a universal twisted point over the ring of
polynomials in variables of positive weights. -/
theorem TwistedCoordinates.exists_forall_isUniversalPoint (𝒞 : TwistedCoordinates i r)
    {F F₀ : ChartFamily L C} (f₀ : F ⟶ F₀) (hF₀ : IsField F₀.base)
    (h₀ : ∀ d, F₀.family.sections (𝒞.matrix d) 0 = ⊥) :
    ∃ g, f₀.base.hom g ≠ 0 ∧ ∃ (n : ℕ) (w : Fin n → ℕ), (∀ j, 0 < w j) ∧
      ∀ {F' U : ChartFamily L C} (f : F ⟶ F') (u : F' ⟶ U)
        (e : MvPolynomial (Fin n) F'.base ≃ₐ[k] U.base), IsUnit (f.base.hom g) →
        (∀ a, e (MvPolynomial.C a) = u.base.hom a) →
          ∃ s : twistedPoints i r U.family.P,
            IsUniversalPoint u (fun j ↦ e (MvPolynomial.X j)) w s := by
  have := 𝒞.finite
  have := Fintype.ofFinite 𝒞.Level
  let := hF₀.toField
  choose g hg m b h using fun d ↦
    exists_isCohomologyFrame (κ := F₀.base) (𝒞.isComatrix d) f₀.map (h₀ d)
  let ε := (Fintype.equivFin (Σ d, Fin (m d))).symm
  refine ⟨∏ d, g d, ?_, _, fun j ↦ 𝒞.weight (ε j).1, fun j ↦ 𝒞.weight_pos _,
    fun {F' U} f u e hf he ↦ ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun d _ ↦ hg d
  · let e' : MvPolynomial (Σ d, Fin (m d)) F'.base ≃ₐ[k] U.base :=
      ((MvPolynomial.renameEquiv F'.base ε.symm).restrictScalars k).trans e
    have he' (j) : e' (MvPolynomial.X j) = e (MvPolynomial.X (ε.symm j)) :=
      congrArg e (MvPolynomial.rename_X ..)
    obtain ⟨s, h₁, h₂, h₃⟩ := 𝒞.exists_isUniversalPoint (fun d ↦ h d f.map
      (isUnit_of_dvd_unit (map_dvd f.base.hom (Finset.dvd_prod_of_mem g (Finset.mem_univ d))) hf)) u
      e' fun a ↦ (congrArg e (MvPolynomial.rename_C _ a)).trans (he a)
    refine ⟨s, h₁, fun f hf ↦ h₂ f fun j ↦ ?_, fun t hfg hf ↦ h₃ t hfg fun j ↦ ?_⟩
    · rw [he', hf]
    · rw [he', hf, Equiv.apply_symm_apply]

/-- **The universal twisted point near a bundle of a Levi subgroup**: if the bundle of the positive
part of the Lie algebra has no global sections at a point, then near the point there is a universal
point of the twisted unipotent radical over a ring of polynomials. -/
theorem exists_forall_isUniversalPoint {X : Type u} [AddCommGroup X] [CharZero k]
    [Algebra.FiniteType k H] (φ : H →ₐc[k] AddMonoidAlgebra k X) (l : X →+ ℤ) {n : ℕ}
    {b : Module.Basis (Fin n) k (PointDerivation k H)} {y : Fin n → X}
    (hb : ∀ j, IsHomogeneous (innerAction φ) (b j) (y j)) {c : Fin n → Fin n → H}
    (hc : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j) {m : ℕ} {s : Fin m → Fin n}
    (hs : Function.Injective s) (hr : ∀ i, i ∈ Set.range s ↔ 0 < l (y i))
    {F F₀ : ChartFamily (H ⧸ fixedIdeal (innerAction φ) l) C} (f₀ : F ⟶ F₀) (hF₀ : IsField F₀.base)
    (h₀ : F₀.family.sections (fun i j ↦ inclusionHom (k := k) (attractorIdeal_le_fixedIdeal _ l)
      (normalComatrix (innerAction φ) l c s i j)) 0 = ⊥) :
    ∃ g, f₀.base.hom g ≠ 0 ∧ ∃ (n : ℕ) (w : Fin n → ℕ), (∀ j, 0 < w j) ∧
      ∀ {F' U : ChartFamily (H ⧸ fixedIdeal (innerAction φ) l) C} (f : F ⟶ F') (u : F' ⟶ U)
        (e : MvPolynomial (Fin n) F'.base ≃ₐ[k] U.base), IsUnit (f.base.hom g) →
        (∀ a, e (MvPolynomial.C a) = u.base.hom a) →
          ∃ s : radicalPoints U.family.P,
            IsUniversalPoint u (fun j ↦ e (MvPolynomial.X j)) w s := by
  classical
  obtain ⟨𝒞⟩ := nonempty_twistedCoordinates φ l
  exact 𝒞.exists_forall_isUniversalPoint f₀ hF₀ (𝒞.sections_eq_bot
    (eq_one_of_mapTwisted_eq hb hc hs hr h₀))

end MainEquivalence
