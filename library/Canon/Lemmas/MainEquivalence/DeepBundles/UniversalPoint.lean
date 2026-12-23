import Canon.Lemmas.MainEquivalence.DeepBundles.FirstCohomology
import Canon.Lemmas.MainEquivalence.DeepBundles.PolynomialFamily
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedCoordinates

/-!
# Universal twisted points

Let `P → M` be a retraction of affine groups with a unipotent kernel, and `F` a family of torsors
under `M` on a curve with two charts. If the coordinates of twisted points are sections of bundles
whose first cohomology is free, then there is a universal twisted point over the overlap, over the
ring of polynomials in the coordinates of the first cohomology.

## Main definitions

* `MainEquivalence.IsUniversalPoint`: universal twisted points.

## Main results

* `MainEquivalence.TwistedCoordinates.exists_isUniversalPoint`
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra LanglandsSpectral
open scoped TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace MainEquivalence

attribute [local instance] AffineTorsor.rowsModule

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {i : H →ₐc[k] L} {r : L →ₐc[k] H} {C : TwoChartCurve k}

variable (𝒞 : TwistedCoordinates i r) {m : 𝒞.Level → ℕ}

/-- **Factorisation of twisted points on two charts**: a twisted point on the overlap is uniquely a
quotient of twisted points on the charts up to one with coordinates in frames of the first
cohomology. -/
theorem TwistedCoordinates.existsUnique_factorisation {R : Type u} [CommRing R] [Algebra k R]
    {E : TwoChartTorsor L C R} {b : ∀ d, Fin (m d) → E.P.rows (𝒞.matrix d)}
    (hb : ∀ d, IsCohomologyFrame E (𝒞.matrix d) (b d))
    {s : (∀ d, Fin (m d) → R) → twistedPoints i r E.P}
    (hs : ∀ y d, 𝒞.coord _ (s y) d = ∑ j, y d j • b d j) (g : twistedPoints i r E.P) :
    ∃! p : (∀ d, Fin (m d) → R) × twistedPoints i r E.P₀ × twistedPoints i r E.P₁,
      mapTwisted E.ι₀ p.2.1 * s p.1 = g * mapTwisted E.ι₁ p.2.2 := by
  have := 𝒞.finite
  refine (𝒞.isTriangular E.P).existsUnique_factorisation (𝒞.isTriangular E.P₀).bijective
    (𝒞.isTriangular E.P₁).bijective (𝒞.coord_mapTwisted E.ι₀)
    (r₁ := fun d ↦ E.ι₁.mapRows.toAddMonoidHom) (𝒞.coord_mapTwisted E.ι₁)
    (ε := fun d y ↦ ∑ j, y j • b d j) hs (fun d ↦ ?_) g
  have h := isCohomologyFrame_iff.1 (hb d)
  exact h

/-- Twisted points whose coordinates differ by a scaling differ by an automorphism. -/
theorem TwistedCoordinates.exists_mapTwisted_eq {R : Type u} [CommRing R] [Algebra k R]
    {E : TwoChartTorsor L C R} {b : ∀ d, Fin (m d) → E.P.rows (𝒞.matrix d)} (t : Rˣ)
    {y y' : ∀ d, Fin (m d) → R} (hy : ∀ d j, y' d j = ↑(t ^ 𝒞.weight d) * y d j)
    {s s' : twistedPoints i r E.P} (hs : ∀ d, 𝒞.coord _ s d = ∑ j, y d j • b d j)
    (hs' : ∀ d, 𝒞.coord _ s' d = ∑ j, y' d j • b d j) :
    ∃ z : TwoChartTorsor.Hom (AlgHom.id k R) E E, mapTwisted z.homOverlap s = s' := by
  obtain ⟨z, hz⟩ := 𝒞.exists_scaling E t
  refine ⟨z, (𝒞.isTriangular E.P).bijective.injective (funext fun d ↦ ?_)⟩
  rw [hz, hs, hs']
  refine (Finset.smul_sum (N := E.P.rows (𝒞.matrix d))).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [hy]
  exact (mul_smul (↑(t ^ 𝒞.weight d) : R) (y d j) (b d j)).symm

/-- Unique pairs may be found through a parametrisation of the first component. -/
private theorem existsUnique_of_parameters {Y Z B : Type*} {P : Z → Prop} {Q : Z → B → Prop}
    {ψ : Y → Z} (hP : ∀ y, P (ψ y)) (hψ : ∀ z, P z → ∃ y, ψ y = z)
    (h : ∃! p : Y × B, Q (ψ p.1) p.2) : ∃! p : Z × B, P p.1 ∧ Q p.1 p.2 := by
  obtain ⟨⟨y, b⟩, h, hu⟩ := h
  refine ⟨(ψ y, b), ⟨hP y, h⟩, fun ⟨z, b'⟩ ⟨hz, hb⟩ ↦ ?_⟩
  obtain ⟨y', rfl⟩ := hψ z hz
  exact congrArg (Prod.map ψ id) (hu (y', b') hb)

variable {F U : ChartFamily L C}

/-- A twisted point over the overlap of a family `U` above `F` is universal if every twisted point
over the overlap of a family above `F` is an image of it, up to unique twisted points over the
charts. It is trivial where the coordinates `x` vanish, and if they are scaled with the weights `w`,
then it changes by an automorphism of the family. -/
structure IsUniversalPoint (u : F ⟶ U) {J : Type} (x : J → U.base) (w : J → ℕ)
    (s : twistedPoints i r U.family.P) : Prop where
  existsUnique (D : ChartFamily L C) (φ : F ⟶ D) (g : twistedPoints i r D.family.P) :
    ∃! p : (U ⟶ D) × twistedPoints i r D.family.P₀ × twistedPoints i r D.family.P₁,
      u ≫ p.1 = φ ∧ mapTwisted D.family.ι₀ p.2.1 * mapTwisted p.1.map.homOverlap s =
        g * mapTwisted D.family.ι₁ p.2.2
  map_eq_one {D : ChartFamily L C} (f : U ⟶ D) (h : ∀ j, f.base.hom (x j) = 0) :
    mapTwisted f.map.homOverlap s = 1
  exists_scaling {D : ChartFamily L C} {f g : U ⟶ D} (t : D.baseˣ) (h : u ≫ f = u ≫ g)
    (h' : ∀ j, g.base.hom (x j) = ↑(t ^ w j) * f.base.hom (x j)) :
    ∃ z : TwoChartTorsor.Hom (AlgHom.id k D.base) D.family D.family,
      mapTwisted z.homOverlap (mapTwisted f.map.homOverlap s) = mapTwisted g.map.homOverlap s

variable {b : ∀ d, Fin (m d) → F.family.P.rows (𝒞.matrix d)}

/-- **The universal twisted point** over a polynomial ring in the coordinates of the first
cohomology. -/
theorem TwistedCoordinates.exists_isUniversalPoint
    (hb : ∀ d, IsCohomologyFrame F.family (𝒞.matrix d) (b d)) (u : F ⟶ U)
    (e : MvPolynomial (Σ d, Fin (m d)) F.base ≃ₐ[k] U.base)
    (he : ∀ a, e (MvPolynomial.C a) = u.base.hom a) :
    ∃ s : twistedPoints i r U.family.P,
      IsUniversalPoint u (fun j ↦ e (MvPolynomial.X j)) (fun j ↦ 𝒞.weight j.1) s := by
  obtain ⟨s, hs⟩ := (𝒞.isTriangular U.family.P).bijective.surjective fun d ↦
    ∑ j, e (MvPolynomial.X ⟨d, j⟩) • u.map.homOverlap.mapRows (b d j)
  have hs' {D : ChartFamily L C} (ψ : U ⟶ D) (d : 𝒞.Level) :
      𝒞.coord _ (mapTwisted ψ.map.homOverlap s) d = ∑ j,
        ψ.base.hom (e (MvPolynomial.X ⟨d, j⟩)) • (u ≫ ψ).map.homOverlap.mapRows (b d j) := by
    rw [𝒞.coord_mapTwisted, hs, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mapRows_baseSMul ψ.map _ _
  refine ⟨s, fun D φ g ↦ ?_, fun {D} f h ↦ ?_, fun {D f g} t h h' ↦ ?_⟩
  rotate_left
  · refine (𝒞.isTriangular D.family.P).bijective.injective (funext fun d ↦ ?_)
    rw [hs', (𝒞.isTriangular D.family.P).map_one]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [h, zero_smul]
  · refine 𝒞.exists_mapTwisted_eq t (fun d j ↦ h' ⟨d, j⟩) (hs' f) fun d ↦ ?_
    rw [hs' g, h]
  choose ψ hψ hψ' using fun y : ∀ d, Fin (m d) → D.base ↦
    ChartFamily.exists_comp_eq_of_polynomial he φ fun j ↦ y j.1 j.2
  exact existsUnique_of_parameters (ψ := ψ) (P := fun ψ : U ⟶ D ↦ u ≫ ψ = φ)
    (Q := fun ψ (p : twistedPoints i r D.family.P₀ × twistedPoints i r D.family.P₁) ↦
      mapTwisted D.family.ι₀ p.1 * mapTwisted ψ.map.homOverlap s =
        g * mapTwisted D.family.ι₁ p.2) hψ
    (fun ψ' (h : u ≫ ψ' = φ) ↦ ⟨fun d j ↦ ψ'.base.hom (e (MvPolynomial.X ⟨d, j⟩)),
      ChartFamily.hom_ext_of_polynomial he ((hψ _).trans h.symm) (hψ' _)⟩)
    (𝒞.existsUnique_factorisation (fun d ↦ (hb d).mapRows (𝒞.isComatrix d) φ.map)
      (s := fun y ↦ mapTwisted (ψ y).map.homOverlap s) (fun y d ↦ by
        rw [hs', hψ]
        simp only [hψ']) g)

end MainEquivalence
