import Canon.Lemmas.MainEquivalence.DeepBundles.CohomologyPresentation
import Canon.Lemmas.MainEquivalence.DeepBundles.PolynomialFamily
import Canon.Lemmas.MainEquivalence.DeepBundles.TriangularSolutions
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedCoordinates

/-!
# Existence of atlases of twisted points

Let `P → M` be a retraction of affine groups with a unipotent kernel, and `F` a family of torsors
under `M` on a curve with two charts. The coordinates of twisted points are sections of bundles. If
the first cohomology of these bundles has presentations, then there is an atlas of twisted points,
over the ring of polynomials in the coefficients of the sections that span the cohomology.

## Main results

* `MainEquivalence.TwistedCoordinates.existsUnique_solution`: the factorisations of a twisted point
  on the two charts.
* `MainEquivalence.TwistedCoordinates.exists_isAtlasPoint`: existence of atlases.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra LanglandsSpectral
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace MainEquivalence

attribute [local instance] AffineTorsor.rowsModule

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {i : H →ₐc[k] L} {r : L →ₐc[k] H} {C : TwoChartCurve k} {F U : ChartFamily L C}

/-- Compatible presentations of all base changes of a family. -/
theorem IsCohomologyPresentation.exists_forall {n : ℕ} {c : Fin n → Fin n → L}
    (hc : FDComod.IsComatrix (k := k) c) {a m : ℕ} {b : Fin a → F.family.P.rows c}
    {κ : ((F.family.P₀.rows c × F.family.P₁.rows c) × (Fin a → F.base)) →ₗ[F.base]
      (Fin m → F.base)} (hb : IsCohomologyPresentation F.family c b κ) :
    ∃ κ' : ∀ D : ChartFamily L C, (F ⟶ D) → ((D.family.P₀.rows c × D.family.P₁.rows c) ×
        (Fin a → D.base)) →ₗ[D.base] (Fin m → D.base),
      (∀ D φ, IsCohomologyPresentation D.family c (fun j ↦ φ.map.homOverlap.mapRows (b j))
        (κ' D φ)) ∧
      ∀ {D D' : ChartFamily L C} (φ : F ⟶ D) (w : D ⟶ D') v₀ v₁ y,
        κ' D' (φ ≫ w) ((w.map.hom₀.mapRows v₀, w.map.hom₁.mapRows v₁), w.base.hom ∘ y) =
          w.base.hom ∘ κ' D φ ((v₀, v₁), y) := by
  choose κ' hκ hκ' using fun (D : ChartFamily L C) (φ : F ⟶ D) ↦ hb.mapRows hc φ.map
  exact ⟨κ', hκ, fun {D D'} φ w ↦ relations_mapRows hc φ.map w.map (hκ' D φ) (hκ' D' (φ ≫ w))⟩

/-- **Factorisations of twisted points on two charts**: if sections over the overlap span the first
cohomology, then the ways to write a twisted point as a quotient of twisted points on the charts up
to one with coordinates in the span of these sections are an affine space. -/
theorem TwistedCoordinates.existsUnique_solution (𝒞 : TwistedCoordinates i r) {R : Type u}
    [CommRing R] [Algebra k R] {E : TwoChartTorsor L C R} {a m : 𝒞.Level → ℕ}
    {b : ∀ d, Fin (a d) → E.P.rows (𝒞.matrix d)}
    {κ : ∀ d, ((E.P₀.rows (𝒞.matrix d) × E.P₁.rows (𝒞.matrix d)) × (Fin (a d) → R)) →ₗ[R]
      (Fin (m d) → R)} (hb : ∀ d, IsCohomologyPresentation E (𝒞.matrix d) (b d) (κ d))
    {s : (∀ d, Fin (a d) → R) → twistedPoints i r E.P}
    (hs : ∀ y d, 𝒞.coord _ (s y) d = ∑ j, y d j • b d j) (g : twistedPoints i r E.P)
    (z : ∀ d, Fin (m d) → R) :
    ∃! p : (∀ d, Fin (a d) → R) × twistedPoints i r E.P₀ × twistedPoints i r E.P₁,
      mapTwisted E.ι₀ p.2.1 * s p.1 = g * mapTwisted E.ι₁ p.2.2 ∧
        ∀ d, κ d ((𝒞.coord _ p.2.1 d, -𝒞.coord _ p.2.2⁻¹ d), p.1 d) = z d := by
  have := 𝒞.finite
  refine (𝒞.isTriangular E.P).existsUnique_solution (𝒞.isTriangular E.P₀).bijective
    (𝒞.isTriangular E.P₁).bijective (𝒞.coord_mapTwisted E.ι₀)
    (r₁ := fun d ↦ E.ι₁.mapRows.toAddMonoidHom) (𝒞.coord_mapTwisted E.ι₁)
    (ε := fun d y ↦ ∑ j, y j • b d j) hs (κ := fun d ↦ κ d) (fun d ↦ ?_) g z
  have h := isCohomologyPresentation_iff.1 (hb d)
  exact h

/-- Twisted points with coordinates in the span of given sections. -/
theorem TwistedCoordinates.exists_coord_eq (𝒞 : TwistedCoordinates i r) {a : 𝒞.Level → ℕ}
    (b : ∀ d, Fin (a d) → F.family.P.rows (𝒞.matrix d)) (u : F ⟶ U)
    (x : ∀ d, Fin (a d) → U.base) :
    ∃ s : twistedPoints i r U.family.P,
      (∀ d, 𝒞.coord _ s d = ∑ j, x d j • u.map.homOverlap.mapRows (b d j)) ∧
      ∀ {D : ChartFamily L C} (ψ : U ⟶ D) d, 𝒞.coord _ (mapTwisted ψ.map.homOverlap s) d =
        ∑ j, ψ.base.hom (x d j) • (u ≫ ψ).map.homOverlap.mapRows (b d j) := by
  obtain ⟨s, hs⟩ := (𝒞.isTriangular U.family.P).bijective.surjective fun d ↦
    ∑ j, x d j • u.map.homOverlap.mapRows (b d j)
  refine ⟨s, congrFun hs, fun ψ d ↦ ?_⟩
  rw [𝒞.coord_mapTwisted, hs, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mapRows_baseSMul ψ.map _ _

/-- Unique pairs may be found through a parametrisation of the first component. -/
private theorem existsUnique_of_parameters {Y Z B : Type*} {P : Z × B → Prop} {Q : Y × B → Prop}
    {ψ : Y → Z} (h : ∃! p, Q p) (hψ : ∀ y b, P (ψ y, b) ↔ Q (y, b))
    (hP : ∀ z b, P (z, b) → ∃ y, ψ y = z) : ∃! p, P p := by
  obtain ⟨⟨y, b⟩, h, hu⟩ := h
  refine ⟨(ψ y, b), (hψ y b).2 h, fun ⟨z, b'⟩ hz ↦ ?_⟩
  obtain ⟨y', rfl⟩ := hP z b' hz
  exact congrArg (Prod.map ψ id) (hu (y', b') ((hψ y' b').1 hz))

/-- **Atlases exist** over the ring of polynomials in the coefficients of sections that span the
first cohomology. -/
theorem TwistedCoordinates.exists_isAtlasPoint (𝒞 : TwistedCoordinates i r)
    {a m : 𝒞.Level → ℕ} {b : ∀ d, Fin (a d) → F.family.P.rows (𝒞.matrix d)}
    {κ : ∀ d, ((F.family.P₀.rows (𝒞.matrix d) × F.family.P₁.rows (𝒞.matrix d)) ×
      (Fin (a d) → F.base)) →ₗ[F.base] (Fin (m d) → F.base)}
    (hb : ∀ d, IsCohomologyPresentation F.family (𝒞.matrix d) (b d) (κ d)) (u : F ⟶ U)
    (e : MvPolynomial (Σ d, Fin (a d)) F.base ≃ₐ[k] U.base)
    (he : ∀ x, e (MvPolynomial.C x) = u.base.hom x) :
    ∃ (s : twistedPoints i r U.family.P) (K : _),
      IsAtlasPoint (J := Σ d, Fin (m d)) u s K ∧ ∀ d, 𝒞.coord _ s d =
        ∑ j, e (MvPolynomial.X ⟨d, j⟩) • u.map.homOverlap.mapRows (b d j) := by
  obtain ⟨s, hs, hs'⟩ := 𝒞.exists_coord_eq b u fun d j ↦ e (MvPolynomial.X ⟨d, j⟩)
  choose κ' hκ hκ' using fun d ↦ (hb d).exists_forall (𝒞.isComatrix d)
  refine ⟨s, fun D ψ g₀ g₁ j ↦ κ' j.1 D (u ≫ ψ) ((𝒞.coord _ g₀ j.1, -𝒞.coord _ g₁⁻¹ j.1),
    fun l ↦ ψ.base.hom (e (MvPolynomial.X ⟨j.1, l⟩))) j.2, ⟨fun {D D'} w ψ g₀ g₁ j ↦ ?_,
      fun D φ g z ↦ ?_⟩, hs⟩
  · rw [← map_inv, 𝒞.coord_mapTwisted, 𝒞.coord_mapTwisted, ← map_neg]
    exact congrFun (hκ' j.1 (u ≫ ψ) w _ _ _) j.2
  · choose ψ hψ hψ' using fun y : ∀ d, Fin (a d) → D.base ↦
      ChartFamily.exists_comp_eq_of_polynomial he φ fun j ↦ y j.1 j.2
    refine existsUnique_of_parameters (ψ := ψ) (𝒞.existsUnique_solution (fun d ↦ hκ d D φ)
      (s := fun y ↦ mapTwisted (ψ y).map.homOverlap s) (fun y d ↦ by
        rw [hs', hψ]
        simp only [hψ']) g fun d j ↦ z ⟨d, j⟩) (fun y p ↦ ?_) fun ψ' p h ↦
      ⟨fun d j ↦ ψ'.base.hom (e (MvPolynomial.X ⟨d, j⟩)),
        ChartFamily.hom_ext_of_polynomial he ((hψ _).trans h.1.1.symm) (hψ' _)⟩
    simp only [hψ, hψ', true_and, funext_iff, Sigma.forall]

end MainEquivalence
