/-
Maps between Floer groups over the integers that match the generators.
-/
import Canon.FloerApplications.ContactIndependence.SignedSystem
import Canon.Lemmas.ContactCurves.CobordismReduction
import Canon.Lemmas.FloerApplications.ContactIndependence.ScalarMaps
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology

/-!
# Matchings of generators

A one-to-one matching of generators is an isomorphism of Floer groups over the integers as soon as
nothing is counted on either side.  The matching of all generators with themselves is the identity.

## Main results

* `StatementNotions.exists_equiv_inducesOnHomology`: isomorphisms of chains give ones of homology.
* `StatementNotions.exists_equiv_isInducedBySignedRelation`: the isomorphism of a matching where
  nothing is counted.
* `StatementNotions.isInducedBySignedRelation_refl`: the multiples of the identity.
-/

open scoped Manifold ContDiff Polynomial
open ContactCurves.CobordismReduction (lowerLevel_hat_eq_zero)
open FarFloer.ContactIndependence FloerAnalysis HeegaardFloer Set

noncomputable section

namespace StatementNotions

section Levels

variable {R G G' : Type*} [CommRing R] {L : Set ℤ} {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R}

/-- An isomorphism of chains that respects the differentials and `U` induces one of the homology. -/
theorem exists_equiv_inducesOnHomology (f : (G × L →₀ R) ≃ₗ[R] (G' × L →₀ R))
    (hδ : f.toLinearMap ∘ₗ levelDifferential c L = levelDifferential c' L ∘ₗ f.toLinearMap)
    (hU : f.toLinearMap ∘ₗ lowerLevel R G L = lowerLevel R G' L ∘ₗ f.toLinearMap) :
    ∃ e : levelHomology c L ≃ₗ[R[X]] levelHomology c' L,
      InducesOnHomology f.toLinearMap e.toLinearMap := by
  have inv : ∀ {a b}, f.toLinearMap ∘ₗ a = b ∘ₗ f.toLinearMap →
      f.symm.toLinearMap ∘ₗ b = a ∘ₗ f.symm.toLinearMap := fun {a b} h =>
    LinearMap.ext fun v => f.injective (by
      simpa using (LinearMap.congr_fun h (f.symm v)).symm)
  obtain ⟨m, hm⟩ := exists_inducesOnHomology hδ hU
  obtain ⟨m', hm'⟩ := exists_inducesOnHomology (inv hδ) (inv hU)
  refine ⟨.ofLinearMap m m' ((hm.comp hm').unique ?_) ((hm'.comp hm).unique ?_), hm⟩
  · rw [f.comp_symm]
    exact .id
  · rw [f.symm_comp]
    exact .id

end Levels

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath} {G : Set D.Generator} {G' : Set D'.Generator} {f : Flavour}

/-- The number of discs that the differential over the integers counts. -/
abbrev discCount (D : AnalyticDiagram X.orientation) (o : D.Orientations) (J : D.StructurePath)
    (x y : D.Generator) : ℤ → ℤ :=
  AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ D.lower)
    (range ∘ D.upper) D.basepoint J x.1 y.1
    fun φ O => CoherentOrientation.diskSign o (x := x) (y := y) J φ O

/-- The differential of a hat complex is zero where no disc off the basepoint is counted. -/
theorem levelDifferential_hat_eq_zero {G : Type} {c : G → G → ℤ → ℤ} (h : ∀ x y, c x y 0 = 0) :
    levelDifferential c Flavour.hat.levels = 0 :=
  Finsupp.lhom_ext fun p r => by
    obtain ⟨x, i, hi⟩ := p
    obtain rfl : i = 0 := hi
    have h0 : ∀ q : G × Flavour.hat.levels, c x q.1 (-q.2) = 0 := fun q => by
      rw [show (q.2 : ℤ) = 0 from q.2.2, neg_zero]
      exact h x q.1
    simp [levelDifferential, h0]

/-- Between hat complexes with differential zero every map of chains gives one of the homology. -/
theorem exists_inducesOnHomology_of_zero {G G' : Type} {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ}
    (h : ∀ x y, c x y 0 = 0) (h' : ∀ x y, c' x y 0 = 0)
    (F : (G × Flavour.hat.levels →₀ ℤ) →ₗ[ℤ] (G' × Flavour.hat.levels →₀ ℤ)) :
    ∃ e : levelHomology c Flavour.hat.levels →ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels,
      InducesOnHomology F e := by
  have hd := levelDifferential_hat_eq_zero h
  have hd' := levelDifferential_hat_eq_zero h'
  exact exists_inducesOnHomology (by rw [hd, hd', LinearMap.comp_zero, LinearMap.zero_comp])
    (by rw [lowerLevel_hat_eq_zero, lowerLevel_hat_eq_zero, LinearMap.comp_zero,
      LinearMap.zero_comp])

/-- **Where nothing is counted** a one-to-one matching of the generators gives an isomorphism of
the groups of every flavour. -/
theorem exists_equiv_isInducedBySignedRelation {R : D.SymProduct → D'.SymProduct → Prop}
    (f : Flavour) (e : G ≃ G') (he : ∀ x y, R x.1.1 y.1.1 ↔ y = e x) (o : D.Orientations)
    (o' : D'.Orientations) (h : ∀ x y n, discCount D o J x y n = 0)
    (h' : ∀ x y n, discCount D' o' J' x y n = 0) :
    ∃ F : D.integralHomology o J f G ≃ₗ[ℤ[X]] D'.integralHomology o' J' f G',
      IsInducedBySignedRelation R 1 o o' f J J' G G' F.toLinearMap := by
  let g : (G × f.levels →₀ ℤ) ≃ₗ[ℤ] (G' × f.levels →₀ ℤ) :=
    Finsupp.domLCongr (e.prodCongr (Equiv.refl _))
  have h1 : levelMap (signedPointCoefficient (fun (x : G) (y : G') => R x.1.1 y.1.1) fun _ _ => 1)
      f.levels = g.toLinearMap := by
    refine Finsupp.lhom_ext fun p c => ?_
    rw [levelMap, Finsupp.linearCombination_single, finsum_eq_single _ (e p.1, p.2)]
    · simp [g, signedPointCoefficient, (he p.1 _).2 rfl]
      rfl
    · rintro ⟨y, j⟩ hne
      rw [Finsupp.single_eq_zero, signedPointCoefficient, if_neg]
      rintro ⟨hj, hy⟩
      exact hne (Prod.ext ((he _ _).1 hy) (Subtype.ext (sub_eq_zero.1 hj).symm))
  have h2 : levelDifferential (fun x y : G => discCount D o J x.1 y.1) f.levels = 0 :=
    Finsupp.lhom_ext fun p c => by simp [levelDifferential, h]
  have h3 : levelDifferential (fun x y : G' => discCount D' o' J' x.1 y.1) f.levels = 0 :=
    Finsupp.lhom_ext fun p c => by simp [levelDifferential, h']
  obtain ⟨F, hF⟩ := exists_equiv_inducesOnHomology (c := fun x y : G => discCount D o J x.1 y.1)
    (c' := fun x y : G' => discCount D' o' J' x.1 y.1) g
    (by rw [h2, h3, LinearMap.comp_zero, LinearMap.zero_comp])
    (Finsupp.lhom_ext fun ⟨x, i⟩ c => by
      by_cases hi : (i : ℤ) - 1 ∈ f.levels <;> simp [lowerLevel, g, hi])
  exact ⟨F, (congrArg (InducesOnHomology · F.toLinearMap) h1).mpr hF⟩

/-- **The matching of the generators with themselves**, with one sign, induces this multiple of the
identity. -/
theorem isInducedBySignedRelation_refl (o : D.Orientations) (u : ℤˣ) :
    IsInducedBySignedRelation (Carries (Homeomorph.refl D.Surface)) (fun _ _ => u) o o f J J G G
      ((u : ℤ) • LinearMap.id) := by
  have h1 : levelMap (signedPointCoefficient (fun x y : G =>
      Carries (Homeomorph.refl D.Surface) x.1.1 y.1.1) fun _ _ => u) f.levels =
        (u : ℤ) • LinearMap.id := by
    refine Finsupp.lhom_ext fun p c => ?_
    rw [levelMap, Finsupp.linearCombination_single, finsum_eq_single _ p]
    · simp [signedPointCoefficient, (carries_id_iff p.1.1.1 p.1.1.1).2 rfl, mul_comm]
    · rintro ⟨y, j⟩ hne
      rw [Finsupp.single_eq_zero, signedPointCoefficient, if_neg]
      rintro ⟨hj, hy⟩
      exact hne (Prod.ext (Subtype.ext (Subtype.ext ((carries_id_iff p.1.1.1 y.1.1).1 hy)))
        (Subtype.ext (sub_eq_zero.1 hj).symm))
  exact (congrArg (InducesOnHomology · _) h1).mpr (ScalarMaps.inducesOnHomology_smul_id _)

end StatementNotions

end
