/-
The signed hat differential for the absolute orientations.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.RegularPaths
import Canon.Lemmas.FloerTheory.SuturedRefined.SelectedPart
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteRule

/-!
# The absolute numbers of discs as a differential

On a diagram with one basepoint let a system of orientations give the discs of a path the signs of a
sign rule. Then the entries of its signed hat differential are the numbers of discs by the rule. The
absolute orientations of the two families are such a system for the absolute rule.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.hatSigned_single`: the entries for a sign rule.
* `RefinedNotions.SignedNaturality.hatSigned_discOrientation`: the entries for the absolute rule.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FarFloer.Based FarFloer.Signs
open FloerAnalysis.Degeneration (Disc)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : BasedDiagram} {A : FarFloer.Based.AnalyticData D}
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **The entries of the signed hat differential** are the numbers of discs by a sign rule with the
signs of the system. -/
theorem SignRule.hatSigned_single (σ : SignRule D.Surface D.d) (o : Systems A) (m : Fin D.k)
    (hk : ∀ i, i = m) {x y : ↥(univ : Set D.Generator)}
    (ho : ∀ t : Disc D.lower D.upper J x.1 y.1, σ.disc t = o.diskSign J t.1.1 t.2.1)
    (hfin : Finite (HatOrbit J x.1 y.1)) :
    hatSigned o J (Finsupp.single x 1) y = σ.discCount (D.w m) J x.1 y.1 := by
  have hfree : ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x.1 : SymmetricProductSpace D.Surface D.d) y.1,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ 0 →
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ := fun φ h i n => by
    rw [hk i]
    exact ⟨fun hn => (CLS.existsUnique_hasClassMultiplicity
      (fun k hk => D.w_notMem m (.inl (mem_iUnion.2 ⟨k, hk⟩)))
      (fun k hk => D.w_notMem m (.inr (mem_iUnion.2 ⟨k, hk⟩))) φ).unique hn h, fun hn => hn ▸ h⟩
  let E : (Σ φ : {φ // IsHatClass D x.1 y.1 φ},
      ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1.1 y.1.1 φ.1)) ≃
      {t : Disc D.lower D.upper J x.1 y.1 //
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 0} :=
    { toFun := fun t => ⟨⟨⟨t.1.1, (isHatClass_iff_avoids.1 t.1.2).2⟩, t.2⟩, (t.1.2.2 m 0).2 rfl⟩
      invFun := fun t => ⟨⟨t.1.1.1, isHatClass_iff_avoids.2 ⟨hfree _ t.2, t.1.1.2⟩⟩, t.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E' : (Σ φ : {φ // IsHatClass D x.1 y.1 φ},
      ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1.1 y.1.1 φ.1)) ≃ HatOrbit J x.1 y.1 :=
    { toFun := fun t => ⟨⟨t.1.1, isHatClass_iff_avoids.1 t.1.2⟩, t.2⟩
      invFun := fun t => ⟨⟨t.1.1, isHatClass_iff_avoids.2 t.1.2⟩, t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [FarFloer.Sutured.hatSigned_single, signedCount_eq_finsum o (Finite.of_equiv _ E'.symm)]
  exact finsum_eq_of_bijective E E.bijective fun t => (ho (E t).1).symm

/-- **The absolute numbers of discs** of two families are the entries of the signed hat differential
for their absolute orientations. -/
theorem hatSigned_discOrientation (hl : IsSmoothFamily D.lower) (hu : IsSmoothFamily D.upper)
    (hx : Crosses D.lower D.upper) (m : Fin D.k) (hk : ∀ i, i = m) (hJ : A.IsPath J)
    (x y : ↥(univ : Set D.Generator)) (hfin : Finite (HatOrbit J x.1 y.1)) :
    hatSigned (restrictPaths (discOrientation hl hu hx) (paths_subset_tamed A)) J
      (Finsupp.single x 1) y = (absoluteRule D.Surface D.d).discCount (D.w m) J x.1 y.1 :=
  SignRule.hatSigned_single _ _ m hk (fun t => (dif_pos ⟨hl, hu, hx⟩).trans
    (diskSign_eq_of_sign_eq (o := restrictPaths (discOrientation hl hu hx) (paths_subset_tamed A))
      hJ (paths_subset_tamed A hJ) (fun _ _ _ _ => rfl) t.2.1)) hfin

end RefinedNotions.SignedNaturality
