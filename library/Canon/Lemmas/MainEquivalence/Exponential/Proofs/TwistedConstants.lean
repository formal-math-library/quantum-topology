import Canon.Lemmas.MainEquivalence.Irregular.Proofs.SliceDirectImage

/-!
# Twisted constant crystals

The exponential of a coordinate along the fibres of a map has no cohomology along the fibres, with
coefficients in any complex from the target.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isZero_directImage_exponentialTwist_derivedPullback`
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.SmoothCrystals

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Twisted direct images of inverse images vanish** if a locally nilpotent field along the fibres
takes the function of the twist to a nonzero constant. -/
theorem isZero_directImage_exponentialTwist_derivedPullback {R B : Type u} [CommRing R]
    [Algebra k R] [Algebra.Smooth k R] [CommRing B] [Algebra k B] [Algebra.Smooth k B]
    {p : R →ₐ[k] B} (hp : p.toRingHom.Flat) {D : Derivation k B B} (hD : ∀ x, ∃ n, D^[n] x = 0)
    (h : ∀ r, D (p r) = 0) {ψ : B} {c : k} (hc : c ≠ 0) (hψ : D ψ = algebraMap k B c)
    (V : DerivedCategory (ModuleCat.{u} (differentialOperators k R))) :
    IsZero ((directImage p).obj ((exponentialTwist ψ).obj ((derivedPullback p).obj V))) := by
  let _ : Algebra R B := p.toRingHom.toAlgebra
  have : IsScalarTower k R B := .of_algebraMap_eq fun c => (p.commutes c).symm
  have : Module.Flat R B := hp
  obtain ⟨_, _⟩ := preservesFiniteLimits_colimits_inverseImage (k := k) (R := R) (S := B)
  obtain ⟨e⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback p)
  let I := inverseImage k R B
  let T : ModuleCat.{u} (differentialOperators k B) ⥤ ModuleCat.{u} (differentialOperators k B) :=
    ModuleCat.restrictScalars (expTwist (k := k) ψ).toRingEquiv.toRingHom
  let K₀ : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ :=
    DerivedCategory.Q.objPreimage V
  let K := (T.mapHomologicalComplex _).obj ((I.mapHomologicalComplex _).obj K₀)
  have hs : D (c⁻¹ • ψ) = 1 := by
    rw [D.map_smul, hψ, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hc, map_one]
  let i : (derivedPullback p).obj V ≅ DerivedCategory.Q.obj ((I.mapHomologicalComplex _).obj K₀) :=
    (derivedPullback p).mapIso (DerivedCategory.Q.objObjPreimageIso V).symm ≪≫ e.app _ ≪≫
      I.mapDerivedCategoryFactors.app K₀
  refine (isZero_directImage_of_slice p hD hs h K fun n => ?_).of_iso ((directImage p).mapIso
    (T.mapDerivedCategory.mapIso i ≪≫ T.mapDerivedCategoryFactors.app _))
  have h0 (x : K₀.X n) : ∃ m : ℕ, (0 : Derivation k R R).toOperator ^ m • x = 0 :=
    ⟨1, (congrArg (· • x) ((pow_one _).trans (Subtype.ext rfl))).trans (zero_smul _ x)⟩
  have h1 := bijective_add_algebraMap_smul (D := differentialOperators k B)
    (M := I.obj (K₀.X n)) (d := D.toOperator)
    (exists_pow_toOperator_smul_eq_zero (L := K₀.X n) (v := D)
      (fun r => (h r).trans (map_zero _).symm) hD h0) hc
  have h2 : expTwist ψ D.toOperator =
      D.toOperator + algebraMap k (differentialOperators k B) c := by
    rw [expTwist_derivation ψ (D := D) fun _ => rfl, hψ]
    exact congrArg (_ + ·) (mulOperator.commutes c)
  refine (congrArg Function.Bijective (funext fun x => ?_)).mp h1
  exact congrArg (fun P : differentialOperators k B => P • (show I.obj (K₀.X n) from x)) h2.symm

end SatakeTheory.CoarseFunctor.Joint

end
