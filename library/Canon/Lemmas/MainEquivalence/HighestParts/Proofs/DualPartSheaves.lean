import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor
import Canon.Lemmas.MainEquivalence.HighestParts.DegreeTransformations
import Canon.Lemmas.MainEquivalence.HighestParts.DualParts
import Canon.Lemmas.MainEquivalence.Reducible.DualMaps

/-!
# The dual sheaves of an irreducible representation and of its highest part

Let contravariant functors take the graded representations of a reductive group to the dual sheaves
on classifying stacks, one of them those of the highest parts.  Their values at an irreducible
representation are the sheaves of irreducible representations with the same highest weight, for a
Borel subgroup of the opposite parabolic subgroup.

## Main result

* `MainEquivalence.exists_dualValues_iso`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HopfAlgebra Opposite DerivedGeometry LanglandsSpectral FDComod
  SatakeTheory SatakeTheory.MainEquivalence

namespace MainEquivalence

/-- A representation in one degree, without the degree. -/
def ofDegreeIso {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] (w : ℤ)
    (V : FDComod.{u, u} k A) : corestrictObj (graphHom (.id k A) 1).toCoalgHom
      (corestrictObj (ofDegree k A w) V) ≅ V :=
  isoOfLinearEquiv (M := corestrictObj (graphHom (.id k A) 1).toCoalgHom
      (corestrictObj (ofDegree k A w) V)) (N := V) (LinearEquiv.refl k V)
    (mem_homSubmodule_of_forall_act_comm _ fun φ => by
      have h : (φ ∘ₗ (graphHom (.id k A) 1).toCoalgHom.toLinearMap) ∘ₗ
          (ofDegree k A w).toLinearMap = φ :=
        LinearMap.ext fun a => congrArg φ (graphHom_one_ofDegree (j := .id k A) a)
      exact (act_corestrictObj (graphHom (.id k A) 1).toCoalgHom φ _).trans
        ((act_corestrictObj (ofDegree k A w) _ V).trans (congrArg (fun φ => act φ V) h)))

variable {k Y A A' Q : Type u} [Field k] [IsAlgClosed k] [CharZero k] [AddCommGroup Y]
  [Module.Free ℤ Y] [Module.Finite ℤ Y] [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [ConnectedSpace (PrimeSpectrum A)] [CommRing A'] [HopfAlgebra k A'] [CommRing Q] [HopfAlgebra k Q]
  -- the Levi subgroup
  (hA : IsReductive k A) {l : Y →+ ℤ} {T S : BorelTorus k A Y} {T' : BorelTorus k A' Y}
  {π : A →ₐc[k] Q} {ι : Q →ₐc[k] A'} {ρ : A' →ₐc[k] Q} {ζ : A' →ₐc[k] AddMonoidAlgebra k ℤ}
  (hl : T.IsDominant l) (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π))
  (hT : T'.torus.comp (ι.comp π) = T.torus)
  (hpos : T'.positiveRoots = {α ∈ T.positiveRoots | l α = 0})
  -- the other Borel subgroup
  (hS : S.torus = T.torus) (hSl : S.IsDominant (-l)) (hS' : T'.positiveRoots ⊆ S.positiveRoots)
  -- the sheaves
  {BG BM : Prestack k} {η : classifyingPoints k A ⟶ BG.obj} {η' : classifyingPoints k A' ⟶ BM.obj}
  {G : _} (hR : IsRealisation η G) {G' : _} (hR' : IsRealisation η' G')
  {V : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    T.torus)).FullSubcategoryᵒᵖ ⥤ sheafColours BG}
  (hV : AreDual (((levelRepresentations _).ι ⋙ corestrict (graphHom (.id k A) 1).toCoalgHom) ⋙
    hR.sheaves) V)
  {V' : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    T.torus)).FullSubcategoryᵒᵖ ⥤ sheafColours BM} (hV' : AreDual (D.functor ⋙ hR'.sheaves) V')
  {w : ℕ}

include hA hl hD hT hpos hS hSl hS' hV hV'

/-- **The dual values at an irreducible representation** and at its highest part are those of
irreducible representations with the same highest weight, if the degree is the largest one. -/
theorem exists_dualValues_iso (U : (ofDegreeProperty (boundedRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)) w).FullSubcategory)
    (hU : Simple U.obj) : ∃ (V₀ : FDComod.{u, u} k A) (V₀' : FDComod.{u, u} k A') (ν : Y),
      Simple V₀ ∧ S.IsHighestWeight V₀ ν ∧
      Nonempty (V.obj (op ((degreeInclusion _ w ⋙ ofBounded _).obj U)) ≅ hR.sheaves.obj V₀) ∧
      Nonempty (V'.obj (op ((degreeInclusion _ w ⋙ ofBounded _).obj U)) ≅ hR'.sheaves.obj V₀') ∧
      (-l ν = w ∧ Simple V₀' ∧ T'.IsHighestWeight V₀' ν ∨ -l ν < w ∧ Subsingleton V₀') := by
  obtain ⟨p, -⟩ := hV
  obtain ⟨p', -⟩ := hV'
  let _ : HasRightDual U.obj := (nonempty_hasRightDual U.obj).some
  let V₀ : FDComod.{u, u} k A := U.objᘁ
  have hV₀ : Simple V₀ := simple_rightDual hA.isSemisimple_comod (V := U.obj)
  let q : ExactPairing V₀ U.obj := BraidedCategory.exactPairing_swap U.obj V₀
  obtain ⟨ν, hν⟩ := exists_isHighestWeight hA S V₀
  let U' : FDComod.{u, u} k A' := D.functor.obj ((degreeInclusion _ w ⋙ ofBounded _).obj U)
  let _ : HasRightDual U' := (nonempty_hasRightDual U').some
  let V₀' : FDComod.{u, u} k A' := U'ᘁ
  let q' : ExactPairing V₀' U' := BraidedCategory.exactPairing_swap U' V₀'
  obtain ⟨h₁, h₂, h₃⟩ := D.isHighestWeight_dual hA hl hD hT hpos hS hSl hS' (V := U.obj) hν
    U.property
  refine ⟨V₀, V₀', ν, hV₀, hν, ⟨leftDualIso (p _) (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _
    hR.sheaves _ V₀ _ (exactPairingCongrRight (ofDegreeIso w U.obj)))⟩, ⟨leftDualIso (p' _)
      (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ hR'.sheaves _ V₀' U' q')⟩, ?_⟩
  rcases h₁.eq_or_lt with h | h
  · exact .inl ⟨h, @h₂ h V₀' q'⟩
  · have : Subsingleton U' := h₃ h
    exact .inr ⟨h, ⟨fun x y => (isPerfPair_evalForm U' V₀').bijective_left.1
      (LinearMap.ext fun z => congrArg₂ _ (Subsingleton.elim _ _) rfl)⟩⟩

end MainEquivalence

end
