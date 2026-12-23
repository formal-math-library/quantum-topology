import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Criterion
import Canon.InfinityCat.EquivalentFunctors
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpTorusSupport
import Canon.Lemmas.SatakeTheory.Tori.QuasiSmooth.Proofs.LocalSystems
import Canon.Lemmas.SatakeTheory.Tori.QuasiSmooth.Proofs.ZeroSection

/-!
# Coherent sheaves with nilpotent support on the local systems of a torus

The global nilpotent cone of a torus is the zero section.  The local systems form a perfect
quasi-smooth stack, so the coherent sheaves supported there are the perfect ones, and an
Ind-completion of them that maps to the quasi-coherent sheaves is equivalent to these.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `SatakeTheory.Tori.isIndCompletion_nilpotentSupport`: the inclusion of the coherent sheaves with
  nilpotent support exhibits the quasi-coherent sheaves as their Ind-completion.
-/

noncomputable section

universe u

open CategoryTheory SSet Simplicial InfinityCat AlgebraicGeometry DerivedGeometry LanglandsStatement
  LanglandsSpectral HopfAlgebra CobordismGeneral.Localisation

namespace SatakeTheory.Tori

/-- A functor that exhibits an Ind-completion extends along one to a functor that preserves
colimits, and every such extension along an Ind-completion is an equivalence. -/
theorem exists_and_isEquivalence_of_isIndCompletion {C D : SSet.{u + 1}} {f : C ⟶ D}
    (hf : IsIndCompletion.{u} f) :
    (∃ (I : SSet.{u + 1}) (j : C ⟶ I) (Ψ : I ⟶ D), IsIndCompletion.{u} j ∧
      SSet.PreservesSmallColimits.{u} Ψ ∧ AreEquivalentFunctors (j ≫ Ψ) f) ∧
    ∀ (I : SSet.{u + 1}) (j : C ⟶ I) (Ψ : I ⟶ D), IsIndCompletion.{u} j →
      SSet.PreservesSmallColimits.{u} Ψ → AreEquivalentFunctors (j ≫ Ψ) f →
        InfinityCat.IsEquivalence Ψ := by
  refine ⟨⟨_, _, 𝟙 _, hf, fun K _ p c hc => ?_, ?_⟩,
    fun I j Ψ ⟨_, _, hI, hff, hcpt, hgen⟩ hΨ h => ?_⟩
  · rw [SSet.MapsToColimit, Category.comp_id]
    exact ⟨c, by simp, rfl, hc⟩
  · rw [Category.comp_id]
    exact ⟨Iso.refl _⟩
  · obtain ⟨_, _, -, hff', hcpt', hgen'⟩ := hf
    exact (isEquivalence_iff_of_isFilteredExtension (fun K hK hf p => hI K hK p hf)
      (isFullyFaithful_iff.2 hff) hcpt
      (fun P hP hcl => hgen P (fun a => hP _ ⟨a, rfl⟩) hcl)
      ⟨fun K hK p c _ hc => hΨ K hK p c hc, areNaturallyEquivalent_of_natEquiv h⟩).2
        ⟨(isFullyFaithful_iff.2 hff'), hcpt', fun P hP hcl => hgen' P (fun a => hP _ ⟨a, rfl⟩) hcl⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}

/-- **The global nilpotent cone of a torus is the zero section.** -/
theorem nilpotentSupport_eq_zeroSectionCondition_torus (hη : IsClassifyingStack k H η) {r : ℕ}
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) :
    nilpotentSupport X H η = Prestack.zeroSectionCondition (localSystems X BG) := by
  refine congrArg Prestack.SupportCondition.ofCharts (funext fun y => Set.Subset.antisymm ?_
    (zeroSectionLocus_subset_nilpotentPoints X hη (exists_borel_of_equiv e) y))
  rintro _ ⟨H', _, _, π, Z', η', f, hπ, hη', hf, y', a, φ, x, hφ, hx, rfl⟩
  obtain ⟨g, h₁, h₂⟩ :=
    exists_inverse_of_isInducedClassifyingMap hη hη' (hπ.bijective_of_equiv e) hf
  have h := (isPerfectArtinStack_hasQuasiSmoothAtlas_localSystems X hη e).2.finiteType_isQuasiSmooth
  exact Prestack.mem_zeroSectionLocus_of_annihilatesImage (isEquivalence_toAnimated k)
    (localSystemsMap X f) (isEquivalence_localSystemsMap X h₁ h₂) (fun y => (h y).1)
    (fun y => (h y).2) y y' a hφ hx

/-- **The quasi-coherent sheaves are the Ind-completion of the coherent sheaves with nilpotent
support.** -/
theorem isIndCompletion_nilpotentSupport (hη : IsClassifyingStack k H η) {r : ℕ}
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) :
    IsIndCompletion.{u}
      (Prestack.supportedCoherent (localSystems X BG) (nilpotentSupport X H η)).ι := by
  obtain ⟨hP, hA⟩ := isPerfectArtinStack_hasQuasiSmoothAtlas_localSystems X hη e
  rw [nilpotentSupport_eq_zeroSectionCondition_torus X hη e]
  exact isIndCompletion_supportedCoherent_zeroSection hA.finiteType_isQuasiSmooth hP

end SatakeTheory.Tori

end
