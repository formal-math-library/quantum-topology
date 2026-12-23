import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Approximation.FinitePresentation

/-!
# Coherent modules are finitely presented

On a locally Noetherian scheme a quasi-coherent module with finitely generated sections over the
affine opens is finitely presented: on an affine open it is the cokernel of a map of finite free
modules.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isFinitePresentation_of_coherent`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A finite presentation of a module gives one of the quasi-coherent module it defines. -/
lemma isFinite_presentationTilde {R : CommRingCat.{u}} (N : ModuleCat.{u} R) (s : Set N)
    (hs : Submodule.span R s = ⊤) (t : Set (s →₀ R))
    (ht : Submodule.span R t = LinearMap.ker (Finsupp.linearCombination R ((↑) : s → N)))
    [hs' : Finite s] [ht' : Finite t] : (presentationTilde N s hs t ht).IsFinite where
  isFiniteType_generators := ⟨hs'⟩
  isFiniteType_relations := ⟨ht'⟩

/-- A finitely generated module over a Noetherian ring gives a finite presentation of the
quasi-coherent module it defines. -/
theorem exists_finite_presentation_of_finite {R : CommRingCat.{u}} [IsNoetherianRing R]
    (G : (Spec R).Modules) [G.IsQuasicoherent]
    [Module.Finite R ((modulesSpecToSheaf.obj G).presheaf.obj (.op ⊤))] :
    ∃ P : G.Presentation, P.IsFinite := by
  let N := (modulesSpecToSheaf.obj G).presheaf.obj (.op ⊤)
  obtain ⟨s, hs⟩ := ‹Module.Finite R N›.fg_top
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian
    (LinearMap.ker (Finsupp.linearCombination R fun x : (↑s : Set N) ↦ (x : N)))
  have : IsIso G.fromTildeΓ := isIso_fromTildeΓ_of_isQuasicoherent G
  exact exists_finite_presentation_of_isIso G.fromTildeΓ
    ⟨presentationTilde N s hs t ht, isFinite_presentationTilde N s hs t ht⟩

/-- A module of finite type on the spectrum of a ring, in terms of global sections. -/
lemma finite_of_finite_sections {R : CommRingCat.{u}} (G : (Spec R).Modules)
    [h : Module.Finite R Γ(G, (⊤ : (Spec R).Opens))] :
    Module.Finite R ((modulesSpecToSheaf.obj G).presheaf.obj (.op ⊤)) :=
  h

/-- Over an affine open set a coherent module has a finite presentation. -/
lemma exists_finite_presentation_over_of_coherent [IsLocallyNoetherian X] {M : X.Modules}
    (hM : coherent M) {U : X.Opens} (hU : IsAffineOpen U) :
    ∃ P : SheafOfModules.Presentation (SheafOfModules.over M U), P.IsFinite := by
  have := hM.1
  have := isNoetherianRing_sections hU
  have := hM.2 U hU
  have := ((isQuasicoherent_iff_forall_isLocalizingOn M).1 ‹_› U
    hU).isQuasicoherent_restrict_fromSpec hU
  have : Module.Finite Γ(X, U) Γ(M.restrict hU.fromSpec, (⊤ : (Spec Γ(X, U)).Opens)) :=
    Module.Finite.equiv (sectionsFromSpecEquiv M hU).symm
  have := finite_of_finite_sections (M.restrict hU.fromSpec)
  obtain ⟨P₀, hP₀⟩ := exists_finite_presentation_of_finite (M.restrict hU.fromSpec)
  obtain ⟨P, hP⟩ := exists_presentation_over M hU P₀
  exact ⟨P, hP hP₀⟩

/-- **Coherent modules are finitely presented.** -/
theorem isFinitePresentation_of_coherent [IsLocallyNoetherian X] {M : X.Modules}
    (hM : coherent M) : SheafOfModules.IsFinitePresentation.{u} (R := X.ringCatSheaf) M := by
  choose P hP using fun U : X.affineOpens ↦ exists_finite_presentation_over_of_coherent hM U.2
  let σ : SheafOfModules.QuasicoherentData.{u} (R := X.ringCatSheaf) M :=
    { I := X.affineOpens
      X := fun U ↦ U.1
      coversTop := (Opens.coversTop_iff X _).mpr (iSup_affineOpens_eq_top X)
      presentation := P }
  have hσ : σ.IsFinitePresentation :=
    SheafOfModules.QuasicoherentData.IsFinitePresentation.mk.{u, u, u, u} hP
  constructor
  exact ⟨σ, hσ⟩

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
