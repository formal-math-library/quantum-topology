/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.Grothendieck
import Canon.Lemmas.SatakeTheory.IntermediateClauses
import Canon.Lemmas.SatakeTheory.Unique.BigModules.Socle

/-!
# Coherent big Satake modules are holonomic

A coherent D-module on a quasi-compact smooth scheme is a Noetherian object, so it has any property
that passes to extensions and holds for a non-zero submodule of each of its non-zero quotients. A
big Satake module contains an intersection cohomology module; so the coherent ones are holonomic,
hence objects of the Satake category at the level.

## Main results

* `SatakeTheory.prop_of_isNoetherianObject`
* `SatakeTheory.IsBigSatakeModule.isSatakeModule`
-/

noncomputable section

universe v u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  MatrixRealisation Opposite TopologicalSpace

namespace SatakeTheory

/-- **Noetherian induction in an abelian category.** A property that zero objects have and that
passes to extensions holds for a Noetherian object once it holds for a non-zero subobject of each
of its non-zero quotients. -/
theorem prop_of_isNoetherianObject {C : Type u} [Category.{v} C] [Abelian C]
    (p : ObjectProperty C) (hzero : ∀ E, IsZero E → p E)
    (hext : ∀ S : ShortComplex C, S.ShortExact → p S.X₁ → p S.X₃ → p S.X₂) {M : C}
    [IsNoetherianObject M]
    (h : ∀ (E : C) (π : M ⟶ E), Epi π → ¬ IsZero E →
      ∃ (T : C) (t : T ⟶ E), Mono t ∧ ¬ IsZero T ∧ p T) : p M := by
  suffices h : ∀ (s : Subobject M) (E : C) (π : M ⟶ E), Epi π → kernelSubobject π = s → p E from
    h _ M (𝟙 M) inferInstance rfl
  intro s
  induction s using (wellFounded_gt (α := Subobject M)).induction with
  | _ s ih => ?_
  intro E π hπ hs
  by_cases hE : IsZero E
  · exact hzero _ hE
  obtain ⟨T, t, _, hT, hpT⟩ := h E π hπ hE
  refine hext (ShortComplex.mk t (cokernel.π t) (cokernel.condition t))
    { exact := ShortComplex.exact_cokernel _ } hpT
    (ih _ (lt_of_le_of_ne (hs ▸ kernelSubobject_comp_le π (cokernel.π t)) fun hk => hT ?_)
      _ (π ≫ cokernel.π t) inferInstance rfl)
  have hz : kernel.ι (π ≫ cokernel.π t) ≫ π = 0 := by
    rw [← kernelSubobject_factors_iff, hs, hk]
    exact kernelSubobject_factors _ _ (kernel.condition _)
  have hr : cokernel.π t ≫ Abelian.epiDesc (π ≫ cokernel.π t) π hz = 𝟙 E := by
    rw [← cancel_epi π, ← Category.assoc, Abelian.comp_epiDesc, Category.comp_id]
  have : Mono (cokernel.π t) := mono_of_mono_fac hr
  exact IsZero.of_mono_eq_zero t (zero_of_comp_mono _ (cokernel.condition t))

/-- An order with a strictly increasing map to a finite product of orders without infinite
increasing sequences has no such sequences. -/
theorem wellFoundedGT_of_strictMono {α : Type*} [Preorder α] {ι : Type*} [Finite ι] {β : ι → Type*}
    [∀ i, PartialOrder (β i)] {f : α → ∀ i, β i} (hf : StrictMono f)
    (h : ∀ i, WellFoundedGT (β i)) : WellFoundedGT α :=
  have : WellFoundedGT (∀ i, β i) := ⟨(inferInstance : WellFoundedLT (∀ i, (β i)ᵒᵈ)).wf⟩
  hf.wellFoundedGT

section Coherent

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- Submodules of the sections of a coherent D-module on a chart satisfy the ascending chain
condition. -/
theorem wellFoundedGT_submodule_dSections (hM : IsCoherentDModule M) {V : X.left.Opens}
    (hV : IsAffineOpen V) {m : ℕ} (c : CoordinateSystem k Γ(X.left, V) (Fin m)) :
    WellFoundedGT (Submodule (differentialOperatorsOn X V) (dSections M V)) :=
  have := isNoetherianRing_sections hV
  have : Module.Finite (differentialOperatorsOn X V) (dSections M V) := hM.finite hV
  isNoetherian_iff'.1 (DifferentialFrame.isNoetherian_of_finite
    (Φ := differentialFrameOn X hV c) _)

/-- A coherent D-module on a quasi-compact smooth scheme is a Noetherian object. -/
theorem isNoetherianObject_of_isCoherentDModule [CompactSpace X.left] (hM : IsCoherentDModule M) :
    IsNoetherianObject (⟨M, isQuasicoherent_of_isCoherent hM⟩ : DModule X) := by
  choose V hxV hV m hc using exists_isAffineOpen_coordinateSystem X
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X.left))
    (fun x => (V x).isOpen) fun x _ => Set.mem_iUnion.2 ⟨x, hxV x⟩
  refine ⟨wellFoundedGT_of_strictMono (strictMono_subobjectSections
    (M := (⟨M, isQuasicoherent_of_isCoherent hM⟩ : DModule X)) (fun x : t => V x) (fun x => hV x)
      (eq_top_iff.2 fun x _ => ?_))
        fun x => wellFoundedGT_submodule_dSections hM (hV x) (hc x).some⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxy⟩

/-- A coherent D-module is holonomic when each of its non-zero quotients receives a non-zero map
from a simple holonomic module. -/
theorem isHolonomicDModule_of_quotients [CompactSpace X.left] (hM : IsCoherentDModule M)
    (h : ∀ (E : SheafOfModules.{u} (differentialOperatorSheaf X)) (π : M ⟶ E), Epi π →
      isQuasicoherentDModule X E → ¬ IsZero E →
      ∃ (T : SheafOfModules.{u} (differentialOperatorSheaf X)) (t : T ⟶ E), t ≠ 0 ∧
        IsSimpleDModule T ∧ IsHolonomicDModule T) : IsHolonomicDModule M := by
  have := isNoetherianObject_of_isCoherentDModule hM
  refine prop_of_isNoetherianObject (C := DModule X) (M := ⟨M, isQuasicoherent_of_isCoherent hM⟩)
    (fun E => IsHolonomicDModule E.obj)
    (fun E hE => isHolonomicDModule_of_isZero ((isQuasicoherentDModule X).ι.map_isZero hE))
    (fun S hS h₁ h₃ => isHolonomicDModule_of_shortExact
      (hS.map_of_exact (isQuasicoherentDModule X).ι) h₁ h₃) fun E π _ hE => ?_
  obtain ⟨T, t, ht, ⟨hTq, _⟩, hT⟩ := h E.obj π.hom
    (inferInstanceAs (Epi ((isQuasicoherentDModule X).ι.map π))) E.property
    fun h => hE ((IsZero.iff_id_eq_zero E).2 (ObjectProperty.hom_ext _
      ((IsZero.iff_id_eq_zero _).1 h)))
  let g : (⟨T, hTq⟩ : DModule X) ⟶ E := ObjectProperty.homMk t
  exact ⟨_, g, mono_of_nonzero_from_simple fun h => ht (congrArg (fun q => q.hom) h),
    Simple.not_isZero _, hT⟩

end Coherent

attribute [local instance] smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H} {N : ℕ}
  {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

include hG

/-- **A coherent big Satake module is an object of the Satake category at the level.** -/
theorem IsBigSatakeModule.isSatakeModule (hM : IsBigSatakeModule ρ P N M)
    (hc : IsCoherentDModule M) : ρ.IsSatakeModule P N M := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := ρ.isProper_latticeAmbient N k
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  refine isSatakeModule_iff.2 ⟨isHolonomicDModule_of_quotients hc fun E π _ hEq hE => ?_, hM⟩
  obtain ⟨ν, L, hν, hL, f, hf⟩ := (hM.of_epi π hEq).exists_hom_ne_zero hG hE
  exact ⟨L, f, hf, IsIntersectionCohomology.isSimpleDModule hG P ρ hν hL,
    isHolonomic_of_isIntermediateExtension hL.2⟩

end SatakeTheory
