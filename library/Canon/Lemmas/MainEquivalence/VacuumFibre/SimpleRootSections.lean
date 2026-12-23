import Canon.Lemmas.ClassicalLanglands.CurveBridge.Omega
import Canon.Lemmas.LanglandsStatement.Whittaker.Character
import Canon.Lemmas.MainEquivalence.Chart.FrameTransition
import Canon.Lemmas.MainEquivalence.Slice.RegularForms

/-!
# Sections of the lines of the simple roots

A section of the line of a character of a torus bundle has values at a frame of the bundle: they are
functions on the two charts that differ by the transition function.  For the torus bundle `ρ(ω)` on
a curve of positive genus the line of a simple root is the canonical bundle, so it has a section
other than zero.

Original citation: Hartshorne, Algebraic Geometry.
See more: Stacks Project, Tag 0C1A; Schnell, Complex Manifolds; McMullen, Riemann Surfaces.

## Main results

* `MainEquivalence.exists_frameValues`: the values of a section.
* `MainEquivalence.exists_section_simpleRoot`: sections of the lines of the simple roots.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet HopfAlgebra LanglandsStatement ClassicalLanglands
  ClassicalLanglands.CurveBridge BunUnipotent BunUnipotent.Cospan
open Multiplicative (ofAdd)
open SatakeTheory.MainEquivalence (curveGenus)

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- The canonical bundle of a curve of positive genus has a section other than zero. -/
theorem exists_canonicalBundle_ne_zero [CharZero k] (hX : 1 ≤ curveGenus X) :
    ∃ s : Γ(Scheme.canonicalBundle X.hom, ⊤), s ≠ 0 := by
  have := isIntegral X.hom
  let _ := functionFieldAlgebra X.hom
  have := isCurveField X.hom
  let _ := fibreModule X.hom (Scheme.canonicalBundle X.hom)
  obtain ⟨η, hη, h⟩ := CurveField.exists_regularForm (k := k) (F := X.left.functionField)
    (Nat.one_le_iff_ne_zero.1 hX)
  let e := globalSectionsEquiv X.hom (hasFrames_canonicalBundle X.hom)
  have hv (P) : (omegaFibre X.hom).symm η ∈ lattice X.hom (Scheme.canonicalBundle X.hom) P :=
    (mem_lattice_canonicalBundle_iff X.hom P _).2 (by simpa using h P)
  refine ⟨e.symm ⟨_, (Submodule.mem_iInf _).2 hv⟩, fun h0 ↦ hη ?_⟩
  have h1 := congrArg Subtype.val ((AddEquiv.symm_apply_eq e).1 h0)
  rw [map_zero] at h1
  exact (LinearEquiv.map_eq_zero_iff _).1 h1

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

/-- **The values of a section of the line of a character at a frame** differ by the transition
function, and the section is zero on the first chart if its value there is zero. -/
theorem exists_frameValues {P : BorelTorus k H Λ} {F : SchemeTorsor P.torusGroup X}
    (w : TorusFrame F) {α : Λ} (s : Γ(F.associatedBundle (FDComod.character k α), ⊤)) :
    ∃ (a : w.curve.A₀) (b : w.curve.A₁), w.curve.i₀ a = w.point (ofAdd α) * w.curve.i₁ b ∧
      (a = 0 → Scheme.Modules.sectionRes _ (le_top : w.cover.U₀ ≤ ⊤) s = 0) := by
  let c := w.twoCharts
  have h₀ : ⊤ ≤ c.sect₀.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ ⊤) := le_rfl
  have h₁ : ⊤ ≤ c.sect₁.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ ⊤) := le_rfl
  refine ⟨F.pointValue c.sect₀ h₀ (lineFunction s), F.pointValue c.sect₁ h₁ (lineFunction s), ?_,
    fun h ↦ ?_⟩
  · have l₀ : ⊤ ≤ (affineMap (CommAlgCat.ofHom w.curve.i₀) ≫ c.sect₀).left ⁻¹ᵁ
      (F.proj.left ⁻¹ᵁ ⊤) := le_rfl
    have l₁ : ⊤ ≤ (affineMap (CommAlgCat.ofHom w.curve.i₁) ≫ c.sect₁).left ⁻¹ᵁ
      (F.proj.left ⁻¹ᵁ ⊤) := le_rfl
    exact (SchemeTorsor.pointValue_affineMap h₀ _ rfl l₀ _).symm.trans
      ((pointValue_lineFunction_act s l₀ c.point c.transition.symm l₁).trans
        (congrArg (_ * ·) (SchemeTorsor.pointValue_affineMap h₁ _ rfl l₁ _)))
  · have hU : ⊤ ≤ c.chart₀.left ⁻¹ᵁ w.cover.U₀ :=
      w.cover.isAffineOpen₀.fromSpec_preimage_self.ge
    have hU' : w.cover.U₀ ≤ Set.range c.chart₀.left := w.cover.isAffineOpen₀.range_fromSpec.ge
    have : IsOpenImmersion c.chart₀.left := w.cover.isAffineOpen₀.isOpenImmersion_fromSpec
    have hv : ⊤ ≤ c.sect₀.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ w.cover.U₀) :=
      le_preimage_proj c.sect₀_proj hU
    have hz : F.pointValue c.sect₀ hv (lineFunction (Scheme.Modules.sectionRes _
        (le_top : w.cover.U₀ ≤ ⊤) s)) = F.pointValue c.sect₀ hv (lineFunction (α := α) 0) := by
      rw [lineFunction_res, lineFunction_zero, map_zero, SchemeTorsor.pointValue_totalRes _ _ h₀]
      exact h
    exact (bijective_pointValue_lineFunction (R := .of k w.curve.A₀) c.sect₀_proj hU hU' α).1 hz

/-- **The lines of the simple roots of `ρ(ω)` have sections** other than zero, if the genus is
positive. -/
theorem exists_section_simpleRoot [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {P : Pinning k H Λ}
    {F : SchemeTorsor P.toBorelTorus.torusGroup X} (w : TorusFrame F) (hG : IsReductive k H)
    {θ : X.left.Modules}
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hF : IsRhoTorsor P.toBorelTorus θ F) (hX : 1 ≤ curveGenus X) {β : Λ} (hβ : β ∈ P.simpleRoots) :
    ∃ (a : w.curve.A₀) (b : w.curve.A₁), a ≠ 0 ∧
      w.curve.i₀ a = w.point (ofAdd β) * w.curve.i₁ b := by
  obtain ⟨s, hs⟩ := exists_canonicalBundle_ne_zero hX
  obtain ⟨eω⟩ := hθω
  obtain ⟨eβ⟩ := hF β
  let j : F.associatedBundle (FDComod.character k β) ≅ Scheme.canonicalBundle X.hom :=
    eβ ≪≫ eqToIso (congrArg (integralPower θ) (finsum_positiveCoroots_eq_two P hG hβ)) ≪≫
      (nonempty_integralPower_two_iso θ).some ≪≫ eω
  obtain ⟨a, b, hab, ha⟩ := exists_frameValues w (j.inv.app ⊤ s)
  refine ⟨a, b, fun h ↦ hs ?_, hab⟩
  have := isIntegral X.hom
  have : Nonempty w.cover.U₀ := w.cover.nonempty_inf.map fun x ↦ ⟨x.1, x.2.1⟩
  have : Nonempty (⊤ : X.left.Opens) := ⟨⟨genericPoint X.left, trivial⟩⟩
  have h1 : Scheme.Modules.sectionRes _ (le_top : w.cover.U₀ ≤ ⊤) s = 0 :=
    (ConcreteCategory.bijective_of_isIso (j.inv.app w.cover.U₀)).1
      ((Scheme.Modules.app_sectionRes j.inv le_top s).trans ((ha h).trans (map_zero _).symm))
  refine toFibre_injective (hasFrames_canonicalBundle X.hom) ⊤ ?_
  rw [map_zero, ← toFibre_res (le_top : w.cover.U₀ ≤ ⊤) s]
  exact (congrArg _ h1).trans (map_zero _)

end MainEquivalence

end
