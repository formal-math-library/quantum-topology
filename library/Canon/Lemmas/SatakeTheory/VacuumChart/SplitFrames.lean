import Canon.Lemmas.LanglandsStatement.Whittaker.RootLine
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.EquivariantGluing
import Canon.Lemmas.SatakeTheory.HiggsCovectors.OppositeTorus
import Canon.Lemmas.SatakeTheory.VacuumChart.SplitBundle

/-!
# Reductions in opposite position on two charts

A bundle with fixed torus bundle and a reduction to the opposite Borel subgroup that have common
frames on two charts of the curve come from the torus bundle.

## Main result

* `SatakeTheory.MainEquivalence.exists_isTorusSection_of_frames`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement SatakeTheory.CoarseFunctor
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (TorsorMapAlong)

namespace SatakeTheory.MainEquivalence

/-- A section over the torus bundle from common frames of two reductions to subgroups that meet in
the torus. -/
theorem exists_isTorusSection_of_discCover {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {P Q : BorelTorus k H Λ} (hQ : Q.torus = P.torus)
    {X : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup X}
    {z : BunUnipotentPoint P X F} {C : DiscCover (X ⊗ testScheme z.borel.algebra)}
    (hC : ∀ (b : C.punctured ⟶ P.borelGroup) (c : C.punctured ⟶ Q.borelGroup),
      b ≫ P.borelInclusion = c ≫ Q.borelInclusion →
        ∃ τ : C.punctured ⟶ P.torusGroup, τ ≫ P.torusInclusion = b ∧ τ ≫ Q.torusInclusion = c)
    {Z : SchemeTorsor Q.borelGroup (X ⊗ testScheme z.borel.algebra)}
    (q : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom Q.borel) Z z.group)
    {x₀ : C.off ⟶ z.borel.torsor.tot} (hx₀ : x₀ ≫ z.borel.torsor.proj = C.offι)
    {x₁ : C.disc ⟶ z.borel.torsor.tot} (hx₁ : x₁ ≫ z.borel.torsor.proj = C.discι)
    {ρ₀ : C.off ⟶ Z.tot} (h₀ : x₀ ≫ z.toGroup = ρ₀ ≫ q.hom)
    {ρ₁ : C.disc ⟶ Z.tot} (h₁ : x₁ ≫ z.toGroup = ρ₁ ≫ q.hom) :
    ∃ (s : z.torusTorsor.tot ⟶ z.borel.torsor.tot) (s' : z.torusTorsor.tot ⟶ Z.tot),
      BunUnipotentPoint.IsTorusSection s ∧ s ≫ z.toGroup = s' ≫ q.hom := by
  have (P : BorelTorus k H Λ) : Algebra.FinitePresentation k (H ⧸ P.borel) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have hPQ : Q.torusInclusion ≫ Q.borelInclusion = P.torusInclusion ≫ P.borelInclusion := by
    refine (algHomEquivSpec_comp _ _).symm.trans (Eq.trans ?_ (algHomEquivSpec_comp _ _))
    exact congrArg algHomEquivSpec (AlgHom.ext fun f => congr($hQ f))
  have hg : z.toGroup ≫ z.group.proj = z.borel.torsor.proj :=
    z.inducesGroup.comp_proj.trans (Category.comp_id _)
  have hga := z.inducesGroup.equivariant
  have hqa : Z.act ≫ q.hom = lift (fst _ _ ≫ q.hom) (snd _ _ ≫ Q.borelInclusion) ≫ z.group.act :=
    q.act_hom
  have hρ₀ : ρ₀ ≫ Z.proj = C.offι := by
    rw [← q.hom_proj, ← Category.assoc, ← h₀, Category.assoc, hg, hx₀]
  have hρ₁ : ρ₁ ≫ Z.proj = C.discι := by
    rw [← q.hom_proj, ← Category.assoc, ← h₁, Category.assoc, hg, hx₁]
  -- the transitions agree in the group, so they lie in the torus
  obtain ⟨b, hb, -⟩ := z.borel.torsor.existsUnique_translation (C.toOff ≫ x₀) (C.toDisc ≫ x₁) (by
    rw [Category.assoc, Category.assoc, hx₀, hx₁, C.isPullback.w])
  obtain ⟨c, hc, -⟩ := Z.existsUnique_translation (C.toOff ≫ ρ₀) (C.toDisc ≫ ρ₁) (by
    rw [Category.assoc, Category.assoc, hρ₀, hρ₁, C.isPullback.w])
  obtain ⟨τ, rfl, rfl⟩ := hC b c <| by
    refine (z.group.existsUnique_translation ((C.toOff ≫ x₀) ≫ z.toGroup)
      ((C.toDisc ≫ x₁) ≫ z.toGroup)
      (by simp only [Category.assoc, hg, hx₀, hx₁, C.isPullback.w])).unique ?_ ?_
    · rw [← hb, act_lift_comp hga]
    · rw [Category.assoc, Category.assoc, h₀, h₁, ← Category.assoc, ← Category.assoc, ← hc,
        act_lift_comp hqa]
  -- the frames of the torus bundle
  have hz := inducesTorusTorsor_torusPullbackLift z.fixed
  have hzp := torusPullbackLift_proj z.fixed
  have hzf := torusPullbackLift_fst z.fixed
  set y := torusPullbackLift z.fixed
  have hya {T} (p : T ⟶ z.borel.torsor.tot) (g : T ⟶ P.torusGroup) :
      (lift p (g ≫ P.torusInclusion) ≫ z.borel.torsor.act) ≫ y =
        lift (p ≫ y) g ≫ z.torusTorsor.act := by
    have h := lift p g ≫= hz.torus_equivariant
    rwa [comp_lift_assoc, comp_lift_assoc, lift_fst, lift_snd_assoc, lift_fst_assoc, lift_snd,
      ← Category.assoc] at h
  have hf₀ : (x₀ ≫ y) ≫ z.torusTorsor.proj = C.offι := by rw [Category.assoc, hzp, hx₀]
  have hf₁ : (x₁ ≫ y) ≫ z.torusTorsor.proj = C.discι := by rw [Category.assoc, hzp, hx₁]
  have hy : C.toDisc ≫ x₁ ≫ y = lift (C.toOff ≫ x₀ ≫ y) τ ≫ z.torusTorsor.act := by
    rw [← reassoc_of% hb, ← Category.assoc _ _ y, hya, Category.assoc]
  obtain ⟨s, hs, hsp, hsa⟩ := C.exists_hom_of_sections (φ := P.torusInclusion) hf₀ hf₁ hy hx₀ hx₁
    hb.symm
  obtain ⟨s', hs', hsp', hsa'⟩ := C.exists_hom_of_sections (F := z.torusTorsor)
    (φ := Q.torusInclusion) hf₀ hf₁ hy hρ₀ hρ₁ hc.symm
  refine ⟨s, s', ⟨?_, hsp, hsa⟩, C.hom_eq_of_section (φ := P.torusInclusion ≫ P.borelInclusion) hf₀
    ?_ ?_ ?_ ?_ ?_⟩
  · have h : s ≫ y = 𝟙 _ := C.hom_eq_of_section (φ := 𝟙 _) hf₀ (by rw [Category.assoc, hzp, hsp])
      (by rw [reassoc_of% hsa, ← Category.assoc, hya, Category.comp_id, Category.assoc])
      (Category.id_comp _) (by simp) (by rw [← Category.assoc, hs, Category.comp_id])
    rw [← hzf, ← Category.assoc, h, Category.id_comp]
    rfl
  · rw [Category.assoc, hg, hsp]
  · rw [reassoc_of% hsa, ← Category.assoc, act_lift_comp hga, Category.assoc, Category.assoc]
  · rw [Category.assoc, q.hom_proj, hsp']
  · rw [reassoc_of% hsa', ← Category.assoc, act_lift_comp hqa, Category.assoc, Category.assoc, hPQ]
  · rw [← Category.assoc, hs, ← Category.assoc, hs', h₀]

/-- **Common frames of two opposite reductions** give a section over the torus bundle. -/
theorem exists_isTorusSection_of_frames {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P Q : BorelTorus k H Λ} (hQ : Q.torus = P.torus)
    (hQ' : ∀ α, α ∈ Q.positiveRoots ↔ -α ∈ P.positiveRoots) {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {F : SchemeTorsor P.torusGroup X} {z : BunUnipotentPoint P X F}
    {Z : SchemeTorsor Q.borelGroup (X ⊗ testScheme z.borel.algebra)}
    (q : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom Q.borel) Z z.group) {D : TwoChartCover X.hom}
    {x₀ : (chartCover D z.borel.algebra).off ⟶ z.borel.torsor.tot}
    (hx₀ : x₀ ≫ z.borel.torsor.proj = (chartCover D z.borel.algebra).offι)
    {x₁ : (chartCover D z.borel.algebra).disc ⟶ z.borel.torsor.tot}
    (hx₁ : x₁ ≫ z.borel.torsor.proj = (chartCover D z.borel.algebra).discι)
    {ρ₀ : (chartCover D z.borel.algebra).off ⟶ Z.tot} (h₀ : x₀ ≫ z.toGroup = ρ₀ ≫ q.hom)
    {ρ₁ : (chartCover D z.borel.algebra).disc ⟶ Z.tot} (h₁ : x₁ ≫ z.toGroup = ρ₁ ≫ q.hom) :
    ∃ (s : z.torusTorsor.tot ⟶ z.borel.torsor.tot) (s' : z.torusTorsor.tot ⟶ Z.tot),
      BunUnipotentPoint.IsTorusSection s ∧ s ≫ z.toGroup = s' ≫ q.hom :=
  exists_isTorusSection_of_discCover hQ
    (hH.exists_comp_torusInclusion_eq hQ hQ' (A := overlapAlg D z.borel.algebra)) q hx₀ hx₁ h₀ h₁

end SatakeTheory.MainEquivalence

end
