import Canon.Lemmas.TensorCat.Dual.CenterCoendBraiding
import Canon.Lemmas.TensorCat.Dual.CenterCoendConstruction
import Canon.Lemmas.TensorCat.Dual.SemisimpleGenerator
import Canon.TensorCat.Separable
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi
import Canon.CategoryTheory.Monoidal.Center.Abelian

/-!
# The central section of the counit of the coend of a separable tensor category

For a separable tensor category `C`, the counit `ε : pt ⟶ 𝟙_ C` of a coend of `Z ↦ Z' ⊗ Z`
with its half-braiding has a section that is a morphism of the Drinfeld centre
(`TensorCat.CentralCoend.exists_section`): the counit is a morphism of the centre and an
epimorphism, and every epimorphism of the centre splits, because the centre is abelian and
semisimple (`TensorCat.CentralCoend.exists_section_of_central`).

Hence a separable tensor category has an additively presented averaging datum
(`TensorCat.IsSeparable.exists_averagingDatum`): the coend is built from a generator with
separable endomorphism algebra, its half-braiding and its counit from the duals of the
objects, and the section is the one above.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

universe w v u

/-- The counit of a coend of `Z ↦ Z' ⊗ Z` is an epimorphism: its restriction to the structure
morphism of the unit object is the evaluation of the unit object, an isomorphism. -/
theorem CentralCoend.epi_ε {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (D : CentralCoend C) : Epi D.ε := by
  refine ⟨fun {W} f g hfg => ?_⟩
  have h2 : D.ι (𝟙_ C) (𝟙_ C) ≫ D.ε ≫ f = D.ι (𝟙_ C) (𝟙_ C) ≫ D.ε ≫ g := by rw [hfg]
  rw [← Category.assoc, ← Category.assoc, D.ι_ε (𝟙_ C) (𝟙_ C)] at h2
  have hiso : IsIso (ε_ (𝟙_ C) (𝟙_ C)) := by
    change IsIso (ρ_ (𝟙_ C)).hom
    infer_instance
  exact (cancel_epi _).1 h2

/-- For a separable tensor category, a counit of a coend of `Z ↦ Z' ⊗ Z` that commutes with
the half-braidings has a section that commutes with the half-braidings: the counit is an
epimorphism of the Drinfeld centre, which is abelian and semisimple. -/
theorem CentralCoend.exists_section_of_central {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] (h : IsSeparable k C)
    (D : CentralCoend C)
    (hε : ∀ U : C, D.ε ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv = (D.β.β U).hom ≫ U ◁ D.ε) :
    ∃ s : 𝟙_ C ⟶ D.pt, s ≫ D.ε = 𝟙 (𝟙_ C) ∧
      ∀ U : C, s ▷ U ≫ (D.β.β U).hom = (λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ s := by
  obtain ⟨-, hmf, hMP, P, L, hinh, hss⟩ := h
  obtain ⟨rig⟩ := hmf.rigid
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  have hP := hinh.preadditive_eq
  subst hP
  -- the counit as a morphism of the centre
  let X : DrinfeldCenter C := DrinfeldCenter.mk D.pt D.β
  let e : X ⟶ 𝟙_ (DrinfeldCenter C) := DrinfeldCenter.homMk D.ε fun U => hε U
  have hepiC : Epi ((DrinfeldCenter.forget C).map e) := D.epi_ε
  have hepi : Epi e := (DrinfeldCenter.forget C).epi_of_epi_map hepiC
  -- the centre is abelian and semisimple
  have hl : ∀ U : C, PreservesFiniteLimits (tensorLeft U) :=
    fun U => MonoidalCategory.preservesFiniteLimits_tensorLeft_of_rigid U
  have hr : ∀ U : C, PreservesFiniteLimits (tensorRight U) :=
    fun U => MonoidalCategory.preservesFiniteLimits_tensorRight_of_rigid U
  have hl' : ∀ U : C, PreservesFiniteColimits (tensorLeft U) :=
    fun U => MonoidalCategory.preservesFiniteColimits_tensorLeft_of_rigid U
  have hr' : ∀ U : C, PreservesFiniteColimits (tensorRight U) :=
    fun U => MonoidalCategory.preservesFiniteColimits_tensorRight_of_rigid U
  let abZ : Abelian (Center C) := CategoryTheory.Center.abelian
  have hz : (@Preadditive.preadditiveHasZeroMorphisms (Center C) _ abZ.toPreadditive) =
      (@Preadditive.preadditiveHasZeroMorphisms (DrinfeldCenter C) _
        DrinfeldCenter.instPreadditive) := Subsingleton.elim _ _
  have hss' : @IsSemisimple (Center C) _
      (@Preadditive.preadditiveHasZeroMorphisms (Center C) _ abZ.toPreadditive) := by
    rw [hz]
    exact hss
  obtain ⟨⟨σ, hσ⟩⟩ :=
    (@IsSemisimple.isSplitEpi_of_epi (Center C) _ abZ hss' _ _ e hepi).exists_splitEpi
  refine ⟨(DrinfeldCenter.forget C).map σ, ?_, fun U => ?_⟩
  · exact congrArg (fun f => (DrinfeldCenter.forget C).map f) hσ
  · have h2 := DrinfeldCenter.halfBraiding_comm σ U
    rw [DrinfeldCenter.halfBraiding_unit, Iso.trans_hom, Iso.symm_hom] at h2
    exact h2.trans (Category.assoc _ _ _)

/-- For a separable tensor category, the counit of a coend of `Z ↦ Z' ⊗ Z` with its
half-braiding has a section that commutes with the half-braidings. -/
theorem CentralCoend.exists_section {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] (h : IsSeparable k C)
    (D : CentralCoend C) :
    ∃ s : 𝟙_ C ⟶ D.pt, s ≫ D.ε = 𝟙 (𝟙_ C) ∧
      ∀ U : C, s ▷ U ≫ (D.β.β U).hom = (λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ s := by
  obtain ⟨rig⟩ := h.2.1.rigid
  exact D.exists_section_of_central h fun U => D.ε_β U Uᘁ

/-- A separable tensor category has an averaging datum that is additively presented: the coend
of `Z ↦ Z' ⊗ Z`, built from a generator with separable endomorphism algebra, with its
half-braiding, its counit and a central section of the counit. -/
theorem IsSeparable.exists_averagingDatum {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] (h : IsSeparable k C) :
    ∃ D : AveragingDatum C, D.IsAdditivelyPresented := by
  obtain ⟨ab, hab⟩ := h.2.1.abelian
  subst hab
  obtain ⟨rig⟩ := h.2.1.rigid
  have hperf : PerfectField k := h.1
  have hmf : IsMultifusion k C := h.2.1
  have hMP : MonoidalPreadditive C := hmf.monoidalPreadditiveB
  have hML : MonoidalLinear k C := hmf.monoidalLinear
  obtain ⟨g, hg, hsep⟩ := IsFiniteAbelian.exists_separable_generator k C
  obtain ⟨D₀, hD₀⟩ := DinaturalCoend.exists_of_separable_generator (k := k) g gᘁ hg hsep
  obtain ⟨D₁, hD₁⟩ := D₀.exists_centralCoend hD₀ (fun U => ⟨Uᘁ, ⟨inferInstance⟩⟩)
    fun U => ⟨ᘁU, ⟨inferInstance⟩⟩
  subst hD₁
  obtain ⟨s, hs, hsβ⟩ := D₁.exists_section h
  exact ⟨{ D₁ with s := s, s_ε := hs, s_β := hsβ }, hD₀⟩

end TensorCat
