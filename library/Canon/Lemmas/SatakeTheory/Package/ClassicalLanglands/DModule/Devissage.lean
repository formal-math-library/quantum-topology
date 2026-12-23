import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.ClassicalLanglands.DModule.Grothendieck
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.HolonomicSerre

/-!
# Dévissage of holonomic modules

On a quasi-compact smooth scheme a property of D-modules that zero modules have and that passes
to extensions holds for a holonomic module once it holds for its simple subquotients.

## Main results

* `ClassicalLanglands.IsHolonomicDModule.devissage`.
-/

universe u

noncomputable section

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [CompactSpace X.left] {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- **Dévissage.** A property that zero modules have and that passes to extensions holds for a
holonomic module once it holds for every simple submodule of each of its quotients. -/
theorem IsHolonomicDModule.devissage
    {p : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hM : IsHolonomicDModule M) (hzero : ∀ E, IsZero E → p E)
    (hext : ∀ S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X)),
      S.ShortExact → p S.X₁ → p S.X₃ → p S.X₂)
    (hsimple : ∀ (E T : SheafOfModules.{u} (differentialOperatorSheaf X)) (π : M ⟶ E) (t : T ⟶ E),
      Epi π → Mono t → IsHolonomicDModule E → IsHolonomicDModule T → IsSimpleDModule T → p T) :
    p M := by
  let M' : DModule X := ⟨M, hM.isQuasicoherent⟩
  have : IsNoetherianObject M' := hM.hasFiniteLengthDModule.choose_spec.1
  suffices h : ∀ (s : Subobject M') (E : DModule X) (π : M' ⟶ E), Epi π.hom →
      kernelSubobject π = s → p E.obj from
    h _ M' (𝟙 M') (inferInstanceAs (Epi (𝟙 M))) rfl
  intro s
  induction s using (wellFounded_gt (α := Subobject M')).induction with
  | _ s ih => ?_
  intro E π hπ hs
  by_cases hE : IsZero E
  · exact hzero _ ((isQuasicoherentDModule X).ι.map_isZero hE)
  have hEhol : IsHolonomicDModule E.obj := hM.of_epi π.hom E.property
  have : IsArtinianObject E := hEhol.hasFiniteLengthDModule.choose_spec.2
  let T := simpleSubobject hE
  let t : T ⟶ E := simpleSubobjectArrow hE
  have : Mono t.hom := inferInstanceAs (Mono ((isQuasicoherentDModule X).ι.map t))
  let E' : DModule X := ⟨cokernel t.hom,
    isQuasicoherentDModule_cokernel t.hom T.property E.property⟩
  let q : E ⟶ E' := ObjectProperty.homMk (cokernel.π t.hom)
  have hπ' : Epi (π ≫ q).hom := inferInstanceAs (Epi (π.hom ≫ cokernel.π t.hom))
  have hlt : s < kernelSubobject (π ≫ q) := by
    refine lt_of_le_of_ne (hs ▸ kernelSubobject_comp_le π q) fun h => Simple.not_isZero T ?_
    have : Epi (π ≫ q) := (isQuasicoherentDModule X).ι.epi_of_epi_map hπ'
    have hz : kernel.ι (π ≫ q) ≫ π = 0 := by
      rw [← kernelSubobject_arrow' (π ≫ q), Category.assoc]
      have he : kernelSubobject (π ≫ q) = kernelSubobject π := by rw [hs, h]
      rw [← Subobject.isoOfEq _ _ he |>.hom_inv_id_assoc ((kernelSubobject (π ≫ q)).arrow ≫ π)]
      simp
    have hr : q ≫ Abelian.epiDesc (π ≫ q) π hz = 𝟙 E := by
      have : Epi π := (isQuasicoherentDModule X).ι.epi_of_epi_map hπ
      rw [← cancel_epi π, ← Category.assoc, Abelian.comp_epiDesc, Category.comp_id]
    have : Mono (cokernel.π t.hom) := by
      have : Mono (cokernel.π t.hom ≫ (Abelian.epiDesc (π ≫ q) π hz).hom) := by
        rw [show cokernel.π t.hom ≫ (Abelian.epiDesc (π ≫ q) π hz).hom = 𝟙 E.obj from
          congrArg (fun f => f.hom) hr]
        infer_instance
      exact mono_of_mono _ (Abelian.epiDesc (π ≫ q) π hz).hom
    have ht : t.hom = 0 := zero_of_comp_mono _ (cokernel.condition t.hom)
    have : Mono t := (isQuasicoherentDModule X).ι.mono_of_mono_map ‹Mono t.hom›
    exact IsZero.of_mono_eq_zero t (ObjectProperty.hom_ext _ ht)
  refine hext (ShortComplex.mk t.hom (cokernel.π t.hom) (cokernel.condition t.hom))
    { exact := ShortComplex.exact_cokernel _ } ?_ (ih _ hlt E' (π ≫ q) hπ' rfl)
  exact hsimple _ _ π.hom t.hom hπ inferInstance hEhol (hEhol.of_mono t.hom T.property)
    ⟨T.property, inferInstanceAs (Simple T)⟩

end SatakePackage.ClassicalLanglands
