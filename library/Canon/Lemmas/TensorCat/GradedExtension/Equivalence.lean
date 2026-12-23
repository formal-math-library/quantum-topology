/-
Equivalence of graded extensions is symmetric and transitive.
-/
import Canon.TensorCat.GradedExtension
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.Gauging.CrossedFunctor

/-!
# Equivalence of graded extensions is symmetric and transitive

* `TensorCat.GradedExtension.IsEquivalent.symm`, `.trans`: equivalence of extensions of a finite
  tensor category by a group is symmetric and transitive.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w t

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  {E E' E'' : GradedExtension C G}

/-- Equivalence of graded extensions is transitive. -/
theorem IsEquivalent.trans (h : E.IsEquivalent E') (h' : E'.IsEquivalent E'') :
    E.IsEquivalent E'' := by
  obtain ⟨F, hFm, hT, hF, hdeg, θ, hθ⟩ := h
  obtain ⟨F', hFm', hT', hF', hdeg', θ', hθ'⟩ := h'
  refine ⟨F ⋙ F', inferInstance, hT.comp hT', inferInstance,
    fun g X hX => hdeg' g _ (hdeg g X hX),
    (Functor.associator _ F F').symm ≪≫ Functor.isoWhiskerRight θ F' ≪≫ θ', ?_⟩
  exact inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator _ F F').inv ≫ Functor.whiskerRight θ.hom F' ≫ θ'.hom))

/-- Equivalence of graded extensions is symmetric. -/
theorem IsEquivalent.symm (h : E.IsEquivalent E') : E'.IsEquivalent E := by
  obtain ⟨F, hFm, hT, hF, hdeg, θ, hθ⟩ := h
  obtain ⟨e, rfl⟩ : ∃ e : E.total.carrier ≌ E'.total.carrier, e.functor = F :=
    ⟨F.asEquivalence, rfl⟩
  have := hT.additive
  have := hT.linear
  let _ := e.inverseMonoidal
  have := isMonoidal_inverseMonoidal e
  refine ⟨e.inverse, inferInstance, IsTensorFunctor.of_isEquivalence e.inverse, inferInstance,
    fun g Y hY => BraidedGCrossed.component_of_component_map e.functor hdeg
      (E'.grading.of_iso (e.counitIso.app Y).symm hY),
    Functor.isoWhiskerRight θ.symm e.inverse ≪≫ Functor.associator _ e.functor e.inverse ≪≫
      Functor.isoWhiskerLeft _ e.unitIso.symm ≪≫ Functor.rightUnitor _, ?_⟩
  exact inferInstanceAs (NatTrans.IsMonoidal
    (Functor.whiskerRight θ.inv e.inverse ≫ (Functor.associator _ e.functor e.inverse).hom ≫
      Functor.whiskerLeft _ e.unitIso.inv ≫ (Functor.rightUnitor _).hom))

end GradedExtension

end TensorCat
