import Canon.Other.Proofs.Category.IndFiniteSemisimple

/-!
# Natural transformations out of ind-completions of finite semisimple categories

A natural transformation between functors that preserve coproducts is invertible as soon as it is
invertible on simple objects.
-/

universe w v v' u u'

namespace Canon

open CategoryTheory Limits

/-- If two functors out of the ind-completion of a finite semisimple category preserve small
colimits, a natural transformation between them that is invertible on simple objects is
invertible everywhere. -/
theorem IsIndFiniteSemisimple.isIso_app (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [IsIndFiniteSemisimple k C] {E : Type u'} [Category.{v'} E]
    {P Q : C ⥤ E} [PreservesColimitsOfSize.{v, v} P] [PreservesColimitsOfSize.{v, v} Q]
    (τ : P ⟶ Q) (h : ∀ S : C, Simple S → IsIso (τ.app S)) (X : C) : IsIso (τ.app X) := by
  obtain ⟨ι, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := exists_simple_cofan (k := k) X
  let hP := isColimitCofanMkObjOfIsColimit P f c.inj (IsColimit.ofIsoColimit hc (Cofan.ext
    (Iso.refl _) fun i ↦ by simp))
  let hQ := isColimitCofanMkObjOfIsColimit Q f c.inj (IsColimit.ofIsoColimit hc (Cofan.ext
    (Iso.refl _) fun i ↦ by simp))
  have hi : ∀ i, IsIso (τ.app (f i)) := fun i ↦ h _ (hf i)
  have : IsIso (τ.app c.pt) := by
    refine ⟨Cofan.IsColimit.desc hQ fun i ↦ inv (τ.app (f i)) ≫ P.map (c.inj i), ?_, ?_⟩
    · refine Cofan.IsColimit.hom_ext hP _ _ fun i ↦ ?_
      have e := Cofan.IsColimit.fac hQ (fun i ↦ inv (τ.app (f i)) ≫ P.map (c.inj i)) i
      simp only [Cofan.inj, Cofan.mk_ι_app] at e ⊢
      simp [e]
    · refine Cofan.IsColimit.hom_ext hQ _ _ fun i ↦ ?_
      have e := Cofan.IsColimit.fac hQ (fun i ↦ inv (τ.app (f i)) ≫ P.map (c.inj i)) i
      simp only [Cofan.inj, Cofan.mk_ι_app] at e ⊢
      simp [reassoc_of% e]
  have e : τ.app X = P.map a.inv ≫ τ.app c.pt ≫ Q.map a.hom := by
    rw [← Category.assoc, τ.naturality, Category.assoc, ← Q.map_comp, Iso.inv_hom_id, Q.map_id,
      Category.comp_id]
  rw [e]
  infer_instance

end Canon
