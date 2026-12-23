import Canon.Lemmas.BraidedDualizability.UnitBimodComposite
import Canon.Lemmas.PrTensor.CenteredComposite
import Canon.Published3.PrTensor.LeftUnitor

/-!
# The left action is the left unitor

The left action of a central algebra on a centered bimodule category presents this category as the
composite of the regular centered bimodule and itself.  This presentation is the official left
unitor, and every left unitor is isomorphic to it as a balanced functor.

## Main results

* `Published3.Links.LeftUnitor.isLeftUnitor_ofLeftAction`: the left action is a left unitor.
* `Published3.Links.LeftUnitor.exists_iso_leftAction`: every left unitor is the left action, up to
  isomorphism.
-/

open CategoryTheory MonoidalCategory PrTensor TensorCat

open scoped MonoidalLeftAction

namespace Published3.Links.LeftUnitor

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}

/-- **The left action is the left unitor** of the composition of centered bimodule categories. -/
theorem isLeftUnitor_ofLeftAction (M : CenteredBimod C D) :
    Published3.IsLeftUnitor (CenteredBimod.Composite.ofLeftAction M) :=
  BraidedDualizability.isLeftUnitBimodComposite_ofLeftAction M.toBimodCatB

/-- **Every left unitor is the left action**, up to an isomorphism of balanced functors. -/
theorem exists_iso_leftAction {M : CenteredBimod C D}
    {l : CenteredBimod.Composite (CenteredBimod.regular C) M M} (h : Published3.IsLeftUnitor l) :
    Nonempty (l.toComposite.functor ≅
      (BimodCatB.Composite.ofLeftAction M.toBimodCatB).functor) := by
  obtain ⟨e, hn, hb, -, -⟩ := h
  let F := l.toComposite.functor.functor
  have hr : ∀ (c : C.carrier) {m m' : M.carrier} (g : m ⟶ m'),
      (F.obj c).map g ≫ (e c m').hom = (e c m).hom ≫ (c ⊴ₗ g) := fun c m m' g => by
    have h := hn (𝟙 c) g
    rwa [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      MonoidalLeftAction.id_actionHom] at h
  have hl : ∀ {c c' : C.carrier} (f : c ⟶ c') (m : M.carrier),
      (F.map f).app m ≫ (e c' m).hom = (e c m).hom ≫ (f ⊵ₗ m) := fun {c c'} f m => by
    have h := hn f (𝟙 m)
    rwa [CategoryTheory.Functor.map_id, Category.id_comp, MonoidalLeftAction.actionHom_id] at h
  exact ⟨BalancedFunctor.isoMk
    (NatIso.ofComponents (fun c => NatIso.ofComponents (e c) (hr c))
      fun f => NatTrans.ext (funext (hl f))) hb⟩

end Published3.Links.LeftUnitor
