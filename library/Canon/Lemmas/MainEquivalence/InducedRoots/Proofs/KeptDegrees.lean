import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingSteps
import Canon.Lemmas.MainEquivalence.Reducible.BorelDegree

/-!
# Degrees that are lost over several operations

A chain by which one colour acts loses the same degree, along the line of a character, whatever the
labels of the module are.

## Main results

* `MainEquivalence.losesDegree_of_ends`: chains with the same first and last bundle.
* `MainEquivalence.losesStep_of_losesDegree`: the action of a colour without other labels.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  LanglandsSpectral LanglandsTheory.Hecke SatakeTheory.ModuleFibre SatakeTheory.MainEquivalence
  SatakeTheory.CoarseFunctor LanglandsStatement.HeckeActionOperad
open SatakeTheory.HeckeKernel (finish)

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {n n' s s' : ℕ} {e : Fin (n + 1) → Fin s}
  {e' : Fin (n' + 1) → Fin s'} {W : FDComod.{u, u} k H} {w : ℤ}

/-- **Chains with the same first and last bundle** lose the same degrees. -/
theorem losesDegree_of_ends {Z : ClassicalPrestack k}
    {F : Z.toBasedCategory ⥤ᵇ (labelsActionFibre L e).toBasedCategory}
    {F' : Z.toBasedCategory ⥤ᵇ (labelsActionFibre L e').toBasedCategory}
    (α : F.comp (rootFunctor L (GlobalCut.start _)) ⟶ F'.comp (rootFunctor L (GlobalCut.start _)))
    (β : F'.comp (rootFunctor L (finish _)) ⟶ F.comp (rootFunctor L (finish _))) {z : Z.obj}
    (h : losesDegree L e W w (F.obj z)) : losesDegree L e' W w (F'.obj z) := by
  intro y g hy d hd
  obtain ⟨z', f, i, hf⟩ := LanglandsTheory.exists_pushforward z
    (eqToHom (F'.w_obj z).symm ≫ (labelsActionFibre L e').p.map g)
  obtain ⟨χ, hχ, -⟩ := (labelsActionFibre L e').existsUnique_factor (F'.map f) g
    (eqToHom (F'.w_obj z') ≫ i.hom) (by
      have h := Functor.congr_hom F'.w f
      change (labelsActionFibre L e').p.map (F'.map f) = _ at h
      rw [h]
      simp [hf])
  have : IsIso χ := LanglandsTheory.Hecke.isIso_of_isIso_map χ (hχ.1 ▸ inferInstance)
  have hz : IsField ((labelsActionFibre L e).p.obj (F.obj z')) :=
    (F.w_obj z').symm ▸ MulEquiv.isField hy (CommAlgCat.algEquivOfIso i).toMulEquiv
  have h₁ := h (F.map f) hz d (hasFibreDegree_of_mapOver
    ((rootFunctor L (finish _)).map (inv χ) ≫ β.toNatTrans.app z').point.torsor hd)
  exact hasFibreDegree_of_mapOver
    (α.toNatTrans.app z' ≫ (rootFunctor L (GlobalCut.start _)).map χ).point.torsor h₁

variable (L) in
/-- The bundles of a chain at a cut are those of its parts. -/
theorem nonempty_rootTransport {ρ σ : ModuleOperation.{u + 1}} {o : ρ ⟶ σ} {D : GlobalCut ρ}
    {c : GlobalCut σ} (h : D = c.lift o) :
    Nonempty (rootFunctor L D ⟶ (rootedCurveTransport L o).comp (rootFunctor L c)) := by
  subst h
  exact ⟨rootTransport L o c⟩

/-- **The action of a colour** on the module without labels loses the same degrees. -/
theorem losesStep_of_losesDegree (y : (rootedCurveFibre L (actedModule n e)).obj)
    (h : losesDegree L e W w ((rootedCurveTransport L (toColourAction n e)).obj y)) :
    losesStep L n W w ((rootedCurveTransport L (toHeckeMap n e)).obj y) := by
  obtain ⟨α₁⟩ := nonempty_rootTransport L (start_eq_lift (toColourAction n e) fun _ => rfl)
  obtain ⟨α₂⟩ := nonempty_rootTransport L
    (start_eq_lift (toHeckeMap n e) fun _ => rfl)
  obtain ⟨α₃⟩ := nonempty_rootTransport L (start_eq_lift (toWholeAction n) fun _ => rfl)
  obtain ⟨β₁⟩ := nonempty_rootTransport L (finish_eq_lift (toColourAction n e) fun _ => rfl)
  obtain ⟨β₂⟩ := nonempty_rootTransport L
    (finish_eq_lift (toHeckeMap n e) fun _ => rfl)
  obtain ⟨β₃⟩ := nonempty_rootTransport L (finish_eq_lift (toWholeAction n) fun _ => rfl)
  exact losesDegree_of_ends (F' := (rootedCurveTransport L (toHeckeMap n e)).comp
    (rootedCurveTransport L (toWholeAction n)))
    (invTransformation α₁ ≫ α₂ ≫ BasedCategory.whiskerLeft _ α₃)
    (invTransformation (β₂ ≫ BasedCategory.whiskerLeft _ β₃) ≫ β₁) h

end MainEquivalence

end
