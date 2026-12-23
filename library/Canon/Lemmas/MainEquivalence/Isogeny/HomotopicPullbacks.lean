import Canon.Lemmas.LanglandsTheory.Tori.TwistEquivalence

/-!
# Inverse images of families of sheaves along homotopic maps

Homotopic maps into a left fibration over the operations and algebras give naturally equivalent
inverse images of families of sheaves.

## Main results

* `MainEquivalence.areNaturallyEquivalentOver_sheafPullback`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  LanglandsStatement DerivedGeometry LanglandsTheory

namespace MainEquivalence

variable {k : Type u} [CommRing k] {T T' : SSet.{u + 1}}
  {ω : T ⟶ nerve FactorisationOperation.{u + 1}} {a : T ⟶ animatedAlgebras k}
  {ω' : T' ⟶ nerve FactorisationOperation.{u + 1}} {a' : T' ⟶ animatedAlgebras k}

/-- **Inverse images of families of sheaves along homotopic maps** are naturally equivalent over the
operators. -/
theorem areNaturallyEquivalentOver_sheafPullback [InnerFibration (sheafFamily.proj ω' a')]
    (hT : leftFibrations (lift ω a)) (h : T' ⊗ (Δ[1] : SSet.{u + 1}) ⟶ T)
    (hω : h ≫ ω = fst _ _ ≫ ω') (ha : h ≫ a = fst _ _ ≫ a') {g₀ g₁ : T' ⟶ T} (h₀ : ι₀ ≫ h = g₀)
    (h₁ : ι₁ ≫ h = g₁) (hω₀ : g₀ ≫ ω = ω') (ha₀ : g₀ ≫ a = a') (hω₁ : g₁ ≫ ω = ω')
    (ha₁ : g₁ ≫ a = a') :
    AreNaturallyEquivalentOver (sheafFamily.proj ω' a') (sheafFamily.pullback g₀ hω₀ ha₀)
      (sheafFamily.pullback g₁ hω₁ ha₁) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_tensorObj (nerve FactorisationOperation.{u + 1}) (animatedAlgebras k)
  obtain ⟨J, C, j₀, j₁, ε, hε, hC, C₀, C₁⟩ := exists_cylinder hT h (lift ω' a')
    (by rw [comp_lift, hω, ha, comp_lift])
  rw [comp_lift, comp_lift] at hC
  have hCω : C ≫ ω = fst _ _ ≫ ω' := by simpa using congrArg (· ≫ fst _ _) hC
  have hCa : C ≫ a = fst _ _ ≫ a' := by simpa using congrArg (· ≫ snd _ _) hC
  let hd : dgPointsOver a' ⊗ J ⟶ dgPointsOver a :=
    pullback.lift (pullback.fst a' (toAnimated k) ▷ J ≫ C) (fst _ _ ≫ pullback.snd _ _)
      (by rw [Category.assoc, hCa, whiskerRight_fst_assoc, Category.assoc, pullback.condition])
  have hdj (j : J _⦋0⦌) (g : T' ⟶ T) (hg : g ≫ a = a') (hj : lift (𝟙 _) (SSet.const j) ≫ C = g) :
      lift (𝟙 _) (SSet.const j) ≫ hd = dgPointsOverMap g hg := by
    refine pullback.hom_ext ?_ ?_
    · rw [dgPointsOverMap, pullback.lift_fst, Category.assoc, pullback.lift_fst, ← hj,
        ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ C) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simp
      · simp [SSet.comp_const]
    · rw [dgPointsOverMap, pullback.lift_snd, Category.assoc, pullback.lift_snd, lift_fst_assoc,
        Category.id_comp]
  have : InnerFibration (correspondenceFamily.proj (pullback.fst a' (toAnimated k) ≫ ω')
    (pullback.snd a' (toAnimated k)) (moduleFamilyProj k)) :=
      ‹InnerFibration (sheafFamily.proj ω' a')›
  exact areNaturallyEquivalentOver_pullback (moduleFamilyProj k) hd
    ((pullback.lift_fst_assoc _ _ _ _).trans (by rw [Category.assoc, hCω, whiskerRight_fst_assoc]))
    (pullback.lift_snd _ _ _) ε hε (hdj j₀ g₀ ha₀ (C₀.trans h₀)) (hdj j₁ g₁ ha₁ (C₁.trans h₁))
    _ _ _ _

end MainEquivalence

end
