import Canon.Lemmas.LanglandsSatake.Exact.HomologyOfExact

/-!
# Maps to a complex and to its cohomology

Let all maps from a complex in low degrees to the cohomology of a bounded below complex vanish. Then
all maps to the complex do.

## Main results

* `DerivedCategory.eq_zero_of_homology`
-/

universe w v u

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The second map of a triangle next to a vanishing part gives an isomorphism on cohomology. -/
theorem isIso_homologyMap_mor₂ {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _) (i : ℤ)
    (h : IsZero ((homologyFunctor C i).obj T.obj₁))
    (h' : IsZero ((homologyFunctor C (i + 1)).obj T.obj₁)) :
    IsIso ((homologyFunctor C i).map T.mor₂) :=
  have := (HomologySequence.mono_homologyMap_mor₂_iff T hT i).2 (h.eq_of_src _ _)
  have := (HomologySequence.epi_homologyMap_mor₂_iff T hT i (i + 1)).2 (h'.eq_of_tgt _ _)
  isIso_of_mono_of_epi _

/-- **Maps from a complex in low degrees** to a bounded below complex vanish if those to its
cohomology do. -/
theorem eq_zero_of_homology {K : DerivedCategory C} {m : ℤ} (hK : K.IsLE m) {a : ℤ}
    {M : DerivedCategory C} (hM : M.IsGE a)
    (h : ∀ i, a ≤ i → i ≤ m →
      ∀ ψ : K ⟶ (singleFunctor C i).obj ((homologyFunctor C i).obj M), ψ = 0) (φ : K ⟶ M) :
    φ = 0 := by
  induction hN : (m + 1 - a).toNat generalizing a M with
  | zero => exact TStructure.t.zero φ m a (by lia)
  | succ N ih =>
    let T := (TStructure.t.triangleLEGE a (a + 1) rfl).obj M
    have hT : T ∈ distTriang _ := TStructure.t.triangleLEGE_distinguished a (a + 1) rfl M
    have h₁ : T.obj₁.IsLE a :=
      inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLE a).obj M) a)
    have h₁' : T.obj₁.IsGE a :=
      inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncLE a).obj M) a)
    have h₃ : T.obj₃.IsGE (a + 1) :=
      inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE (a + 1)).obj M) (a + 1))
    have h₀ : φ ≫ T.mor₂ = 0 := by
      refine ih h₃ (fun i hi hi' ψ => ?_) _ (by lia)
      have := isIso_homologyMap_mor₂ hT i (isZero_of_isLE T.obj₁ a i (by lia))
        (isZero_of_isLE T.obj₁ a (i + 1) (by lia))
      have e := (singleFunctor C i).mapIso (asIso ((homologyFunctor C i).map T.mor₂))
      exact (cancel_mono e.inv).1 ((h i (by lia) hi' _).trans zero_comp.symm)
    obtain ⟨ψ, rfl⟩ := Triangle.coyoneda_exact₂ T hT φ h₀
    have := isIso_homologyMap_mor₁ hT a (isZero_of_isGE T.obj₃ (a + 1) (a - 1) (by lia))
      (isZero_of_isGE T.obj₃ (a + 1) a (by lia))
    obtain ⟨e⟩ := nonempty_iso_single_homology T.obj₁ a
    let e' := e ≪≫ (singleFunctor C a).mapIso (asIso ((homologyFunctor C a).map T.mor₁))
    have : ψ = 0 := (cancel_mono e'.hom).1 ((h a le_rfl (by lia) _).trans zero_comp.symm)
    exact (congrArg (· ≫ T.mor₁) this).trans zero_comp

end DerivedCategory

end
