import Canon.Lemmas.MainEquivalence.Reducible.ImageValues

/-!
# Symmetric algebras along universal arrows

Consider a square of symmetric monoidal functors that commutes up to isomorphism.  Let a function on
one side be linear in an object `N'`, and let the functions there be the symmetric algebra of `N'`.
If the powers of a universal arrow from `N'` are universal, the functions on the other side are the
symmetric algebra of its target.

## Main result

* `MainEquivalence.isSymmetricAlgebra_of_isUniversalArrowTo`
-/

open CategoryTheory MonoidalCategory BraidRep SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

variable {C D U V : Type*} [Category* C] [Category* D] [Category* U] [Category* V]
  [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory D] [SymmetricCategory D]
  [MonoidalCategory U] [SymmetricCategory U] [MonoidalCategory V] [SymmetricCategory V]
  {F : C ⥤ D} [F.Braided] {G : C ⥤ U} [G.Braided] {H : D ⥤ V} [H.Monoidal] {F' : U ⥤ V} [F'.Braided]
  (e : F ⋙ H ≅ G ⋙ F') [NatTrans.IsMonoidal e.hom] {N b : C} {α : F.obj N ⟶ 𝟙_ D}
  {β : F.obj b ⟶ 𝟙_ D} {N' b' : U} {α' : F'.obj N' ⟶ 𝟙_ V} {β' : F'.obj b' ⟶ 𝟙_ V}

/-- **Symmetric algebras along universal arrows.**  The arrow `u` takes the linear functions `α'` to
`α`, and `ζ` takes the functions `β'` to `β`. -/
theorem isSymmetricAlgebra_of_isUniversalArrowTo
    (hβ : ∀ E, Function.Bijective fun φ : E ⟶ b => F.map φ ≫ β)
    (hβ' : ∀ E, Function.Injective fun φ : E ⟶ G.obj b =>
      F'.map φ ≫ e.inv.app b ≫ H.map β ≫ η H)
    (h : IsSymmetricAlgebra F' α' β') {u : N' ⟶ G.obj N}
    (hu : F'.map u ≫ e.inv.app N ≫ H.map α ≫ η H = α')
    (hu' : ∀ n, G.IsUniversalArrowTo (tensorPowMap u n ≫ (tensorPowIso G N n).hom))
    {ζ : b' ⟶ G.obj b} (hζ : G.IsUniversalArrowTo ζ)
    (hζ' : F'.map ζ ≫ e.inv.app b ≫ H.map β ≫ η H = β') : IsSymmetricAlgebra F α β := by
  obtain ⟨w, hw, hinv⟩ := exists_lift_functionPower α hβ
  obtain ⟨w', hw', -, h'⟩ := h
  have key (n : ℕ) : (tensorPowMap u n ≫ (tensorPowIso G N n).hom) ≫ G.map (w n) = w' n ≫ ζ :=
    hβ' _ (by
      have h₁ : F'.map (G.map (w n)) ≫ e.inv.app b ≫ H.map β ≫ η H =
          e.inv.app _ ≫ H.map (functionPower F α n) ≫ η H := by
        rw [← hw, Functor.map_comp, Category.assoc]
        exact e.inv.naturality_assoc (w n) _
      simp only [Functor.map_comp, Category.assoc]
      rw [hζ', hw', h₁, map_functionPower_comp, map_tensorPowMap_comp_functionPower, hu])
  refine ⟨w, hw, hinv, fun X f hf => ?_⟩
  obtain ⟨ψ, hψ, hψ'⟩ := h' (fun n => (tensorPowMap u n ≫ (tensorPowIso G N n).hom) ≫ G.map (f n))
    fun n σ => by
      rw [← Category.assoc, ← Category.assoc, permPow_naturality, Category.assoc (tensorPowMap u n),
        permPow_comp_tensorPowIso]
      simp only [Category.assoc, ← Functor.map_comp, hf]
  obtain ⟨φ, hφ⟩ := (hζ X).2 ψ
  simp only at hφ
  refine ⟨φ, fun n => (hu' n X).1 ?_, fun φ' h₁ => (hζ X).1 ((hψ' _ fun n => ?_).trans hφ.symm)⟩
  · simp only
    rw [Functor.map_comp, ← Category.assoc, key, Category.assoc, hφ, hψ]
  · simp only
    rw [← Category.assoc, ← key, Category.assoc, ← Functor.map_comp, h₁]

end MainEquivalence

end
