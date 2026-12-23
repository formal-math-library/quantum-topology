import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.ProductDuality

/-!
# Base change of the dualising object of a closed map

Let `g`, `p` be pullbacks of sheaves along a closed map and a base change of it, with right adjoints
`g'`, `p'`, which have right adjoints `h`, `h'`.  If the direct image of the structure sheaf has a
dual and `p'` detects isomorphisms, then the dualising object `h' 𝟙` is the pullback of `h 𝟙`.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.4, 5.1.

## Main result

* `SatakeTheory.MainEquivalence.nonempty_iso_dualising_of_baseChange`
-/

open CategoryTheory MonoidalCategory SatakeTheory.CoarseFunctor.Vanishing

namespace SatakeTheory.MainEquivalence

variable {A B C T : Type*} [Category* A] [Category* B] [Category* C] [Category* T]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory T]
  {g : A ⥤ C} {g' : C ⥤ A} (adjg : g ⊣ g') {f : A ⥤ B} {p : B ⥤ T} {p' : T ⥤ B}
  (adjp : p ⊣ p') {q : C ⥤ T} [f.Monoidal] [p.Monoidal] [g.Monoidal] [q.Monoidal]
  (e : f ⋙ p ⟶ g ⋙ q) [NatTrans.IsMonoidal e] {h : A ⥤ C} (adjg' : g' ⊣ h) {h' : B ⥤ T}
  (adjp' : p' ⊣ h')

include adjg adjp e adjg' adjp'

/-- **The dualising object of a base change** is the pullback of the dualising object. -/
theorem nonempty_iso_dualising_of_baseChange [p'.ReflectsIsomorphisms]
    [∀ c, IsIso (adjg.exchangeMap adjp e c)] [∀ Z, IsIso (adjg.projectionMap Z (𝟙_ C))]
    [∀ x c, IsIso (adjp.projectionMap x (q.obj c))] {d : A} [ExactPairing (g'.obj (𝟙_ C)) d] :
    Nonempty (h'.obj (𝟙_ B) ≅ q.obj (h.obj (𝟙_ A))) := by
  have hε (c : C) : Function.Bijective fun u : c ⟶ h.obj (𝟙_ A) =>
      g'.map u ≫ adjg'.counit.app (𝟙_ A) :=
    (congrArg Function.Bijective (funext fun _ => adjg'.homEquiv_counit _ _ _)).mp
      (adjg'.homEquiv c (𝟙_ A)).symm.bijective
  let t := exteriorTrace adjg adjp e (adjg'.counit.app (𝟙_ A)) (𝟙_ B)
  let b := adjp'.homEquiv _ _ t
  have : IsIso (p'.map b) := (isIso_iff_yoneda_map_bijective _).2 fun V => by
    let i : p.obj V ≅ p.obj V ⊗ q.obj (𝟙_ C) :=
      (ρ_ _).symm ≪≫ whiskerLeftIso _ (Functor.Monoidal.εIso q)
    have h₁ := bijective_exteriorTrace adjg adjp e (adjg'.counit.app (𝟙_ A)) hε (n := 𝟙_ C)
      (n' := 𝟙_ C) (d := d) V (𝟙_ B)
    refine (congrArg Function.Bijective (funext fun u => ?_)).mp
      ((i.homFromEquiv.symm.trans (adjp.homEquiv V _)).bijective.comp
        (((adjp'.homEquiv _ _).bijective.comp h₁).comp
          ((adjp.homEquiv V _).symm.trans i.homFromEquiv).bijective))
    obtain ⟨v, rfl⟩ := (adjp.homEquiv V _).surjective u
    dsimp
    rw [Equiv.symm_apply_apply, ← adjp.homEquiv_naturality_right, adjp'.homEquiv_naturality_left]
    exact congrArg _ (by simp [b, t])
  have := isIso_of_reflects_iso b p'
  exact ⟨(asIso b).symm ≪≫ whiskerRightIso (Functor.Monoidal.εIso p).symm _ ≪≫ λ_ _⟩

end SatakeTheory.MainEquivalence
