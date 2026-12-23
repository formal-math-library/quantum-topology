import Canon.Lemmas.WebsterWilliamson.QuotientEquivalence.FaithfullyFlat

/-!
# The quotient equivalence

Let the product of two groups `G₁` and `G₂` act on a variety `X`, and let `X` be a torsor for `G₁`
over a variety `Y`. Then the quotient stack of `X` by the product is that of `Y` by `G₂`.

## Main definitions

* `WebsterWilliamson.QuotientStack.SchemeAction.map`: the map of quotient stacks that an equivariant
  morphism of schemes gives.

## Main results

* `WebsterWilliamson.QuotientStack.SchemeAction.isLocalEquivalence_map`
-/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite

open scoped MonObj

noncomputable section

namespace WebsterWilliamson.QuotientStack.SchemeAction

variable {k : Type} [Field k] {S T : QuotientStack k}

section

variable {G H X Y : Over (Spec (.of k))} [GrpObj G] [ModObj G X] [GrpObj H] [ModObj H Y]
  (P : S.SchemeAction G X) (Q : T.SchemeAction H Y) (a : G ⟶ H) [IsMonHom a] {π : X ⟶ Y}
  (hπ : γ[G, X] ≫ π = (a ⊗ₘ π) ≫ γ[H, Y])

/-- The map of quotient stacks that an equivariant morphism of schemes gives. -/
def map : Map S T where
  onGroup A := (Q.groupEquiv A).symm.toMonoidHom.comp
    ((IsMonHom.monoidHom a (spec k A)).comp (P.groupEquiv A).toMonoidHom)
  onPoints x := (Q.pointEquiv _).symm (P.pointEquiv _ x ≫ π)
  onGroup_mapGroup {A B} _ _ _ _ f g := by
    refine (Q.groupEquiv B).symm_apply_eq.2 ?_
    rw [Q.groupEquiv_mapGroup]
    change P.groupEquiv B (mapGroup f g) ≫ a =
      specMap f ≫ Q.groupEquiv A ((Q.groupEquiv A).symm (P.groupEquiv A g ≫ a))
    rw [MulEquiv.apply_symm_apply, P.groupEquiv_mapGroup, Category.assoc]
  onPoints_mapPoint {A B} _ _ _ _ f x := by
    rw [Equiv.symm_apply_eq, Q.pointEquiv_mapPoint, Equiv.apply_symm_apply, P.pointEquiv_mapPoint,
      Category.assoc]
  onPoints_smul {A} _ _ g x := by
    rw [Equiv.symm_apply_eq, Q.pointEquiv_smul, Equiv.apply_symm_apply, P.pointEquiv_smul]
    change _ = Q.groupEquiv A ((Q.groupEquiv A).symm (P.groupEquiv A g ≫ a)) • _
    rw [MulEquiv.apply_symm_apply, Hom.smul_def, Hom.smul_def, Category.assoc, hπ, lift_map_assoc]

@[simp]
theorem groupEquiv_map {A : Type} [CommRing A] [Algebra k A] (g : S.Group A) :
    Q.groupEquiv A ((P.map Q a hπ).onGroup A g) = P.groupEquiv A g ≫ a :=
  (Q.groupEquiv A).apply_symm_apply _

@[simp]
theorem pointEquiv_map {A : Type} [CommRing A] [Algebra k A] (x : S.Points A) :
    Q.pointEquiv A ((P.map Q a hπ).onPoints x) = P.pointEquiv A x ≫ π :=
  (Q.pointEquiv A).apply_symm_apply _

end

variable {G₁ G₂ X Y : Over (Spec (.of k))} [GrpObj G₁] [GrpObj G₂] [ModObj (G₁ ⊗ G₂) X]
  [ModObj G₂ Y] (P : S.SchemeAction (G₁ ⊗ G₂) X) (Q : T.SchemeAction G₂ Y) {π : X ⟶ Y}
  (hπ : γ[G₁ ⊗ G₂, X] ≫ π = (snd G₁ G₂ ⊗ₘ π) ≫ γ[G₂, Y])

/-- The action of the first factor on points. -/
theorem lift_firstAction {Z : Over (Spec (.of k))} (c : Z ⟶ G₁) (x : Z ⟶ X) :
    lift c x ≫ lift (𝟙 G₁) 1 ▷ X ≫ γ[G₁ ⊗ G₂, X] = (lift c 1 : Z ⟶ G₁ ⊗ G₂) • x := by
  rw [lift_whiskerRight_assoc, comp_lift, Category.comp_id, MonObj.comp_one, Hom.smul_def]

/-- **The quotient equivalence.** Let `G₁ × G₂` act on a variety `X`, and let `X` be a torsor for
`G₁` over a variety `Y`. Then the map from the quotient stack of `X` by `G₁ × G₂` to that of `Y` by
`G₂` is a local equivalence. -/
theorem isLocalEquivalence_map [S.IsAlgebraic] [T.IsAlgebraic] [Flat π.left] [Surjective π.left]
    [QuasiCompact π.left]
    (h : IsPullback (lift (𝟙 G₁) 1 ▷ X ≫ γ[G₁ ⊗ G₂, X]) (snd G₁ X) π π) :
    (P.map Q (snd G₁ G₂) hπ).IsLocalEquivalence := by
  refine .of_faithfullyFlat (fun {A} _ _ x y b hxy ↦ ?_) fun {A} _ _ y ↦ ?_
  · let b' := Q.groupEquiv A b
    let x' := P.pointEquiv A x
    let y' := P.pointEquiv A y
    have hb (c : spec k A ⟶ G₁) : (lift c b' : spec k A ⟶ G₁ ⊗ G₂) = lift c 1 * lift 1 b' := by
      ext1 <;> simp [MonObj.mul_comp]
    have hx : ((lift 1 b' : spec k A ⟶ G₁ ⊗ G₂) • x') ≫ π = b' • x' ≫ π := by
      rw [Hom.smul_def, Category.assoc, hπ, lift_map_assoc, lift_snd, Hom.smul_def]
    have hy : y' ≫ π = b' • x' ≫ π := by
      have := congrArg (Q.pointEquiv A) hxy
      rw [Q.pointEquiv_smul, pointEquiv_map, pointEquiv_map] at this
      exact this.symm
    obtain ⟨t, ht, ht'⟩ := h.exists_lift _ _ (hy.trans hx.symm)
    have key (c : spec k A ⟶ G₁) : lift c b' • x' = y' ↔ c = t ≫ fst G₁ X := by
      rw [hb, mul_smul, ← lift_firstAction]
      refine ⟨fun hc ↦ ?_, ?_⟩
      · rw [← h.hom_ext (hc.trans ht.symm) ((lift_snd _ _).trans ht'.symm), lift_fst]
      · rintro rfl
        rw [← ht', lift_comp_fst_snd, ht]
    refine ⟨(P.groupEquiv A).symm (lift (t ≫ fst G₁ X) b'), ⟨(P.pointEquiv A).injective ?_,
      (Q.groupEquiv A).injective ?_⟩, fun g ⟨hg, hg'⟩ ↦ (P.groupEquiv A).eq_symm_apply.2 ?_⟩
    · rw [P.pointEquiv_smul, MulEquiv.apply_symm_apply]
      exact (key _).2 rfl
    · rw [groupEquiv_map, MulEquiv.apply_symm_apply, lift_snd]
    · have e : P.groupEquiv A g ≫ snd G₁ G₂ = b' := by
        rw [← groupEquiv_map P Q _ hπ, hg']
      have e' : lift (P.groupEquiv A g ≫ fst G₁ G₂) b' = P.groupEquiv A g := by
        rw [← e, lift_comp_fst_snd]
      rw [← e', (key (P.groupEquiv A g ≫ fst G₁ G₂)).1 (by rw [e', ← P.pointEquiv_smul, hg])]
  · let f := pullback.snd π (Q.pointEquiv A y)
    have hp := (IsPullback.of_hasPullback π (Q.pointEquiv A y)).map (Over.forget _)
    have : Flat f.left := MorphismProperty.of_isPullback hp ‹Flat π.left›
    have : Surjective f.left := MorphismProperty.of_isPullback hp ‹Surjective π.left›
    have : QuasiCompact f.left := MorphismProperty.of_isPullback hp ‹QuasiCompact π.left›
    have : CompactSpace (spec k A).left := inferInstanceAs (CompactSpace (PrimeSpectrum A))
    have := QuasiCompact.compactSpace_of_compactSpace f.left
    obtain ⟨B, _, _, g, t, hg, ht⟩ := exists_faithfullyFlat_section f
    refine ⟨B, _, _, g, (P.pointEquiv B).symm (t ≫ pullback.fst π (Q.pointEquiv A y)), 1, hg,
      (Q.pointEquiv B).injective ?_⟩
    rw [one_smul, pointEquiv_map, Equiv.apply_symm_apply, Category.assoc, pullback.condition,
      Q.pointEquiv_mapPoint, ← ht, Category.assoc]

end WebsterWilliamson.QuotientStack.SchemeAction
