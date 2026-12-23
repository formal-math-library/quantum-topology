/-
Balanced functors with values in a full subcategory closed under finite colimits.
-/
import Canon.Lemmas.SharedLemmasB.IndCompletions.Generation
import Canon.TensorCat.RelativeDeligneKelly

/-!
# Balanced functors and embeddings of their targets

* `postcompBalancedFunctor`: composition of balanced functors with a right exact linear functor. It
  is fully faithful when the latter is.
* `isEquivalence_postcompFunctor_of_embedding`: when the values of a balanced functor generate, its
  universal property for a target passes to full subcategories of the target that are closed under
  finite colimits.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

namespace SharedLemmasB.IndCompletions

variable {k : Type u} [Field k]
variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
variable {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
variable {E' : Type (u + 1)} [Category.{u} E'] [Preadditive E'] [Linear k E'] (Y : E ⥤ E')

variable (C M N) in
/-- Composition of balanced functors with a right exact linear functor. -/
def postcompBalancedFunctor (hY : IsRightExactLinear k Y) :
    BalancedFunctor k C M N E ⥤ BalancedFunctor k C M N E' where
  obj B := B.postcomp Y hY
  map η :=
    { natTrans := Functor.whiskerRight η.natTrans ((Functor.whiskeringRight N E E').obj Y)
      comm := fun m c n => (Y.map_comp _ _).symm.trans
        ((congrArg Y.map (η.comm m c n)).trans (Y.map_comp _ _)) }
  map_id B := BalancedFunctor.Hom.ext (by ext m n; exact Y.map_id _)
  map_comp η θ := BalancedFunctor.Hom.ext (by ext m n; exact Y.map_comp _ _)

variable [Y.Full] [Y.Faithful]

/-- Composition of balanced functors with a fully faithful functor is full. -/
instance full_postcompBalancedFunctor (hY : IsRightExactLinear k Y) :
    (postcompBalancedFunctor C M N Y hY).Full where
  map_surjective {F G} τ := by
    have f := ((Functor.FullyFaithful.ofFullyFaithful Y).whiskeringRight N).whiskeringRight M
    let δ : F.functor ⟶ G.functor := f.preimage τ.natTrans
    have hδ (m n) : Y.map ((δ.app m).app n) = (τ.natTrans.app m).app n :=
      congrArg (fun t => (t.app m).app n) (f.map_preimage τ.natTrans)
    refine ⟨⟨δ, fun m c n => Y.map_injective ?_⟩, BalancedFunctor.Hom.ext (f.map_preimage _)⟩
    rw [Y.map_comp, Y.map_comp, hδ, hδ]
    exact τ.comm m c n

/-- Composition of balanced functors with a faithful functor is faithful. -/
instance faithful_postcompBalancedFunctor (hY : IsRightExactLinear k Y) :
    (postcompBalancedFunctor C M N Y hY).Faithful where
  map_injective {F G} η θ h := BalancedFunctor.Hom.ext (by
    ext m n
    exact Y.map_injective (congrArg (fun t => (t.natTrans.app m).app n) h))

/-- When the values of a balanced functor generate under finite colimits, its universal property for
a target gives the one for a full subcategory closed under finite colimits. -/
theorem isEquivalence_postcompFunctor_of_embedding [HasFiniteColimits E]
    (hY : IsRightExactLinear k Y) (B : BalancedFunctor k C M N P)
    [(B.postcompFunctor E').Full] [(B.postcompFunctor E').Faithful]
    (h : ∀ F : BalancedFunctor k C M N E, (B.postcompFunctor E').essImage (F.postcomp Y hY))
    (gen : ∀ (S : ObjectProperty P) [S.IsClosedUnderIsomorphisms],
      (∀ (J : Type u) [SmallCategory J] [FinCategory J], S.IsClosedUnderColimitsOfShape J) →
        (∀ m n, S ((B.functor.obj m).obj n)) → ∀ q, S q) :
    (B.postcompFunctor E).IsEquivalence := by
  have := hY.1
  have := hY.2.1
  have := hY.2.2
  let V : (rightExactLinear k P E).FullSubcategory ⥤ (rightExactLinear k P E').FullSubcategory :=
    (rightExactLinear k P E').lift
      ((rightExactLinear k P E).ι ⋙ (Functor.whiskeringRight P E E').obj Y)
      fun G => G.property.comp hY
  let W := postcompBalancedFunctor C M N Y hY
  have fP := (Functor.FullyFaithful.ofFullyFaithful Y).whiskeringRight P
  have : V.Full := ⟨fun {F G} f => ⟨ObjectProperty.homMk (fP.preimage f.hom),
    ObjectProperty.hom_ext _ (fP.map_preimage f.hom)⟩⟩
  have : V.Faithful := ⟨fun {F G} f g e => ObjectProperty.hom_ext _
    (fP.map_injective (congrArg (fun t => t.hom) e))⟩
  let i : B.postcompFunctor E ⋙ W ≅ V ⋙ B.postcompFunctor E' := Iso.refl _
  have : (B.postcompFunctor E ⋙ W).Full := Functor.Full.of_iso i.symm
  have : (B.postcompFunctor E ⋙ W).Faithful := Functor.Faithful.of_iso i.symm
  exact
    { faithful := Functor.Faithful.of_comp _ W
      full := Functor.Full.of_comp_faithful _ W
      essSurj := ⟨fun F => by
        obtain ⟨G, ⟨e⟩⟩ := h F
        have hG (q : P) : Y.essImage (G.obj.obj q) := by
          obtain ⟨_, _, _⟩ := G.property
          obtain ⟨x, -, e'⟩ := gen (((⊤ : ObjectProperty E).map Y).inverseImage G.obj)
            (fun J _ _ =>
              have := isClosedUnderColimitsOfShape_map Y J ⊤
              inferInstance)
            (fun m n => ⟨(F.functor.obj m).obj n, trivial,
              ⟨(((BalancedFunctor.functorIso e).app m).app n).symm⟩⟩) q
          exact ⟨x, e'⟩
        let G₀ := Functor.essImage.liftFunctor G.obj Y hG
        let a : G₀ ⋙ Y ≅ G.obj := Functor.essImage.liftFunctorCompIso G.obj Y hG
        let G₁ : (rightExactLinear k P E).FullSubcategory :=
          ⟨G₀, isRightExactLinear_of_comp Y (IsRightExactLinear.of_iso a.symm G.property)⟩
        exact ⟨G₁, ⟨W.preimageIso
          ((B.postcompFunctor E').mapIso (X := V.obj G₁) (ObjectProperty.isoMk _ a) ≪≫ e)⟩⟩⟩ }

end SharedLemmasB.IndCompletions
