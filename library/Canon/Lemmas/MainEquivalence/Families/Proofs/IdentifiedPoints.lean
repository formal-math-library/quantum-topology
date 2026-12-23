import Canon.Lemmas.MainEquivalence.Families.ComparedImages
import Canon.Lemmas.MainEquivalence.Families.DeckFunctors
import Canon.Lemmas.MainEquivalence.Families.Proofs.IdentifiedImages

/-!
# Points over the operation with identified labels

The chains at points of a cover that permutations fix give points of the spaces over all operations
of the identification of labels and the action of the colour.  Over the source these are the points
given by the chains of the cover.  Over the middle, and at translated operations, they do not see
the permutations.

## Main results

* `SatakeTheory.MainEquivalence.IdentifiedChains.along_given`: points over the source.
* `SatakeTheory.MainEquivalence.IdentifiedChains.along_identified`: points over the middle.
* `SatakeTheory.MainEquivalence.IdentifiedChains.translate_identified`: translated operations.
-/

noncomputable section

universe w u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open SSet ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral InfinityCat
open LanglandsStatement.HeckeActionOperad DerivedGeometry LanglandsTheory
open DerivedGeometry.ClassicalPrestack (fiberProduct deRhamMap)
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre LanglandsTheory.Hecke

namespace SatakeTheory.MainEquivalence

section Images

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]

/-- Maps to images at equal points. -/
theorem Deck.BaseImages.exists_hom_eq {G : Type} [Group G] {S O : Type w} [Category.{0} S]
    [Category.{0} O] {F : S ⥤ O} {h : Deck.Action G F} {π : O ⥤ FinPtd.{w}} {e₀ e₁ : S}
    {he₀ : IsInitial e₀} {he₁ : IsTerminal e₁} {r₁ : Fin (π.obj (F.obj e₁)).card}
    {hr : ∀ (σ : G) (e : S) (r : Fin (π.obj (F.obj e)).card),
      InfinityCat.positionMap π ((h.act σ).app e ≫ F.map (he₁.from e)) r = some r₁}
    {p : C ⥤ Operation π × A} {q : D ⥤ A} {c : Deck.ActedChains he₀ he₁ hr p q}
    (E : Deck.BaseImages c) (b : Deck.BaseOperation π h) {y y' : D} (e : y' = y) :
    ∃ e', E.hom b y' = eqToHom (congrArg c.chain.obj e) ≫ E.hom b y ≫ eqToHom e' := by
  subst e
  exact ⟨rfl, by simp⟩

/-- Maps that agree up to identifications of their targets. -/
theorem exists_comp_eqToHom_eq {a b b' c : C} {f : a ⟶ b} {g : a ⟶ b'} {h : a ⟶ c}
    (hf : ∃ e, f ≫ eqToHom e = h) (hg : ∃ e, g ≫ eqToHom e = h) : ∃ e, f ≫ eqToHom e = g := by
  obtain ⟨rfl, hf⟩ := hf
  obtain ⟨rfl, hg⟩ := hg
  exact ⟨rfl, hf.trans (hg.symm.trans (Category.comp_id g))⟩

variable {a a' b c c' d d' : C} {m : a ⟶ a'} {e : a' = a} {k : a ⟶ b} {i : a ⟶ c}
  {i' : a' ⟶ c'} (hi : ∃ h, i' = eqToHom e ≫ i ≫ eqToHom h) {j : b ⟶ d}
  (hij : ∃ h, i ≫ eqToHom h = k ≫ j)

include hi hij in
/-- Images of moved objects. -/
theorem exists_comp_eq {k' : a ⟶ b} (h : m ≫ eqToHom e ≫ k = k') :
    ∃ h, (m ≫ i') ≫ eqToHom h = k' ≫ j := by
  obtain ⟨rfl, rfl⟩ := hi
  obtain ⟨rfl, hij⟩ := hij
  subst e h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, Category.assoc] at hij ⊢
  exact ⟨trivial, congrArg (m ≫ ·) hij⟩

include hi hij in
/-- Images of objects that move alike. -/
theorem exists_comp_eq_comp {b' : C} {n : b ⟶ b'} {e' : b' = b}
    (h : m ≫ eqToHom e ≫ k = k ≫ n ≫ eqToHom e') {j' : b' ⟶ d'}
    (hj : ∃ h, j' = eqToHom e' ≫ j ≫ eqToHom h) : ∃ h, (m ≫ i') ≫ eqToHom h = k ≫ n ≫ j' := by
  obtain ⟨h₁, h₂⟩ := exists_comp_eq hi hij h
  obtain ⟨rfl, rfl⟩ := hj
  exact ⟨h₁, by simpa using h₂⟩

end Images

variable {n r : ℕ} {l : Fin (n + 1) → Fin (r + 1)} (hl : Function.Surjective l)
  {G : Subgroup (Equiv.Perm (Fin (n + 1)))} (hG : ∀ σ ∈ G, ∀ i, l (σ i) = l i)
  {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  {S R : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X}
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op))
  {z : Fin (n + 1) → ((algSpec (.of k)).obj (op R) ⟶ X)}
  (d : graphsComplement (fun i : ULift.{u} (Fin (n + 1)) => z i.down) ⟶ U')
  (hd : d ≫ lift (q ≫ v) p' = graphsComplementι _)
  {b : Equiv.Perm (Fin (n + 1)) →
    ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
  (hb : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ)) (hφ : ∀ σ, (b σ).comp φ = φ)
  (hz : ∀ σ j, (algSpec (.of k)).map (affineMap (b σ)).op ≫ z j = z (σ j))
  [Mono (lift v p)] {D : ClassicalPrestack k}
  (x : D.toBasedCategory ⥤ᵇ (fiberProduct φ (pairsToBase (p := p) (v := v) L)).toBasedCategory)

variable {hl hG χ hχ hq d hd hb hφ hz x} (c : IdentifiedChains hl hG χ hχ hq d hd hb hφ hz x)
  (E : Deck.BaseImages (coverChains χ hχ hq d hd hb hφ hz))
  (hp : ∀ {a b : HeckeChain χ hχ} (φ : a ⟶ b),
    (HeckeChain.toBase χ hχ).IsStronglyCocartesian ((HeckeChain.toBase χ hχ).map φ) φ)
  {I : Deck.BaseImages c.acted}

/-- **Over the source** they are the points given by the chains of the cover. -/
theorem IdentifiedChains.along_given
    (hI : ∀ (σ : G) s a, ∃ e, I.hom ⟨⟨0⟩, ⟨0⟩, σ, 𝟙 _, s⟩ a ≫ eqToHom e =
      c.given.app a ≫ E.hom ⟨⟨0⟩, ⟨0⟩, σ.1, 𝟙 _, s⟩ (x.obj a))
    (hx : ∀ σ ∈ G, x.comp (moveFirst (pairsToBase L) (hφ σ)) = x) :
    nerveMap (Operation.along (Prod.sectL (Deck.{u + 1} G) (⟨0⟩ : Stages.{u + 1}))
        (Deck.functor (identifyAction hl hG) ⋙ toFinPtd)) ▷ _ ≫
          Deck.actedPoints (isPullback_globalChains χ hχ) hp I =
      _ ◁ Prestack.dgPointsMap (deRhamMap x) ≫
        nerveMap (Operation.along (Deck.inclusionAt G (⟨0⟩ : Ends.{u + 1}))
          (Deck.functor (labelsAction n) ⋙ toFinPtd)) ▷ _ ≫
            Deck.actedPoints (isPullback_globalChains χ hχ) hp E := by
  let T := Operation.along (Prod.sectL (Deck.{u + 1} G) (⟨0⟩ : Stages.{u + 1}))
    (Deck.functor (identifyAction hl hG) ⋙ toFinPtd)
  let T₂ : Operation (Prod.sectL (Deck.{u + 1} G) (⟨0⟩ : Stages.{u + 1}) ⋙
      Deck.functor (identifyAction hl hG) ⋙ toFinPtd) ⥤
        Operation (Deck.functor (labelsAction.{u + 1} n) ⋙ toFinPtd) :=
    Operation.along (Deck.inclusionAt G (⟨0⟩ : Ends.{u + 1}))
      (Deck.functor (labelsAction n) ⋙ toFinPtd)
  have key := Deck.actedPoints_square (isPullback_globalChains χ hχ) hp I E (T := T) (T₂ := T₂) rfl
    (s := x) c.given fun i a => by
      have e₁ := CategoryTheory.Functor.congr_obj (c.point_eq i.src.elem) a
      have e₂ := CategoryTheory.Functor.congr_obj (congrArg BasedFunctor.toFunctor
        (hx i.src.elem.1 i.src.elem.2)) a
      obtain ⟨h, h'⟩ := c.move_given i.src.elem a
      exact exists_comp_eq_comp (I.exists_hom_eq _ e₁) (hI i.hom.1 i.root a) h'
        (E.exists_hom_eq _ e₂)
  exact key.trans ((congrArg (· ≫ _) (MonoidalCategory.tensorHom_def' _ _)).trans
    (Category.assoc _ _ _))

/-- **Over the middle** they do not see the permutations. -/
theorem IdentifiedChains.along_identified
    (hI : ∀ s a, ∃ (y : HeckeChain χ hχ) (ζ : c.chain.obj a ⟶ y), ∀ σ : G,
      ∃ e, I.hom ⟨⟨1⟩, ⟨1⟩, σ, 𝟙 _, s⟩ a ≫ eqToHom e = c.identified.app a ≫ ζ) :
    nerveMap (Operation.along (Prod.sectL (Deck.{u + 1} G) (⟨1⟩ : Stages.{u + 1}))
        (Deck.functor (identifyAction hl hG) ⋙ toFinPtd)) ▷ _ ≫
          Deck.actedPoints (isPullback_globalChains χ hχ) hp I =
      nerveMap (Operation.along (Deck.unitAt G (⟨1⟩ : Stages.{u + 1}))
        (Deck.functor (identifyAction hl hG) ⋙ toFinPtd)) ▷ _ ≫
          Deck.actedPoints (isPullback_globalChains χ hχ) hp I := by
  let T := Operation.along (Prod.sectL (Deck.{u + 1} G) (⟨1⟩ : Stages.{u + 1}))
    (Deck.functor (identifyAction hl hG) ⋙ toFinPtd)
  let T₂ : Operation (Prod.sectL (Deck.{u + 1} G) (⟨1⟩ : Stages.{u + 1}) ⋙
      Deck.functor (identifyAction hl hG) ⋙ toFinPtd) ⥤
        Operation (Deck.functor (identifyAction hl hG) ⋙ toFinPtd) :=
    Operation.along (Deck.unitAt G (⟨1⟩ : Stages.{u + 1}))
      (Deck.functor (identifyAction hl hG) ⋙ toFinPtd)
  have key := Deck.actedPoints_square (isPullback_globalChains χ hχ) hp I I (T := T) (T₂ := T₂) rfl
    (s := BasedFunctor.id _) (𝟙 _) fun i a => by
      obtain ⟨y, ζ, h⟩ := hI i.root a
      have key (σ τ : G) := exists_comp_eq (I.exists_hom_eq _ (CategoryTheory.Functor.congr_obj
        (c.point_eq σ) a)) (h τ) (c.move_identified σ a)
      obtain ⟨e, h⟩ := exists_comp_eqToHom_eq (key i.src.elem i.hom.1) (key 1 1)
      exact ⟨e, h.trans (Category.id_comp _).symm⟩
  have e : Prestack.dgPointsMap (deRhamMap (BasedFunctor.id D.toBasedCategory)) = 𝟙 _ :=
    Prestack.dgPointsMap_id _
  exact key.trans (congrArg (· ≫ _) ((congrArg (nerveMap T₂ ⊗ₘ ·) e).trans
    (MonoidalCategory.tensorHom_id _ _)))

/-- **At translated operations** they do not see the permutations. -/
theorem IdentifiedChains.translate_identified (σ : G) :
    nerveMap (Deck.translateOperation (identifyAction hl hG) toFinPtd σ) ▷ _ ≫
        Deck.actedPoints (isPullback_globalChains χ hχ) hp I =
      Deck.actedPoints (isPullback_globalChains χ hχ) hp I := by
  refine (Deck.translate_actedPoints (isPullback_globalChains χ hχ) hp I
    (s := BasedFunctor.id _) (c.point_eq σ).symm).trans ?_
  have e : Prestack.dgPointsMap (deRhamMap (BasedFunctor.id D.toBasedCategory)) = 𝟙 _ :=
    Prestack.dgPointsMap_id _
  rw [e, MonoidalCategory.whiskerLeft_id, Category.id_comp]

end SatakeTheory.MainEquivalence

end
