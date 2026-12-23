import Canon.Lemmas.MainEquivalence.Reducible.JoinedArrows
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ProductsOfIntegrals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PushedIntegrals

/-!
# Words of exterior products

Let `S`, `L` and `Y` be prestacks.  Sheaves on `L × Y` and on `S × Y` have an exterior product over
`S × L × Y`, and words are products of arrows from exterior products to sheaves on `L × S`.  Along a
map `Y' ⟶ Y` two neighbouring labels of a word change places, or a label moves.

## Main definitions

* `SatakeTheory.MainEquivalence.toBase`: the projection from `S × L × Y` to `L × S`.
* `SatakeTheory.MainEquivalence.IsWordSquare`: maps of words along a map `Y' ⟶ Y`.

## Main results

* `SatakeTheory.MainEquivalence.isWordSquare_exchange`: two neighbouring labels change places.
* `SatakeTheory.MainEquivalence.isWordSquare_move`: a label moves.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsStatement Functor.LaxMonoidal Functor.OplaxMonoidal BraidRep
  _root_.MainEquivalence SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

section Base

variable {k : Type u} [Field k] {S L Y Y' : Prestack k}

/-- The factors of a product change places. -/
abbrev swapBase (S L : Prestack k) : prod S L ⟶ prod L S :=
  prod.lift (prod.snd S L) (prod.fst S L)

variable (S L Y) in
/-- The projection of triples to the base. -/
abbrev toBase : prod S (prod L Y) ⟶ prod L S := prod.map (𝟙 S) (prod.fst L Y) ≫ swapBase S L

theorem toBase_fst : toBase S L Y ≫ prod.fst L S = prod.snd S (prod L Y) ≫ prod.fst L Y := by
  rw [Category.assoc, prod.lift_fst, prod.map_snd]

theorem toBase_snd :
    toBase S L Y ≫ prod.snd L S = prod.map (𝟙 S) (prod.snd L Y) ≫ prod.fst S Y := by
  rw [Category.assoc, prod.lift_snd, prod.map_fst, prod.map_fst]

variable (S L) in
theorem prodMap_toBase (f : Y' ⟶ Y) :
    prod.map (𝟙 S) (prod.map (𝟙 L) f) ≫ toBase S L Y = toBase S L Y' := by
  rw [← Category.assoc, prod.map_map, prod.map_fst, Category.comp_id, Category.comp_id]

end Base

variable {k : Type u} [Field k] [CharZero k] {S L Y Y' : Prestack k}

/-- **Restrictions of exterior products.** -/
theorem exists_restrictExterior (f : Y' ⟶ Y) :
    ∃ (i : colourPullback (prod.map (𝟙 L) f) ⋙ colourPullback (prod.snd S (prod L Y')) ⟶
        colourPullback (prod.snd S (prod L Y)) ⋙
          colourPullback (prod.map (𝟙 S) (prod.map (𝟙 L) f)))
      (j : colourPullback (prod.map (𝟙 S) f) ⋙ colourPullback (prod.map (𝟙 S) (prod.snd L Y')) ⟶
        colourPullback (prod.map (𝟙 S) (prod.snd L Y)) ⋙
          colourPullback (prod.map (𝟙 S) (prod.map (𝟙 L) f)))
      (κ : colourPullback (toBase S L Y) ⋙ colourPullback (prod.map (𝟙 S) (prod.map (𝟙 L) f)) ⟶
        colourPullback (toBase S L Y')),
      NatTrans.IsMonoidal i ∧ NatTrans.IsMonoidal j ∧ NatTrans.IsMonoidal κ ∧
      ∀ {a b c} (β : (colourPullback (prod.snd S (prod L Y))).obj a ⊗
          (colourPullback (prod.map (𝟙 S) (prod.snd L Y))).obj b ⟶
            (colourPullback (toBase S L Y)).obj c) h₃ h₄ h₅,
        restrictExterior i j κ β =
          restrictPairing (prod.map (𝟙 S) (prod.map (𝟙 L) f)) β h₃ h₄ h₅ := by
  have w₁ : prod.snd S (prod L Y') ≫ prod.map (𝟙 L) f =
    prod.map (𝟙 S) (prod.map (𝟙 L) f) ≫ prod.snd S (prod L Y) := (prod.map_snd _ _).symm
  have w₂ : prod.map (𝟙 S) (prod.snd L Y') ≫ prod.map (𝟙 S) f =
      prod.map (𝟙 S) (prod.map (𝟙 L) f) ≫ prod.map (𝟙 S) (prod.snd L Y) := by
    rw [prod.map_map, prod.map_map, prod.map_snd]
  obtain ⟨i, hi', hi⟩ := exists_colourPullback_square w₁
  obtain ⟨j, hj', hj⟩ := exists_colourPullback_square w₂
  obtain ⟨m, hm', hm⟩ := exists_colourPullback_triangle (prodMap_toBase S L f)
  refine ⟨i.hom, j.hom, m.hom, hi', hj', hm', fun β h₃ h₄ h₅ => ?_⟩
  rw [restrictExterior, hi, hj, (hm _).choose_spec]
  rfl

/-- Equal factors of a restriction. -/
theorem map_eqToHom_comp_restrictPairing {f : Y' ⟶ Y} {a : sheafColours (prod L Y)}
    {b : sheafColours (prod S Y)} {m : sheafColours (prod L S)}
    {e : (colourPullback (prod.snd S (prod L Y))).obj a ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L Y))).obj b ⟶
        (colourPullback (toBase S L Y)).obj m}
    {a₁ : sheafColours (prod L Y')} {b₁ : sheafColours (prod S Y')}
    (ha : a₁ = (colourPullback (prod.map (𝟙 L) f)).obj a)
    (hb : b₁ = (colourPullback (prod.map (𝟙 S) f)).obj b)
    (h₃ : (colourPullback (prod.snd S (prod L Y'))).obj
      ((colourPullback (prod.map (𝟙 L) f)).obj a) = _)
    (h₄ : (colourPullback (prod.map (𝟙 S) (prod.snd L Y'))).obj
      ((colourPullback (prod.map (𝟙 S) f)).obj b) = _) {M} (h₅ : _ = M) :
    ((colourPullback (prod.snd S (prod L Y'))).map (eqToHom ha) ⊗ₘ
        (colourPullback (prod.map (𝟙 S) (prod.snd L Y'))).map (eqToHom hb)) ≫
      restrictPairing (prod.map (𝟙 S) (prod.map (𝟙 L) f)) e h₃ h₄ h₅ =
        restrictPairing (prod.map (𝟙 S) (prod.map (𝟙 L) f)) e ((congrArg _ ha).trans h₃)
          ((congrArg _ hb).trans h₄) h₅ := by
  subst ha hb
  rw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    id_tensorHom_id, Category.id_comp]

/-- **Maps of words**, along a map `Y' ⟶ Y`. -/
def IsWordSquare (f : Y' ⟶ Y) {a : sheafColours (prod L Y)} {b : sheafColours (prod S Y)}
    {m : sheafColours (prod L S)} {a₁ : sheafColours (prod L Y')} {b₁ : sheafColours (prod S Y')}
    {m₁ : sheafColours (prod L S)} (φ : a₁ ⟶ (colourPullback (prod.map (𝟙 L) f)).obj a)
    (ψ : b₁ ⟶ (colourPullback (prod.map (𝟙 S) f)).obj b)
    (β : (colourPullback (prod.snd S (prod L Y))).obj a ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L Y))).obj b ⟶
        (colourPullback (toBase S L Y)).obj m)
    (β₁ : (colourPullback (prod.snd S (prod L Y'))).obj a₁ ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L Y'))).obj b₁ ⟶
        (colourPullback (toBase S L Y')).obj m₁) (θ : m₁ ⟶ m) : Prop :=
  ∀ h₃ h₄ h₅, ((colourPullback (prod.snd S (prod L Y'))).map φ ⊗ₘ
    (colourPullback (prod.map (𝟙 S) (prod.snd L Y'))).map ψ) ≫
      restrictPairing (prod.map (𝟙 S) (prod.map (𝟙 L) f)) β h₃ h₄ h₅ =
        β₁ ≫ (colourPullback (toBase S L Y')).map θ

/-- **Two neighbouring labels of a word change places.** -/
theorem isWordSquare_exchange (f : Y' ⟶ Y) {n : ℕ} (r : Fin n) {a : sheafColours (prod L Y)}
    {b : sheafColours (prod S Y)} {m c : sheafColours (prod L S)}
    {e : (colourPullback (prod.snd S (prod L Y))).obj a ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L Y))).obj b ⟶
        (colourPullback (toBase S L Y)).obj m}
    {a' : Fin (n + 1) → sheafColours (prod L Y)} {b' : Fin (n + 1) → sheafColours (prod S Y)}
    {g : ∀ r, (colourPullback (prod.snd S (prod L Y))).obj (a' r) ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L Y))).obj (b' r) ⟶
        (colourPullback (toBase S L Y)).obj c}
    {a₁ : sheafColours (prod L Y')} {b₁ : sheafColours (prod S Y')}
    {e₁ : (colourPullback (prod.snd S (prod L Y'))).obj a₁ ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L Y'))).obj b₁ ⟶
        (colourPullback (toBase S L Y')).obj m}
    {a₁' : Fin (n + 1) → sheafColours (prod L Y')} {b₁' : Fin (n + 1) → sheafColours (prod S Y')}
    {g₁ : ∀ r, (colourPullback (prod.snd S (prod L Y'))).obj (a₁' r) ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L Y'))).obj (b₁' r) ⟶
        (colourPullback (toBase S L Y')).obj c}
    (ha : a₁ = (colourPullback (prod.map (𝟙 L) f)).obj a)
    (hb : b₁ = (colourPullback (prod.map (𝟙 S) f)).obj b)
    (he : ∀ h₃ h₄ h₅, restrictPairing (prod.map (𝟙 S) (prod.map (𝟙 L) f)) e h₃ h₄ h₅ = e₁)
    (ha' : ∀ u, a₁' (exchangeIndex r u) = (colourPullback (prod.map (𝟙 L) f)).obj (a' u))
    (hb' : ∀ u, b₁' (exchangeIndex r u) = (colourPullback (prod.map (𝟙 S) f)).obj (b' u))
    (hg : ∀ u h₃ h₄ h₅, restrictPairing (prod.map (𝟙 S) (prod.map (𝟙 L) f)) (g u) h₃ h₄ h₅ =
      g₁ (exchangeIndex r u)) : IsWordSquare f
    (arrowMul (colourPullback (prod.map (𝟙 L) f)) (eqToHom ha) (exchangeFactors r a₁' ≫
      tupleMap (colourPullback (prod.map (𝟙 L) f)) fun u => eqToHom (ha' u)))
    (arrowMul (colourPullback (prod.map (𝟙 S) f)) (eqToHom hb) (exchangeFactors r b₁' ≫
      tupleMap (colourPullback (prod.map (𝟙 S) f)) fun u => eqToHom (hb' u)))
    (exteriorWord e g) (exteriorWord e₁ g₁) (m ◁ (gen c n r).hom) := by
  intro h₃ h₄ h₅
  obtain ⟨ι, ι', κ, _, _, _, h⟩ := exists_restrictExterior (S := S) (L := L) f
  have w₁ : prod.snd S (prod L Y') ≫ prod.map (𝟙 L) f =
    prod.map (𝟙 S) (prod.map (𝟙 L) f) ≫ prod.snd S (prod L Y) := (prod.map_snd _ _).symm
  have w₂ : prod.map (𝟙 S) (prod.snd L Y') ≫ prod.map (𝟙 S) f =
      prod.map (𝟙 S) (prod.map (𝟙 L) f) ≫ prod.map (𝟙 S) (prod.snd L Y) := by
    rw [prod.map_map, prod.map_map, prod.map_snd]
  have w₃ := (colourPullback_obj_of_comp (prodMap_toBase S L f) m).symm
  have w₄ := (colourPullback_obj_of_comp (prodMap_toBase S L f) c).symm
  obtain ⟨x, hx⟩ : ∃ x : ∀ u, a₁' (exchangeIndex r u) ⟶
    (colourPullback (prod.map (𝟙 L) f)).obj (a' u), x = fun u => eqToHom (ha' u) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ∀ u, b₁' (exchangeIndex r u) ⟶
    (colourPullback (prod.map (𝟙 S) f)).obj (b' u), y = fun u => eqToHom (hb' u) := ⟨_, rfl⟩
  rw [← h, ← hx, ← hy]
  refine exteriorWord_exchange (i := ι) (j := ι') (κ := κ) r ?_ fun u => ?_
  · rw [h e (colourPullback_obj_eq w₁ a) (colourPullback_obj_eq w₂ b) w₃,
      map_eqToHom_comp_restrictPairing]
    exact he _ _ _
  · rw [h (g u) (colourPullback_obj_eq w₁ (a' u)) (colourPullback_obj_eq w₂ (b' u)) w₄,
      congrFun hx u, congrFun hy u, map_eqToHom_comp_restrictPairing]
    exact hg u _ _ _

/-- **A label of a word moves.** -/
theorem isWordSquare_move (f : Y' ⟶ Y) {n : ℕ} {a : sheafColours (prod L Y)}
    {b : sheafColours (prod S Y)} {m c : sheafColours (prod L S)}
    {e : (colourPullback (prod.snd S (prod L Y))).obj a ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L Y))).obj b ⟶
        (colourPullback (toBase S L Y)).obj m}
    {a' : Fin (n + 1) → sheafColours (prod L Y)} {b' : Fin (n + 1) → sheafColours (prod S Y)}
    {g : ∀ r, (colourPullback (prod.snd S (prod L Y))).obj (a' r) ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L Y))).obj (b' r) ⟶
        (colourPullback (toBase S L Y)).obj c}
    {a₀ a₁ a₂ : sheafColours (prod L Y')} {b₀ b₁ b₂ : sheafColours (prod S Y')}
    {m₀ m₂ : sheafColours (prod L S)}
    {e₀ : (colourPullback (prod.snd S (prod L Y'))).obj a₀ ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L Y'))).obj b₀ ⟶
        (colourPullback (toBase S L Y')).obj m₀}
    {e₁ : (colourPullback (prod.snd S (prod L Y'))).obj a₁ ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L Y'))).obj b₁ ⟶
        (colourPullback (toBase S L Y')).obj m}
    {e₂ : (colourPullback (prod.snd S (prod L Y'))).obj a₂ ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L Y'))).obj b₂ ⟶
        (colourPullback (toBase S L Y')).obj m₂}
    {a₁' : Fin n → sheafColours (prod L Y')} {b₁' : Fin n → sheafColours (prod S Y')}
    {g₁ : ∀ r, (colourPullback (prod.snd S (prod L Y'))).obj (a₁' r) ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L Y'))).obj (b₁' r) ⟶
        (colourPullback (toBase S L Y')).obj c}
    {d : a₀ ⟶ a₁ ⊗ a₂} {d' : b₀ ⟶ b₁ ⊗ b₂} {θ : m₀ ⟶ m ⊗ m₂}
    (h₀ : e₀ ≫ (colourPullback (toBase S L Y')).map θ =
      ((colourPullback (prod.snd S (prod L Y'))).prod
        (colourPullback (prod.map (𝟙 S) (prod.snd L Y'))) ⋙ tensor _).map (Prod.mkHom d d') ≫
          joinArrows (F := (colourPullback (prod.snd S (prod L Y'))).prod
            (colourPullback (prod.map (𝟙 S) (prod.snd L Y'))) ⋙ tensor _)
              (a := (a₁, b₁)) (a' := (a₂, b₂)) e₁ e₂)
    (ha : a₁ = (colourPullback (prod.map (𝟙 L) f)).obj a)
    (hb : b₁ = (colourPullback (prod.map (𝟙 S) f)).obj b)
    (he : ∀ h₃ h₄ h₅, restrictPairing (prod.map (𝟙 S) (prod.map (𝟙 L) f)) e h₃ h₄ h₅ = e₁)
    (ha₀ : a₂ = (colourPullback (prod.map (𝟙 L) f)).obj (a' 0))
    (hb₀ : b₂ = (colourPullback (prod.map (𝟙 S) f)).obj (b' 0)) {i : m₂ ⟶ c}
    (hg₀ : ∀ h₃ h₄ h₅, restrictPairing (prod.map (𝟙 S) (prod.map (𝟙 L) f)) (g 0) h₃ h₄ h₅ =
      e₂ ≫ (colourPullback (toBase S L Y')).map i)
    (ha' : ∀ u, a₁' u = (colourPullback (prod.map (𝟙 L) f)).obj (a' u.succ))
    (hb' : ∀ u, b₁' u = (colourPullback (prod.map (𝟙 S) f)).obj (b' u.succ))
    (hg : ∀ u h₃ h₄ h₅, restrictPairing (prod.map (𝟙 S) (prod.map (𝟙 L) f)) (g u.succ) h₃ h₄ h₅ =
      g₁ u) : IsWordSquare f
    (d ▷ _ ≫ (α_ _ _ _).hom ≫
      arrowMul (colourPullback (prod.map (𝟙 L) f)) (Y := tensorTuple a') (eqToHom ha)
        (arrowMul (colourPullback (prod.map (𝟙 L) f)) (eqToHom ha₀)
          (tupleMap (colourPullback (prod.map (𝟙 L) f)) fun u => eqToHom (ha' u))))
    (d' ▷ _ ≫ (α_ _ _ _).hom ≫
      arrowMul (colourPullback (prod.map (𝟙 S) f)) (Y := tensorTuple b') (eqToHom hb)
        (arrowMul (colourPullback (prod.map (𝟙 S) f)) (eqToHom hb₀)
          (tupleMap (colourPullback (prod.map (𝟙 S) f)) fun u => eqToHom (hb' u))))
    (exteriorWord e g) (exteriorWord e₀ g₁) ((θ ≫ m ◁ i) ▷ _ ≫ (α_ _ _ _).hom) := by
  intro h₃ h₄ h₅
  obtain ⟨ι, ι', κ, _, _, _, h⟩ := exists_restrictExterior (S := S) (L := L) f
  have w₁ : prod.snd S (prod L Y') ≫ prod.map (𝟙 L) f =
    prod.map (𝟙 S) (prod.map (𝟙 L) f) ≫ prod.snd S (prod L Y) := (prod.map_snd _ _).symm
  have w₂ : prod.map (𝟙 S) (prod.snd L Y') ≫ prod.map (𝟙 S) f =
      prod.map (𝟙 S) (prod.map (𝟙 L) f) ≫ prod.map (𝟙 S) (prod.snd L Y) := by
    rw [prod.map_map, prod.map_map, prod.map_snd]
  have w₃ := (colourPullback_obj_of_comp (prodMap_toBase S L f) m).symm
  have w₄ := (colourPullback_obj_of_comp (prodMap_toBase S L f) c).symm
  obtain ⟨x, hx⟩ : ∃ x : ∀ u, a₁' u ⟶
    (colourPullback (prod.map (𝟙 L) f)).obj (a' u.succ), x = fun u => eqToHom (ha' u) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ∀ u, b₁' u ⟶
    (colourPullback (prod.map (𝟙 S) f)).obj (b' u.succ), y = fun u => eqToHom (hb' u) := ⟨_, rfl⟩
  refine (congrArg (_ ≫ ·) (h _ h₃ h₄ h₅).symm).trans ?_
  have key := exteriorWord_move (i := ι) (j := ι') (κ := κ) h₀ (e := e) (p := eqToHom ha)
    (p' := eqToHom hb) ?_ (f := g) (q := eqToHom ha₀) (q' := eqToHom hb₀) (ι := i) ?_ (x := x)
    (y := y) (f₁ := g₁) fun u => ?_
  · subst hx hy
    exact key
  · rw [h e (colourPullback_obj_eq w₁ a) (colourPullback_obj_eq w₂ b) w₃,
      map_eqToHom_comp_restrictPairing]
    exact he _ _ _
  · rw [h (g 0) (colourPullback_obj_eq w₁ (a' 0)) (colourPullback_obj_eq w₂ (b' 0)) w₄,
      map_eqToHom_comp_restrictPairing]
    exact hg₀ _ _ _
  · rw [h (g u.succ) (colourPullback_obj_eq w₁ (a' u.succ)) (colourPullback_obj_eq w₂ (b' u.succ))
      w₄, congrFun hx u, congrFun hy u, map_eqToHom_comp_restrictPairing]
    exact hg u _ _ _

end SatakeTheory.MainEquivalence

end
