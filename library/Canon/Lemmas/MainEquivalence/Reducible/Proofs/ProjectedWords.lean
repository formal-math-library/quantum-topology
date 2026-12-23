import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelWord
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RestrictedMultiples
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RestrictedSquares
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TransformedWords

/-!
# Words and transformations of restricted labels

Let the values of labels restrict along a map of classifying stacks, and let a monoidal
transformation take the restrictions to the values of another monoidal functor.  Then the
restrictions of words map to the words of this functor.  This commutes with all maps of words and
with products with values at a point.

## Main definition and results

* `SatakeTheory.MainEquivalence.projectWord`: the maps of words.
* `SatakeTheory.MainEquivalence.value_comp_projectWord`: they commute with maps of words.
* `SatakeTheory.MainEquivalence.multiplyWord_comp_projectWord`: they keep products with values.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor _root_.MainEquivalence
  Functor.OplaxMonoidal

open SatakeTheory.Tori (entryPoint)

namespace SatakeTheory.MainEquivalence

section General

variable {C D : Type*} [Category* C] [Category* D]

/-- Composites of squares. -/
private theorem square_comp {M N M' N' M'' N'' : C} {a : M ⟶ N} {r : N ⟶ N'} {s : M ⟶ M'}
    {c : M' ⟶ N'} {r' : N' ⟶ N''} {s' : M' ⟶ M''} {d : M'' ⟶ N''} (h : a ≫ r = s ≫ c)
    (h' : c ≫ r' = s' ≫ d) : a ≫ r ≫ r' = (s ≫ s') ≫ d := by
  rw [reassoc_of% h, h', Category.assoc]

/-- Squares of a functor in a row. -/
private theorem map_comp_row (Q : C ⥤ D) {M N L : C} {M' N' L' : D} {a : M ⟶ N} {c : N ⟶ L}
    {r : Q.obj M ⟶ M'} {r' : Q.obj N ⟶ N'} {r'' : Q.obj L ⟶ L'} {a' : M' ⟶ N'} {c' : N' ⟶ L'}
    (h : Q.map a ≫ r' = r ≫ a') (h' : Q.map c ≫ r'' = r' ≫ c') :
    Q.map (a ≫ c) ≫ r'' = r ≫ a' ≫ c' := by
  rw [Q.map_comp, Category.assoc, h', reassoc_of% h]

end General

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (x : point k ⟶ schemeDeRham X) {B B₀ : Prestack k} {b : B₀ ⟶ B} {𝒱 : Type*} [Category* 𝒱]
  {V : 𝒱 ⥤ sheafColours B} {V' : 𝒱 ⥤ sheafColours B₀} (τ : V ⋙ colourPullback b ⟶ V') {n : ℕ}

/-- **The maps of restricted words** of a transformation of the restricted values of labels. -/
def projectWord (U : 𝒱) (W : Fin n → 𝒱) (P : sheafColours (pointTuples X n)) :
    (colourPullback (localSystemsMap X b)).obj ((labelWords x V (𝟭 𝒱) n).obj ((U, W), P)) ⟶
      (labelWords x V' (𝟭 𝒱) n).obj ((U, W), P) :=
  (restrictWord x b V (𝟭 𝒱) U W P).hom ≫ transformWord x τ U W P

theorem projectWord_naturality {U U' : 𝒱} (u : U ⟶ U') {W W' : Fin n → 𝒱} (w : W ⟶ W')
    {P P' : sheafColours (pointTuples X n)} (g : P ⟶ P') :
    (colourPullback (localSystemsMap X b)).map
        ((labelWords x V (𝟭 𝒱) n).map (Prod.mkHom (Prod.mkHom u w) g)) ≫ projectWord x τ U' W' P' =
      projectWord x τ U W P ≫ (labelWords x V' (𝟭 𝒱) n).map (Prod.mkHom (Prod.mkHom u w) g) :=
  square_comp (restrictWord_naturality x b V (𝟭 𝒱) (Prod.mkHom (Prod.mkHom u w) g))
    (mapWords_naturality x (τ ≫ V'.leftUnitor.inv) (𝟭 𝒱).leftUnitor.hom u w g)

theorem projectWord_exchange (i : Fin n) {s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1)}
    (hs : ∀ j, s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩) (U : 𝒱)
    (W : Fin (n + 1) → 𝒱) (P : sheafColours (pointTuples X (n + 1))) :
    (colourPullback (localSystemsMap X b)).map (wordMap (exchangeValues x V (𝟭 𝒱) i hs U W) P) ≫
        projectWord x τ U _ P =
      projectWord x τ U W _ ≫ wordMap (exchangeValues x V' (𝟭 𝒱) i hs U W) P :=
  square_comp (restrictWord_exchange x b V (𝟭 𝒱) i hs U W P)
    (mapWords_exchange x (τ ≫ V'.leftUnitor.inv) (𝟭 𝒱).leftUnitor.hom i hs U W P)

variable [MonoidalCategory 𝒱] [V.Monoidal] [V'.Monoidal] [NatTrans.IsMonoidal τ]

variable {x} in
theorem projectWord_move {f : pointTuples X n ⟶ pointTuples X (n + 1)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
    (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U W₀ : 𝒱) (W : Fin n → 𝒱)
    (P : sheafColours (pointTuples X (n + 1))) :
    (colourPullback (localSystemsMap X b)).map (wordMap (moveValues V (𝟭 𝒱) h₀ hf U W₀ W) P) ≫
        projectWord x τ U _ P =
      projectWord x τ (U ⊗ W₀) W _ ≫ wordMap (moveValues V' (𝟭 𝒱) h₀ hf U W₀ W) P := by
  refine square_comp (restrictWord_move b V (𝟭 𝒱) h₀ hf U W₀ W P)
    ((mapWords_move x (τ ≫ V'.leftUnitor.inv) (𝟭 𝒱).leftUnitor.hom h₀ hf U W₀ W P).trans
      (congrArg (_ ≫ ·) ?_))
  have h : δ (𝟭 𝒱) U W₀ ≫ (𝟭 𝒱).obj U ◁ (𝟭 𝒱).leftUnitor.hom.app W₀ = 𝟙 (U ⊗ W₀) := by
    rw [id_δ, Category.id_comp]
    exact whiskerLeft_id U W₀
  exact (congrArg (fun a => (labelWords x V' (𝟭 𝒱) n).map
    (Prod.mkHom (Prod.mkHom a (𝟙 W)) (𝟙 _)) ≫ _) h).trans
      ((congrArg (· ≫ _) ((labelWords x V' (𝟭 𝒱) n).map_id _)).trans (Category.id_comp _))

theorem projectWord_join {f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
    (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U W₀ : 𝒱)
    (W : Fin (n + 1) → 𝒱) (P : sheafColours (pointTuples X (n + 2))) :
    (colourPullback (localSystemsMap X b)).map (wordMap (joinValues x V (𝟭 𝒱) h₀ hf U W₀ W) P) ≫
        projectWord x τ U _ P =
      projectWord x τ U _ _ ≫ wordMap (joinValues x V' (𝟭 𝒱) h₀ hf U W₀ W) P :=
  square_comp (restrictWord_join x b V (𝟭 𝒱) h₀ hf U W₀ W P)
    (mapWords_join x (τ ≫ V'.leftUnitor.inv) (𝟭 𝒱).leftUnitor.hom h₀ hf U W₀ W P)

variable {x} in
/-- **All maps of words** commute with the maps of restricted words. -/
theorem value_comp_projectWord {a a' : LabelWord x 𝒱} (i : a.Hom a') :
    (colourPullback (localSystemsMap X b)).map (i.value (V := V)) ≫
        projectWord x τ a'.labels.1 a'.labels.2 a'.crystal =
      projectWord x τ a.labels.1 a.labels.2 a.crystal ≫ i.value (V := V') := by
  cases i with
  | map f => exact projectWord_naturality x τ f.1.1 f.1.2 f.2
  | @exchange n i s hs U W P P' p =>
    have h := map_comp_row (colourPullback (localSystemsMap X b))
      (projectWord_naturality x τ (𝟙 U) (𝟙 W) p) (projectWord_exchange x τ i hs U W P')
    dsimp only [LabelWord.Hom.value, LabelWord.sheaf, crystalMap]
    exact h
  | @move n f h₀ hf U U' W₀ u W P P' p =>
    have h := map_comp_row (colourPullback (localSystemsMap X b)) (projectWord_naturality x τ
      (U' := U' ⊗ (𝟭 𝒱).obj W₀) u (𝟙 W) p) (projectWord_move τ h₀ hf U' W₀ W P')
    dsimp only [LabelWord.Hom.value, LabelWord.sheaf]
    exact h
  | @join n f h₀ hf U W₀ W P P' p =>
    have h := map_comp_row (colourPullback (localSystemsMap X b)) (projectWord_naturality x τ (𝟙 U)
      (𝟙 (Fin.cons (W₀ ⊗ W 0) fun j => W j.succ : Fin (n + 1) → 𝒱)) p)
        (projectWord_join x τ h₀ hf U W₀ W P')
    dsimp only [LabelWord.Hom.value, LabelWord.sheaf, crystalMap]
    exact h

/-- **Products of words with values** are kept. -/
theorem multiplyWord_comp_projectWord (L U : 𝒱) (W : Fin n → 𝒱)
    (P : sheafColours (pointTuples X n)) :
    (colourPullback (localSystemsMap X b)).map (multiplyWord x V (𝟭 𝒱) L U W P).hom ≫
        projectWord x τ (L ⊗ U) W P =
      δ (colourPullback (localSystemsMap X b)) _ _ ≫
        (eqToHom (colourPullback_evaluationAt_obj x b V L) ≫
          (colourPullback (evaluationAt x B₀)).map (τ.app L) ⊗ₘ projectWord x τ U W P) ≫
            (multiplyWord x V' (𝟭 𝒱) L U W P).hom := by
  have h₁ := restrictWord_multiplyWord x b V (𝟭 𝒱) L U W P
  have h₂ := transformWord_multiplyWord x τ L U W P
  refine (square_comp h₁ h₂.symm).trans ?_
  rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom_assoc]
  rfl

end SatakeTheory.MainEquivalence

end
