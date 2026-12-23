import Canon.Lemmas.MainEquivalence.Reducible.Proofs.MultipliedIntegrals

/-!
# Words absorb values at a point

The product of a word of labels with a value of the universal local system at `x` is a word, in
which the label at `x` has a factor more.  This is natural, and holds with the exchange of
neighbouring labels, with labels that move and with labels that come together.

## Main definitions

* `SatakeTheory.MainEquivalence.multiplyValues`: values in labels absorb a value at `x`.
* `SatakeTheory.MainEquivalence.multiplyWord`: words absorb values at `x`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor _root_.MainEquivalence
  Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

section General

variable {𝒜 𝒜' 𝒱 : Type*} [Category* 𝒜] [Category* 𝒜'] [Category* 𝒱] [MonoidalCategory 𝒜]
  [MonoidalCategory 𝒜'] [MonoidalCategory 𝒱]

/-- Maps of products with one factor more. -/
theorem whiskerLeft_tensorHom_comp {a b b' d d' q q' : 𝒜} {φ : b ⟶ b'} {m : a ⊗ b ⟶ d}
    {m' : a ⊗ b' ⟶ d'} {ψ : d ⟶ d'} (h : a ◁ φ ≫ m' = m ≫ ψ) (c : q ⟶ q') :
    a ◁ (φ ⊗ₘ c) ≫ (α_ a b' q').inv ≫ m' ▷ q' = ((α_ a b q).inv ≫ m ▷ q) ≫ (ψ ⊗ₘ c) := by
  rw [← id_tensorHom, associator_inv_naturality_assoc, Category.assoc, ← tensorHom_id,
    ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, id_tensorHom, h,
    Category.comp_id, Category.id_comp]

/-- Products over a monoidal functor with one factor more. -/
theorem arrowMul_arrowMul_comp_map {F : 𝒜' ⥤ 𝒜} [F.LaxMonoidal] {a b d q : 𝒜} {a' b' d' q' : 𝒜'}
    {t : a ⟶ F.obj a'} {φ : b ⟶ F.obj b'} {m : a ⊗ b ⟶ d} {m' : a' ⊗ b' ⟶ d'} {ψ : d ⟶ F.obj d'}
    (h : arrowMul F t φ ≫ F.map m' = m ≫ ψ) (c : q ⟶ F.obj q') :
    arrowMul F t (arrowMul F φ c) ≫ F.map ((α_ a' b' q').inv ≫ m' ▷ q') =
      ((α_ a b q).inv ≫ m ▷ q) ≫ arrowMul F ψ c := by
  have h₁ := associator_comp_arrowMul (F := F) (a := t) (b := φ) (c := c)
  rw [← Iso.eq_inv_comp] at h₁
  have h₂ := arrowMul_comp_map (F := F) (a := arrowMul F t φ) (b := c) m' (𝟙 q')
  rw [h, F.map_id, Category.comp_id, tensorHom_id] at h₂
  rw [h₁, F.map_comp, Category.assoc, Category.assoc, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id,
    Category.id_comp, ← h₂, Category.assoc, ← tensorHom_id, ← comp_arrowMul, Category.id_comp]

/-- Products of values in three labels. -/
theorem whiskerLeft_split_comp (G : 𝒱 ⥤ 𝒜) [G.Monoidal] (L U W : 𝒱) (T : 𝒜) :
    G.obj L ◁ (δ G U W ▷ T ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ μ G L U ▷ (G.obj W ⊗ T) =
      ((α_ _ _ _).inv ≫ μ G L (U ⊗ W) ▷ T) ≫ G.map (α_ L U W).inv ▷ T ≫ δ G (L ⊗ U) W ▷ T ≫
        (α_ _ _ _).hom := by
  have h : μ G L (U ⊗ W) ≫ G.map (α_ L U W).inv ≫ δ G (L ⊗ U) W =
      G.obj L ◁ δ G U W ≫ (α_ _ _ _).inv ≫ μ G L U ▷ G.obj W := by
    rw [← cancel_epi (G.obj L ◁ μ G U W), Functor.LaxMonoidal.associativity_inv_assoc,
      Functor.Monoidal.μ_δ, Category.comp_id, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Functor.Monoidal.μ_δ, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [Category.assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, h]
  simp

end General

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (x : point k ⟶ schemeDeRham X) {B : Prestack k} {𝒱 𝒲 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  [Category* 𝒲] (V : 𝒱 ⥤ sheafColours B) [V.Monoidal] (E : 𝒲 ⥤ 𝒱) (L : 𝒱) {n : ℕ} (U : 𝒱)
  (W : Fin n → 𝒲)

/-- **Values in labels absorb a value at `x`.** -/
def multiplyValues : (V ⋙ colourPullback (prod.fst _ _ ≫ evaluationAt x B)).obj L ⊗
    (wordValues x V E n).obj (U, W) ≅ (wordValues x V E n).obj (L ⊗ U, W) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (Functor.Monoidal.μIso
    (V ⋙ colourPullback (prod.fst _ _ ≫ evaluationAt x B)) L U) _

/-- The factors of a word absorb a value at `x`. -/
def multiplyFactors (P : sheafColours (pointTuples X n)) :
    (colourPullback (prod.fst _ _)).obj ((colourPullback (evaluationAt x B)).obj (V.obj L)) ⊗
        ((wordValues x V E n).obj (U, W) ⊗ (colourPullback (prod.snd _ _)).obj P) ≅
      (wordValues x V E n).obj (L ⊗ U, W) ⊗ (colourPullback (prod.snd _ _)).obj P :=
  whiskerRightIso (eqToIso (colourPullback_obj_of_comp rfl _).symm) _ ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (multiplyValues x V E L U W) _

/-- **Words absorb values at `x`.** -/
def multiplyWord [IsProper X.hom] (P : sheafColours (pointTuples X n)) :
    (colourPullback (evaluationAt x B)).obj (V.obj L) ⊗ (labelWords x V E n).obj ((U, W), P) ≅
      (labelWords x V E n).obj ((L ⊗ U, W), P) :=
  have := isIso_multiplyIntegral (multiplyFactors x V E L U W P).hom
  asIso (multiplyIntegral (multiplyFactors x V E L U W P).hom)

end SatakeTheory.MainEquivalence

end
