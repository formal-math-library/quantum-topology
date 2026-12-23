import Canon.Lemmas.CategoryTheory.Monoidal.PlacedMaps
import Canon.Lemmas.MainEquivalence.Hecke.SheavesInTurn
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.LabelledSpreads

/-!
# Products of sheaves with the same labels

Let a sheaf act on a module, and then another one with the same labels.  The value is that of their
product.

## Main definitions

* `CategoryTheory.TensorPullback.diagonalProduct`: the restriction of an exterior product to the
  diagonal.
* `SatakeTheory.SheafColours.inTurn`: the product of two sheaves, as a colour, with
  `SatakeTheory.SheafColours.inTurn_naturality`.
-/

universe v₁ v₂ u₁ u₂ u

open CategoryTheory Opposite MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  SatakeTheory.CoarseFunctor

noncomputable section

section

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜) {Y Z : S}
  {p : Y ⟶ Z} {f s : Z ⟶ Y} (hf : p ≫ f = 𝟙 Y) (hs : p ≫ s = 𝟙 Y)

/-- **The restriction of an exterior product to the diagonal** `p`, with its factors in the other
order. -/
def CategoryTheory.TensorPullback.diagonalProduct (A B : 𝒜 Y) :
    (F.map p).obj ((F.map s).obj B ⊗ (F.map f).obj A) ≅ A ⊗ B :=
  (Functor.Monoidal.μIso (F.map p) _ _).symm ≪≫ (((F.comp hs).app B ≪≫ (F.idIso B).symm) ⊗ᵢ
    ((F.comp hf).app A ≪≫ (F.idIso A).symm)) ≪≫ β_ B A

/-- It is natural. -/
theorem CategoryTheory.TensorPullback.diagonalProduct_naturality {A A' B B' : 𝒜 Y} (a : A ⟶ A')
    (b : B ⟶ B') :
    (F.map p).map ((F.map s).map b ⊗ₘ (F.map f).map a) ≫ (F.diagonalProduct hf hs A' B').hom =
      (F.diagonalProduct hf hs A B).hom ≫ (a ⊗ₘ b) := by
  have key {c c' : 𝒜 Y} (g : c ⟶ c') {r : Z ⟶ Y} (hr : p ≫ r = 𝟙 Y) :
      (F.map p).map ((F.map r).map g) ≫ (F.comp hr).hom.app c' ≫ (F.idIso c').inv =
        ((F.comp hr).hom.app c ≫ (F.idIso c).inv) ≫ g := by
    have h := (F.comp hr).hom.naturality g
    rw [Functor.comp_map] at h
    rw [reassoc_of% h, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    rw [Iso.comp_inv_eq, Category.assoc, ← F.idIso_naturality, Iso.inv_hom_id_assoc]
  have h₁ := Functor.OplaxMonoidal.δ_natural (F.map p) ((F.map s).map b) ((F.map f).map a)
  simp only [TensorPullback.diagonalProduct, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    Category.assoc, tensorIso_hom, Iso.app_hom]
  rw [← reassoc_of% h₁, tensorHom_comp_tensorHom_assoc, key, key, ← tensorHom_comp_tensorHom_assoc,
    BraidedCategory.braiding_naturality]

end

namespace SatakeTheory

open NewLabels

/-- Labels that are all marked. -/
abbrev NewLabels.allMarked (n : ℕ) : NewLabels.{u} (n + 1) := ⟨n, id⟩

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) (n : ℕ)

/-- The first labels on the diagonal. -/
theorem joinMarks_firstLabels : (labelledSpreads X W).map ((joinMarks n).app (allMarked n)).op ≫
    (firstLabels X W).app (op ((withFirst n).obj (allMarked n))) = 𝟙 _ := by
  refine (spreadDiagonal_comp X W _ _).symm.trans
    ((congrArg (spreadDiagonal X W) (funext fun i => ?_)).trans (spreadDiagonal_id X W))
  exact congrArg ULift.up (congrArg (Sum.elim id id)
    (Equiv.symm_apply_apply (unionLabels n n) (.inl i.down)))

/-- The second labels on the diagonal. -/
theorem joinMarks_secondLabels : (labelledSpreads X W).map ((joinMarks n).app (allMarked n)).op ≫
    (secondLabels X W).app (op ((withFirst n).obj (allMarked n))) = 𝟙 _ := by
  refine (spreadDiagonal_comp X W _ _).symm.trans
    ((congrArg (spreadDiagonal X W) (funext fun i => ?_)).trans (spreadDiagonal_id X W))
  exact congrArg ULift.up (congrArg (Sum.elim id id)
    (Equiv.symm_apply_apply (unionLabels n n) (.inr i.down)))

variable {X W n} {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {𝒜 : Prestack k → Type u₂} [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  (K : SheafColours P F (labelledSpreads X W) (firstLabels X W) (secondLabels X W))
  {A B A' B' : 𝒜 ((labelledSpreads X W).obj (op ⟨n, Fin.elim0⟩))} {T T' : 𝒳}
  {a : T ⟶ (K.colour ⟨n, Fin.elim0⟩).obj A} {b : T ⟶ (K.colour ⟨n, Fin.elim0⟩).obj B}
  {a' : T' ⟶ (K.colour ⟨n, Fin.elim0⟩).obj A'} {b' : T' ⟶ (K.colour ⟨n, Fin.elim0⟩).obj B'}
  (ha : P.IsStronglyCocartesian (keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) a)
  (hb : P.IsStronglyCocartesian (keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) b)
  (ha' : P.IsStronglyCocartesian (keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) a')
  (hb' : P.IsStronglyCocartesian (keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) b')

namespace SheafColours

/-- **The product of two sheaves with the same labels**, as a colour: `A` acts first, and `B` after
it. -/
def inTurn : T ⟶ (K.colour ⟨n, Fin.elim0⟩).obj (A ⊗ B) :=
  K.join (Q := allMarked n) (F.diagonalProduct (joinMarks_firstLabels X W n)
    (joinMarks_secondLabels X W n) A B) ha hb

theorem isStronglyCocartesian_inTurn :
    P.IsStronglyCocartesian ((joinMarked n).app (allMarked n)) (K.inTurn ha hb) :=
  K.isStronglyCocartesian_join _ ha hb

/-- **Products are natural** in the two sheaves. -/
theorem inTurn_naturality {t : T ⟶ T'} {f : A ⟶ A'} {g : B ⟶ B'}
    (hf : a ≫ (K.colour _).map f = t ≫ a') (hg : b ≫ (K.colour _).map g = t ≫ b') :
    K.inTurn ha hb ≫ (K.colour _).map (f ⊗ₘ g) = t ≫ K.inTurn ha' hb' := by
  have h₁ := K.fuse_naturality ha hb ha' hb' hf hg
  have h₂ := (K.restrict ((joinMarks n).app (allMarked n))).naturality
    ((F.map ((secondLabels X W).app (op (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)))).map g ⊗ₘ
      (F.map ((firstLabels X W).app (op (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)))).map f)
  have h₃ := F.diagonalProduct_naturality (joinMarks_firstLabels X W n)
    (joinMarks_secondLabels X W n) f g
  have h₄ := ((K.colour ⟨n, Fin.elim0⟩).map_comp _ _).symm.trans
    ((congrArg (K.colour ⟨n, Fin.elim0⟩).map h₃).trans ((K.colour ⟨n, Fin.elim0⟩).map_comp _ _))
  unfold inTurn join
  refine Eq.trans ?_ ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₄.symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂.symm).trans (Category.assoc _ _ _))

end SheafColours

end SatakeTheory

end
