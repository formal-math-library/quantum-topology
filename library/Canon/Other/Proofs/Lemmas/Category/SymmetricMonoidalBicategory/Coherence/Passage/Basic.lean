import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Natural
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Solve
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.Inverse
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LiftPaths

/-!
# Squares of a factor passing 1-morphisms

A factor `x` passes a 1-morphism `f` by a square from `x ⊗ f` to another 1-morphism. Such squares
compose, and the 2-cells along which two of them are natural are closed under the operations of
bicategories: composites, inverses, whiskering, associators and unitors.

## Main definitions

* `BicatSquare.passComp`, `BicatSquare.passId`: composite and empty passages.
-/

namespace Canon.BicatSquare

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {x p q r t : M}
  {p' q' r' t' : M} {i : tensorObj x p ⟶ p'} {j : tensorObj x q ⟶ q'}
  {k : tensorObj x r ⟶ r'} {l : tensorObj x t ⟶ t'}
  {f f₁ f₂ : p ⟶ q} {g g₁ g₂ : p' ⟶ q'} {f' f₁' : q ⟶ r} {g' g₁' : q' ⟶ r'}

/-- A passage of a composite from the passages of its parts. -/
abbrev passComp (s : BicatSquare i j (tensorHom (𝟙 x) f) g)
    (s' : BicatSquare j k (tensorHom (𝟙 x) f') g') :
    BicatSquare i k (tensorHom (𝟙 x) (f ≫ f')) (g ≫ g') :=
  changeSides (compTensorLeft x f f') (Iso.refl _) (comp s s')

/-- The passage of an identity. -/
abbrev passId (i : tensorObj x p ⟶ p') : BicatSquare i i (tensorHom (𝟙 x) (𝟙 p)) (𝟙 p') :=
  changeSides (tensorId x p).symm (Iso.refl _) (idSides i)

variable {s : BicatSquare i j (tensorHom (𝟙 x) f) g}
  {s₁ : BicatSquare i j (tensorHom (𝟙 x) f₁) g₁} {s₂ : BicatSquare i j (tensorHom (𝟙 x) f₂) g₂}
  {s' : BicatSquare j k (tensorHom (𝟙 x) f') g'}
  {s₁' : BicatSquare j k (tensorHom (𝟙 x) f₁') g₁'}

/-- A passage is natural along identities. -/
theorem isNatural_pass_refl (s : BicatSquare i j (tensorHom (𝟙 x) f) g) :
    IsNatural s s (tensorHom₂ (𝟙 (𝟙 x)) (𝟙 f)) (𝟙 g) := by
  rw [HomFunctor.tensorHom₂_id]
  exact isNatural_refl s

/-- Passages natural along 2-cells are natural along their composite. -/
theorem IsNatural.passTrans {η : f ⟶ f₁} {η' : g ⟶ g₁} {θ : f₁ ⟶ f₂} {θ' : g₁ ⟶ g₂}
    (h : IsNatural s s₁ (tensorHom₂ (𝟙 (𝟙 x)) η) η')
    (h' : IsNatural s₁ s₂ (tensorHom₂ (𝟙 (𝟙 x)) θ) θ') :
    IsNatural s s₂ (tensorHom₂ (𝟙 (𝟙 x)) (η ≫ θ)) (η' ≫ θ') := by
  convert h.trans h' using 1
  rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]

/-- Passages natural along invertible 2-cells are natural along their inverses. -/
theorem IsNatural.passInv {η : f ≅ f₁} {η' : g ≅ g₁}
    (h : IsNatural s s₁ (tensorHom₂ (𝟙 (𝟙 x)) η.hom) η'.hom) :
    IsNatural s₁ s (tensorHom₂ (𝟙 (𝟙 x)) η.inv) η'.inv :=
  IsNatural.inv_cells (p := tensorIso (Iso.refl _) η) h

/-- Passages natural along invertible 2-cells are natural along their composite. -/
theorem IsNatural.passTransIso {η : f ≅ f₁} {η' : g ≅ g₁} {θ : f₁ ≅ f₂} {θ' : g₁ ≅ g₂}
    (h : IsNatural s s₁ (tensorHom₂ (𝟙 (𝟙 x)) η.hom) η'.hom)
    (h' : IsNatural s₁ s₂ (tensorHom₂ (𝟙 (𝟙 x)) θ.hom) θ'.hom) :
    IsNatural s s₂ (tensorHom₂ (𝟙 (𝟙 x)) (η ≪≫ θ).hom) (η' ≪≫ θ').hom :=
  h.passTrans h'

/-- Passages natural along invertible 2-cells are natural along their inverses. -/
theorem IsNatural.passSymm {η : f ≅ f₁} {η' : g ≅ g₁}
    (h : IsNatural s s₁ (tensorHom₂ (𝟙 (𝟙 x)) η.hom) η'.hom) :
    IsNatural s₁ s (tensorHom₂ (𝟙 (𝟙 x)) η.symm.hom) η'.symm.hom :=
  h.passInv

/-- A change of the last of two passages. -/
theorem IsNatural.passWhiskerLeft {η : f' ⟶ f₁'} {η' : g' ⟶ g₁'}
    (h : IsNatural s' s₁' (tensorHom₂ (𝟙 (𝟙 x)) η) η') :
    IsNatural (passComp s s') (passComp s s₁') (tensorHom₂ (𝟙 (𝟙 x)) (f ◁ η)) (g ◁ η') := by
  refine ((isNatural_refl s).comp h).changeSides ?_ (by simp)
  simpa using (HomFunctor.compTensorLeft_natural_right x f η).symm

/-- A change of the first of two passages. -/
theorem IsNatural.passWhiskerRight {η : f ⟶ f₁} {η' : g ⟶ g₁}
    (h : IsNatural s s₁ (tensorHom₂ (𝟙 (𝟙 x)) η) η') :
    IsNatural (passComp s s') (passComp s₁ s') (tensorHom₂ (𝟙 (𝟙 x)) (η ▷ f')) (η' ▷ g') := by
  refine (h.comp (isNatural_refl s')).changeSides ?_ (by simp)
  simpa using (HomFunctor.compTensorLeft_natural_left x η f').symm

/-- A change of the last of two passages along invertible 2-cells. -/
theorem IsNatural.passWhiskerLeftIso {η : f' ≅ f₁'} {η' : g' ≅ g₁'}
    (h : IsNatural s' s₁' (tensorHom₂ (𝟙 (𝟙 x)) η.hom) η'.hom) :
    IsNatural (passComp s s') (passComp s s₁') (tensorHom₂ (𝟙 (𝟙 x)) (whiskerLeftIso f η).hom)
      (whiskerLeftIso g η').hom :=
  h.passWhiskerLeft

/-- A change of the first of two passages along invertible 2-cells. -/
theorem IsNatural.passWhiskerRightIso {η : f ≅ f₁} {η' : g ≅ g₁}
    (h : IsNatural s s₁ (tensorHom₂ (𝟙 (𝟙 x)) η.hom) η'.hom) :
    IsNatural (passComp s s') (passComp s₁ s') (tensorHom₂ (𝟙 (𝟙 x)) (whiskerRightIso η f').hom)
      (whiskerRightIso η' g').hom :=
  h.passWhiskerRight

variable {p'' q'' r'' : M} {e : p' ⟶ p''} {e' : q' ⟶ q''} {e'' : r' ⟶ r''} {h : p'' ⟶ q''}
  {h' : q'' ⟶ r''} {T : BicatSquare e e' g h} {T' : BicatSquare e' e'' g' h'}

/-- Two agreeing passages followed by agreeing squares agree. -/
theorem IsNatural.passPaste {o o' o'' : M} {j₁ : tensorObj x o ⟶ o'} {e₁ : o' ⟶ o''}
    {F : p ⟶ o} {F' : o ⟶ r} {G : p' ⟶ o'} {G' : o' ⟶ r'} {K : p'' ⟶ o''} {K' : o'' ⟶ r''}
    {S : BicatSquare i j₁ (tensorHom (𝟙 x) F) G} {S' : BicatSquare j₁ k (tensorHom (𝟙 x) F') G'}
    {U : BicatSquare e e₁ G K} {U' : BicatSquare e₁ e'' G' K'} {η : f ≫ f' ⟶ F ≫ F'}
    {m : g ≫ g' ⟶ G ≫ G'} {η' : h ≫ h' ⟶ K ≫ K'}
    (hs : IsNatural (passComp s s') (passComp S S') (tensorHom₂ (𝟙 (𝟙 x)) η) m)
    (ht : IsNatural (BicatSquare.comp T T') (BicatSquare.comp U U') m η') :
    IsNatural (passComp (BicatSquare.paste s T) (BicatSquare.paste s' T'))
      (passComp (BicatSquare.paste S U) (BicatSquare.paste S' U'))
      (tensorHom₂ (𝟙 (𝟙 x)) η) η' := by
  have k := hs.of_changeSides.paste
    (t := BicatSquare.comp T T') (t₁ := BicatSquare.comp U U') (r := η')
    (by simpa using ht)
  rw [comp_paste, comp_paste] at k
  exact k.changeSides (by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]) (by simp)

/-- Passages with changed ends compose. -/
theorem passComp_changeEnds {i₁ : tensorObj x p ⟶ p'} {j₁ : tensorObj x q ⟶ q'}
    {k₁ : tensorObj x r ⟶ r'} (P : i ≅ i₁) (Q : j ≅ j₁) (R : k ≅ k₁)
    (s : BicatSquare i j (tensorHom (𝟙 x) f) g) (s' : BicatSquare j k (tensorHom (𝟙 x) f') g') :
    passComp (changeEnds P Q s) (changeEnds Q R s') = changeEnds P R (passComp s s') := by
  simp only [passComp]
  generalize compTensorLeft x f f' = C
  ext
  simp
  rw [whisker_exchange_assoc]
  simp

omit [SymmetricMonoidalBicategory M] in
/-- A square with unchanged ends. -/
theorem changeEnds_refl {q₀ q₁ : M} {F : p ⟶ q₀} {G : p' ⟶ q₁} {i₀ : p ⟶ p'} {j₀ : q₀ ⟶ q₁}
    (s : BicatSquare i₀ j₀ F G) : BicatSquare.changeEnds (Iso.refl _) (Iso.refl _) s = s := by
  ext
  simp

/-- A change of the ends of passages keeps them natural. -/
theorem IsNatural.changeEnds {i₁ : tensorObj x p ⟶ p'} {j₁ : tensorObj x q ⟶ q'}
    {η : f ⟶ f₁} {η' : g ⟶ g₁} (P : i ≅ i₁) (Q : j ≅ j₁)
    (hs : IsNatural s s₁ (tensorHom₂ (𝟙 (𝟙 x)) η) η') :
    IsNatural (BicatSquare.changeEnds P Q s) (BicatSquare.changeEnds P Q s₁)
      (tensorHom₂ (𝟙 (𝟙 x)) η) η' :=
  hs.congr (isCompatible_changeEnds P Q s) (isCompatible_changeEnds P Q s₁)

variable {f'' : r ⟶ t} {g'' : r' ⟶ t'}

/-- The two bracketings of three passages are natural along associators. -/
theorem isNatural_passComp_assoc (s : BicatSquare i j (tensorHom (𝟙 x) f) g)
    (s' : BicatSquare j k (tensorHom (𝟙 x) f') g')
    (s'' : BicatSquare k l (tensorHom (𝟙 x) f'') g'') :
    IsNatural (passComp (passComp s s') s'') (passComp s (passComp s' s''))
      (tensorHom₂ (𝟙 (𝟙 x)) (α_ f f' f'').hom) (α_ g g' g'').hom := by
  rw [passComp, passComp, passComp, comp_changeSides_left, comp_changeSides_right,
    changeSides_changeSides, changeSides_changeSides]
  refine (isNatural_comp_assoc _ _ _).changeSides ?_ (by simp)
  simpa using compTensorLeft_assoc x f f' f''

/-- An empty passage in front is omitted. -/
theorem isNatural_passId_comp (s : BicatSquare i j (tensorHom (𝟙 x) f) g) :
    IsNatural (passComp (passId i) s) s (tensorHom₂ (𝟙 (𝟙 x)) (λ_ f).hom) (λ_ g).hom := by
  rw [passComp, passId, comp_changeSides_left, changeSides_changeSides]
  convert (isNatural_changeSides _ _ _).inv_cells.trans (isNatural_idSides_comp s) using 1
  · rw [← compTensorLeft_id_comp x f]
    simp
    erw [← SymmetricMonoidalBicategoryData.tensor.map₂_comp_assoc]
    simp
    exact (Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (HomFunctor.tensorHom₂_id _ _).symm)
  · simp

/-- An empty passage at the end is omitted. -/
theorem isNatural_passComp_id (s : BicatSquare i j (tensorHom (𝟙 x) f) g) :
    IsNatural (passComp s (passId j)) s (tensorHom₂ (𝟙 (𝟙 x)) (ρ_ f).hom) (ρ_ g).hom := by
  rw [passComp, passId, comp_changeSides_right, changeSides_changeSides]
  convert (isNatural_changeSides _ _ _).inv_cells.trans (isNatural_comp_idSides s) using 1
  · rw [← compTensorLeft_comp_id x f]
    simp
    erw [← SymmetricMonoidalBicategoryData.tensor.map₂_comp_assoc]
    simp
    exact (Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (HomFunctor.tensorHom₂_id _ _).symm)
  · simp

end Canon.BicatSquare
