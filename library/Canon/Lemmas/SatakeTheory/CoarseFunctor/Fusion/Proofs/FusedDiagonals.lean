import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.RestrictedColours

/-!
# Exterior products and diagonals

Let objects over colours with labels be read as tuples of sheaves.  Maps of two sets of labels give
a map of their unions.  The pullback of an exterior product along it is the exterior product of the
pullbacks, and the maps from pairs of colours to the colours of exterior products are compatible
with these pullbacks.

See more: Beilinson–Drinfeld, *Chiral algebras*, Section 3.4.

## Main results

* `SatakeTheory.CoarseFunctor.SheafReading.fuseHom_restrictHom`: convolution is compatible with
  restriction to diagonals.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement InfinityCat InfinityCat.Operators
  LanglandsSpectral.RankOne
open CategoryTheory.Functor (BaseChange)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (leftLabel rightLabel)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Identifications

variable {𝒞 : Type*} [Category* 𝒞] {a b c c₁ c₂ c₃ d e : 𝒞} (p : a ⟶ b) (f : b ⟶ c)

/-- Identifications after a map. -/
private theorem comp_eqToHom_conj (h₁ : c = c₁) (h₂ : c₁ = c₂) (h₃ : c₂ = d) (h₄ : c = c₃)
    (h₅ : c₃ = d) :
    (p ≫ (f ≫ eqToHom h₁) ≫ eqToHom h₂) ≫ eqToHom h₃ = (p ≫ f ≫ eqToHom h₄) ≫ eqToHom h₅ := by
  subst h₁ h₂ h₃ h₄
  simp

/-- Identifications between maps. -/
private theorem comp_eqToHom_cancel (h : c = c₁) (g : c ⟶ d) (r : d ⟶ e) :
    p ≫ (f ≫ eqToHom h) ≫ eqToHom h.symm ≫ g ≫ r = ((p ≫ f) ≫ g) ≫ r := by
  subst h
  simp

end Identifications

section Combinations

variable {E E' E₁ E₁' : Type*} [Category* E] [Category* E'] [Category* E₁] [Category* E₁']
  {P : E ⥤ FinPtd.{u}} {P' : E' ⥤ FinPtd.{u}} {P₁ : E₁ ⥤ FinPtd.{u}} {P₁' : E₁' ⥤ FinPtd.{u}}
  (hP : IsOperatorCategory P) (hP' : IsOperatorCategory P') (hP₁ : IsOperatorCategory P₁)
  (hP₁' : IsOperatorCategory P₁')

/-- The comparison of tensor products depends on the map alone. -/
private theorem combine_comparison_congr {R R' : OperatorMap P P'} (e : R = R') {a : E'}
    {x y : Colour P} {f : a ⟶ (R.colour x).1} {g : a ⟶ (R.colour y).1} {f' : a ⟶ (R'.colour x).1}
    {g' : a ⟶ (R'.colour y).1} (H : Operators.Disjoint (selection f) (selection g))
    (hf : f ≫ eqToHom (e ▸ rfl) = f') (hg : g ≫ eqToHom (e ▸ rfl) = g')
    (H' : Operators.Disjoint (selection f') (selection g')) :
    (combine hP' f g H ≫ (tensorComparison hP hP' R x y).hom.1) ≫ eqToHom (e ▸ rfl) =
      combine hP' f' g' H' ≫ (tensorComparison hP hP' R' x y).hom.1 := by
  subst e
  obtain rfl : f = f' := (Category.comp_id f).symm.trans hf
  obtain rfl : g = g' := (Category.comp_id g).symm.trans hg
  exact Category.comp_id _

variable (S : OperatorMap P P') (Q : OperatorMap P' P₁') (F : OperatorMap P P₁)
  (S' : OperatorMap P₁ P₁')

/-- Combinations, followed by the comparison of tensor products, are natural. -/
private theorem combine_comparison_map {a : E₁'} {x x' y y' : Colour P₁} {f : a ⟶ (S'.colour x).1}
    {g : a ⟶ (S'.colour y).1} (H : Operators.Disjoint (selection f) (selection g)) (u : x ⟶ x')
    (v : y ⟶ y') (H' : Operators.Disjoint (selection (x := S'.colour x') (f ≫ S'.functor.map u.1))
      (selection (x := S'.colour y') (g ≫ S'.functor.map v.1))) :
    combine hP₁' f g H ≫ (tensorComparison hP₁ hP₁' S' x y).hom.1 ≫
        S'.functor.map (tensorMap hP₁ u v).1 =
      combine hP₁' (f ≫ S'.functor.map u.1) (g ≫ S'.functor.map v.1) H' ≫
        (tensorComparison hP₁ hP₁' S' x' y').hom.1 := by
  have h := congrArg Subtype.val (tensorComparison_natural hP₁ hP₁' S' u v)
  refine (congrArg (_ ≫ ·) h).symm.trans ((Category.assoc _ _ _).symm.trans ?_)
  exact congrArg (· ≫ _) (combine_tensorMap hP₁' f g H _ _)

/-- The image of a combination under a square of maps of categories of operators. -/
private theorem combine_comparison_square
    (e : S.functor ⋙ Q.functor = F.functor ⋙ S'.functor) {a : E'} {x y : Colour P}
    {f : a ⟶ (S.colour x).1} {g : a ⟶ (S.colour y).1}
    (H : Operators.Disjoint (selection f) (selection g)) {a' a₁ : E₁'} (w : a' ⟶ Q.functor.obj a)
    (κ : a' ⟶ a₁) {x' y' : Colour P₁} {f₁ : a₁ ⟶ (S'.colour x').1} {g₁ : a₁ ⟶ (S'.colour y').1}
    (H₁ : Operators.Disjoint (selection f₁) (selection g₁)) (u : x' ⟶ F.colour x)
    (v : y' ⟶ F.colour y)
    (hf : w ≫ Q.functor.map f ≫ eqToHom (Functor.congr_obj e x.1) = (κ ≫ f₁) ≫ S'.functor.map u.1)
    (hg : w ≫ Q.functor.map g ≫ eqToHom (Functor.congr_obj e y.1) =
      (κ ≫ g₁) ≫ S'.functor.map v.1) :
    (κ ≫ combine hP₁' f₁ g₁ H₁ ≫ (tensorComparison hP₁ hP₁' S' x' y').hom.1) ≫
        S'.functor.map (tensorMap hP₁ u v ≫ (tensorComparison hP hP₁ F x y).hom).1 =
      w ≫ Q.functor.map (combine hP' f g H ≫ (tensorComparison hP hP' S x y).hom.1) ≫
        eqToHom (Functor.congr_obj e _) := by
  have H₂ : Operators.Disjoint (selection (x := S'.colour x') (κ ≫ f₁))
      (selection (x := S'.colour y') (κ ≫ g₁)) :=
    (congrArg₂ Operators.Disjoint (selection_comp κ f₁) (selection_comp κ g₁)).mpr (H₁.comp _)
  have H₃ : Operators.Disjoint
      (selection (x := S'.colour (F.colour x)) ((κ ≫ f₁) ≫ S'.functor.map u.1))
      (selection (x := S'.colour (F.colour y)) ((κ ≫ g₁) ≫ S'.functor.map v.1)) :=
    (congrArg₂ Operators.Disjoint
      (selection_comp_colourHom (κ ≫ f₁) ((colourFunctor hP₁ hP₁' S').map u))
      (selection_comp_colourHom (κ ≫ g₁) ((colourFunctor hP₁ hP₁' S').map v))).mpr H₂
  have H₄ : Operators.Disjoint (selection (x := (S.comp Q).colour x) (w ≫ Q.op f))
      (selection (x := (S.comp Q).colour y) (w ≫ Q.op g)) :=
    (congrArg₂ Operators.Disjoint (selection_comp w (Q.op f)) (selection_comp w (Q.op g))).mpr
      ((disjoint_op Q H).comp _)
  have h₁ : Q.functor.map (combine hP' f g H ≫ (tensorComparison hP hP' S x y).hom.1) =
      combine hP₁' (Q.op f) (Q.op g) (disjoint_op Q H) ≫
        (tensorComparison hP hP₁' (S.comp Q) x y).hom.1 := by
    rw [tensorComparison_comp hP hP' hP₁', Functor.map_comp]
    refine (congrArg (· ≫ _) (combine_tensorComparison hP' hP₁' Q f g H)).symm.trans ?_
    exact Category.assoc _ _ _
  have h₂ : (tensorComparison hP hP₁' (F.comp S') x y).hom.1 =
      (tensorComparison hP₁ hP₁' S' (F.colour x) (F.colour y)).hom.1 ≫
        S'.functor.map (tensorComparison hP hP₁ F x y).hom.1 :=
    congrArg Subtype.val (tensorComparison_comp hP hP₁ hP₁' F S' x y)
  have h₃ := combine_comparison_congr hP hP₁' (OperatorMap.ext' e : S.comp Q = F.comp S') H₄
    ((Category.assoc _ _ _).trans hf) ((Category.assoc _ _ _).trans hg) H₃
  rw [h₁]
  refine Eq.trans ?_ (h₃.symm.trans ?_)
  · refine Eq.trans ?_ (congrArg (_ ≫ ·) h₂).symm
    refine Eq.trans ?_ ((congrArg (· ≫ S'.functor.map (tensorComparison hP hP₁ F x y).hom.1)
      (combine_comparison_map hP₁ hP₁' S' H₂ u v H₃)).trans (Category.assoc _ _ _))
    refine (congrArg₂ (· ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (comp_combine hP₁' κ f₁ g₁ H₁))) (S'.functor.map_comp _ _)).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Category.assoc _ _ _))
  · refine Eq.trans (congrArg (· ≫ eqToHom _) ?_) (Category.assoc _ _ _)
    exact (congrArg (· ≫ _) (comp_combine hP₁' w (Q.op f) (Q.op g) (disjoint_op Q H))).symm.trans
      (Category.assoc _ _ _)

end Combinations

open NewLabels

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}}

/-- A change of labels after another is the change along the composite. -/
theorem relabelObjects_comp {l m n : ℕ} {φ : Fin (m + 1) → Fin (n + 1)}
    {ψ : Fin (l + 1) → Fin (m + 1)} {χ : Fin (l + 1) → Fin (n + 1)} (h : ∀ i, φ (ψ i) = χ i)
    (x : BaseChange (CommonLabels.forget (Fin (l + 1))) P) :
    (relabelObjects φ).obj ((relabelObjects ψ).obj x) = (relabelObjects χ).obj x := by
  obtain rfl : φ ∘ ψ = χ := funext h
  rfl

/-- The map of pairs of colours with labels in the unions. -/
def CommonLabels.mapPair {Z Z' : NewLabels.{u + 1} 0 × NewLabels.{u + 1} 0} (t : Z ⟶ Z') :
    (relabel (Hom.label (union.map t))).obj (pair Z) ⟶ pair Z' :=
  ⟨(besideColour ⋙ LabelledOperator.colours).map t, fun (a : Fin 2) (b : Fin 2) h i => by
    match a, b, h with
    | 0, 0, _ => exact (union_map_left t i).symm
    | 1, 1, _ => exact (union_map_right t i).symm⟩

namespace SheafReading

/-- Pullbacks of pullbacks along maps of labels with one composite. -/
private theorem sheafRelabel_congr {l m m' n : ℕ} {φ : Fin (m + 1) → Fin (n + 1)}
    {ψ : Fin (l + 1) → Fin (m + 1)} {φ' : Fin (m' + 1) → Fin (n + 1)}
    {ψ' : Fin (l + 1) → Fin (m' + 1)} (h : ∀ i, φ (ψ i) = φ' (ψ' i))
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} l))) :
    (sheafRelabel φ').obj ((sheafRelabel ψ').obj A) =
      (sheafRelabel φ).obj ((sheafRelabel ψ).obj A) := by
  have key {m : ℕ} {φ : Fin (m + 1) → Fin (n + 1)} {ψ : Fin (l + 1) → Fin (m + 1)}
      {χ : Fin (l + 1) → Fin (n + 1)} (h : ∀ i, φ (ψ i) = χ i) :
      (sheafRelabel φ).obj ((sheafRelabel ψ).obj A) = (sheafRelabel χ).obj A :=
    Functor.congr_obj (pullbackColourMap_comp hm ((spreadDiagonal_comp X W
      (fun i : Labels.{u} l => (⟨ψ i.down⟩ : Labels.{u} m))
        fun i : Labels.{u} m => (⟨φ i.down⟩ : Labels.{u} n)).symm.trans
          (congrArg (spreadDiagonal X W) (funext fun i => congrArg ULift.up (h i.down))))) A
  exact (key fun i => (h i).symm).trans (key fun _ => rfl).symm

variable (R : SheafReading hm X W P O)

section

variable {m n : ℕ} {φ : Fin (m + 1) → Fin (n + 1)}
  {x : BaseChange (CommonLabels.forget (Fin (m + 1))) P}
  {x' : BaseChange (CommonLabels.forget (Fin (n + 1))) P} (K : (relabelObjects φ).obj x ⟶ x')
  {Q Q' : NewLabels.{u + 1} 0} (s : Q ⟶ Q') {l : Fin (Q.card + 1) → Fin (m + 1)}
  {l' : Fin (Q'.card + 1) → Fin (n + 1)}
  {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Q.card))}

/-- The reading of an identification of sheaves. -/
private theorem sheaf_map_eqToHom {C D : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))}
    (e : C = D) : (R.sheaf n).functor.map (eqToHom e).1 =
      eqToHom (congrArg (fun C => (R.sheaf n).functor.obj C.1) e) := by
  subst e
  exact (R.sheaf n).functor.map_id _

/-- The pullback of the reading of a map to the colour of a sheaf. -/
private theorem pull_read (e : (sheafRelabel l').obj ((sheafRelabel (Hom.label s)).obj A) =
      (sheafRelabel φ).obj ((sheafRelabel l).obj A))
    (f : x ⟶ (relabelObjects l).obj ((R.point Q.card).obj A))
    (f' : x' ⟶ (relabelObjects l').obj
      ((R.point Q'.card).obj ((sheafRelabel (Hom.label s)).obj A)))
    (hl : ∀ i, φ (l i) = l' (Hom.label s i))
    (hb : f.base.1 ≫ NewLabels.colour.map s = K.base.1 ≫ f'.base.1)
    (ht : f.total ≫ (R.restrictHom s A).total = K.total ≫ f'.total) :
    eqToHom (Functor.congr_obj (R.relabel_read φ) x) ≫ (R.pull φ).functor.map ((R.read m).map f ≫
        eqToHom (R.read_relabel_point l A)) ≫ eqToHom (Functor.congr_obj (R.sheaf_pull φ) _) =
      ((R.read n).map K ≫ (R.read n).map f' ≫ eqToHom (R.read_relabel_point l' _)) ≫
        (R.sheaf n).functor.map (eqToHom e).1 := by
  have e₀ : (relabelObjects φ).obj ((relabelObjects l).obj ((R.point Q.card).obj A)) =
      (relabelObjects l').obj ((relabelObjects (Hom.label s)).obj ((R.point Q.card).obj A)) :=
    (relabelObjects_comp hl _).trans (relabelObjects_comp (fun _ => rfl) _).symm
  have key : K ≫ f' = (relabelObjects φ).map f ≫ eqToHom e₀ ≫
      (relabelObjects l').map (R.restrictHom s A) := by
    have h₁ : (eqToHom e₀).total = 𝟙 _ := (eqToHom_map (BaseChange.toTotal _ _) e₀).trans
      (eqToHom_refl _ rfl)
    have h₂ : (eqToHom e₀).base.1 = 𝟙 _ :=
      (eqToHom_map (BaseChange.toBase _ _ ⋙ CommonLabels.forget _) e₀).trans (eqToHom_refl _ rfl)
    refine BaseChange.Hom.ext (Subtype.ext ?_) ?_
    · refine hb.symm.trans (congrArg (f.base.1 ≫ ·) ?_)
      refine Eq.trans ?_ ((congrArg (· ≫ _) h₂).trans (Category.id_comp _)).symm
      exact (congrArg Subtype.val (R.base_restrictHom s A)).symm
    · refine ht.symm.trans (congrArg (f.total ≫ ·) ?_)
      exact ((congrArg (· ≫ _) h₁).trans (Category.id_comp _)).symm
  have h₃ : (R.read n).map ((relabelObjects φ).map f) =
      eqToHom (Functor.congr_obj (R.relabel_read φ) _) ≫ (R.pull φ).functor.map ((R.read m).map f) ≫
        eqToHom (Functor.congr_obj (R.relabel_read φ) _).symm :=
    Functor.congr_hom (R.relabel_read φ) f
  have h₄ := Functor.congr_hom (R.relabel_read l') (R.restrictHom s A)
  rw [Functor.comp_map, Functor.comp_map, read_restrictHom, eqToHom_map, eqToHom_trans,
    eqToHom_trans] at h₄
  have h₅ := congrArg (R.read n).map key
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, h₃, h₄, eqToHom_map,
    eqToHom_trans] at h₅
  rw [R.sheaf_map_eqToHom, ← Category.assoc ((R.read n).map K), h₅, Functor.map_comp, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans]
  rfl

end

variable {Z Z' : NewLabels.{u + 1} 0 × NewLabels.{u + 1} 0} {T T' : 𝒳}
  (h : P.obj T = (besideColour ⋙ LabelledOperator.colours).obj Z)
  {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Z.1.card))}
  {B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Z.2.card))}
  {a : T ⟶ (R.colour Z.1.card).obj A} {b : T ⟶ (R.colour Z.2.card).obj B}

/-- A label of the first set in another union. -/
theorem sheafRelabel_left (t : Z ⟶ Z')
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Z.1.card))) :
    (sheafRelabel (leftLabel Z'.1.card Z'.2.card)).obj ((sheafRelabel (Hom.label t.1)).obj A) =
      (sheafRelabel (Hom.label (union.map t))).obj
        ((sheafRelabel (leftLabel Z.1.card Z.2.card)).obj A) :=
  sheafRelabel_congr (union_map_left t) A

/-- A label of the second set in another union. -/
theorem sheafRelabel_right (t : Z ⟶ Z')
    (B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Z.2.card))) :
    (sheafRelabel (rightLabel Z'.1.card Z'.2.card)).obj ((sheafRelabel (Hom.label t.2)).obj B) =
      (sheafRelabel (Hom.label (union.map t))).obj
        ((sheafRelabel (rightLabel Z.1.card Z.2.card)).obj B) :=
  sheafRelabel_congr (union_map_right t) B

/-- **Convolution is compatible with restriction to diagonals.** -/
theorem fuseHom_restrictHom (t : Z ⟶ Z') (ha : P.IsHomLift (keepLabels.app Z) a)
    (hb : P.IsHomLift (keepFurther.app Z) b)
    (h' : P.obj T' = (besideColour ⋙ LabelledOperator.colours).obj Z')
    {a' : T' ⟶ (R.colour Z'.1.card).obj ((sheafRelabel (Hom.label t.1)).obj A)}
    {b' : T' ⟶ (R.colour Z'.2.card).obj ((sheafRelabel (Hom.label t.2)).obj B)}
    (ha' : P.IsHomLift (keepLabels.app Z') a') (hb' : P.IsHomLift (keepFurther.app Z') b')
    {k : T ⟶ T'} (hA : a ≫ (R.restrictHom t.1 A).total = k ≫ a')
    (hB : b ≫ (R.restrictHom t.2 B).total = k ≫ b') :
    (R.fuseHom h ha hb).total ≫ (R.restrictHom (union.map t) _).total =
      k ≫ (R.fuseHom h' ha' hb').total ≫ (R.colour _).map
        ((eqToHom (sheafRelabel_right t B) ⊗ₘ eqToHom (sheafRelabel_left t A)) ≫
          Functor.LaxMonoidal.μ (sheafRelabel (Hom.label (union.map t))) _ _) := by
  have hk : P.IsHomLift ((besideColour ⋙ LabelledOperator.colours).map t) k := by
    have h₁ := (R.restrictHom t.1 A).isHomLift
    have h₂ := (R.restrictHom t.2 B).isHomLift
    rw [R.base_restrictHom] at h₁ h₂
    exact isHomLift_of_parts t h ha' hb'
      (hA ▸ @IsHomLift.comp _ _ _ _ P _ _ _ _ _ _ (keepLabels.app Z) _ a _ ha h₁)
        (hB ▸ @IsHomLift.comp _ _ _ _ P _ _ _ _ _ _ (keepFurther.app Z) _ b _ hb h₂)
  obtain ⟨hb₁, hr₁⟩ := (R.existsUnique_fuse h ha hb).choose_spec.1
  obtain ⟨hb₂, hr₂⟩ := (R.existsUnique_fuse h' ha' hb').choose_spec.1
  let φ := Hom.label (union.map t)
  let C := (sheafRelabel (rightLabel Z.1.card Z.2.card)).obj B ⊗
    (sheafRelabel (leftLabel Z.1.card Z.2.card)).obj A
  let K : (relabelObjects φ).obj (pairObject h) ⟶ pairObject h' := ⟨CommonLabels.mapPair t, k, hk⟩
  let v := (eqToHom (sheafRelabel_right t B) ⊗ₘ eqToHom (sheafRelabel_left t A)) ≫
    Functor.LaxMonoidal.μ (sheafRelabel φ) _ _
  have h₁ := R.pull_read (φ := φ) K t.1 (sheafRelabel_left t A) ⟨CommonLabels.first Z, a, ha⟩
    ⟨CommonLabels.first Z', a', ha'⟩ (union_map_left t) (keepLabels.naturality t).symm hA
  have h₂ := R.pull_read (φ := φ) K t.2 (sheafRelabel_right t B) ⟨CommonLabels.second Z, b, hb⟩
    ⟨CommonLabels.second Z', b', hb'⟩ (union_map_right t) (keepFurther.naturality t).symm hB
  have h₃ : (R.read _).map ((relabelObjects φ).map (R.fuseHom h ha hb)) =
      eqToHom (Functor.congr_obj (R.relabel_read φ) (pairObject h)) ≫
        ((R.pull φ).functor.map (R.readFuse h ha hb) ≫
          eqToHom (congrArg (R.pull φ).functor.obj (R.read_point C).symm)) ≫
            eqToHom (Functor.congr_obj (R.relabel_read φ) _).symm :=
    (Functor.congr_hom (R.relabel_read φ) (R.fuseHom h ha hb)).trans (congrArg (_ ≫ · ≫ _)
      ((congrArg (R.pull φ).functor.map hr₁).trans (((R.pull φ).functor.map_comp _ _).trans
        (congrArg (_ ≫ ·) (eqToHom_map _ _)))))
  have key : (relabelObjects φ).map (R.fuseHom h ha hb) ≫ R.restrictHom (union.map t) _ =
      K ≫ R.fuseHom h' ha' hb' ≫ (R.point _).map v := by
    refine R.hom_ext (Subtype.ext ?_) ?_
    · refine (congrArg₂ (fun f g => f.1 ≫ g.1) hb₁ (R.base_restrictHom (union.map t) C)).trans
        ((NewLabels.convolve.naturality t).symm.trans (congrArg (_ ≫ ·) ?_))
      exact ((Category.comp_id _).trans (congrArg Subtype.val hb₂)).symm
    · refine ((R.read _).map_comp _ _).trans ((congrArg₂ (· ≫ ·) h₃
        (R.read_restrictHom _ _)).trans ?_)
      refine Eq.trans ?_ (((R.read _).map_comp _ _).trans ((congrArg (_ ≫ ·)
        (((R.read _).map_comp _ _).trans (congrArg₂ (· ≫ ·) hr₂ (R.read_map_point v)))).trans
          (comp_eqToHom_cancel _ _ _ _ _))).symm
      refine (comp_eqToHom_conj _ _ _ _ _ (Functor.congr_obj (R.sheaf_pull φ) C.1)
        (R.read_point ((sheafRelabel φ).obj C)).symm).trans (congrArg (· ≫ _) (Eq.symm ?_))
      exact combine_comparison_square (isOperatorCategory_homotopyIndex _) (R.isOperatorCategory _)
        (isOperatorCategory_homotopyIndex _) (R.isOperatorCategory _) (R.sheaf _) (R.pull φ)
          (sheafTuples.relabel hm X W φ) (R.sheaf _) (R.sheaf_pull φ) (R.disjoint_read h ha hb) _ _
            (R.disjoint_read h' ha' hb') _ _ h₂ h₁
  exact congrArg BaseChange.Hom.total key

end SheafReading

end SatakeTheory.CoarseFunctor

end
