import Canon.Lemmas.MainEquivalence.Hecke.CombinedOperations
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SheavesAtLabels
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.ReadColours

/-!
# Products of sheaves with the same labels, read as tuples

Let objects over colours with labels be read as tuples of sheaves.  The colour of the product of two
sheaves with the same labels is read as the combination of the two sheaves.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.SheafReading.readTo`: the operation to a sheaf that is read from a map
  to its colour.
* `SatakeTheory.CoarseFunctor.SheafReading.ReadsProduct`: maps that are read as combinations.
* `SatakeTheory.CoarseFunctor.SheafReading.readsProduct_inTurn`: products of sheaves with the same
  labels.
-/

universe v₁ v₂ u₁ u₂ u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.Operators
  LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne MonoidalCategory
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Functor (BaseChange)
open LanglandsStatement.HeckeActionOperad (leftLabel rightLabel)

noncomputable section

section

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {Y Z : S}
  {p : Y ⟶ Z} {f s : Z ⟶ Y}

/-- For strict pullbacks the restriction of a pullback to a section is an identification. -/
theorem CategoryTheory.TensorPullback.IsStrict.exists_comp_idIso (hF : F.IsStrict)
    (h : p ≫ s = 𝟙 Y) {B : 𝒜 Y} (e : (F.map (𝟙 Y)).obj B = B) :
    ∃ e, ((F.comp h).app B ≪≫ (F.idIso B).symm).hom = eqToHom e := by
  obtain ⟨e₁, he₁⟩ := hF h B
  obtain ⟨e₂, he₂⟩ := hF (Category.id_comp (𝟙 Y)) B
  have key : (F.idIso B).hom = eqToHom e.symm := by
    refine (F.map (𝟙 Y)).map_injective ?_
    rw [F.map_idIso_id, eqToHom_map, ← cancel_epi ((F.comp (Category.id_comp (𝟙 Y))).hom.app B),
      Iso.hom_inv_id_app, he₂]
    exact (eqToHom_trans e₂ e₂.symm).symm
  have key' : (F.idIso B).inv = eqToHom e := by
    rw [← cancel_epi (F.idIso B).hom, Iso.hom_inv_id, key, eqToHom_trans, eqToHom_refl]
  exact ⟨e₁.trans e, (congrArg₂ (· ≫ ·) he₁ key').trans (eqToHom_trans e₁ e)⟩

/-- For strict pullbacks the factors of an exterior product restrict to the diagonal by
identifications. -/
theorem CategoryTheory.TensorPullback.IsStrict.exists_diagonalProduct (hF : F.IsStrict)
    (hf : p ≫ f = 𝟙 Y) (hs : p ≫ s = 𝟙 Y) {A B : 𝒜 Y} (hA : (F.map (𝟙 Y)).obj A = A)
    (hB : (F.map (𝟙 Y)).obj B = B) : ∃ e e', (F.diagonalProduct hf hs A B).hom =
      Functor.OplaxMonoidal.δ (F.map p) _ _ ≫ (eqToHom e' ⊗ₘ eqToHom e) ≫ (β_ B A).hom := by
  obtain ⟨e, he⟩ := hF.exists_comp_idIso hf hA
  obtain ⟨e', he'⟩ := hF.exists_comp_idIso hs hB
  exact ⟨e, e', congrArg₂ (fun i j => Functor.OplaxMonoidal.δ (F.map p) _ _ ≫ (i ⊗ₘ j) ≫
    (β_ B A).hom) he' he⟩

end

namespace SatakeTheory.CoarseFunctor

open NewLabels

/-- Morphisms over colours with common labels are determined by those of the objects. -/
theorem CommonLabels.hom_ext {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u}} {ι : Type}
    {x y : BaseChange (CommonLabels.forget ι) P} {f g : x ⟶ y} (h : f.total = g.total) : f = g := by
  have h₁ := f.isHomLift
  have h₂ := g.isHomLift
  rw [h] at h₁
  exact BaseChange.Hom.ext (Subtype.ext
    ((IsHomLift.fac P ((CommonLabels.forget ι).map f.base) g.total).trans
      (IsHomLift.fac P ((CommonLabels.forget ι).map g.base) g.total).symm)) h

/-- The first labels of a pair with the same labels. -/
theorem label_joinMarks_left (n : ℕ) (i : Fin (n + 1)) :
    Hom.label ((joinMarks.{u + 1} n).app (allMarked n)) (leftLabel n n i) = i :=
  congrArg (Sum.elim id id) (Equiv.symm_apply_apply (unionLabels n n) (.inl i))

/-- The second labels of a pair with the same labels. -/
theorem label_joinMarks_right (n : ℕ) (i : Fin (n + 1)) :
    Hom.label ((joinMarks.{u + 1} n).app (allMarked n)) (rightLabel n n i) = i :=
  congrArg (Sum.elim id id) (Equiv.symm_apply_apply (unionLabels n n) (.inr i))

namespace SheafReading

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} (R : SheafReading hm X W P O) {n : ℕ}
  {A B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))}
  {x y : BaseChange (CommonLabels.forget (Fin (n + 1))) P}

/-- **The operation to a sheaf** that is read from a map to its colour. -/
def readTo (φ : x ⟶ (R.point n).obj A) : (R.read n).obj x ⟶ ((R.sheaf n).colour A).1 :=
  (R.read n).map φ ≫ eqToHom (R.read_point A)

theorem readTo_comp (f : x ⟶ y) (φ : y ⟶ (R.point n).obj A) :
    R.readTo (f ≫ φ) = (R.read n).map f ≫ R.readTo φ := by
  rw [readTo, Functor.map_comp, Category.assoc]
  rfl

theorem readTo_map (φ : x ⟶ (R.point n).obj A) (f : A ⟶ B) :
    R.readTo (φ ≫ (R.point n).map f) = R.readTo φ ≫ (R.sheaf n).functor.map f.1 := by
  rw [readTo, Functor.map_comp, read_map_point, readTo]
  simp

theorem readTo_injective {φ ψ : x ⟶ (R.point n).obj A} (h : φ.base = ψ.base)
    (h' : R.readTo φ = R.readTo ψ) : φ = ψ :=
  R.hom_ext h ((cancel_mono _).1 h')

variable {R} in
/-- **The map `χ` is read as the product** of `φ` and `ψ`. -/
abbrev ReadsProduct (φ : x ⟶ (R.point n).obj A) (ψ : x ⟶ (R.point n).obj B)
    (χ : x ⟶ (R.point n).obj (A ⊗ B)) : Prop :=
  IsCombination (isOperatorCategory_homotopyIndex _) (R.isOperatorCategory n) (R.sheaf n)
    (R.readTo φ) (R.readTo ψ) (R.readTo χ)

section

variable {m : ℕ} (p : Fin (m + 1) → Fin (n + 1))
  {z : BaseChange (CommonLabels.forget (Fin (m + 1))) P}
  {C C' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} m))}

/-- The pullback of an operation to a sheaf along a map of the labels. -/
def pullOp (f : (R.read m).obj z ⟶ ((R.sheaf m).colour C).1) :
    (R.read n).obj ((relabelObjects p).obj z) ⟶ ((R.sheaf n).colour ((sheafRelabel p).obj C)).1 :=
  eqToHom (Functor.congr_obj (R.relabel_read p) z) ≫ (R.pull p).functor.map f ≫
    eqToHom (Functor.congr_obj (R.sheaf_pull p) C.1)

/-- Pullbacks of combinations are combinations. -/
theorem isCombination_pullOp {f : (R.read m).obj z ⟶ ((R.sheaf m).colour C).1}
    {g : (R.read m).obj z ⟶ ((R.sheaf m).colour C').1}
    {r : (R.read m).obj z ⟶ (R.sheaf m).functor.obj (C ⊗ C').1} (h : IsCombination
      (isOperatorCategory_homotopyIndex _) (R.isOperatorCategory m) (R.sheaf m) f g r) :
    IsCombination (isOperatorCategory_homotopyIndex _) (R.isOperatorCategory n) (R.sheaf n)
      (R.pullOp p f) (R.pullOp p g) (R.pullOp p r ≫ (R.sheaf n).functor.map
        (Functor.OplaxMonoidal.δ (sheafRelabel p) C C').1) :=
  (((h.op (hP'' := R.isOperatorCategory n) (R.pull p)).congr
    (S' := (sheafTuples.relabel hm X W p).comp (R.sheaf n)) (OperatorMap.ext' (R.sheaf_pull p))
      (h₁ := Functor.congr_obj (R.sheaf_pull p) C.1)
        (h₂ := Functor.congr_obj (R.sheaf_pull p) C'.1)
          (h₃ := Functor.congr_obj (R.sheaf_pull p) _)).comp
            (eqToHom (Functor.congr_obj (R.relabel_read p) z))).of_comp
              (hP' := isOperatorCategory_homotopyIndex _)

/-- The reading of a map to the colour of a sheaf at other labels. -/
theorem readTo_relabel {l : Fin (n + 1) → Fin (m + 1)} (h : ∀ i, p (l i) = i)
    (K : z ⟶ (relabelObjects l).obj ((R.point n).obj A))
    {φ : (relabelObjects p).obj z ⟶ (R.point n).obj A} (hφ : φ.total = K.total)
    (e : (sheafRelabel p).obj ((sheafRelabel l).obj A) = A) :
    R.readTo φ = R.pullOp p ((R.read m).map K ≫ eqToHom (R.read_relabel_point l A)) ≫
      (R.sheaf n).functor.map (eqToHom e).1 := by
  have e₀ : (relabelObjects p).obj ((relabelObjects l).obj ((R.point n).obj A)) =
      (R.point n).obj A := relabelObjects_comp (χ := id) h _
  have h₀ : (eqToHom e₀).total = 𝟙 _ := (eqToHom_map (BaseChange.toTotal _ _) e₀).trans
    (eqToHom_refl _ rfl)
  have h₁ : φ = (relabelObjects p).map K ≫ eqToHom e₀ := CommonLabels.hom_ext
    (hφ.trans ((congrArg (K.total ≫ ·) h₀).trans (Category.comp_id _)).symm)
  have h₂ := Functor.congr_hom (R.relabel_read p) K
  have h₃ {C D : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))} (e : C = D) :
      (R.sheaf n).functor.map (eqToHom e).1 =
        eqToHom (congrArg (fun C => (R.sheaf n).functor.obj C.1) e) := by
    subst e
    exact (R.sheaf n).functor.map_id _
  rw [Functor.comp_map] at h₂
  rw [readTo, pullOp, h₁, Functor.map_comp, h₂, eqToHom_map, h₃, Functor.map_comp, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans]
  exact congrArg (_ ≫ _ ≫ ·)
    ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)).symm

end

section

variable {Q Q' : NewLabels.{u + 1} 0} (s : Q ⟶ Q')
  {z : BaseChange (CommonLabels.forget (Fin (Q.card + 1))) P}
  {C C' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Q.card))}

/-- The reading of the restriction of a map to the colour of a sheaf. -/
theorem readTo_restrict (φ : z ⟶ (R.point Q.card).obj C) :
    R.readTo ((relabelObjects (Hom.label s)).map φ ≫ R.restrictHom s C) =
      R.pullOp (Hom.label s) (R.readTo φ) := by
  have h := Functor.congr_hom (R.relabel_read (Hom.label s)) φ
  rw [Functor.comp_map] at h
  rw [readTo, pullOp, readTo, Functor.map_comp, read_restrictHom, h, Functor.comp_map,
    Functor.map_comp, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans]
  exact congrArg (_ ≫ _ ≫ ·) (eqToHom_trans _ _).symm

variable {A B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Q'.card))}

/-- The restriction of a product, with its factors exchanged, is a product. -/
theorem readsProduct_restrict {f : (R.read Q.card).obj z ⟶ ((R.sheaf Q.card).colour C).1}
    {f' : (R.read Q.card).obj z ⟶ ((R.sheaf Q.card).colour C').1}
    {g : z ⟶ (R.point Q.card).obj (C' ⊗ C)} (h : IsCombination (isOperatorCategory_homotopyIndex _)
      (R.isOperatorCategory _) (R.sheaf _) f' f (R.readTo g))
    (e : (sheafRelabel (Hom.label s)).obj C = A) (e' : (sheafRelabel (Hom.label s)).obj C' = B)
    {φ : (relabelObjects (Hom.label s)).obj z ⟶ (R.point Q'.card).obj A}
    {ψ : (relabelObjects (Hom.label s)).obj z ⟶ (R.point Q'.card).obj B}
    {χ : (relabelObjects (Hom.label s)).obj z ⟶ (R.point Q'.card).obj (A ⊗ B)}
    (hφ : R.readTo φ = R.pullOp _ f ≫ (R.sheaf _).functor.map (eqToHom e).1)
    (hψ : R.readTo ψ = R.pullOp _ f' ≫ (R.sheaf _).functor.map (eqToHom e').1)
    (hχ : χ.total = g.total ≫ (R.restrictHom s _).total ≫
      (R.colour Q'.card).map (Functor.OplaxMonoidal.δ (sheafRelabel (Hom.label s)) _ _ ≫
        (eqToHom e' ⊗ₘ eqToHom e) ≫ (β_ B A).hom)) : ReadsProduct φ ψ χ := by
  obtain rfl : χ = ((relabelObjects (Hom.label s)).map g ≫ R.restrictHom s _) ≫
      (R.point Q'.card).map (Functor.OplaxMonoidal.δ (sheafRelabel (Hom.label s)) _ _ ≫
        (eqToHom e' ⊗ₘ eqToHom e) ≫ (β_ B A).hom) :=
    CommonLabels.hom_ext (hχ.trans (Category.assoc _ _ _).symm)
  exact ((R.isCombination_pullOp (Hom.label s) h).map (eqToHom e') (eqToHom e)).swap.of_eq hφ hψ
    ((R.readTo_map _ _).trans ((congrArg (· ≫ _) (R.readTo_restrict s g)).trans
      (comp_map_comp _).symm))

end

/-- The reading of the exterior product of two colours. -/
theorem isCombination_fuseHom {Z : NewLabels.{u + 1} 0 × NewLabels.{u + 1} 0} {T : 𝒳}
    (h : P.obj T = (besideColour ⋙ LabelledOperator.colours).obj Z)
    {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Z.1.card))}
    {B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Z.2.card))} {a : T ⟶ (R.colour _).obj A}
    {b : T ⟶ (R.colour _).obj B} (ha : P.IsHomLift (keepLabels.app Z) a)
    (hb : P.IsHomLift (keepFurther.app Z) b) :
    IsCombination (isOperatorCategory_homotopyIndex _) (R.isOperatorCategory _) (R.sheaf _)
      (R.readSecond h hb) (R.readFirst h ha) (R.readTo (R.fuseHom h ha hb)) := by
  refine ⟨R.disjoint_read h ha hb, (congrArg (· ≫ eqToHom (R.read_point _))
    (R.existsUnique_fuse h ha hb).choose_spec.1.2).trans ((Category.assoc _ _ _).trans ?_)⟩
  exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _)

/-- The combination of two sheaves, restricted along a map of the labels that joins them. -/
private theorem readsProduct_along {F : TensorPullback (ColoursQCoh hm)}
    (hF : F = colourPullbacks hm) {T : 𝒳} {a : T ⟶ (R.colour n).obj A} {b : T ⟶ (R.colour n).obj B}
    (ha : P.IsHomLift (keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) a)
    (hb : P.IsHomLift (keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) b)
    (h : P.obj T = (besideColour ⋙ LabelledOperator.colours).obj (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩))
    {s : union.obj (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩) ⟶ (⟨n, Fin.elim0⟩ : NewLabels.{u + 1} 0)}
    (hs : ∀ i, Hom.label s (leftLabel n n i) = i) (hs' : ∀ i, Hom.label s (rightLabel n n i) = i)
    {φ : (relabelObjects (Hom.label s)).obj (pairObject h) ⟶ (R.point n).obj A}
    {ψ : (relabelObjects (Hom.label s)).obj (pairObject h) ⟶ (R.point n).obj B}
    {χ : (relabelObjects (Hom.label s)).obj (pairObject h) ⟶ (R.point n).obj (A ⊗ B)}
    {l r : spreadPrestack X W (Labels.{u} (n + n + 1)) ⟶ spreadPrestack X W (Labels.{u} n)}
    {d : spreadPrestack X W (Labels.{u} n) ⟶ spreadPrestack X W (Labels.{u} (n + n + 1))}
    (hl : l = spreadDiagonal X W fun i => ⟨leftLabel n n i.down⟩)
    (hr : r = spreadDiagonal X W fun i => ⟨rightLabel n n i.down⟩)
    (hd : d = spreadDiagonal X W fun i => ⟨Hom.label s i.down⟩)
    (e : (F.map d).obj ((F.map l).obj A) = A) (e' : (F.map d).obj ((F.map r).obj B) = B)
    (hφ : φ.total = a) (hψ : ψ.total = b)
    (hχ : χ.total = R.fuseAlong (Z := (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) hF ha hb hl hr ≫
      (R.restrictAlong hF s hd).app _ ≫ (R.colour n).map
        (Functor.OplaxMonoidal.δ (F.map d) _ _ ≫ (eqToHom e' ⊗ₘ eqToHom e) ≫ (β_ B A).hom)) :
    ReadsProduct φ ψ χ := by
  subst hF hl hr hd
  have key := R.readsProduct_restrict s (φ := φ) (ψ := ψ) (χ := χ) (R.isCombination_fuseHom h ha hb)
  have h₁ := R.readTo_relabel _ hs (⟨CommonLabels.first (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩), a, ha⟩ :
    BaseChange.Hom (pairObject h) ((relabelObjects (leftLabel n n)).obj ((R.point n).obj A))) hφ
  have h₂ := R.readTo_relabel _ hs' (⟨CommonLabels.second (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩), b, hb⟩ :
    BaseChange.Hom (pairObject h) ((relabelObjects (rightLabel n n)).obj ((R.point n).obj B))) hψ
  dsimp +instances only [colourPullbacks, TensorPullback.ofStrict, fuseAlong, restrictAlong,
    sheafRelabel, readFirst, readSecond] at e e' hχ key h₁ h₂
  exact key e e' (h₁ e) (h₂ e') hχ

/-- **The colour of the product of two sheaves with the same labels** is read as the combination of
the two sheaves. -/
theorem readsProduct_inTurn {F : TensorPullback (ColoursQCoh hm)} (hF : F = colourPullbacks hm)
    {T : 𝒳} {a : T ⟶ (R.colour n).obj A} {b : T ⟶ (R.colour n).obj B}
    (ha : P.IsStronglyCocartesian (keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) a)
    (hb : P.IsStronglyCocartesian (keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) b)
    (h : P.obj T = (besideColour ⋙ LabelledOperator.colours).obj (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩))
    {φ : (relabelObjects (Hom.label ((joinMarks n).app (allMarked n)))).obj (pairObject h) ⟶
      (R.point n).obj A}
    {ψ : (relabelObjects (Hom.label ((joinMarks n).app (allMarked n)))).obj (pairObject h) ⟶
      (R.point n).obj B}
    {χ : (relabelObjects (Hom.label ((joinMarks n).app (allMarked n)))).obj (pairObject h) ⟶
      (R.point n).obj (A ⊗ B)}
    (hφ : φ.total = a) (hψ : ψ.total = b) (hχ : χ.total = (R.sheafColours hF).inTurn ha hb) :
    ReadsProduct φ ψ χ := by
  have hF' : F.IsStrict := hF ▸ isStrict_colourPullbacks hm
  have hid (C : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))) :
      (F.map (𝟙 _)).obj C = C := by
    subst hF
    obtain ⟨e, -⟩ := isStrict_colourPullbacks hm (Category.id_comp (𝟙 _)) C
    exact e.symm.trans (colourPullback_obj_eq_self (Category.id_comp (𝟙 _)) C)
  obtain ⟨e, e', he⟩ := hF'.exists_diagonalProduct
    (joinMarks_firstLabels X W n) (joinMarks_secondLabels X W n) (hid A) (hid B)
  refine R.readsProduct_along hF ha.toIsHomLift hb.toIsHomLift h (label_joinMarks_left.{u} n)
    (label_joinMarks_right.{u} n) rfl rfl rfl e e' hφ hψ (hχ.trans ?_)
  exact congrArg (fun D => R.fuseAlong (Z := (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) hF ha.toIsHomLift
    hb.toIsHomLift rfl rfl ≫ (R.restrictAlong hF ((joinMarks n).app (allMarked n)) rfl).app _ ≫
      (R.colour n).map D) he

end SheafReading

end SatakeTheory.CoarseFunctor

end
