import Canon.Lemmas.MainEquivalence.Hecke.Proofs.GraphColours
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.JoinedSpreads
import Canon.Lemmas.MainEquivalence.Reducible.SplitSquares

/-!
# Sheaves with a factor, as colours

A sheaf on a space gives factors of sheaves on all spaces over it.  The product of a sheaf with such
a factor is an exterior product, restricted to a graph.  As a colour, it is compatible with maps of
the sheaf over maps of the labels.

## Main definitions and results

* `CategoryTheory.TensorPullback.graphFactor`: a sheaf with a factor, as a product on a graph.
* `CategoryTheory.TensorPullback.IsStrict.map_graphFactor_comp`: its pullbacks.
* `SatakeTheory.SheafColours.join_graphFactor_comp`: maps over maps of the labels.
* `SatakeTheory.SheafColours.join_mapWithFactor_comp`: the same for a factor from the point.
-/

universe v₁ v₂ u₁ u₂ u

open CategoryTheory Opposite MonoidalCategory LanglandsStatement TensorPullback
  Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

noncomputable section

namespace CategoryTheory

/-- Products on a graph, along a square of monoidal functors. -/
theorem NatTrans.IsMonoidal.map_graph_comp {ℬ 𝒜 ℬ' 𝒜' : Type*} [Category* ℬ] [MonoidalCategory ℬ]
    [Category* 𝒜] [MonoidalCategory 𝒜] [Category* ℬ'] [MonoidalCategory ℬ'] [Category* 𝒜']
    [MonoidalCategory 𝒜'] {J : ℬ ⥤ 𝒜} {S : 𝒜 ⥤ 𝒜'} {N : ℬ ⥤ ℬ'} {J' : ℬ' ⥤ 𝒜'} [J.Monoidal]
    [S.Monoidal] [N.Monoidal] [J'.Monoidal] (σ : J ⋙ S ⟶ N ⋙ J') [NatTrans.IsMonoidal σ]
    {O : 𝒜' ⥤ ℬ'} (ι : O ⋙ J' ⟶ 𝟭 𝒜') {c u : 𝒜} {c' u' : 𝒜'} (f : S.obj c ⟶ c') {b g : ℬ} {g' : ℬ'}
    {x : J.obj b ⟶ c} {y : J.obj g ⟶ u} {z : S.obj u ⟶ u'} {x' : N.obj b ⟶ O.obj (S.obj c)}
    {y' : N.obj g ⟶ g'} {z' : J'.obj g' ⟶ u'}
    (h₁ : σ.app b ≫ J'.map x' ≫ ι.app (S.obj c) = S.map x)
    (h₂ : σ.app g ≫ J'.map y' ≫ z' = S.map y ≫ z) :
    S.map (δ J b g ≫ (x ⊗ₘ y)) ≫ δ S c u ≫ (f ⊗ₘ z) =
      (σ.app (b ⊗ g) ≫ J'.map (δ N b g ≫ (x' ≫ O.map f ⊗ₘ y'))) ≫
        δ J' (O.obj c') g' ≫ (ι.app c' ⊗ₘ z') := by
  have h := ι.naturality f
  have h₃ := SatakeTheory.MainEquivalence.app_comp_map_δ σ b g
  rw [Functor.OplaxMonoidal.comp_δ] at h₃
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h h₁ h₂ h₃
  simp only [Functor.map_comp, Category.assoc, ← δ_natural_assoc]
  rw [reassoc_of% h₃]
  simp only [μ_δ_assoc, tensorHom_comp_tensorHom, Category.assoc, h, h₂, reassoc_of% h₁]

namespace TensorPullback

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜)
  {Y Y₀ Z T : S} {t : ∀ Y, Y ⟶ T} (ht : ∀ {Y Z} (g : Y ⟶ Z), g ≫ t Z = t Y)
  {p : Y ⟶ Z} {s : Z ⟶ Y} (hs : p ≫ s = 𝟙 Y) (f : Z ⟶ Y₀)

/-- A sheaf pulled back from `T` as a factor of a sheaf. -/
def graphFactor (E : 𝒜 T) (A : 𝒜 Y) :
    (F.map p).obj ((F.map s).obj A ⊗ (F.map f).obj ((F.map (t Y₀)).obj E)) ≅
      A ⊗ (F.map (t Y)).obj E :=
  F.graphProduct hs f _ A ≪≫ whiskerLeftIso A ((F.comp (ht (p ≫ f))).app E)

variable {F}

theorem IsStrict.exists_graphFactor_hom (hF : F.IsStrict) (E : 𝒜 T) (A : 𝒜 Y) :
    ∃ e, (F.graphFactor ht hs f E A).hom =
      δ (F.map p) _ _ ≫ (((F.comp hs).hom.app A ≫ (F.idIso A).inv) ⊗ₘ eqToHom e) := by
  obtain ⟨e₁, h₁⟩ := hF (rfl : p ≫ f = _) ((F.map (t Y₀)).obj E)
  obtain ⟨e₂, h₂⟩ := hF (ht (p ≫ f)) E
  refine ⟨e₁.trans e₂, ?_⟩
  change (δ (F.map p) _ _ ≫ (((F.comp hs).hom.app A ≫ (F.idIso A).inv) ⊗ₘ (F.comp rfl).hom.app _)) ≫
    A ◁ (F.comp (ht (p ≫ f))).hom.app E = _
  rw [h₁, h₂, Category.assoc, tensorHom_comp_whiskerLeft, eqToHom_trans]

/-- **The product with a factor from `T`** pulls back. -/
theorem IsStrict.map_graphFactor_comp (hF : F.IsStrict) {Y' Z' : S} {p' : Y' ⟶ Z'} {s' : Z' ⟶ Y'}
    (hs' : p' ≫ s' = 𝟙 Y') {f' : Z' ⟶ Y₀} {a : Y' ⟶ Y} {b : Z' ⟶ Z} (w : a ≫ p = p' ≫ b) (E : 𝒜 T)
    {C : 𝒜 Y} {C' : 𝒜 Y'} (g : (F.map a).obj C ⟶ C') (e₁) (e₂) (e₃) (e₄) :
    (F.map a).map (F.graphFactor ht hs f E C).hom ≫ δ (F.map a) _ _ ≫ (g ⊗ₘ eqToHom e₄) =
      (eqToHom e₁ ≫ (F.map p').map
        (δ (F.map b) ((F.map s).obj C) ((F.map f).obj ((F.map (t Y₀)).obj E)) ≫
          (eqToHom e₂ ≫ (F.map s').map g ⊗ₘ eqToHom e₃))) ≫ (F.graphFactor ht hs' f' E C').hom := by
  let σ : F.map p ⋙ F.map a ⟶ F.map b ⋙ F.map p' := (F.comp rfl).hom ≫ (F.comp w.symm).inv
  let ι : F.map s' ⋙ F.map p' ⟶ 𝟭 (𝒜 Y') := (F.comp hs').hom ≫
    { app A := (F.idIso A).inv
      naturality A A' f := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact F.idIso_naturality f }
  have : NatTrans.IsMonoidal σ := inferInstanceAs (NatTrans.IsMonoidal (_ ≫ _))
  have hσ (A : 𝒜 Z) : ∃ e, σ.app A = eqToHom e := hF.exists_square w.symm A
  have h₁ : (F.map a).map (F.idIso C).inv = (F.comp (Category.comp_id a)).hom.app C := by
    rw [← cancel_epi ((F.map a).map (F.idIso C).hom), F.map_idIso, ← Functor.map_comp,
      Iso.hom_inv_id, Functor.map_id]
  have h₂ : (F.idIso ((F.map a).obj C)).inv = (F.comp (Category.id_comp a)).hom.app C := by
    rw [← cancel_epi (F.idIso ((F.map a).obj C)).hom, F.idIso_comp, Iso.hom_inv_id]
  have h₃ : σ.app ((F.map s).obj C) ≫ (F.map p').map (eqToHom e₂) ≫ ι.app ((F.map a).obj C) =
      (F.map a).map ((F.comp hs).hom.app C ≫ (F.idIso C).inv) := by
    obtain ⟨_, k₁⟩ := hσ ((F.map s).obj C)
    obtain ⟨_, k₂⟩ := hF hs' ((F.map a).obj C)
    obtain ⟨_, k₃⟩ := hF (Category.id_comp a) C
    obtain ⟨_, k₄⟩ := hF hs C
    obtain ⟨_, k₅⟩ := hF (Category.comp_id a) C
    change σ.app _ ≫ (F.map p').map (eqToHom e₂) ≫ (F.comp hs').hom.app ((F.map a).obj C) ≫
      (F.idIso ((F.map a).obj C)).inv = _
    rw [Functor.map_comp, h₁, h₂, k₁, k₂, k₃, k₄, k₅, eqToHom_map, eqToHom_map]
    simp only [eqToHom_trans]
  obtain ⟨_, h₄⟩ := hF.exists_graphFactor_hom ht hs f E C
  obtain ⟨_, h₅⟩ := hF.exists_graphFactor_hom ht hs' f' E C'
  obtain ⟨_, h₆⟩ := hσ ((F.map f).obj ((F.map (t Y₀)).obj E))
  rw [h₄, h₅, ← (hσ _).choose_spec]
  exact NatTrans.IsMonoidal.map_graph_comp σ ι g h₃ (by
    rw [h₆, eqToHom_map, eqToHom_map]
    simp only [eqToHom_trans])

end TensorPullback

end CategoryTheory

namespace SatakeTheory.SheafColours

open NewLabels

variable {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {S : Type u₁}
  [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {Y : (NewLabels.{u + 1} 0)ᵒᵖ ⥤ S}
  {first : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y}
  {second : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y}
  (K : SheafColours P F Y first second)

/-- **The convolution with a colour** is compatible with all maps over maps of the other labels. -/
theorem fuse_comp_arrow_of_splitsColours (hF : F.IsStrict) (hP : SplitsColours P)
    {J Q Q' : NewLabels.{u + 1} 0} (s : Q ⟶ Q') {A : 𝒜 (Y.obj (op J))} {B : 𝒜 (Y.obj (op Q))}
    {B' : 𝒜 (Y.obj (op Q'))} {f : (F.map (Y.map s.op)).obj B ⟶ B'} {T T' : 𝒳}
    {a : T ⟶ (K.colour J).obj A} {b : T ⟶ (K.colour Q).obj B}
    (ha : P.IsStronglyCocartesian (keepLabels.app (J, Q)) a)
    (hb : P.IsStronglyCocartesian (keepFurther.app (J, Q)) b)
    {a' : T' ⟶ (K.colour J).obj A} {b' : T' ⟶ (K.colour Q').obj B'}
    (ha' : P.IsStronglyCocartesian (keepLabels.app (J, Q')) a')
    (hb' : P.IsStronglyCocartesian (keepFurther.app (J, Q')) b') {l : T ⟶ T'}
    (hl : P.IsHomLift ((NewLabels.besideColour ⋙ LabelledOperator.colours).map
      ((𝟙 J, s) : (J, Q) ⟶ (J, Q'))) l) (h₁ : l ≫ a' = a) (h₂ : l ≫ b' = b ≫ K.arrow s rfl f)
    (w : Y.map (union.map ((𝟙 J, s) : (J, Q) ⟶ (J, Q'))).op ≫ first.app (op (J, Q)) =
      first.app (op (J, Q'))) (p) (p') :
    K.fuse ha hb ≫ K.arrow (union.map ((𝟙 J, s) : (J, Q) ⟶ (J, Q'))) rfl
      (δ (F.map (Y.map (union.map ((𝟙 J, s) : (J, Q) ⟶ (J, Q'))).op)) _ _ ≫
        (eqToHom p ≫ (F.map (second.app (op (J, Q')))).map f ⊗ₘ eqToHom p')) =
      l ≫ K.fuse ha' hb' := by
  let t : (J, Q) ⟶ (J, Q') := (𝟙 J, s)
  have n : (NewLabels.besideColour ⋙ LabelledOperator.colours).map t ≫ keepLabels.app (J, Q') =
      keepLabels.app (J, Q) :=
    (keepLabels.naturality t).trans
      ((congrArg (_ ≫ ·) (NewLabels.colour.map_id J)).trans (Category.comp_id _))
  have n' : (NewLabels.besideColour ⋙ LabelledOperator.colours).map t ≫ keepFurther.app (J, Q') =
      keepFurther.app (J, Q) ≫ NewLabels.colour.map s := keepFurther.naturality t
  have hb₀ := hb.toIsHomLift
  have hs := (K.isStronglyCocartesian_restrict s B).toIsHomLift
  obtain ⟨T₂, a₂, b₂, ha₂, hb₂⟩ := hP.exists_parts (J, Q') (K.obj_colour A)
    (K.obj_colour ((F.map (Y.map s.op)).obj B))
  obtain ⟨k, ⟨hk, hka, hkb⟩, -⟩ := hP.existsUnique ha₂ hb₂
    ((NewLabels.besideColour ⋙ LabelledOperator.colours).map t)
    (a' := a) (b' := b ≫ (K.restrict s).app B) (n ▸ ha.toIsHomLift) (hb₀.comp_of_eq hs n'.symm)
  obtain ⟨k', ⟨hk', hka', hkb'⟩, -⟩ := hP.existsUnique ha' hb' (𝟙 _) (a' := a₂)
    (b' := b₂ ≫ (K.colour _).map f) (by rw [Category.id_comp]; exact ha₂.toIsHomLift)
    (by rw [Category.id_comp]; exact hb₂.toIsHomLift.comp_right_id (K.isHomLift_map f))
  have hl' : l = k ≫ k' := by
    refine (hP.existsUnique ha' hb' ((NewLabels.besideColour ⋙ LabelledOperator.colours).map t)
      (a' := a) (b' := b ≫ K.arrow s rfl f) (n ▸ ha.toIsHomLift)
      (hb₀.comp_of_eq (K.isHomLift_arrow s rfl f) n'.symm)).unique ⟨hl, h₁, h₂⟩ ⟨?_, ?_, ?_⟩
    · exact hk.comp_right_id hk'
    · rw [Category.assoc, hka', hka]
    · rw [Category.assoc, hkb', reassoc_of% hkb]
      rfl
  have e₁ := K.fuse_comp_arrow hF s (f := 𝟙 ((F.map (Y.map s.op)).obj B)) inferInstance ha hb ha₂
    hb₂ hka (hkb.trans (congrArg (b ≫ ·) ((congrArg (_ ≫ ·) ((K.colour Q').map_id _)).trans
      (Category.comp_id _)).symm)) w p p'
  have e₂ := K.fuse_naturality ha₂ hb₂ ha' hb' (k := k') (f := 𝟙 A) (g := f)
    ((congrArg (a₂ ≫ ·) ((K.colour J).map_id A)).trans ((Category.comp_id _).trans hka'.symm))
    hkb'.symm
  rw [hl', Category.assoc, ← e₂, ← Category.assoc, ← e₁, Category.assoc]
  refine congrArg (K.fuse ha hb ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) (((K.colour _).congr_map ?_).trans ((K.colour _).map_comp _ _))
  rw [Category.assoc, tensorHom_comp_tensorHom, CategoryTheory.Functor.map_id, Category.comp_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- **The product of a sheaf with a factor** that is pulled back from `U` is compatible with maps
over maps of the labels. -/
theorem join_graphFactor_comp (hF : F.IsStrict) (hP : SplitsColours P) {U : S} {τ : ∀ Y, Y ⟶ U}
    (hτ : ∀ {Y Z} (g : Y ⟶ Z), g ≫ τ Z = τ Y)
    (hj : ∀ Q, Y.map ((joinMarks 0).app Q).op ≫ second.app (op ((withFirst 0).obj Q)) = 𝟙 _)
    (E : 𝒜 U) {Q Q' : NewLabels.{u + 1} 1} (t : Q ⟶ Q')
    {C : 𝒜 (Y.obj (op ((forgetMarks 1).obj Q)))} {C' : 𝒜 (Y.obj (op ((forgetMarks 1).obj Q')))}
    (f : (F.map (Y.map ((forgetMarks 1).map t).op)).obj C ⟶ C') (e) {T T' : 𝒳}
    {a₀ : T ⟶ (K.colour ⟨0, Fin.elim0⟩).obj ((F.map (τ _)).obj E)}
    {b₀ : T ⟶ (K.colour ((forgetMarks 1).obj Q)).obj C}
    (ha₀ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj Q)) a₀)
    (hb₀ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj Q)) b₀)
    {a₁ : T' ⟶ (K.colour ⟨0, Fin.elim0⟩).obj ((F.map (τ _)).obj E)}
    {b₁ : T' ⟶ (K.colour ((forgetMarks 1).obj Q')).obj C'}
    (ha₁ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj Q')) a₁)
    (hb₁ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj Q')) b₁)
    {l : T ⟶ T'} (hl : P.IsHomLift ((markedPairs 0).map t) l) (h₁ : l ≫ a₁ = a₀)
    (h₂ : l ≫ b₁ = b₀ ≫ K.arrow ((forgetMarks 1).map t) rfl f) :
    K.join (F.graphFactor hτ (hj Q) (first.app (op ((withFirst 0).obj Q))) E C) ha₀ hb₀ ≫
        K.arrow ((forgetMarks 1).map t) rfl (δ (F.map _) C ((F.map (τ _)).obj E) ≫
          (f ⊗ₘ eqToHom e)) =
      l ≫ K.join (F.graphFactor hτ (hj Q') (first.app (op ((withFirst 0).obj Q'))) E C')
        ha₁ hb₁ := by
  have w₁ : Y.map ((forgetMarks 1).map t).op ≫ Y.map ((joinMarks 0).app Q).op =
      Y.map ((joinMarks 0).app Q').op ≫ Y.map (union.map ((withFirst 0).map t)).op :=
    (Y.map_comp _ _).symm.trans ((congrArg (fun i => Y.map (Quiver.Hom.op i))
      ((joinMarks 0).naturality t).symm).trans (Y.map_comp _ _))
  have w₂ : Y.map (union.map ((withFirst 0).map t)).op ≫ second.app (op ((withFirst 0).obj Q)) =
      second.app (op ((withFirst 0).obj Q')) ≫ Y.map ((forgetMarks 1).map t).op :=
    second.naturality ((withFirst 0).map t).op
  have w₃ : Y.map (union.map ((withFirst 0).map t)).op ≫ first.app (op ((withFirst 0).obj Q)) =
      first.app (op ((withFirst 0).obj Q')) :=
    (first.naturality ((withFirst 0).map t).op).trans
      ((congrArg (_ ≫ ·) (Y.map_id _)).trans (Category.comp_id _))
  obtain ⟨e₁, -⟩ := hF.exists_square w₁.symm
    ((F.map (second.app (op ((withFirst 0).obj Q)))).obj C ⊗
      (F.map (first.app (op ((withFirst 0).obj Q)))).obj ((F.map (τ _)).obj E))
  obtain ⟨e₂, -⟩ := hF.exists_square w₂.symm C
  obtain ⟨e₃, -⟩ := hF w₃ ((F.map (τ _)).obj E)
  exact K.join_comp_arrow_of_fuse t _ _ ha₀ hb₀ ha₁ hb₁ hF
    (hF.map_graphFactor_comp hτ (hj Q) _ (hj Q') w₁ E f e₁ e₂ e₃ e)
    (K.fuse_comp_arrow_of_splitsColours hF hP ((forgetMarks 1).map t) ha₀ hb₀ ha₁ hb₁ hl h₁ h₂ w₃
      _ _)

end SatakeTheory.SheafColours

namespace SatakeTheory.SheafColours

open NewLabels AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  SatakeTheory.CoarseFunctor MainEquivalence.LabelWord InfinityCat

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {𝒳 : Type*} [Category* 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {Y : (NewLabels.{u + 1} 0)ᵒᵖ ⥤ Prestack k}
  {first : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y}
  {second : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y}
  (K : SheafColours P (colourPullbacks hm) Y first second)

/-- **The product of a sheaf with a factor from the point** is compatible with maps over maps of the
labels. -/
theorem join_mapWithFactor_comp (hP : SplitsColours P)
    (hj : ∀ Q, Y.map ((joinMarks 0).app Q).op ≫ second.app (op ((withFirst 0).obj Q)) = 𝟙 _)
    (E : sheafColours (point k)) {Q Q' : NewLabels.{u + 1} 1} (t : Q ⟶ Q')
    {s : (forgetMarks 1).obj Q ⟶ (forgetMarks 1).obj Q'} (hs : (forgetMarks 1).map t = s)
    {φ : Y.obj (op ((forgetMarks 1).obj Q')) ⟶ Y.obj (op ((forgetMarks 1).obj Q))}
    (hφ : Y.map s.op = φ) {C : sheafColours (Y.obj (op ((forgetMarks 1).obj Q)))}
    {C' : sheafColours (Y.obj (op ((forgetMarks 1).obj Q')))}
    (f : (colourPullback φ).obj C ⟶ C') {T T' : 𝒳}
    {a₀ : T ⟶ (K.colour ⟨0, Fin.elim0⟩).obj (((colourPullbacks hm).map (toPoint _)).obj E)}
    {b₀ : T ⟶ (K.colour ((forgetMarks 1).obj Q)).obj C}
    (ha₀ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj Q)) a₀)
    (hb₀ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj Q)) b₀)
    {a₁ : T' ⟶ (K.colour ⟨0, Fin.elim0⟩).obj (((colourPullbacks hm).map (toPoint _)).obj E)}
    {b₁ : T' ⟶ (K.colour ((forgetMarks 1).obj Q')).obj C'}
    (ha₁ : P.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj Q')) a₁)
    (hb₁ : P.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj Q')) b₁)
    {l : T ⟶ T'} (hl : P.IsHomLift ((markedPairs 0).map t) l) (h₁ : l ≫ a₁ = a₀)
    (h₂ : l ≫ b₁ = b₀ ≫ K.arrow s hφ f) :
    K.join ((colourPullbacks hm).graphFactor (fun g => comp_toPoint g) (hj Q)
        (first.app (op ((withFirst 0).obj Q))) E C) ha₀ hb₀ ≫ K.arrow s hφ (mapWithFactor E f) =
      l ≫ K.join ((colourPullbacks hm).graphFactor (fun g => comp_toPoint g) (hj Q')
        (first.app (op ((withFirst 0).obj Q'))) E C') ha₁ hb₁ := by
  subst hs hφ
  exact K.join_graphFactor_comp (isStrict_colourPullbacks hm) hP (fun g => comp_toPoint g) hj E t f
    _ ha₀ hb₀ ha₁ hb₁ hl h₁ h₂

end SatakeTheory.SheafColours

end
