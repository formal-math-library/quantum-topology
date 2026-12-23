import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.DerivedSingle
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Products with one object

If the products with one object are given by a functor, then so are the total complexes with this
object in degree zero, and the tensor products with it after a localization.

## Main definitions and results

* `CategoryTheory.Localization.nonempty_tensorLeft_iso`: products after a localization.
* `SatakeTheory.totalTwistIso`: total complexes.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open ComplexShape (up)

/-- **Products with an object after a localization**: if a functor to a monoidal category takes the
products with an object to the tensor products and these are given by a functor on the localization,
that functor is the tensor product, too. -/
theorem CategoryTheory.Localization.nonempty_tensorLeft_iso {K D V V' : Type*} [Category* K]
    [Category* D] [Category* V] [Category* V'] [MonoidalCategory V] [MonoidalCategory V']
    {N : K ⥤ V'} {m : K × K ⥤ K} (i : m ⋙ N ≅ N.prod N ⋙ tensor V') (c : V' ⥤ V) [c.Monoidal]
    (L : K ⥤ D) (W : MorphismProperty K) [L.IsLocalization W] {G : D ⥤ V} (j : N ⋙ c ≅ L ⋙ G)
    {M : K} {T : D ⥤ D} (s : Prod.sectR M K ⋙ m ⋙ L ≅ L ⋙ T) :
    Nonempty (T ⋙ G ≅ G ⋙ tensorLeft (G.obj (L.obj M))) := by
  let t : Prod.sectR M K ⋙ N.prod N ⋙ tensor V' ≅ N ⋙ tensorLeft (N.obj M) :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
      (Category.comp_id _).trans (((congrArg (· ⊗ₘ N.map f) (N.map_id M)).trans
        (id_tensorHom _ _)).trans (Category.id_comp _).symm)
  exact ⟨Localization.liftNatIso L W (L ⋙ T ⋙ G) (L ⋙ G ⋙ tensorLeft (G.obj (L.obj M))) _ _
    (Functor.isoWhiskerRight s.symm G ≪≫ Functor.isoWhiskerLeft (Prod.sectR M K ⋙ m) j.symm ≪≫
      Functor.isoWhiskerLeft (Prod.sectR M K) (Functor.isoWhiskerRight i c) ≪≫
      Functor.isoWhiskerRight t c ≪≫
      Functor.isoWhiskerLeft N (Functor.Monoidal.commTensorLeft c (N.obj M)).symm ≪≫
      Functor.isoWhiskerRight j (tensorLeft (c.obj (N.obj M))) ≪≫
      Functor.isoWhiskerLeft (L ⋙ G) ((curriedTensor V).mapIso (j.app M)))⟩

namespace SatakeTheory

/-- Two comparisons of functors along a square. -/
def comparedFunctorIso {A B C D V V' : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* V] [Category* V'] {N : A ⥤ V'} {a : A ⥤ B} {E : B ⥤ C} {τ : C ⥤ V'}
    (e : N ≅ a ⋙ E ⋙ τ) {C' : Type*} [Category* C'] {P : C ⥤ C'} {τ' : C' ⥤ V} {c : V' ⥤ V}
    (i : P ⋙ τ' ≅ τ ⋙ c) {D' : Type*} [Category* D'] {O : A ⥤ D} {Q : D ⥤ D'} {F : D' ⥤ C'}
    (j : a ⋙ E ⋙ P ≅ O ⋙ Q ⋙ F) : N ⋙ c ≅ (O ⋙ Q) ⋙ F ⋙ τ' :=
  Functor.isoWhiskerRight e c ≪≫ Functor.isoWhiskerLeft (a ⋙ E) i.symm ≪≫
    Functor.isoWhiskerRight j τ'

section

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ)] [Limits.HasZeroObject C₁]
  [Limits.HasZeroObject D] (M : C₁)

/-- The total complexes with an object in degree zero on the left. -/
def totalLeftIso : Prod.sectR ((HomologicalComplex.single C₁ (up ℤ) 0).obj M) _ ⋙ totalPairs F ≅
    (F.obj M).mapHomologicalComplex (up ℤ) := by
  have i : Prod.sectR M _ ⋙ complexFamily F ≅ (F.obj M).mapHomologicalComplex (up ℤ) :=
    NatIso.ofComponents (fun K => Iso.refl _) fun φ => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      have h : NatTrans.mapHomologicalComplex (F.map (𝟙 M)) (up ℤ) = 𝟙 _ := by
        rw [F.map_id]
        rfl
      exact (congrArg (fun α => NatTrans.app α _ ≫ _) h).trans (Category.id_comp _)
  let s : Prod.sectR ((HomologicalComplex.single C₁ (up ℤ) 0).obj M) (CochainComplex C₂ ℤ) ≅
      Prod.sectR M _ ⋙ (HomologicalComplex.single C₁ (up ℤ) (-0)).prod (𝟭 _) :=
    NatIso.ofComponents (fun K => Iso.refl _) fun φ => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (Prod.mkHom · φ) ((HomologicalComplex.single C₁ (up ℤ) 0).map_id M).symm
  exact Functor.isoWhiskerRight s (totalPairs F) ≪≫
    Functor.isoWhiskerLeft (Prod.sectR M _) (singleLeftIso F 0).symm ≪≫
    Functor.isoWhiskerLeft (Prod.sectR M _ ⋙ complexFamily F) (shiftFunctorZero _ ℤ) ≪≫ i

end

section

variable {K A A' B : Type*} [Category* K] [Category* A] [Category* A'] [Category* B]
  [Preadditive A] [Preadditive A'] [Preadditive B] {ι : A ⥤ A'} [ι.Additive]
  {κ : K ⥤ CochainComplex A ℤ} {κ' : K ⥤ CochainComplex A' ℤ}
  (i : κ ⋙ ι.mapHomologicalComplex (up ℤ) ≅ κ') {F : A' ⥤ A' ⥤ A'} [F.Additive]
  [∀ X, (F.obj X).Additive] [∀ K : HomologicalComplex₂ A' (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [Limits.HasZeroObject A'] {m : K × K ⥤ K} (j : m ⋙ κ' ≅ κ'.prod κ' ⋙ totalPairs F) {M : A'}
  {M' : K} (e : κ'.obj M' ≅ (HomologicalComplex.single A' (up ℤ) 0).obj M)
  {u : A' ⥤ B} [u.Additive] {v : B ⥤ B} [v.Additive] (s : ι ⋙ F.obj M ⋙ u ≅ ι ⋙ u ⋙ v)

/-- Total complexes with an object in degree zero on the left, seen by an additive functor that
takes products with the object to the values of a functor. -/
def totalTwistIso : Prod.sectR M' K ⋙ m ⋙ κ ⋙ (ι ⋙ u).mapHomologicalComplex (up ℤ) ≅
    (κ ⋙ (ι ⋙ u).mapHomologicalComplex (up ℤ)) ⋙ v.mapHomologicalComplex (up ℤ) :=
  let c := up ℤ
  let t : Prod.sectR M' K ⋙ κ'.prod κ' ≅ κ' ⋙ Prod.sectR _ _ :=
    NatIso.ofComponents (fun X => e.prod (Iso.refl (κ'.obj X))) fun f => by
      refine Prod.ext ?_ ?_
      · exact (congrArg (· ≫ e.hom) (κ'.map_id M')).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm)
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
  Functor.isoWhiskerLeft (Prod.sectR M' K ⋙ m) (Functor.isoWhiskerRight i
      (u.mapHomologicalComplex c)) ≪≫
    Functor.isoWhiskerLeft (Prod.sectR M' K) (Functor.isoWhiskerRight j
      (u.mapHomologicalComplex c)) ≪≫
    Functor.isoWhiskerRight t (totalPairs F ⋙ u.mapHomologicalComplex c) ≪≫
    Functor.isoWhiskerLeft κ' (Functor.isoWhiskerRight (totalLeftIso F M)
      (u.mapHomologicalComplex c)) ≪≫
    Functor.isoWhiskerRight i.symm ((F.obj M).mapHomologicalComplex c ⋙
      u.mapHomologicalComplex c) ≪≫
    Functor.isoWhiskerLeft κ (NatIso.mapHomologicalComplex s c)

end

end SatakeTheory

end
