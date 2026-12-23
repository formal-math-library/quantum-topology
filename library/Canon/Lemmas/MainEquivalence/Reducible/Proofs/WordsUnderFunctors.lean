import Canon.Lemmas.MainEquivalence.Reducible.Proofs.FullTuples
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordModules
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.RelabelledActions
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SymmetricValues

/-!
# Values of words under two functors

The unit crystal of a word of labels acts on a module, and two functors read such an action as a map
from an exterior product to the value of the word.  If the first functor is an equivalence on
modules without colours, then every map of the first kind is the value of a unique action.  So the
values under the first functor are carried to those under the second, and this respects the maps of
the values, the maps of words and the unit step.

## Main definitions and results

* `SatakeTheory.MainEquivalence.BundleRead.WordModules.fullMaps`: the maps from exterior products to
  the values of the words.
* `SatakeTheory.MainEquivalence.CrystalFunctor.wordValue`: the value of an action, as such a map.
* `SatakeTheory.MainEquivalence.exists_transferredWords`: values are transferred.
-/

universe u

open CategoryTheory MonoidalCategory SSet DerivedGeometry InfinityCat LanglandsStatement
  AlgebraicGeometry InfinityCat.Operators LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre
open DerivedGeometry.Prestack (pullbackColourMap)
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Functor.LaxMonoidal
open InfinityCat.SegalFibration (mapHo)
open MainEquivalence (LabelWord)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Braided

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Braided] {e a o n : C}
  {e' a' o' a₁ n' : D}

/-- Maps from tensor products in the other order, under a braided functor. -/
theorem comp_map_comp_eq_of_braiding {f : e ⟶ o} {w : a ⊗ o ⟶ n} {κ : F.obj n ⟶ n'}
    {α : e' ⟶ F.obj e} {γ : a' ⟶ a₁} {i : a₁ ⟶ F.obj a} {f' : e' ⟶ o'} {j : o' ⟶ F.obj o}
    (hf : α ≫ F.map f = f' ≫ j) {v : a₁ ⊗ o' ⟶ n'} (hv : v = (i ⊗ₘ j) ≫ μ F a o ≫ F.map w ≫ κ)
    {c : e' ⊗ a' ⟶ F.obj (e ⊗ a)} (hc : c = (α ⊗ₘ (γ ≫ i)) ≫ μ F e a) {r : e ⊗ a ⟶ n}
    (hr : r = (β_ e a).hom ≫ a ◁ f ≫ w) {r' : e' ⊗ a' ⟶ n'}
    (hr' : r' = (β_ e' a').hom ≫ a' ◁ f' ≫ γ ▷ o' ≫ v) : c ≫ F.map r ≫ κ = r' := by
  subst hv hc hr hr'
  have h₁ : (α ⊗ₘ (γ ≫ i)) ≫ μ F e a ≫ F.map (β_ e a).hom =
      (β_ e' a').hom ≫ ((γ ≫ i) ⊗ₘ α) ≫ μ F a e := by
    rw [Functor.LaxBraided.braided, BraidedCategory.braiding_naturality_assoc]
  rw [F.map_comp, F.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, ← μ_natural_right_assoc]
  rw [← id_tensorHom, ← id_tensorHom, ← tensorHom_id]
  simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, hf]

omit [BraidedCategory C] [BraidedCategory D] [F.Braided] [MonoidalCategory C] in
theorem map_id_whiskerRight_comp (w : F.obj a ⊗ o' ⟶ n') : F.map (𝟙 a) ▷ o' ≫ w = w := by
  simp

end Braided

private theorem eqToHom_map_comp_eqToHom {𝒢 𝒮₀ 𝒮 𝒮' : Type*} [Category* 𝒢] [Category* 𝒮₀]
    [Category* 𝒮] [Category* 𝒮'] {B₀ : 𝒢 ⥤ 𝒮₀} {B : 𝒢 ⥤ 𝒮} {B' : 𝒢 ⥤ 𝒮'} {R : 𝒮₀ ⥤ 𝒮}
    {R' : 𝒮₀ ⥤ 𝒮'} {Q : 𝒮 ⥤ 𝒮'}
    (hB : B₀ ⋙ R = B) (hQ : B ⋙ Q = B') (hR : R ⋙ Q = R') {E : 𝒢} {O : 𝒮₀} {f : B₀.obj E ⟶ O}
    {e : B.obj E = R.obj (B₀.obj E)} {w : B.obj E ⟶ R.obj O} (hw : w = eqToHom e ≫ R.map f)
    {e' : B'.obj E = R'.obj (B₀.obj E)} {w' : B'.obj E ⟶ R'.obj O}
    (hw' : w' = eqToHom e' ≫ R'.map f)
    (e₀ : B'.obj E = Q.obj (B.obj E)) (e₁ : R'.obj O = Q.obj (R.obj O)) :
    eqToHom e₀ ≫ Q.map w = w' ≫ eqToHom e₁ := by
  subst hB hR hQ hw hw'
  simp

namespace PointedSpaces.Splitting

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {S : PointedSpaces X} {G : Prestack k} (s : S.Splitting G) {E : sheafColours G}
  {O : sheafColours (S.space 0)} (f : (colourPullback (s.base 0)).obj E ⟶ O)

/-- A map from the restriction of a sheaf on `G`, on the spaces with points. -/
def withPoints (n : ℕ) : (colourPullback (s.base n)).obj E ⟶
    (S.pullSheaves (Fin.elim0 : Fin 0 → Fin n)).obj O :=
  eqToHom (Functor.congr_obj (colourPullback_of_comp (s.relabel_base Fin.elim0)) E).symm ≫
    (S.pullSheaves (Fin.elim0 : Fin 0 → Fin n)).map f

instance [IsIso f] (n : ℕ) : IsIso (s.withPoints f n) :=
  inferInstanceAs (IsIso (eqToHom _ ≫ (S.pullSheaves (Fin.elim0 : Fin 0 → Fin n)).map f))

theorem map_comp_withPoints {E' : sheafColours G} (u : E' ⟶ E) (n : ℕ) :
    (colourPullback (s.base n)).map u ≫ s.withPoints f n =
      s.withPoints ((colourPullback (s.base 0)).map u ≫ f) n := by
  have h : (S.pullSheaves (Fin.elim0 : Fin 0 → Fin n)).map
      ((colourPullback (s.base 0)).map u) = _ :=
    Functor.congr_hom (colourPullback_of_comp (s.relabel_base (Fin.elim0 : Fin 0 → Fin n))) u
  rw [withPoints, withPoints, Functor.map_comp, h, Category.assoc, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

theorem withPoints_relabel {m n : ℕ} (φ : Fin m → Fin n) (e₀ : (colourPullback (s.base n)).obj E =
      (S.pullSheaves φ).obj ((colourPullback (s.base m)).obj E))
    (e₁ : (S.pullSheaves (Fin.elim0 : Fin 0 → Fin n)).obj O =
      (S.pullSheaves φ).obj ((S.pullSheaves (Fin.elim0 : Fin 0 → Fin m)).obj O)) :
    eqToHom e₀ ≫ (S.pullSheaves φ).map (s.withPoints f m) = s.withPoints f n ≫ eqToHom e₁ :=
  eqToHom_map_comp_eqToHom (R := S.pullSheaves Fin.elim0) (R' := S.pullSheaves Fin.elim0)
    (Q := S.pullSheaves φ) (colourPullback_of_comp (s.relabel_base Fin.elim0))
    (colourPullback_of_comp (s.relabel_base φ))
    (colourPullback_of_comp ((S.relabel_comp (Fin.elim0 : Fin 0 → Fin m) φ).symm.trans
      (congrArg S.relabel (funext fun i => i.elim0)))) (w := s.withPoints f m) rfl
        (w' := s.withPoints f n) rfl e₀ e₁

variable {m n : ℕ}

/-- A map from a crystal beside a sheaf as a map from an exterior product. -/
def ofBeside {A : sheafColours (tuplesDeRham X (Labels.{u} n))} {N : sheafColours (S.space (n + 1))}
    (w : (colourPullback (S.tuple (n + 1))).obj A ⊗
      (S.pullSheaves (Fin.elim0 : Fin 0 → Fin (n + 1))).obj O ⟶ N) :
    (colourPullback (s.base (n + 1))).obj E ⊗ (colourPullback (S.tuple (n + 1))).obj A ⟶ N :=
  (β_ _ _).hom ≫ _ ◁ s.withPoints f (n + 1) ≫ w

theorem ofBeside_comp {A : sheafColours (tuplesDeRham X (Labels.{u} n))}
    {N N' : sheafColours (S.space (n + 1))} (w : (colourPullback (S.tuple (n + 1))).obj A ⊗
      (S.pullSheaves (Fin.elim0 : Fin 0 → Fin (n + 1))).obj O ⟶ N) (g : N ⟶ N') :
    s.ofBeside f w ≫ g = s.ofBeside f (w ≫ g) :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

theorem bijective_ofBeside [IsIso f] {A : sheafColours (tuplesDeRham X (Labels.{u} n))}
    {N : sheafColours (S.space (n + 1))} :
    Function.Bijective (s.ofBeside f (A := A) (N := N)) := by
  let i := β_ ((colourPullback (s.base (n + 1))).obj E)
    ((colourPullback (S.tuple (n + 1))).obj A) ≪≫ whiskerLeftIso _ (asIso (s.withPoints f (n + 1)))
  have hi (w) : s.ofBeside f (A := A) (N := N) w = i.hom ≫ w := (Category.assoc _ _ _).symm
  exact ⟨fun w w' h => (cancel_epi i.hom).1 ((hi w).symm.trans (h.trans (hi w'))),
    fun w => ⟨i.inv ≫ w, (hi _).trans (i.hom_inv_id_assoc w)⟩⟩

theorem whiskerRight_comp_ofBeside {E' : sheafColours G} (u : E' ⟶ E)
    {A : sheafColours (tuplesDeRham X (Labels.{u} n))} {N : sheafColours (S.space (n + 1))}
    (w : (colourPullback (S.tuple (n + 1))).obj A ⊗
      (S.pullSheaves (Fin.elim0 : Fin 0 → Fin (n + 1))).obj O ⟶ N) :
    (colourPullback (s.base (n + 1))).map u ▷ _ ≫ s.ofBeside f w =
      s.ofBeside ((colourPullback (s.base 0)).map u ≫ f) w := by
  rw [ofBeside, ofBeside, ← map_comp_withPoints]
  simp

/-- Maps from exterior products are bijective if this is so for maps out of crystals. -/
theorem bijective_ofBeside_comp {A : sheafColours (tuplesDeRham X (Labels.{u} n))}
    {N : sheafColours (S.space (n + 1))} {Y : Type*}
    {w : Y → ((colourPullback (S.tuple (n + 1))).obj A ⊗
      (S.pullSheaves (Fin.elim0 : Fin 0 → Fin (n + 1))).obj O ⟶ N)}
    (h : Function.Bijective fun y =>
      _ ◁ (S.pullSheaves (Fin.elim0 : Fin 0 → Fin (n + 1))).map f ≫ w y) :
    Function.Bijective fun y => s.ofBeside f (w y) := by
  let i := β_ ((colourPullback (s.base (n + 1))).obj E)
    ((colourPullback (S.tuple (n + 1))).obj A) ≪≫ whiskerLeftIso _ (eqToIso (Functor.congr_obj
      (colourPullback_of_comp (s.relabel_base (Fin.elim0 : Fin 0 → Fin (n + 1)))) E).symm)
  refine (congrArg Function.Bijective (funext fun y => ?_)).mp
    (i.symm.homFromEquiv.bijective.comp h)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ w y) (whiskerLeft_comp _ _ _).symm)))

variable [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- Maps from crystals beside sheaves at other labels. -/
theorem coverArrow_comp_ofBeside {φ : Fin (n + 1) → Fin (m + 1)}
    {A : sheafColours (tuplesDeRham X (Labels.{u} n))}
    {A' : sheafColours (tuplesDeRham X (Labels.{u} m))} {N : sheafColours (S.space (n + 1))}
    {N' : sheafColours (S.space (m + 1))} (p : A' ⟶ (crystalRelabel X hm φ).obj A)
    (w : (colourPullback (S.tuple (n + 1))).obj A ⊗
      (S.pullSheaves (Fin.elim0 : Fin 0 → Fin (n + 1))).obj O ⟶ N)
    (κ : (S.pullSheaves φ).obj N ⟶ N') :
    coverArrow E p (s.relabel_base φ) (S.relabel_tuple φ).symm ≫
        (colourPullback (S.relabel φ)).map (s.ofBeside f w) ≫ κ =
      s.ofBeside f ((colourPullback (S.tuple (m + 1))).map p ▷ _ ≫
        S.relabelValue (hm := hm) (fun i => i.elim0) κ w) :=
  comp_map_comp_eq_of_braiding (colourPullback (S.relabel φ)) (s.withPoints_relabel f φ _ _) rfl rfl
    rfl rfl

end PointedSpaces.Splitting

section Words

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : Prestack.point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] {V : 𝒱}
  {S : PointedSpaces X} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}}
  {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)]
  {I : ∀ n, ℳ n ⥤ sheafColours (S.space n)} {T : BundleRead S P Z I} {𝒞 : Type*} [Category* 𝒞]
  {W : 𝒞 ⥤ 𝒞}

/-- **The maps from exterior products to the values of words at all tuples.** -/
abbrev BundleRead.WordModules.fullMaps [∀ n, (colourPullback (prependPoint x n)).IsRightAdjoint]
    (D : T.WordModules x V W) {G : Prestack k} (s : S.Splitting G) (E : sheafColours G) :
    WordMaps (LabelWord x 𝒱) (LabelWord.mul V).obj W :=
  s.fullMaps (fun a => D.obj a ⋙ I (a.length + 1)) (fun i => sheafTrans (D.isHomLift_map i))
    (fun a => Functor.whiskerRight (D.step a) (I (a.length + 1))) E

variable {𝒴₀ : Type*} [Category* 𝒴₀] (F : 𝒴₀ ⥤ 𝒴) {N : LabelWord x 𝒱 → (𝒞 ⥤ 𝒴₀)}
  (q : ∀ {a b : LabelWord x 𝒱}, a.Hom b → (N b ⟶ N a))
  (t : ∀ a : LabelWord x 𝒱, N ((LabelWord.mul V).obj a) ⟶ W ⋙ N a)

/-- **The modules of words are read from the values** `N` of the words under a functor. -/
structure BundleRead.WordModules.ReadsValues (D : T.WordModules x V W) where
  /-- The comparison. -/
  iso (a : LabelWord x 𝒱) : N a ⋙ F ≅ D.obj a ⋙ T.module (a.length + 1)
  isHomLift_iso (a : LabelWord x 𝒱) (B : 𝒞) : P.IsHomLift
    (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (a.length + 1))) ((iso a).hom.app B)
  iso_map {a b : LabelWord x 𝒱} (i : a.Hom b) (B : 𝒞) :
    (iso b).hom.app B ≫ (D.map i).app B = F.map ((q i).app B) ≫ (iso a).hom.app B
  iso_step (a : LabelWord x 𝒱) (B : 𝒞) : (iso ((LabelWord.mul V).obj a)).hom.app B ≫
    (T.module (a.length + 1)).map ((D.step a).app B) =
      F.map ((t a).app B) ≫ (iso a).hom.app (W.obj B)

end Words

section Transfer

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {x : Prestack.point k ⟶ schemeDeRham X} [∀ n, (colourPullback (prependPoint x n)).IsRightAdjoint]
  {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] {V : 𝒱} {𝒞 : Type*} [Category* 𝒞] {W : 𝒞 ⥤ 𝒞}
  {𝒴₀ : Type*} [Category* 𝒴₀] {P₀ : 𝒴₀ ⥤ PlainOperator.{u + 1}} {E₀ : SSet.{u + 1}}
  {p₀ : E₀ ⟶ nerve FactorisationOperad.{u + 1}} {g₀ : tupleFamily X ⟶ E₀}
  {hg₀ : g₀ ≫ p₀ = tupleFamily.proj X} {c₀ : 𝒴₀ ⥤ hoFunctor.obj E₀}
  -- the values of the words
  {N : LabelWord x 𝒱 → (𝒞 ⥤ 𝒴₀)} (hN : ∀ (a : LabelWord x 𝒱) {B B' : 𝒞} (f : B ⟶ B'),
    P₀.IsHomLift (𝟙 (PlainOperator.moduleObject.{u + 1} (a.length + 1))) ((N a).map f))
  {q : ∀ {a b : LabelWord x 𝒱}, a.Hom b → (N b ⟶ N a)}
  (hq : ∀ {a b : LabelWord x 𝒱} (i : a.Hom b) (B : 𝒞),
    P₀.IsHomLift (changeModule.{u} i.labelMap) ((q i).app B))
  {t : ∀ a : LabelWord x 𝒱, N ((LabelWord.mul V).obj a) ⟶ W ⋙ N a}
  (ht : ∀ (a : LabelWord x 𝒱) (B : 𝒞),
    P₀.IsHomLift (𝟙 (PlainOperator.moduleObject.{u + 1} (a.length + 1))) ((t a).app B))
  -- a functor
  {S : PointedSpaces X} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}}
  {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)]
  {I : ∀ n, ℳ n ⥤ sheafColours (S.space n)} {T : BundleRead S P Z I} {E : SSet.{u + 1}}
  {p : E ⟶ nerve FactorisationOperad.{u + 1}} {g : tupleFamily X ⟶ E}
  {hg : g ≫ p = tupleFamily.proj X} {c : 𝒴 ⥤ hoFunctor.obj E} {F : 𝒴₀ ⥤ 𝒴}
  {hc : KeepsLifts P (indexFunctor p) HeckeActionOperad.algebraPart c}
  (K : CrystalOps T hg hm hc) (Φ : CrystalFunctor P₀ hg₀ c₀ P hg c F hm)
  {D : T.WordModules x V W} (e : D.ReadsValues F q t)
  -- another functor
  {S' : PointedSpaces X} {𝒴' : Type*} [Category* 𝒴'] {P' : 𝒴' ⥤ HeckeActionOperad.{u + 1}}
  {ℰ' ℳ' : ℕ → Type*} [∀ n, Category* (ℰ' n)] {Z' : ∀ n, ℰ' n ⥤ FinPtd.{u + 1}}
  [∀ n, Category* (ℳ' n)] {I' : ∀ n, ℳ' n ⥤ sheafColours (S'.space n)} {T' : BundleRead S' P' Z' I'}
  {E' : SSet.{u + 1}} {p' : E' ⟶ nerve FactorisationOperad.{u + 1}} {g' : tupleFamily X ⟶ E'}
  {hg' : g' ≫ p' = tupleFamily.proj X} {c' : 𝒴' ⥤ hoFunctor.obj E'} {F' : 𝒴₀ ⥤ 𝒴'}
  {hc' : KeepsLifts P' (indexFunctor p') HeckeActionOperad.algebraPart c'}
  (K' : CrystalOps T' hg' hm hc') (Φ' : CrystalFunctor P₀ hg₀ c₀ P' hg' c' F' hm)
  {D' : T'.WordModules x V W} (e' : D'.ReadsValues F' q t)
  -- a module
  {v : 𝒴₀} (y : ∀ a : LabelWord x 𝒱, CrystalPair (hm := hm) P₀ hg₀ c₀ (fullCrystal a) 0 v)
  {M : ℳ 0} {i : F.obj v ≅ (T.module 0).obj M}
  (hi : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 0)) i.hom)
  {G : Prestack k} (s : S.Splitting G) {O : sheafColours G}
  (f : (colourPullback (s.base 0)).obj O ⟶ (I 0).obj M)
  {M' : ℳ' 0} {i' : F'.obj v ≅ (T'.module 0).obj M'}
  (hi' : P'.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 0)) i'.hom)
  {G' : Prestack k} (s' : S'.Splitting G') {O' : sheafColours G'}
  (f' : (colourPullback (s'.base 0)).obj O' ⟶ (I' 0).obj M')
  (hI : IsColouring (indexFunctor p₀) P₀ c₀)
  (hF : ∀ (m : ℕ) {a b : 𝒴₀}, P₀.obj a = PlainOperator.moduleObject (m + 1) →
    P₀.obj b = PlainOperator.moduleObject (m + 1) → ∀ {f : F.obj a ⟶ F.obj b},
      P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (m + 1))) f →
        ∃! g : a ⟶ b, P₀.IsHomLift (𝟙 (PlainOperator.moduleObject (m + 1))) g ∧ F.map g = f)

/-- The value of an action of the crystal of a word. -/
def CrystalFunctor.wordValue {a : LabelWord x 𝒱} {B : 𝒞} {h : (y a).object ⟶ (N a).obj B}
    (hh : P₀.IsHomLift (actingCrystal a.length Fin.elim0) h) : (D.fullMaps s O).Hom a B :=
  s.ofBeside f (Φ.value K (y a) hi hh (j := (e.iso a).app B) (e.isHomLift_iso a B))

theorem CrystalFunctor.wordValue_comp {a : LabelWord x 𝒱} {B B' : 𝒞}
    {h : (y a).object ⟶ (N a).obj B} (hh : P₀.IsHomLift (actingCrystal a.length Fin.elim0) h)
    (u : B ⟶ B') (hu : P₀.IsHomLift (actingCrystal a.length Fin.elim0) (h ≫ (N a).map u)) :
    Φ.wordValue K e y hi s f hu = (D.fullMaps s O).comp (Φ.wordValue K e y hi s f hh) u :=
  (congrArg (s.ofBeside f) (Φ.value_comp K (y a) hi hh (e.isHomLift_iso a B) (e.isHomLift_iso a B')
    ((e.iso a).hom.naturality u).symm hu rfl)).trans (s.ofBeside_comp f _ _).symm

theorem CrystalFunctor.wordValue_step {a : LabelWord x 𝒱} {B : 𝒞}
    {h : (y ((LabelWord.mul V).obj a)).object ⟶ (N ((LabelWord.mul V).obj a)).obj B}
    (hh : P₀.IsHomLift (actingCrystal a.length Fin.elim0) h)
    {r : (y a).object ⟶ (y ((LabelWord.mul V).obj a)).object}
    (hr : P₀.IsHomLift (𝟙 (⟨baseColour.{u + 1} a.length, 0⟩ : PlainOperator)) r)
    (hr₁ : c₀.map r ≫ (y ((LabelWord.mul V).obj a)).colour =
      (y a).colour ≫ (mapHo g₀).map ((tupleCrystal X a.length hm).map (𝟙 (fullCrystal a))).1)
    (hr₂ : r ≫ (y ((LabelWord.mul V).obj a)).module = (y a).module)
    (hu : P₀.IsHomLift (actingCrystal a.length Fin.elim0) (h ≫ (t a).app B))
    (hu' : P₀.IsHomLift (actingCrystal a.length Fin.elim0) (r ≫ h ≫ (t a).app B)) :
    Φ.wordValue K e y hi s f hu' =
      (D.fullMaps s O).step (Φ.wordValue K e y hi s f (a := (LabelWord.mul V).obj a) hh) := by
  have h₁ := Φ.value_mapCrystal K (y ((LabelWord.mul V).obj a)) hi hu
    (j := (e.iso a).app (W.obj B)) (e.isHomLift_iso a (W.obj B)) (x' := y a) hr hr₁ hr₂ hu' rfl
  have h₂ := Φ.value_comp K (y ((LabelWord.mul V).obj a)) hi hh
    (j := (e.iso ((LabelWord.mul V).obj a)).app B)
    (e.isHomLift_iso ((LabelWord.mul V).obj a) B) (j' := (e.iso a).app (W.obj B))
    (e.isHomLift_iso a (W.obj B)) (e.iso_step a B) hu rfl
  exact (congrArg (s.ofBeside f) (h₁.trans ((map_id_whiskerRight_comp (pullbackColourMap hm
    (S.tuple (a.length + 1))) (a := fullCrystal a) _).trans h₂))).trans (s.ofBeside_comp f _ _).symm

theorem CrystalFunctor.wordValue_map {a b : LabelWord x 𝒱} (j : a.Hom b) {B : 𝒞}
    {h : (y b).object ⟶ (N b).obj B} (hh : P₀.IsHomLift (actingCrystal b.length Fin.elim0) h)
    {x' : CrystalPair P₀ hg₀ c₀ ((crystalRelabel X hm j.labelMap).obj (fullCrystal b)) 0 v}
    {h' : x'.object ⟶ (N a).obj B} (hh' : P₀.IsHomLift (actingCrystal a.length Fin.elim0) h')
    (hb : (y b).Relabels j.labelMap x' h ((q j).app B) h') {r : (y a).object ⟶ x'.object}
    (hr : P₀.IsHomLift (𝟙 (⟨baseColour.{u + 1} a.length, 0⟩ : PlainOperator)) r)
    (hr₁ : c₀.map r ≫ x'.colour =
      (y a).colour ≫ (mapHo g₀).map ((tupleCrystal X a.length hm).map (fullMap j)).1)
    (hr₂ : r ≫ x'.module = (y a).module)
    (hu : P₀.IsHomLift (actingCrystal a.length Fin.elim0) (r ≫ h')) :
    Φ.wordValue K e y hi s f hu = (D.fullMaps s O).map j (Φ.wordValue K e y hi s f hh) := by
  have h₁ := Φ.value_mapCrystal K x' hi hh' (j := (e.iso a).app B) (e.isHomLift_iso a B)
    (x' := y a) hr hr₁ hr₂ hu rfl
  have h₂ := Φ.value_eq_relabelValue K (y b) hi hh (j := (e.iso b).app B) (e.isHomLift_iso b B)
    (l' := Fin.elim0) (fun i => i.elim0) (j' := (e.iso a).app B) (e.isHomLift_iso a B)
    (D.isHomLift_map j B) (e.iso_map j B) hh' hb
  rw [h₂] at h₁
  exact (congrArg (s.ofBeside f) h₁).trans (s.coverArrow_comp_ofBeside f (fullMap j) _ _).symm

include hI hF in
/-- **Maps from exterior products are values of actions.** -/
theorem CrystalFunctor.bijective_wordValue [IsIso f] {a : LabelWord x 𝒱} {B : 𝒞}
    (hN : P₀.obj ((N a).obj B) = PlainOperator.moduleObject (a.length + 1)) :
    Function.Bijective fun h : {h : (y a).object ⟶ (N a).obj B //
        P₀.IsHomLift (actingCrystal a.length Fin.elim0) h} =>
      (Φ.wordValue K e y hi s f h.2 : (D.fullMaps s O).Hom a B) := by
  have h₀ (w : (D.fullMaps s O).Hom a B) : ∃! h : (y a).object ⟶ (N a).obj B,
      ∃ hh : P₀.IsHomLift (actingCrystal a.length Fin.elim0) h,
        Φ.wordValue K e y hi s f hh = w := by
    obtain ⟨w, rfl⟩ := (s.bijective_ofBeside f).2 w
    exact (existsUnique_congr fun h => exists_congr fun hh => (s.bijective_ofBeside f).1.eq_iff).2
      (Φ.existsUnique_value K (y a) hi (j := (e.iso a).app B) (e.isHomLift_iso a B) hI (hF _) hN w)
  refine ⟨fun h h' hh => Subtype.ext ((h₀ _).unique ⟨h.2, rfl⟩ ⟨h'.2, hh.symm⟩), fun w => ?_⟩
  obtain ⟨h, ⟨hh, hw⟩, -⟩ := h₀ w
  exact ⟨⟨h, hh⟩, hw⟩

include hN hq ht K Φ e hI hF in
/-- **Values of words are transferred** from one functor to another. -/
theorem exists_transferredWords [IsIso f] :
    ∃ Θ : (D.fullMaps s O).Map (D'.fullMaps s' O'),
      ∀ {a : LabelWord x 𝒱} {B : 𝒞} {h : (y a).object ⟶ (N a).obj B}
        (hh : P₀.IsHomLift (actingCrystal a.length Fin.elim0) h),
        Θ.app (Φ.wordValue K e y hi s f hh) = Φ'.wordValue K' e' y hi' s' f' hh := by
  have h₀ (a : LabelWord x 𝒱) (B : 𝒞) := Φ.bijective_wordValue K e y hi s f hI hF (a := a) (B := B)
    (@IsHomLift.domain_eq _ _ _ _ P₀ _ _ _ _ _ _ (hN a (𝟙 B)))
  choose act hw using fun a B => (h₀ a B).2
  have key {a B w} {h : (y a).object ⟶ (N a).obj B}
      (hh : P₀.IsHomLift (actingCrystal a.length Fin.elim0) h)
      (hw' : Φ.wordValue K e y hi s f hh = w) :
      Φ'.wordValue K' e' y hi' s' f' (act a B w).2 = Φ'.wordValue K' e' y hi' s' f' hh := by
    rw [(h₀ a B).1 (a₁ := act a B w) (a₂ := ⟨h, hh⟩) ((hw a B w).trans hw'.symm)]
  refine ⟨⟨fun {a B} w => Φ'.wordValue K' e' y hi' s' f' (act a B w).2, fun {a B B'} r u => ?_,
    fun {a b} i B r => ?_, fun {a B} r => ?_⟩, fun hh' => key hh' rfl⟩
  · have hu : P₀.IsHomLift (actingCrystal a.length Fin.elim0) ((act a B r).1 ≫ (N a).map u) :=
      (act a B r).2.comp_right_id (hN a u)
    refine (key hu ?_).trans (Φ'.wordValue_comp K' e' y hi' s' f' (act a B r).2 u hu)
    exact (Φ.wordValue_comp K e y hi s f (act a B r).2 u hu).trans
      (congrArg (fun r => (D.fullMaps s O).comp r u) (hw a B r))
  · obtain ⟨x'⟩ := nonempty_crystalPair hg₀ hI (hm := hm)
      ((crystalRelabel X hm i.labelMap).obj (fullCrystal b))
        (@IsHomLift.codomain_eq _ _ _ _ P₀ _ _ _ _ _ _
          (y b).isStronglyCocartesian_module.toIsHomLift)
    obtain ⟨h', hh', hb⟩ := Φ.exists_relabels K (y b) hi (act b B r).2 (j := (e.iso b).app B)
      (e.isHomLift_iso b B) hI (hF _) (l' := Fin.elim0) (fun i => i.elim0) (x' := x')
        (j' := (e.iso a).app B) (e.isHomLift_iso a B) (D.isHomLift_map i B) (e.iso_map i B) (hq i B)
    obtain ⟨ρ, ⟨hρ, hρ₁, hρ₂⟩, -⟩ := x'.existsUnique_mapCrystal hI (y a) (fullMap i)
    have hu : P₀.IsHomLift (actingCrystal a.length Fin.elim0) (ρ ≫ h') := hh'.comp_left_id hρ
    refine (key hu ?_).trans
      (Φ'.wordValue_map K' e' y hi' s' f' i (act b B r).2 hh' hb hρ hρ₁ hρ₂ hu)
    exact (Φ.wordValue_map K e y hi s f i (act b B r).2 hh' hb hρ hρ₁ hρ₂ hu).trans
      (congrArg (fun r => (D.fullMaps s O).map i r) (hw b B r))
  · obtain ⟨ρ, ⟨hρ, hρ₁, hρ₂⟩, -⟩ := (y ((LabelWord.mul V).obj a)).existsUnique_mapCrystal hI (y a)
      (𝟙 (fullCrystal a))
    have hu : P₀.IsHomLift (actingCrystal a.length Fin.elim0) ((act _ B r).1 ≫ (t a).app B) :=
      (act _ B r).2.comp_right_id (ht a B)
    have hu' : P₀.IsHomLift (actingCrystal a.length Fin.elim0) (ρ ≫ (act _ B r).1 ≫ (t a).app B) :=
      hu.comp_left_id hρ
    refine (key hu' ?_).trans
      (Φ'.wordValue_step K' e' y hi' s' f' (act _ B r).2 hρ hρ₁ hρ₂ hu hu')
    exact (Φ.wordValue_step K e y hi s f (act _ B r).2 hρ hρ₁ hρ₂ hu hu').trans
      (congrArg (fun r => (D.fullMaps s O).step r) (hw _ B r))

end Transfer

end SatakeTheory.MainEquivalence

end
