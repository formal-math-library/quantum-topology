/-
Points and dominance through evaluation at an object.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.CountingPoint
import Canon.Lemmas.TopologicalTheories.Fusion.PointHom.Restriction
import Canon.Lemmas.TopologicalTheories.Fusion.Transport.EndsPoints
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.HomCategoryAdditive

/-!
# Evaluation at an object

If a pseudofunctor `G` composed with fully faithful functors on hom categories is a pseudofunctor
`F` on 1-morphisms and their 2-morphisms, then a counting point and dominance of images pass from
`F` to `G`.  For module endofunctors of a module with a free retraction with dominant images,
evaluation at an object equivalent to the free object on the unit is such a functor.

## Main definitions

* `FarTopology.Fusion.endEval`: evaluation on the hom categories of `LinearModuleEnd`.

## Main results

* `FarTopology.Fusion.bijective_endEval_map`: it is fully faithful.
* `FarTopology.Fusion.hasCountingPoint_of_eval`, `FarTopology.Fusion.hasDominantImages_of_eval`.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor UnitTransport

section Generic

variable {k : Type w} [Field k] {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {D : Type u₂} [Bicategory.{w₂, v₂} D] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {G : Z ⥤ᵖ D} {F : Z ⥤ᵖ N} (P : ∀ x y : Z, (G.obj x ⟶ G.obj y) ⥤ (F.obj x ⟶ F.obj y))
  (hP : ∀ (x y : Z) (t t' : G.obj x ⟶ G.obj y),
    Function.Bijective ((P x y).map : (t ⟶ t') → _))
  (e : ∀ x y : Z, G.mapFunctor x y ⋙ P x y ≅ F.mapFunctor x y)

include hP e in
/-- Dominance of images passes back through evaluation. -/
theorem hasDominantImages_of_eval
    (h : ∀ (x y : Z) (t : F.obj x ⟶ F.obj y), ∃ f, Nonempty (Retract t (F.map f))) :
    HasDominantImages G := by
  intro x y t
  obtain ⟨f, ⟨q⟩⟩ := h x y ((P x y).obj t)
  let q' := q.trans (Retract.ofIso ((e x y).app f).symm)
  obtain ⟨i, hi⟩ := (hP x y t (G.map f)).2 q'.i
  obtain ⟨p, hp⟩ := (hP x y (G.map f) t).2 q'.r
  refine ⟨f, i, p, (hP x y t t).1 ?_⟩
  rw [CategoryTheory.Functor.map_comp, hi, hp, CategoryTheory.Functor.map_id]
  exact q'.retract

variable [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  [∀ a b : N, Preadditive (a ⟶ b)] [∀ a b : N, Linear k (a ⟶ b)]
  [∀ x y : Z, (P x y).Additive] [∀ x y : Z, (P x y).Linear k]

include hP e in
/-- A counting point passes back through evaluation. -/
theorem hasCountingPoint_of_eval (h : HasCountingPoint k MZ F) : HasCountingPoint k MZ G := by
  obtain ⟨a, η, r, h1, hb, hdim⟩ := h
  let I := MZ.tensorUnit.unit
  let i := e I I
  obtain ⟨r', hr'⟩ := (hP I I (G.map a) (G.map (𝟙 I))).2
    ((i.app a).hom ≫ r ≫ (i.app (𝟙 I)).inv)
  have key (X : I ⟶ I) (φ : X ⟶ a) : (P I I).map (G.map₂ φ ≫ r') =
      (i.app X).hom ≫ (F.map₂ φ ≫ r) ≫ (i.app (𝟙 I)).inv := by
    rw [CategoryTheory.Functor.map_comp, hr']
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r ≫ (i.app (𝟙 I)).inv)
      (i.hom.naturality φ)).trans ((Category.assoc _ _ _).trans ?_))
    exact congrArg ((i.app X).hom ≫ ·) (Category.assoc _ _ _).symm
  refine ⟨a, η, r', (hP I I _ _).1 ?_, fun X => ?_, fun x y f f' => (hdim x y f f').trans ?_⟩
  · refine (key _ η).trans ((congrArg
      (fun s => (i.app (𝟙 I)).hom ≫ s ≫ (i.app (𝟙 I)).inv) h1).trans ?_)
    exact ((congrArg ((i.app (𝟙 I)).hom ≫ ·) (Category.id_comp _)).trans
      (i.app (𝟙 I)).hom_inv_id).trans
      ((P I I).map_id (G.map (𝟙 I))).symm
  · have hΦ := ((Iso.homCongr (i.app X).symm (i.app (𝟙 I)).symm).bijective.comp (hb X))
    refine (Function.Bijective.of_comp_iff' (hP I I (G.map X) (G.map (𝟙 I))) _).1 ?_
    refine (iff_of_eq (congrArg Function.Bijective (funext fun φ => ?_))).1 hΦ
    exact (key X φ).symm
  · exact (((LinearEquiv.ofBijective ((P x y).mapLinearMap k) (hP x y (G.map f) (G.map f'))).trans
      (Linear.homCongr k ((e x y).app f) ((e x y).app f'))).finrank_eq).symm

end Generic

variable {k : Type w} [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M}

omit [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : M, Preadditive (a ⟶ b)] in
/-- Modifications that are their component at an object are their component at an equivalent
one. -/
theorem bijective_app_of_equivalence {B : ModuleTwoCategory MC N} {F G : ModuleTwoFunctor A B}
    {m m' : M} {u : m' ⟶ m} (hu : Bicategory.IsEquivalence u) {φ ψ : F ⟶ G}
    (h : Function.Bijective fun Γ : φ ⟶ ψ => Γ.1.as.app m') :
    Function.Bijective fun Γ : φ ⟶ ψ => Γ.1.as.app m := by
  obtain ⟨f', ⟨ηf⟩, ⟨εf⟩⟩ :=
    SymBicatGeneral.isEquivalence_pseudofunctor_map F.toPseudofunctor hu
  obtain ⟨g', ⟨ηg⟩, ⟨εg⟩⟩ :=
    SymBicatGeneral.isEquivalence_pseudofunctor_map G.toPseudofunctor hu
  have hn (Γ : φ ⟶ ψ) : F.map u ◁ Γ.1.as.app m ≫ (ψ.trans.naturality u).hom =
      (φ.trans.naturality u).hom ≫ Γ.1.as.app m' ▷ G.map u := Γ.1.as.naturality u
  let P := precompEquivalenceOfIso ηf εf (G.obj m)
  let Q := postcompEquivalenceOfIso ηg εg (F.obj m')
  have hF : Function.Injective fun s : φ.trans.app m ⟶ ψ.trans.app m => F.map u ◁ s :=
    fun _ _ h => P.functor.map_injective h
  have hG : Function.Bijective fun s : φ.trans.app m' ⟶ ψ.trans.app m' => s ▷ G.map u :=
    ⟨fun _ _ h => Q.functor.map_injective h, fun t => Q.functor.map_surjective t⟩
  refine ⟨fun Γ Γ' e => h.1 (hG.1 ?_), fun s => ?_⟩
  · change Γ.1.as.app m = Γ'.1.as.app m at e
    rw [← cancel_epi (φ.trans.naturality u).hom, ← hn Γ, ← hn Γ', e]
  · obtain ⟨s', hs'⟩ := hG.2
      ((φ.trans.naturality u).inv ≫ F.map u ◁ s ≫ (ψ.trans.naturality u).hom)
    obtain ⟨Γ, hΓ⟩ := h.2 s'
    refine ⟨Γ, hF ?_⟩
    rw [← cancel_mono (ψ.trans.naturality u).hom, hn Γ]
    change Γ.1.as.app m' = s' at hΓ
    rw [hΓ]
    exact ((φ.trans.naturality u).eq_inv_comp.1 hs')

variable [LocallyLinear k M] [A.IsLinear k]

/-- Evaluation at an object on the module transformations between linear module endofunctors. -/
def endEval (X Y : LinearModuleEnd k A) (m : M) : (X ⟶ Y) ⥤ (X.1.obj m ⟶ Y.1.obj m) where
  obj t := t.hom.trans.app m
  map s := s.hom.1.as.app m

omit [LocallyLinear k M] [A.IsLinear k] in
/-- **Evaluation is fully faithful** at an object equivalent to the free object on the unit, when
the images of a free retraction dominate. -/
theorem bijective_endEval_map (R : FreeRetraction k A)
    (hdom : ∀ {c d : C} (t : R.free.obj c ⟶ R.free.obj d),
      ∃ f : c ⟶ d, Nonempty (Retract t (R.free.map f)))
    {J : M} {u : R.free.obj MC.tensorUnit.unit ⟶ J} (hu : Bicategory.IsEquivalence u)
    (X Y : LinearModuleEnd k A) (t t' : X ⟶ Y) :
    Function.Bijective ((endEval X Y J).map : (t ⟶ t') → _) :=
  (bijective_app_of_equivalence hu (bijective_app_free_unit R hdom t.hom t'.hom)).comp
    ⟨fun _ _ h => InducedBicategory.hom₂_ext h, fun Γ => ⟨⟨Γ⟩, rfl⟩⟩

end FarTopology.Fusion

end
