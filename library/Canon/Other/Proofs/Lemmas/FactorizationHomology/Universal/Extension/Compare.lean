import Canon.Other.Proofs.FactorizationHomology.Balanced
import Canon.Other.Proofs.Lemmas.Category.FullEssSurjDescent
import Canon.Other.Proofs.Lemmas.FactorizationHomology.OpenSubsurface
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Values extended from an open subsurface

When every family of discs of a surface can be moved into an open subsurface, and every isotopy
between such families too, the values of a cocone on the subsurface which identify the isotopies
identified in the surface extend to the surface. The extended renumbering, splitting and forgetting
are computed after transporting into the subsurface.

## Main definitions

* `Canon.DiscCocone.RespectsInclusion`: the values identify isotopies identified in the surface.
* `Canon.DiscCocone.extendValue`: the extended values.
* `Canon.DiscCocone.extendComparison`: extended comparisons of values.
* `Canon.DiscCocone.compareAlong`: comparison of values along an isotopy into the subsurface.
-/

open CategoryTheory Limits MonoidalCategory
open scoped unitInterval

noncomputable section

namespace Canon

universe w v u vE uE uM

variable {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} {U : Set M} (hU : IsOpen U)

/-- Isotopy classes of discs in an open subsurface, as isotopy classes in the surface. -/
abbrev DiscEmbeddings.openFunctor (r : ℕ) : FundamentalGroupoid (DiscEmbeddings (o.restrict hU) r) ⥤
    FundamentalGroupoid (DiscEmbeddings o r) :=
  FundamentalGroupoid.map (DiscEmbeddings.includeOpen hU)

/-- Including isotopies commutes with configurations of smaller discs. -/
theorem DiscEmbeddings.openFunctor_map_precomp {s r : ℕ} (c : DiscConfiguration s r)
    {x y : FundamentalGroupoid (DiscEmbeddings (o.restrict hU) r)} (f : x ⟶ y) :
    (openFunctor (o := o) hU s).map ((FundamentalGroupoid.map c.precomp).map f) =
      (FundamentalGroupoid.map c.precomp).map ((openFunctor hU r).map f) := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective f
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

/-- Including isotopies and a configuration of smaller discs commute, as functors. -/
def DiscEmbeddings.openFunctorPrecompIso {s r : ℕ} (c : DiscConfiguration s r) :
    openFunctor (o := o) hU r ⋙ FundamentalGroupoid.map c.precomp ≅
      FundamentalGroupoid.map c.precomp ⋙ openFunctor hU s :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
    (Category.comp_id _).trans
      ((openFunctor_map_precomp hU c f).symm.trans (Category.id_comp _).symm)

namespace DiscCocone

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]

/-- The values of a cocone on an open subsurface identify isotopies identified in the surface. -/
def RespectsInclusion (τ : DiscCocone k A E (o.restrict hU)) : Prop :=
  ∀ (r : ℕ) {x y : FundamentalGroupoid (DiscEmbeddings (o.restrict hU) r)} (f g : x ⟶ y),
    (DiscEmbeddings.openFunctor hU r).map f = (DiscEmbeddings.openFunctor hU r).map g →
      (τ.value r).map f = (τ.value r).map g

variable {hU} [∀ r, (DiscEmbeddings.openFunctor (o := o) hU r).Full]
  [∀ r, (DiscEmbeddings.openFunctor (o := o) hU r).EssSurj]
  {τ : DiscCocone k A E (o.restrict hU)} (hτ : τ.RespectsInclusion hU)

/-- The values extended to the surface. -/
abbrev extendValue : DiscValue A E o :=
  fun r => (DiscEmbeddings.openFunctor hU r).descend (τ.value r) (hτ r)

/-- The extended values at discs of the subsurface are the values. -/
def extendIso (r : ℕ) : DiscEmbeddings.openFunctor hU r ⋙ extendValue hτ r ≅ τ.value r :=
  (DiscEmbeddings.openFunctor hU r).descendIso (τ.value r) (hτ r)

/-- A comparison of values along a configuration of smaller discs, extended to the surface. -/
def extendComparison {s r n : ℕ} (c : DiscConfiguration s r)
    (F : ((Fin s → A) ⥤ E) ⥤ ((Fin n → A) ⥤ E)) (F' : ((Fin r → A) ⥤ E) ⥤ ((Fin n → A) ⥤ E))
    (α : FundamentalGroupoid.map c.precomp ⋙ τ.value s ⋙ F ≅ τ.value r ⋙ F') :
    FundamentalGroupoid.map c.precomp ⋙ extendValue hτ s ⋙ F ≅ extendValue hτ r ⋙ F' :=
  (DiscEmbeddings.openFunctor hU r).descendNatIso
    (Functor.isoWhiskerRight (DiscEmbeddings.openFunctorPrecompIso hU c) (extendValue hτ s ⋙ F) ≪≫
      Functor.isoWhiskerLeft (FundamentalGroupoid.map c.precomp)
        (Functor.isoWhiskerRight (extendIso hτ s) F) ≪≫
      α ≪≫ (Functor.isoWhiskerRight (extendIso hτ r) F').symm)

theorem extendComparison_app_hom {s r n : ℕ} (c : DiscConfiguration s r)
    (F : ((Fin s → A) ⥤ E) ⥤ ((Fin n → A) ⥤ E)) (F' : ((Fin r → A) ⥤ E) ⥤ ((Fin n → A) ⥤ E))
    (α : FundamentalGroupoid.map c.precomp ⋙ τ.value s ⋙ F ≅ τ.value r ⋙ F')
    (x : FundamentalGroupoid (DiscEmbeddings (o.restrict hU) r)) :
    (extendComparison hτ c F F' α).hom.app ((DiscEmbeddings.openFunctor hU r).obj x) =
      F.map ((extendIso hτ s).hom.app ((FundamentalGroupoid.map c.precomp).obj x)) ≫
        α.hom.app x ≫ F'.map ((extendIso hτ r).inv.app x) := by
  refine ((DiscEmbeddings.openFunctor hU r).descendTrans_app_obj _ x).trans ?_
  refine (congrArg (· ≫ _) ((extendValue hτ s ⋙ F).map_id _)).trans (Category.id_comp _)

/-- Values at discs joined by an isotopy to discs of the subsurface, compared. -/
def compareAlong {r : ℕ} {x' : DiscEmbeddings (o.restrict hU) r} {x : DiscEmbeddings o r}
    (q : Path (DiscEmbeddings.includeOpen hU x') x) (X : Fin r → A) :
    τ.value.obj x' X ≅ (extendValue hτ).obj x X :=
  (((extendIso hτ r).app ⟨x'⟩).app X).symm ≪≫ (extendValue hτ).transport q X

variable {r : ℕ}

/-- Comparison is natural in the objects. -/
theorem compareAlong_mapIso {x' : DiscEmbeddings (o.restrict hU) r} {x : DiscEmbeddings o r}
    (q : Path (DiscEmbeddings.includeOpen hU x') x) {X X' : Fin r → A} (f : X ≅ X') :
    τ.value.mapIso x' f ≪≫ compareAlong hτ q X' =
      compareAlong hτ q X ≪≫ (extendValue hτ).mapIso x f := by
  have h1 := ((extendValue hτ r).map (X := ⟨DiscEmbeddings.includeOpen hU x'⟩) (Y := ⟨x⟩)
    (Path.Homotopic.Quotient.mk q)).naturality f.hom
  have h2 := ((extendIso hτ r).inv.app ⟨x'⟩).naturality f.hom
  exact (Iso.ext ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1.symm).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h2.symm).trans (Category.assoc _ _ _)))))).symm

variable {s n : ℕ} (c : DiscConfiguration s r)
  (F : ((Fin s → A) ⥤ E) ⥤ ((Fin n → A) ⥤ E)) (F' : ((Fin r → A) ⥤ E) ⥤ ((Fin n → A) ⥤ E))
  (α : FundamentalGroupoid.map c.precomp ⋙ τ.value s ⋙ F ≅ τ.value r ⋙ F')

/-- Extended comparisons agree with the given ones after moving into the subsurface. -/
theorem extendComparison_comm {x' : DiscEmbeddings (o.restrict hU) r} {x : DiscEmbeddings o r}
    (q : Path (DiscEmbeddings.includeOpen hU x') x) (X : Fin n → A) :
    (F.map ((extendIso hτ s).inv.app ⟨c.precomp x'⟩)).app X ≫
        ((extendValue hτ s ⋙ F).map ((FundamentalGroupoid.map c.precomp).map
          (X := ⟨DiscEmbeddings.includeOpen hU x'⟩) (Y := ⟨x⟩)
          (Path.Homotopic.Quotient.mk q))).app X ≫
        ((extendComparison hτ c F F' α).hom.app ⟨x⟩).app X =
      (α.hom.app ⟨x'⟩).app X ≫ (F'.map ((extendIso hτ r).inv.app ⟨x'⟩)).app X ≫
        ((extendValue hτ r ⋙ F').map (X := ⟨DiscEmbeddings.includeOpen hU x'⟩) (Y := ⟨x⟩)
          (Path.Homotopic.Quotient.mk q)).app X := by
  have h1 := (extendComparison hτ c F F' α).hom.naturality
    (X := ⟨DiscEmbeddings.includeOpen hU x'⟩) (Y := ⟨x⟩) (Path.Homotopic.Quotient.mk q)
  have h2 := extendComparison_app_hom hτ c F F' α ⟨x'⟩
  have h3 : F.map ((extendIso hτ s).inv.app ⟨c.precomp x'⟩) ≫
      F.map ((extendIso hτ s).hom.app ⟨c.precomp x'⟩) = 𝟙 _ :=
    (F.map_comp _ _).symm.trans
      ((congrArg F.map ((extendIso hτ s).inv_hom_id_app _)).trans (F.map_id _))
  exact congr_app ((congrArg (_ ≫ ·) (h1.trans ((congrArg (· ≫ _) h2).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3).trans (Category.id_comp _)))) X

end DiscCocone

end Canon

end
