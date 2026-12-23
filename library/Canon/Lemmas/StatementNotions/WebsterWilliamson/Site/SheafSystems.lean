import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SystemMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Systems
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SystemEquivalence

/-!
# Weil sheaves on any site with the same sheaves

Over a finite field, a Weil sheaf on a quotient stack is a projective system of lisse-étale sheaves
over the algebraic closure, with an isomorphism with its inverse image under the Frobenius map. Here
the lisse-étale sheaves may be those on any site to which the smooth maps from affine schemes that
lift to the space belong, provided that the sheaves are the same.

## Main definitions

* `WebsterWilliamson.SheafSystem J c R`: the projective systems of sheaves on a site, each with an
  isomorphism with its inverse image under a functor `c`.

## Main results

* `WebsterWilliamson.exists_equivalence_sheafSystem`: the sheaves on the charts are such systems.
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson

section Systems

variable {C D : Type*} [Category* C] [Category* D] (J : GrothendieckTopology C)
  (K : GrothendieckTopology D) (c : C ⥤ C) [c.IsContinuous J J] (R : Type) [CommRing R]

/-- The projective systems of sheaves of `R`-modules on a site, each with an isomorphism with its
inverse image under a functor `c` from the site to itself. -/
abbrev SheafSystem : Type _ :=
  ObjectProperty.FullSubcategory fun V : Endofunctor.Algebra ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
    (c.sheafPushforwardContinuous (ModuleCat.{0} R) J J)) ↦ IsIso V.str

variable {c} {d : D ⥤ D} [d.IsContinuous K K] {u : C ⥤ D} [u.IsContinuous J K] (i : u ⋙ d ≅ c ⋙ u)

/-- The inverse image of projective systems under a functor of sites that commutes with the functors
from the sites to themselves. -/
def SheafSystem.restrict : SheafSystem K d R ⥤ SheafSystem J c R :=
  Weil.mapSystem (u.sheafPushforwardContinuous _ J K) (FurtherNotions.WebsterWilliamson.siteConj i)

theorem SheafSystem.isEquivalence_restrict
    [(u.sheafPushforwardContinuous (ModuleCat.{0} R) J K).IsEquivalence] :
    (restrict J K R i).IsEquivalence :=
  inferInstanceAs (Weil.mapSystem _ _).IsEquivalence

end Systems

open QuotientStack LisseEtale

/-- **Weil sheaves are projective systems of lisse-étale sheaves with a Frobenius isomorphism.**
Let `u` take the smooth maps to a quotient stack from affine schemes over `F` to a site `C` with the
same sheaves, where `c` is the conjugation by the inverse of the Frobenius automorphism of `F`. The
Weil sheaves `M` on the stack are equivalent to the projective systems `V` of sheaves on `C`, each
with an isomorphism with its inverse image under `c`. The sections of the `m`-th sheaf of `V` on a
scheme are the sections of `M` on the chart of level `m`. The restriction, the transition maps and
the Frobenius isomorphism of `V` are the maps that `M` has for the maps of charts. -/
theorem exists_equivalence_sheafSystem {k : Type} [Field k] [Fintype k] (S : QuotientStack k)
    (F : Type) [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] (R : Type) [CommRing R]
    {C : Type*} [Category* C] (J : GrothendieckTopology C) {c : C ⥤ C} [c.IsContinuous J J]
    {u : LisseEtale S F ⥤ C} [u.IsContinuous (lisseEtaleTopology S F) J]
    [(u.sheafPushforwardContinuous (ModuleCat.{0} R) (lisseEtaleTopology S F) J).IsEquivalence]
    (i : u ⋙ c ≅ conj (Chart.frobenius k F).symm ⋙ u) :
    ∃ e : Charts.WeilSheaf S F R ≌ SheafSystem J c R, ∀ M : Charts.WeilSheaf S F R,
      let V := (e.functor.obj M).obj
      ∃ j : ∀ (m : ℕ) (p : LisseEtale S F),
          (V.a.obj (op m)).obj.obj (op (u.obj p)) ≅ M.obj.obj (op (p.toChart m)),
        (∀ {m : ℕ} {p q : LisseEtale S F} (f : p ⟶ q),
          (V.a.obj (op m)).obj.map (u.map f).op ≫ (j m p).hom =
            (j m q).hom ≫ M.obj.map (chartMap f le_rfl).op) ∧
        (∀ {m n : ℕ} (h : m ≤ n) (p : LisseEtale S F),
          (V.a.map (homOfLE h).op).hom.app (op (u.obj p)) ≫ (j m p).hom =
            (j n p).hom ≫ M.obj.map (chartMap (𝟙 p) h).op) ∧
        ∀ (m : ℕ) (p : LisseEtale S F), (V.a.obj (op m)).obj.map (i.hom.app p).op ≫
          (V.str.app (op m)).hom.app (op (u.obj p)) ≫ (j m p).hom =
            (j m _).hom ≫ M.obj.map (p.chartConj m).op := by
  let r : SheafSystem J c R ⥤ WeilSystem S F R :=
    SheafSystem.restrict (lisseEtaleTopology S F) J R i
  have : r.IsEquivalence := SheafSystem.isEquivalence_restrict _ J R i
  refine ⟨(toSystem S F R).asEquivalence.trans r.asEquivalence.symm, ?_⟩
  intro M V
  let ι : r.obj ⟨V, _⟩ ≅ (toSystem S F R).obj M := r.asEquivalence.counitIso.app _
  refine ⟨fun m p ↦ (ObjectProperty.ι _ ⋙ Endofunctor.Algebra.forget _ ⋙
    (evaluation _ _).obj (op m) ⋙ sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op p)).mapIso ι,
    fun f ↦ (ι.hom.hom.f.app _).hom.naturality f.op,
    fun h p ↦ congr(($(ι.hom.hom.f.naturality (homOfLE h).op)).hom.app (op p)), fun m p ↦ ?_⟩
  exact (Category.assoc _ _ _).symm.trans congr((($(ι.hom.hom.h)).app (op m)).hom.app (op p)).symm

end WebsterWilliamson
