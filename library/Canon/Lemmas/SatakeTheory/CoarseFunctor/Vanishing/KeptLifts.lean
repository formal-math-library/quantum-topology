import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.SheafEvaluation

/-!
# Maps over a functor of the bases, on homotopy categories

Let a map of families over two categories lie over a functor of these.  If it keeps coCartesian
edges, the functor of homotopy categories keeps strongly cocartesian arrows.

## Main results

* `SatakeTheory.mapHo_comp_indexFunctor_eq`: it lies over the functor of the bases.
* `SatakeTheory.keepsLifts_mapHo`: it keeps strongly cocartesian arrows.
-/

universe w

open CategoryTheory Simplicial SSet InfinityCat
open InfinityCat.SegalFibration (mapHo mapHo_comp_indexFunctor)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

variable {E R : SSet.{w}} {O O' : Type w} [Category.{0} O] [Category.{0} O'] {p : E ⟶ nerve O}
  {p' : R ⟶ nerve O'} {g : E ⟶ R} {Φ : O ⥤ O'}

/-- A map over a functor of the bases, on homotopy categories. -/
theorem mapHo_comp_indexFunctor_eq (h : g ≫ p' = p ≫ nerveMap Φ) :
    mapHo g ⋙ indexFunctor p' = indexFunctor p ⋙ Φ := by
  rw [mapHo_comp_indexFunctor, h]
  refine HomotopyCategory.functor_ext (fun _ => rfl) fun x y e => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (indexFunctor_map _ (Edge.ofTruncated e)).trans (Eq.trans ?_
    (congrArg Φ.map (indexFunctor_map p (Edge.ofTruncated e))).symm)
  refine Eq.trans ?_ ((Φ.map_comp _ _).trans (congr (congrArg (· ≫ ·) (eqToHom_map Φ _))
    ((Φ.map_comp _ _).trans (congrArg (_ ≫ ·) (eqToHom_map Φ _))))).symm
  rfl

/-- **Maps that keep coCartesian edges** over a functor of the bases, on homotopy categories. -/
theorem keepsLifts_mapHo [Quasicategory E] [Quasicategory R] (hp : IsCoCartesianFibration p)
    (h : g ≫ p' = p ≫ nerveMap Φ)
    (hg : ∀ {e : E _⦋1⦌}, IsCoCartesianEdge p e → IsCoCartesianEdge p' (g.app _ e)) :
    KeepsLifts (indexFunctor p) (indexFunctor p') Φ (mapHo g) := by
  have key {S T : O} {f : S ⟶ T} {a b} {φ : a ⟶ b} (hφ : (indexFunctor p).IsHomLift f φ) :
      (indexFunctor p').IsHomLift (Φ.map f) ((mapHo g).map φ) := by
    have : (mapHo g ⋙ indexFunctor p').IsHomLift (Φ.map f) φ := by
      rw [mapHo_comp_indexFunctor_eq h]
      subst_hom_lift (indexFunctor p) f φ
      exact IsHomLift.map (indexFunctor p ⋙ Φ) φ
    exact isHomLift_map_of_comp _ _ _ _
  refine ⟨key, fun {S T f a b φ} hφ => ?_⟩
  obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
  obtain rfl := IsHomLift.domain_eq (indexFunctor p) f φ
  obtain ⟨y, e, he, hec⟩ := hp.exists_edge a f
  have h₁ := hec.isStronglyCocartesian_homMk f he
  have h₂ := (hg hec).isStronglyCocartesian_homMk (e := e.map g) (Φ.map f)
    ((congrArg (fun i : E ⟶ nerve O' => i.app _ e.edge) h).trans
      ((congrArg ((nerveMap Φ).app _) he).trans (InfinityCat.nerveMap_app_mk₁ Φ f)))
  -- two strongly cocartesian arrows differ by an isomorphism
  let i := Functor.IsCocartesian.codomainUniqueUpToIso (indexFunctor p) f
    (HomotopyCategory.homMk e.toTruncated) φ
  have hi : (indexFunctor p).IsHomLift (𝟙 T) i.hom :=
    Functor.IsCocartesian.map_isHomLift _ f _ φ
  have hi' := key hi
  rw [show φ = HomotopyCategory.homMk e.toTruncated ≫ i.hom from
    (Functor.IsCocartesian.fac _ f _ φ).symm, (mapHo g).map_comp, ← Category.comp_id (Φ.map f),
    ← Φ.map_id]
  exact @Functor.IsStronglyCocartesian.comp _ _ _ _ (indexFunctor p') _ _ _ _ _ _ _ _ _ _ h₂
    inferInstance

end SatakeTheory
