import Canon.Lemmas.CategoryTheory.FiberedCategory.BaseChangeFunctor
import Canon.Lemmas.InfinityCat.NerveAssociated
import Canon.Lemmas.InfinityCat.Operators.Homotopy
import Canon.Lemmas.SatakeTheory.Unique.Final.Proofs.BaseChangeFunctors

/-!
# Base change of homotopy categories

The base change along a functor of the homotopy category of a family over the nerve of a category is
the homotopy category of the base change.  So maps from the base change to tuples give functors from
the base change of the homotopy category.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.baseChangeHo`: the functor to the homotopy category of the base change.
* `SatakeTheory.CoarseFunctor.comp_baseChangeHo`: functors to the base change.
* `SatakeTheory.CoarseFunctor.isUniversalArrow_baseChangeHo`: maps that keep coCartesian edges.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat InfinityCat.Operators
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {D S : Type u} [Category.{0} D] [Category.{0} S] {X : SSet.{u}} (κ : D ⥤ S)

/-- The arrows below an arrow, in two steps. -/
theorem indexFunctor_comp_nerveMap (f : X ⟶ nerve D) :
    indexFunctor (f ≫ nerveMap κ) = indexFunctor f ⋙ κ := by
  refine HomotopyCategory.functor_ext (fun _ => rfl) fun x y e => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (indexFunctor_map _ (Edge.ofTruncated e)).trans (Eq.trans ?_
    (congrArg κ.map (indexFunctor_map f (Edge.ofTruncated e))).symm)
  refine Arrow.mk_injective _ _ (ComposableArrows.arrowEquiv.symm.injective ?_)
  exact (mk₁_arrowBelow _ _).trans ((congrArg ((nerveMap κ).app _) (mk₁_arrowBelow f _).symm).trans
    (CategoryTheory.nerveMap_app_mk₁ κ _))

/-- The arrows below a constant map are identities. -/
theorem indexFunctor_const (d : D) :
    indexFunctor (SSet.const (nerveEquiv.symm d) : X ⟶ nerve D) = (Functor.const _).obj d := by
  refine HomotopyCategory.functor_ext (fun _ => rfl) fun x y e => ?_
  refine ((indexFunctor_map _ (Edge.ofTruncated e)).trans ?_).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine Arrow.mk_injective _ _ (ComposableArrows.arrowEquiv.symm.injective ?_)
  exact (mk₁_arrowBelow _ _).trans (const_app_one_eq_mk₁_id d _)

variable {p : X ⟶ nerve S} (hp : IsCoCartesianFibration p)
include hp

/-- The homotopy category of the base change is a pullback. -/
theorem isPullbackFunctor_baseChange :
    IsPullbackFunctor (mapHo (pullback.snd (nerveMap κ) p))
      (indexFunctor (pullback.fst (nerveMap κ) p)) κ (indexFunctor p) := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  have hκ := (IsPullback.of_hasPullback (nerveMap κ) p).flip
  have := (IsCoCartesianFibration.of_isPullback hκ hp).1
  have : Quasicategory (pullback (nerveMap κ) p) :=
    quasicategory_of_innerFibration (pullback.fst (nerveMap κ) p)
  exact isPullbackFunctor_mapHo hκ

/-- **The base change of the homotopy category** as the homotopy category of the base change. -/
def baseChangeHo : BaseChange κ (indexFunctor p) ⥤
    ((truncation 2).obj (pullback (nerveMap κ) p)).HomotopyCategory :=
  (isPullbackFunctor_baseChange κ hp).ofBaseChange

/-- Functors to the base change are those to the homotopy category with the same parts. -/
theorem comp_baseChangeHo {ℬ : Type*} [Category* ℬ] {F : ℬ ⥤ BaseChange κ (indexFunctor p)}
    {F' : ℬ ⥤ ((truncation 2).obj (pullback (nerveMap κ) p)).HomotopyCategory}
    (h₁ : F ⋙ BaseChange.toBase _ _ = F' ⋙ indexFunctor (pullback.fst _ _))
    (h₂ : F ⋙ BaseChange.toTotal _ _ = F' ⋙ mapHo (pullback.snd _ _)) :
    F ⋙ baseChangeHo κ hp = F' := by
  have h := isPullbackFunctor_baseChange κ hp
  refine h.functor_ext (fun a b e₁ e₂ => ?_) ?_ ?_
  · obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
    obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective b
    exact congrArg HomotopyCategory.mk (pullback_simplex_ext (nerveEquiv.injective e₁)
      (congrArg (fun x : ((truncation 2).obj X).HomotopyCategory => x.as.as) e₂))
  · rw [← h₁, ← h.ofBaseChange_comp_base]
    rfl
  · rw [← h₂, ← h.ofBaseChange_comp_total]
    rfl

/-- Its functor to the base. -/
theorem baseChangeHo_comp_index : baseChangeHo κ hp ⋙ indexFunctor (pullback.fst (nerveMap κ) p) =
    BaseChange.toBase _ _ :=
  (isPullbackFunctor_baseChange κ hp).ofBaseChange_comp_base

/-- Its functor to the family. -/
theorem baseChangeHo_comp_mapHo :
    baseChangeHo κ hp ⋙ mapHo (pullback.snd (nerveMap κ) p) = BaseChange.toTotal _ _ :=
  (isPullbackFunctor_baseChange κ hp).ofBaseChange_comp_total

/-- A cocartesian arrow is the class of a coCartesian edge, followed by an isomorphism. -/
theorem exists_homMk_comp {R T : S} {f : R ⟶ T} {a : X _⦋0⦌}
    {b : ((truncation 2).obj X).HomotopyCategory} {φ : HomotopyCategory.mk a ⟶ b}
    (hφ : (indexFunctor p).IsStronglyCocartesian f φ) :
    ∃ (c : X _⦋0⦌) (e : Edge a c) (i : HomotopyCategory.mk c ≅ b), IsCoCartesianEdge p e.edge ∧
      HomotopyCategory.homMk e.toTruncated ≫ i.hom = φ := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain rfl := IsHomLift.domain_eq (indexFunctor p) f φ
  obtain ⟨c, e, hpe, he⟩ := hp.exists_edge a f
  have := he.isStronglyCocartesian_homMk f hpe
  exact ⟨c, e, Functor.IsCocartesian.codomainUniqueUpToIso (indexFunctor p) f _ φ, he,
    Functor.IsCocartesian.fac (indexFunctor p) f _ φ⟩

/-- Maps that keep coCartesian edges send cocartesian arrows to universal arrows. -/
theorem isUniversalArrow_mapHo {C : SymmetricMonoidalInfinityCategory.{u}} {g : X ⟶ C.total}
    (hg : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge C.proj (g.app _ e)) {R T : S} {f : R ⟶ T}
    {a b : ((truncation 2).obj X).HomotopyCategory} {φ : a ⟶ b}
    (hφ : (indexFunctor p).IsStronglyCocartesian f φ) :
    IsUniversalArrow (homotopyIndex C.proj) ((mapHo g).map φ) := by
  obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
  obtain ⟨c, e, i, he, rfl⟩ := exists_homMk_comp hp hφ
  have hi : IsIso ((mapHo g).map i.hom) := ((mapHo g).mapIso i).isIso_hom
  rw [(mapHo g).map_comp]
  exact (isUniversalArrow_edgeClass C (e := e.map g) (hg _ he)).comp
    (@isUniversalArrow_of_isIso _ _ (homotopyIndex C.proj) _ _ _ hi)

variable {κ} in
/-- **Maps out of the base change** that keep coCartesian edges send cocartesian arrows to universal
arrows. -/
theorem isUniversalArrow_baseChangeHo {C : SymmetricMonoidalInfinityCategory.{u}}
    {g : pullback (nerveMap κ) p ⟶ C.total}
    (hg : ∀ e, IsCoCartesianEdge (pullback.fst (nerveMap κ) p) e →
      IsCoCartesianEdge C.proj (g.app _ e)) {x y : BaseChange κ (indexFunctor p)} {f : x ⟶ y}
    (hf : (indexFunctor p).IsStronglyCocartesian (κ.map f.base) f.total) :
    IsUniversalArrow (homotopyIndex C.proj) ((baseChangeHo κ hp ⋙ mapHo g).map f) :=
  isUniversalArrow_mapHo
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback (nerveMap κ) p).flip hp) hg
    ((isPullbackFunctor_baseChange κ hp).isStronglyCocartesian_ofBaseChange hf)

end SatakeTheory.CoarseFunctor

end
