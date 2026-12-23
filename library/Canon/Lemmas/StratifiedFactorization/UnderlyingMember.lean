/-
The underlying ∞-category of the families of objects over singular manifolds.
-/
import Canon.Lemmas.StratifiedFactorization.MemberFibre

/-!
# The objects of the underlying ∞-category are the one-member families

For a map `f : E ⟶ Snglr` the families of objects of `E` over `⟨1⟩` are the objects of `E`: the
member gives a bijection, whose inverse sends a manifold to the family with this one member.

## Main definitions and results

* `Topology.SnglrFam.singleApp`: a simplex of singular manifolds as one of one-member families.
* `BManifold.theMember f`: the member, from the fibre over `⟨1⟩` to `E`, injective
  (`BManifold.theMember_injective`) and surjective (`BManifold.exists_theMember_eq`).
* `BManifold.theMember_comp`: it lies over the member of the family of singular manifolds.
-/

open CategoryTheory Opposite Simplicial SSet Topology InfinityCat Topology.SnglrFam

noncomputable section

namespace Topology.SnglrFam

/-- A simplex of embeddings as one of morphisms of one-member families. -/
def singleSimplex {M N : SnglrInfty} {n : SimplexCategoryᵒᵖ}
    (e : (embeddingSpace M.space N.space).obj n) : HomSimplex (single M) (single N) n :=
  ⟨⟨fun _ => some (0 : Fin 1), fun _ _ _ => e⟩,
    fun i i' _ _ _ hne _ => absurd (Subsingleton.elim (α := Fin 1) i i') hne⟩

theorem singleSimplex_eq {M N : SnglrInfty} {n : SimplexCategoryᵒᵖ}
    (w : HomSimplex (single M) (single N) n) (h : ∀ j, w.index j = some j) :
    singleSimplex (w.map (0 : Fin 1) (0 : Fin 1) (h (0 : Fin 1))) = w :=
  HomSimplex.ext'
    (funext fun j => ((h j).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))).symm)
    fun i j _ _ => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl

/-- Singular manifolds among their finite families, as one-member families. -/
def singleMap (M N : SnglrInfty) :
    embeddingSpace M.space N.space ⟶ SnglrFam.homSpace (single M) (single N) where
  app _ := TypeCat.ofHom singleSimplex
  naturality _ _ _ := rfl

/-- One-member families, as a simplicial functor of the member. -/
def singleFunctor : EnrichedFunctor SSet.{0} SnglrInfty SnglrFam where
  obj := single
  map := singleMap
  map_id M := by
    ext n x : 4
    exact singleSimplex_eq (idSimplex (single M) n) fun j => rfl
  map_comp M N L := by
    ext n x : 4
    refine Eq.trans ?_ (singleSimplex_eq (compSimplex (singleSimplex x.1) (singleSimplex x.2))
      fun j => congrArg some (Subsingleton.elim (α := Fin 1) _ _))
    refine congrArg singleSimplex ?_
    exact (compMap_eq (singleSimplex x.1) (singleSimplex x.2) (i := (0 : Fin 1))
      (j := (0 : Fin 1)) (l := (0 : Fin 1)) rfl rfl rfl).symm

variable {d : SimplexCategoryᵒᵖ}

/-- A simplex of singular manifolds as one of one-member families. -/
def singleApp (τ : snglrNerve.obj d) : snglrTensorNerve.obj d :=
  τ.comp SSet singleFunctor

theorem isOverPt_singleApp (τ : snglrNerve.obj d) : IsOverPt 1 (singleApp τ) :=
  ⟨fun _ => rfl, fun _ _ _ _ _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩

/-- The member of the one-member families of a simplex is that simplex. -/
theorem member_markAt_singleApp (τ : snglrNerve.obj d) (hτ : IsOverPt 1 (singleApp τ)) :
    snglrMarkedNerve.member.app d (markAt hτ 0) = τ := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun a b => ?_
  refine (Category.comp_id _).trans ?_
  ext e v
  rfl

/-- A simplex over `⟨1⟩` is the simplex of one-member families of its member. -/
theorem singleApp_member_markAt (σ : snglrTensorNerve.obj d) (hσ : IsOverPt 1 σ) :
    singleApp (snglrMarkedNerve.member.app d (markAt hσ 0)) = σ := by
  obtain ⟨M, D, hD, rfl⟩ := exists_diagram_single_of_isOverPt _ hσ
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun a b e v => ?_
  refine congrArg (fun w => (⟨single (M a.as), single (M b.as), w⟩ :
    Σ X Y : SnglrFam, (SimplicialCategory.sHom X Y).obj e)) ?_
  exact singleSimplex_eq (D.app a.as b.as e v) fun j => hD _ _ _ _ j

end Topology.SnglrFam

namespace BManifold

variable {E : SSet.{1}} (f : E ⟶ snglrNerve)

/-- The one member of a simplex over `⟨1⟩`. -/
def theMember : (fibre (familyProj f) (NFin.pt 1) : SSet.{1}) ⟶ E where
  app d := TypeCat.ofHom fun x => x.1.lift (𝟙 d) (markAt (isOverPt_base f x.2) 0)
    ((forget_markAt _ _).trans x.1.map_id_base.symm)
  naturality d l η := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    have h₀ : snglrMarkedNerve.forget.app l (snglrMarkedNerve.map η
        (markAt (isOverPt_base f x.2) 0)) = snglrTensorNerve.map (𝟙 d ≫ η) x.1.base := by
      rw [Category.id_comp, NatTrans.naturality_apply snglrMarkedNerve.forget η, forget_markAt]
    refine Eq.trans ?_ (x.1.natural (𝟙 d) η (markAt (isOverPt_base f x.2) 0)
      ((forget_markAt _ _).trans x.1.map_id_base.symm) h₀)
    refine (x.1.lift_congr (θ := η ≫ 𝟙 l) (θ' := 𝟙 d ≫ η) (by simp) _ _ ?_).trans
      (lift_eq_of_eq rfl (map_markAt η (isOverPt_base f x.2) _ 0).symm _ h₀)
    rw [Category.id_comp]
    exact forget_markAt (isOverPt_map (isOverPt_base f x.2) η) (0 : Fin 1)

/-- The member lies over the member of the family of singular manifolds. -/
theorem theMember_comp {d : SimplexCategoryᵒᵖ}
    (x : (fibre (familyProj f) (NFin.pt 1) : SSet.{1}).obj d) :
    f.app d ((theMember f).app d x) =
      snglrMarkedNerve.member.app d (markAt (isOverPt_base f x.2) 0) :=
  x.1.over (𝟙 d) _ _

/-- A simplex over `⟨1⟩` is determined by its member. -/
theorem theMember_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((theMember f).app d) := fun x y h => by
  have hb : x.1.base = y.1.base := by
    refine (singleApp_member_markAt _ (isOverPt_base f x.2)).symm.trans
      ((congrArg singleApp ?_).trans (singleApp_member_markAt _ (isOverPt_base f y.2)))
    rw [← theMember_comp, ← theMember_comp, h]
  refine Subtype.ext (Members.ext' hb fun k θ a ha ha' => ?_)
  have key : ∀ (z : (fibre (familyProj f) (NFin.pt 1) : SSet.{1}).obj d)
      (hz : snglrMarkedNerve.forget.app k a = snglrTensorNerve.map θ z.1.base),
      z.1.lift θ a hz = E.map θ ((theMember f).app d z) := fun z hz => by
    obtain ⟨i, hi, -⟩ := existsUnique_markAt (isOverPt_map (isOverPt_base f z.2) θ) a hz
    obtain rfl : i = 0 := Subsingleton.elim _ _
    subst hi
    have h₁ : snglrMarkedNerve.forget.app k (snglrMarkedNerve.map θ
        (markAt (isOverPt_base f z.2) 0)) = snglrTensorNerve.map (𝟙 d ≫ θ) z.1.base := by
      rw [Category.id_comp, NatTrans.naturality_apply snglrMarkedNerve.forget θ, forget_markAt]
    refine Eq.trans ?_ (z.1.natural (𝟙 d) θ (markAt (isOverPt_base f z.2) 0)
      ((forget_markAt _ _).trans z.1.map_id_base.symm) h₁)
    exact (z.1.lift_congr (Category.id_comp θ).symm _ _ (by rw [Category.id_comp]; exact hz)).trans
      (lift_eq_of_eq rfl (map_markAt θ (isOverPt_base f z.2) _ 0).symm _ h₁)
  rw [key x ha, key y ha', h]

/-- A simplex is the member of one over `⟨1⟩`. -/
theorem exists_theMember_eq {d : SimplexCategoryᵒᵖ} (e : E.obj d) :
    ∃ z, (theMember f).app d z = e := by
  have hσ : IsOverPt 1 (singleApp (f.app d e)) := isOverPt_singleApp _
  let x : Members snglrMarkedNerve.forget snglrMarkedNerve.member f d :=
    ⟨singleApp (f.app d e), fun k θ _ _ => E.map θ e,
      fun _ _ θ η _ _ _ => Functor.map_comp_apply E θ η e,
      fun k θ a ha => by
        obtain ⟨i, hi, -⟩ := existsUnique_markAt (isOverPt_map hσ θ) a ha
        obtain rfl : i = 0 := Subsingleton.elim _ _
        subst hi
        show f.app k (E.map θ e) = _
        rw [NatTrans.naturality_apply, ← map_markAt θ hσ _ 0, NatTrans.naturality_apply,
          member_markAt_singleApp]⟩
  exact ⟨⟨x, mem_of_isOverPt hσ⟩, Functor.map_id_apply E _ e⟩

end BManifold

end
