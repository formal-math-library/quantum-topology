import Canon.InfinityCat.RestrictedFamily
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.SatakeTheory.Existence.Scalars.ScaledFamily

/-!
# Multiples of maps to a family of modules on correspondences

Scalars at the positions of the ends of arrows of operators multiply the sections over chains of
operators: at a part of a chain the scalars are those of its leaves.  So they multiply maps to the
family of modules on the correspondences of any spaces over the operations.

## Main definitions and results

* `SatakeTheory.leafScalars`: the scalars at the leaves of the parts of a chain.
* `SatakeTheory.scaledSimplex x G hG`: multiples of a simplex of the family on correspondences.
-/

universe u

open CategoryTheory Opposite Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry SSet
open DerivedGeometry.Koszul (fibre mem_fibre)

noncomputable section

namespace SatakeTheory

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {n m : ℕ}
  {σ : ComposableArrows O n}

/-- Products over the fibres of the map of leaves are products over the fibres of the map of
positions. -/
theorem pushScalars_leavesMap {K : Type*} [CommMonoid K] {x y : SubOperation π σ} (f : x ⟶ y)
    (c : Fin (π.obj (σ.obj x.level)).card → K) (b : Fin y.leaves.card) :
    pushScalars (SubOperation.leavesMap f) (fun a => c (x.leaves.orderEmbOfFin rfl a)) b =
      pushScalars (positionMap π (σ.map (homOfLE f.level_le))) c
        (y.leaves.orderEmbOfFin rfl b) := by
  refine Finset.prod_nbij (x.leaves.orderEmbOfFin rfl) (fun a ha => ?_)
    (x.leaves.orderEmbOfFin rfl).injective.injOn (fun a ha => ?_) fun _ _ => rfl
  · exact mem_fibre.2 ((SubOperation.leavesMap_eq_some f a b).1 (mem_fibre.1 ha))
  · have ha' := mem_fibre.1 (Finset.mem_coe.1 ha)
    have h := SubOperation.mem_leaves_of_map f ha' (y.leaves.orderEmbOfFin_mem rfl b)
    have e : x.leaves.orderEmbOfFin rfl ((x.leaves.orderIsoOfFin rfl).symm ⟨a, h⟩) = a :=
      congrArg Subtype.val ((x.leaves.orderIsoOfFin rfl).apply_symm_apply ⟨a, h⟩)
    exact ⟨_, mem_fibre.2 ((SubOperation.leavesMap_eq_some f _ b).2 (e.symm ▸ ha')), e⟩

variable {k : Type u} [CommRing k]

/-- The scalars at the leaves of the parts of a chain of operators. -/
def leafScalars (G : ComposableArrows (ScaledSet.{u + 1} k) n)
    (hG : G ⋙ ScaledSet.forget k = σ ⋙ π) : SubOperation π σ ⥤ ScaledSet.{u + 1} k where
  obj x := ⟨FinPtd.of x.leaves.card⟩
  map {x y} f := ⟨SubOperation.leavesMap f, fun b =>
    extendScalars (G.map (homOfLE f.level_le)).scalar (y.leaves.orderEmbOfFin rfl b)⟩
  map_id x := ScaledSet.Hom.ext ((SubOperation.toFinPtd σ).map_id x) (funext fun b => by
    refine (congrArg (fun f : ScaledSet.Hom _ _ => extendScalars f.scalar _)
      (G.map_id x.level)).trans ?_
    exact extendScalars_one _)
  map_comp {x y z} f g := ScaledSet.Hom.ext ((SubOperation.toFinPtd σ).map_comp f g)
    (funext fun b => by
      have e : G.map (homOfLE (f ≫ g).level_le) =
          G.map (homOfLE f.level_le) ≫ G.map (homOfLE g.level_le) := by
        rw [← G.map_comp]
        rfl
      have hg : positions (positionMap π (σ.map (homOfLE g.level_le))) =
          positions (G.map (homOfLE g.level_le)).map := by
        have := congrArg (fun F : ComposableArrows FinPtd.{u + 1} n =>
          positions (F.map (homOfLE g.level_le))) hG
        exact this.symm
      refine (congrArg (fun f : ScaledSet.Hom _ _ => extendScalars f.scalar _) e).trans ?_
      refine (extendScalars_mul _ _ _).trans (congrArg (· * _) ?_)
      refine Eq.trans ?_ (pushScalars_leavesMap g (fun a => extendScalars _ a) b).symm
      exact (congrFun (pushScalars_extendScalars hg _) _).symm)

section Leaves

variable {G : ComposableArrows (ScaledSet.{u + 1} k) n} (hG : G ⋙ ScaledSet.forget k = σ ⋙ π)

/-- The scalars are one where the level stays. -/
theorem leafScalars_map_scalar {x y : SubOperation π σ} (f : x ⟶ y) (h : x.level = y.level) :
    ((leafScalars G hG).map f).scalar = 1 := by
  obtain ⟨i, l, j, hil, hlj, r⟩ := x
  obtain ⟨i', l', j', hil', hlj', r'⟩ := y
  obtain rfl : l = l' := h
  funext b
  refine (congrArg (fun f : ScaledSet.Hom _ _ => extendScalars f.scalar _) (G.map_id l)).trans ?_
  exact extendScalars_one _

/-- The scalars at leaves, on chains of parts. -/
def leafScalarsMap : nerve (SubOperation π σ) ⟶ (nerve (ScaledSet.{u + 1} k) : SSet.{u + 1}) where
  app _ := ↾fun x => x ⋙ leafScalars G hG
  naturality _ _ _ := rfl

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  {t : partPoints ω σ ⟶ moduleFamily k}

/-- The scalars at leaves belong to the positions of a section. -/
theorem leafScalarsMap_toNFin (ht : t ≫ moduleFamilyProj k = partPoints.base ω β σ) :
    (pullback.fst _ _ ≫ leafScalarsMap hG) ≫ ScaledSet.toNFin k = t ≫ moduleFamilyToNFin k := by
  have h := congrArg (· ≫ snd _ _) ht
  rw [moduleFamilyProj, partPoints.base] at h
  simp only [Category.assoc, lift_snd] at h
  exact h.symm

/-- **Multiples of a section** over a chain of operators. -/
def scaledSection (ht : t ≫ moduleFamilyProj k = partPoints.base ω β σ) :
    partPoints ω σ ⟶ moduleFamily k :=
  scaledMap t (pullback.fst _ _ ≫ leafScalarsMap hG) (leafScalarsMap_toNFin hG ht)

/-- Where all scalars are one, a section is kept. -/
theorem scaledSection_of_forall (ht : t ≫ moduleFamilyProj k = partPoints.base ω β σ)
    (h : ∀ {i j : Fin (n + 1)} (hij : i ≤ j), (G.map (homOfLE hij)).scalar = 1) :
    scaledSection hG ht = t := by
  refine NatTrans.ext (funext fun e => ConcreteCategory.hom_ext _ _ fun a => ?_)
  refine scaledMap_app_of_forall t _ (leafScalarsMap_toNFin hG ht) a
    fun {i j} hij => funext fun b => ?_
  refine (congrArg (fun c => extendScalars c _) (h _)).trans ?_
  exact extendScalars_one _

/-- They are sections. -/
theorem isCorrespondenceSection_scaledSection
    (ht : IsCorrespondenceSection ω β (moduleFamilyProj k) σ t) :
    IsCorrespondenceSection ω β (moduleFamilyProj k) σ (scaledSection hG ht.1) := by
  refine ⟨(scaledMap_proj _ _ _).trans ht.1, fun e he => ?_⟩
  rw [scaledSection, scaledMap_app_of_forall]
  · exact ht.2 e he
  · intro i j hij
    let e' : ComposableArrows (SubOperation π σ) 1 :=
      (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e
    have he' : ∀ i j : Fin 2, (e'.obj i).level = (e'.obj j).level := by
      have : (e'.obj 0).level = (e'.obj 1).level := he
      intro i j
      fin_cases i <;> fin_cases j
      exacts [rfl, this, this.symm, rfl]
    exact leafScalars_map_scalar hG (e'.map (homOfLE (show i.down ≤ j.down from hij))) (he' _ _)

end Leaves

/-- Multiples of a section restrict along maps of chains. -/
theorem restrict_scaledSection {G : ComposableArrows (ScaledSet.{u + 1} k) n}
    (hG : G ⋙ ScaledSet.forget k = σ ⋙ π) {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
    {β : W ⟶ DGAlgebra k} {t : partPoints ω σ ⟶ moduleFamily k}
    (ht : t ≫ moduleFamilyProj k = partPoints.base ω β σ) (τ : Fin (m + 1) →o Fin (n + 1))
    (hG' : G.whiskerLeft τ.monotone.functor ⋙ ScaledSet.forget k =
      σ.whiskerLeft τ.monotone.functor ⋙ π)
    (ht' : (partPoints.restrict ω σ τ ≫ t) ≫ moduleFamilyProj k =
      partPoints.base ω β (σ.whiskerLeft τ.monotone.functor)) :
    scaledSection hG' ht' = partPoints.restrict ω σ τ ≫ scaledSection hG ht := by
  have e : pullback.fst _ ω ≫ leafScalarsMap hG' =
      partPoints.restrict ω σ τ ≫ pullback.fst _ ω ≫ leafScalarsMap hG := by
    rw [← Category.assoc, partPoints.restrict, pullback.lift_fst, Category.assoc]
    rfl
  have key : ∀ (g : partPoints ω (σ.whiskerLeft τ.monotone.functor) ⟶
      (nerve (ScaledSet.{u + 1} k) : SSet.{u + 1}))
      (h : g ≫ ScaledSet.toNFin k = (partPoints.restrict ω σ τ ≫ t) ≫ moduleFamilyToNFin k),
      g = partPoints.restrict ω σ τ ≫ pullback.fst _ ω ≫ leafScalarsMap hG →
        scaledMap (partPoints.restrict ω σ τ ≫ t) g h =
          partPoints.restrict ω σ τ ≫ scaledSection hG ht := by
    rintro g h rfl
    rfl
  exact key _ _ e

section Family

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}

/-- Multiples of a simplex of the family on correspondences. -/
def scaledSimplex {d : SimplexCategoryᵒᵖ} (x : CorrespondenceSimplex ω β (moduleFamilyProj k) d)
    (G : ComposableArrows (ScaledSet.{u + 1} k) d.unop.len)
    (hG : G ⋙ ScaledSet.forget k = x.1 ⋙ π) :
    CorrespondenceSimplex ω β (moduleFamilyProj k) d :=
  ⟨x.1, scaledSection hG x.2.2.1, isCorrespondenceSection_scaledSection hG x.2.2⟩

/-- Multiples of a simplex restrict along maps of simplices. -/
theorem map_scaledSimplex {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (x : CorrespondenceSimplex ω β (moduleFamilyProj k) d)
    (G : ComposableArrows (ScaledSet.{u + 1} k) d.unop.len)
    (hG : G ⋙ ScaledSet.forget k = x.1 ⋙ π) :
    (correspondenceFamily ω β (moduleFamilyProj k)).map θ (scaledSimplex x G hG) =
      scaledSimplex ((correspondenceFamily ω β (moduleFamilyProj k)).map θ x)
        ((nerve (ScaledSet.{u + 1} k)).map θ G)
        (congrArg (fun F => (nerve FinPtd.{u + 1}).map θ F) hG) := by
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  exact (restrict_scaledSection _ x.2.2.1 θ.unop.toOrderHom _
    (x.2.2.restrict _ _ _ θ.unop.toOrderHom).1).symm

/-- Where all scalars are one, a simplex is kept. -/
theorem scaledSimplex_of_forall {d : SimplexCategoryᵒᵖ}
    (x : CorrespondenceSimplex ω β (moduleFamilyProj k) d)
    (G : ComposableArrows (ScaledSet.{u + 1} k) d.unop.len)
    (hG : G ⋙ ScaledSet.forget k = x.1 ⋙ π)
    (h : ∀ {i j : Fin (d.unop.len + 1)} (hij : i ≤ j), (G.map (homOfLE hij)).scalar = 1) :
    scaledSimplex x G hG = x := by
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  exact scaledSection_of_forall hG x.2.2.1 h

end Family

end SatakeTheory

end
