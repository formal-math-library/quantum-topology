import Canon.Lemmas.InfinityCat.AtomicFactors
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointPushes

/-!
# Morphisms to atomic points

Let a functor give points of an arrow and keep small colimits.  Every morphism from one of its
values to an atomic point factors through its value at a generator.

## Main results

* `Supplements.IsPointFamily.exists_generator`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat
open Supplements.FamilyBicat
open SSet (Edge hoObj opFunctor opObjEquiv ι₀ ι₁)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace Supplements

/-- A factorisation, up to an isomorphism of its end. -/
theorem comp_comp_inv_eq {C : Type*} [Category* C] {a b c d : C} {f : a ⟶ b} {i : b ⟶ c}
    {w : a ⟶ d} {o : d ≅ c} {t : a ⟶ c} (h : f ≫ i = t) (h' : w ≫ o.hom = t) :
    f ≫ i ≫ o.inv = w := by
  rw [reassoc_of% h, ← h', Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The end of such a factorisation. -/
theorem comp_hom_of_eq {C : Type*} [Category* C] {b c d : C} {i : b ⟶ c} {v : b ⟶ d} {o : d ≅ c}
    (h : v = i ≫ o.inv) : v ≫ o.hom = i := by
  rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {Ψ Φ : SimplicialObject SSet.{u}}

/-- Morphisms of arrows with one edge and equal ends. -/
theorem FamilyBicat.cell_comp_eqToIso_eq {hΦ : IsSegalFamily Φ} {a b : Φ _⦋0⦌ _⦋0⦌}
    {x y M N : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌} (hx : x = M) (hy : y = N) (e : Edge x y)
    (g : Edge M N) (h : e.edge = g.edge) :
    cell hΦ e ≫ (eqToIso (congrArg (arrow hΦ) hy)).hom =
      (eqToIso (congrArg (arrow hΦ) hx)).hom ≫ cell hΦ g := by
  subst hx hy
  obtain rfl := Edge.ext h
  exact (Category.comp_id _).trans (Category.id_comp _).symm

namespace IsPointFamily

variable {π : Ψ ⟶ Φ} (h : IsPointFamily.{w} π) {a b : Ψ _⦋0⦌ _⦋0⦌}
  {M N : (arrowsBetween Φ ((π.app (op ⦋0⦌)).app _ a) ((π.app (op ⦋0⦌)).app _ b) : SSet.{u}) _⦋0⦌}

/-- The image of a morphism between points. -/
theorem map₂_cell_comp_over_eq {x : (pointsOver π a b M) _⦋0⦌} {y : (pointsOver π a b N) _⦋0⦌}
    (e : Edge x.1 y.1) (g : Edge M N) (he : (arrowsMap π a b).app _ e.edge = g.edge) :
    h.forget.map₂ (cell h.source e) ≫ (h.over y).hom = (h.over x).hom ≫ cell h.target g :=
  cell_comp_eqToIso_eq ((vertex_mem_fibre_iff (arrowsMap π a b) M _).1 x.2)
    ((vertex_mem_fibre_iff (arrowsMap π a b) N _).1 y.2) (e.map (arrowsMap π a b)) g he

/-- **Morphisms to an atomic point** factor through the values at generators. -/
theorem exists_generator (g : Edge M N) {x : (pointsOver π a b N) _⦋0⦌}
    (hx : IsAtomic.{w} (C := opFunctor.obj (pointsOver π a b N)) (opObjEquiv.symm x))
    {P : SSet.{u}} [SSet.Quasicategory P] {F : P ⟶ pointsOver π a b M}
    (hF : SSet.PreservesSmallColimits.{w} (opFunctor.map F)) {G : Set ((opFunctor.obj P) _⦋0⦌)}
    {y : P _⦋0⦌} (hy : opObjEquiv.symm y ∈ Generation.smallColimitClosure.{w} (opFunctor.obj P) G)
    (v : arrow h.source (F.app _ y).1 ⟶ arrow h.source x.1)
    (hv : h.forget.map₂ v ≫ (h.over x).hom = (h.over (F.app _ y)).hom ≫ cell h.target g) :
    ∃ z : P _⦋0⦌, opObjEquiv.symm z ∈ G ∧
      ∃ (p : Edge y z) (v' : arrow h.source (F.app _ z).1 ⟶ arrow h.source x.1),
        h.forget.map₂ v' ≫ (h.over x).hom = (h.over (F.app _ z)).hom ≫ cell h.target g ∧
          cell h.source ((p.map F).map pointsι) ≫ v' = v := by
  have := h.source.quasicategory_arrowsBetween a b
  have hq := (h.isCoCartesianFibration a b).1
  have hP (K) : SSet.Quasicategory (pointsOver π a b K) := quasicategory_fibre (arrowsMap π a b) K
  obtain ⟨A, H, hH, h₀, h₁⟩ :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration (h.isCoCartesianFibration a b) g
  let κ (z : (pointsOver π a b M) _⦋0⦌) : Edge z.1 (A.app _ z).1 := MapEdge.component H h₀ h₁ z
  have hκ (z) : IsCoCartesianEdge (arrowsMap π a b) (κ z).edge := hH.2 z
  have hκg (z) : h.forget.map₂ (cell h.source (κ z)) ≫ (h.over (A.app _ z)).hom =
      (h.over z).hom ≫ cell h.target g := h.map₂_cell_comp_over_eq _ g (by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hH.1, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply])
  obtain ⟨v', hv', hπv'⟩ := h.isPush_cell (hκ (F.app _ y)) v
    ((h.over (A.app _ (F.app _ y))).hom ≫ (h.over x).inv) (comp_comp_inv_eq (hκg _) hv)
  obtain ⟨v₀, hv₀⟩ := h.exists_edge_of_over (x := A.app _ (F.app _ y)) (y := x) v'
    (comp_hom_of_eq hπv')
  have hFA : SSet.PreservesSmallColimits.{w} (opFunctor.map (F ≫ A)) := by
    rw [Functor.map_comp]
    have hP' (K) : SSet.Quasicategory (opFunctor.obj (pointsOver π a b K)) :=
      SSet.JoyalHorn.quasicategory_op
    have : SSet.Quasicategory (opFunctor.obj P) := SSet.JoyalHorn.quasicategory_op
    exact preservesSmallColimits_comp hF (h.preservesSmallColimits g ⟨H, hH, h₀, h₁⟩)
  obtain ⟨z, hz, p, u, hu⟩ := hx.exists_generator_op hFA hy v₀
  refine ⟨z, hz, p, cell h.source (κ (F.app _ z)) ≫ cell h.source (u.map pointsι),
    map₂_comp_comp (h.map₂_cell_comp_over u) (hκg _), ?_⟩
  have sq : cell h.source ((p.map F).map pointsι) ≫ cell h.source (κ (F.app _ z)) =
      cell h.source (κ (F.app _ y)) ≫ cell h.source ((p.map (F ≫ A)).map pointsι) :=
    (homMk_component_square H h₀ h₁ (p.map F)).symm
  have hu' : cell h.source ((p.map (F ≫ A)).map pointsι) ≫ cell h.source (u.map pointsι) = v' :=
    (((SegalFibration.mapHo pointsι).map_comp _ _).symm.trans
      (congrArg (SegalFibration.mapHo pointsι).map hu)).trans hv₀
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) sq).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hu').trans hv')))

end IsPointFamily

end Supplements

end
