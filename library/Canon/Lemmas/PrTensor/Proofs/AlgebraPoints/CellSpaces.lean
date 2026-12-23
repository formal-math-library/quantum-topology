/-
Spaces of iterated morphisms.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.PointValues
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Functors.TwoMorphisms

/-!
# Spaces of iterated morphisms

The spaces of morphisms of a multi-simplicial space, of morphisms between these, and so on, are
spaces of points with fixed ends in all directions.  Families of points with constant ends are
families of such cells, so an edge with constant ends joins cells in their space.

## Main definitions and results

* `PrTensor.AlgebraPoints.HasConstantSides`: families that are constant on the faces in a direction.
* `PrTensor.AlgebraPoints.IsCellInclusion`: inclusions of spaces of iterated morphisms.
* `PrTensor.AlgebraPoints.IsCellInclusion.hom`: the morphisms between cells are cells.
* `PrTensor.AlgebraPoints.IsCellInclusion.π₀_mk_eq`: paths of cells.
-/

universe u

open CategoryTheory Opposite Simplicial Canon Canon.MultiSimplicialSpace
open ComparisonTheorems.TCPresentation Supplements

namespace PrTensor.AlgebraPoints

variable {n : ℕ}

/-- A map of multi-indices is a *side in the direction* `i` if it picks a point there and is an
isomorphism in the other directions. -/
def IsSide (i : Fin n) {k k' : MultiSimplex n} (f : k' ⟶ k) : Prop :=
  k' i = ⦋0⦌ ∧ ∀ i' ≠ i, IsIso (f i')

/-- A family of points of a multi-simplicial space *has constant sides in a direction* if its
restrictions to the sides in this direction are constant. -/
def HasConstantSides (X : MultiSimplicialSpace.{u} n) (i : Fin n) {k : MultiSimplex n}
    {L : SSet.{u}} (s : L ⟶ X.obj (op k)) : Prop :=
  ∀ ⦃k' : MultiSimplex n⦄ (f : k' ⟶ k), IsSide i f → ∃ v, s ≫ X.map f.op = SSet.const v

/-- A point of a multi-simplicial space *has degenerate ends in a direction* if its restrictions to
the multi-indices that vanish there come from multi-indices that vanish in all later directions. -/
def HasDegenerateEnds (X : MultiSimplicialSpace.{u} n) (i : Fin n) {k : MultiSimplex n}
    (y : (X.obj (op k)) _⦋0⦌) : Prop :=
  ∀ ⦃k' : MultiSimplex n⦄ (f : k' ⟶ k), k' i = ⦋0⦌ → ∃ (k₀ : MultiSimplex n) (g : k' ⟶ k₀)
    (x : (X.obj (op k₀)) _⦋0⦌), (∀ i', i < i' → k₀ i' = ⦋0⦌) ∧
      (X.map f.op).app _ y = (X.map g.op).app _ x

/-- A map to the points at a multi-index is an *inclusion of cells* if it is injective, has constant
and degenerate ends in all directions in which the multi-index does not vanish, and contains all
families with constant sides in these directions that have a member in common with it. -/
structure IsCellInclusion (X : MultiSimplicialSpace.{u} n) {k : MultiSimplex n} {H : SSet.{u}}
    (m : H ⟶ X.obj (op k)) : Prop where
  mono : Mono m
  hasConstantEnds : ∀ i, k i ≠ ⦋0⦌ → HasConstantEnds X i m
  hasDegenerateEnds : ∀ i, k i ≠ ⦋0⦌ → ∀ z : H _⦋0⦌, HasDegenerateEnds X i (m.app _ z)
  exists_lift : ∀ {L : SSet.{u}} {s : L ⟶ X.obj (op k)} (l : L _⦋0⦌) (z : H _⦋0⦌),
    s.app _ l = m.app _ z → (∀ i, k i ≠ ⦋0⦌ → HasConstantSides X i s) → ∃ t, t ≫ m = s

/-- The objects are cells. -/
theorem isCellInclusion_zero (X : MultiSimplicialSpace.{u} n) :
    IsCellInclusion X (𝟙 (X.obj (op (MultiSimplex.zero n)))) where
  mono := inferInstance
  hasConstantEnds _ h := absurd rfl h
  hasDegenerateEnds _ h := absurd rfl h
  exists_lift {_ s} _ _ _ _ := ⟨s, Category.comp_id s⟩

/-- A family in a simplicial subset that is constant as a family of the whole is constant. -/
theorem eq_const_of_comp_eq {A A' L : SSet.{u}} {t : L ⟶ A} {i : A ⟶ A'} (hi : Mono i) {v : A' _⦋0⦌}
    (h : t ≫ i = SSet.const v) (l : L _⦋0⦌) : t = SSet.const (t.app _ l) := by
  refine (cancel_mono i).1 (h.trans ?_)
  rw [SSet.const_comp]
  refine congrArg SSet.const ?_
  exact (const_app_vertex v l).symm.trans (congrArg (fun φ : L ⟶ A' => φ.app _ l) h).symm

namespace IsCellInclusion

section Hom

variable {X : MultiSimplicialSpace.{u} (n + 1)} {x y : X.Object} {k : MultiSimplex n} {H : SSet.{u}}
  {m : H ⟶ (Hom x y).obj (op k)}

/-- The restrictions of restrictions. -/
theorem map_comp_app {n : ℕ} {X : MultiSimplicialSpace.{u} n} {k k' k'' : MultiSimplex n}
    (f : k' ⟶ k) (g : k'' ⟶ k') (x : (X.obj (op k)) _⦋0⦌) :
    (X.map (g ≫ f).op).app _ x = (X.map g.op).app _ ((X.map f.op).app _ x) := by
  rw [op_comp, X.map_comp]
  rfl

/-- The morphisms have degenerate ends in their direction. -/
theorem hasDegenerateEnds_zero (z : ((Hom x y).obj (op k)) _⦋0⦌) :
    HasDegenerateEnds X 0 (k := (MultiSimplex.cons n).obj (⦋1⦌, k))
      (((homι x y).app (op k)).app _ z) := by
  intro k' f h
  obtain ⟨u, v, s, rfl⟩ := exists_cons_map_eq f
  obtain ⟨p, t, rfl⟩ := exists_comp_δ_eq h u
  have hf : s ≫ (MultiSimplex.cons n).map (X := (k' 0, fun i => k' i.succ)) (Y := (⦋1⦌, k))
      (t ≫ SimplexCategory.δ p, v) =
        (s ≫ (MultiSimplex.cons n).map (X := (k' 0, fun i => k' i.succ)) (Y := (⦋0⦌, k)) (t, v)) ≫
          (MultiSimplex.cons n).map (X := (⦋0⦌, k)) (Y := (⦋1⦌, k)) (SimplexCategory.δ p, 𝟙 k) := by
    rw [Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id]
  refine ⟨MultiSimplex.zero _, MultiSimplex.toZero k', ![y, x] p, fun _ _ => rfl, ?_⟩
  refine (congrArg (fun φ => (X.map φ.op).app _ _) hf).trans ((map_comp_app _ _ _).trans
    ((congrArg _ (slice_map_eq_objectSimplex z p)).trans ((map_comp_app _ _ _).symm.trans ?_)))
  exact congrArg (fun φ : k' ⟶ MultiSimplex.zero _ => (X.map φ.op).app _ _)
    (funext fun _ => Subsingleton.elim _ _)

/-- Morphisms with degenerate ends in a direction have degenerate ends there as cells. -/
theorem hasDegenerateEnds_succ {i : Fin n} {z : ((Hom x y).obj (op k)) _⦋0⦌}
    (hz : HasDegenerateEnds (Hom x y) i z) :
    HasDegenerateEnds X i.succ (k := (MultiSimplex.cons n).obj (⦋1⦌, k))
      (((homι x y).app (op k)).app _ z) := by
  intro k' f h
  obtain ⟨u, v, s, rfl⟩ := exists_cons_map_eq f
  obtain ⟨k₀, g, a, hk, ha⟩ := hz v h
  have hf {k₁ : MultiSimplex n} (v : (fun i => k' i.succ) ⟶ k₁) :
      s ≫ (MultiSimplex.cons n).map (X := (k' 0, fun i => k' i.succ)) (Y := (⦋1⦌, k₁)) (u, v) =
        (s ≫ (MultiSimplex.cons n).map (X := (k' 0, fun i => k' i.succ))
          (Y := (⦋1⦌, fun i => k' i.succ)) (u, 𝟙 _)) ≫
            (MultiSimplex.cons n).map (X := (⦋1⦌, fun i => k' i.succ)) (Y := (⦋1⦌, k₁))
              (𝟙 _, v) := by
    rw [Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
  refine ⟨(MultiSimplex.cons n).obj (⦋1⦌, k₀), _, ((homι x y).app (op k₀)).app _ a, fun i' hi => ?_,
    (congrArg (fun φ => (X.map φ.op).app _ _) (hf v)).trans (Eq.trans ?_
      (congrArg (fun φ => (X.map φ.op).app _ _) (hf g)).symm)⟩
  · cases i' using Fin.cases with
    | zero => exact absurd hi (Fin.not_lt_zero _)
    | succ i' => exact hk i' (Fin.succ_lt_succ_iff.1 hi)
  · refine (map_comp_app _ _ _).trans ((congrArg _ ?_).trans (map_comp_app _ _ _).symm)
    have key {k₁ k₂ : MultiSimplex n} (f : k₁ ⟶ k₂) (b : ((Hom x y).obj (op k₂)) _⦋0⦌) :
        ((homι x y).app (op k₁)).app _ (((Hom x y).map f.op).app _ b) =
          ((X.slice.obj (op ⦋1⦌)).map f.op).app _ (((homι x y).app (op k₂)).app _ b) :=
      congrArg (fun φ => φ.app (op ⦋0⦌) b) ((homι x y).naturality f.op)
    exact (key v z).symm.trans ((congrArg _ ha).trans (key g a))

/-- The morphisms between cells are cells. -/
theorem hom (hm : IsCellInclusion (Hom x y) m) :
    IsCellInclusion X (k := (MultiSimplex.cons n).obj (⦋1⦌, k)) (m ≫ (homι x y).app (op k)) := by
  have hι (k : MultiSimplex n) : Mono ((homι x y).app (op k)) :=
    inferInstanceAs (Mono (homSubcomplex x y k).ι)
  refine ⟨@mono_comp _ _ _ _ _ _ hm.mono _ (hι k), fun i hi => ?_, fun i hi z => ?_,
    fun {L s} l z hz hs => ?_⟩
  · cases i using Fin.cases with
    | zero => exact (hasConstantEnds_homι x y k).comp m
    | succ i => exact HasConstantEnds.succ (hm.hasConstantEnds i hi)
  · cases i using Fin.cases with
    | zero => exact hasDegenerateEnds_zero (m.app _ z)
    | succ i => exact hasDegenerateEnds_succ (hm.hasDegenerateEnds i hi z)
  · have h₀ (p : Fin 2) : s ≫ (X.slice.map (SimplexCategory.δ p).op).app (op k) =
        SSet.const (objectSimplex (![y, x] p) k) := by
      obtain ⟨v, hv⟩ := hs 0 (by simp [MultiSimplex.cons]) ((MultiSimplex.cons n).map
        (X := (⦋0⦌, k)) (Y := (⦋1⦌, k)) (SimplexCategory.δ p, 𝟙 k)) ⟨rfl, fun i hi => by
          cases i using Fin.cases with
          | zero => exact absurd rfl hi
          | succ i => exact inferInstanceAs (IsIso (𝟙 (k i)))⟩
      refine hv.trans (congrArg SSet.const ?_)
      have h₁ := congrArg (fun φ => φ.app (op ⦋0⦌) l) hv
      have h₂ := congrArg (fun φ => φ.app (op ⦋0⦌) z) (hom_family_comp m p)
      exact (const_app_vertex v l).symm.trans (h₁.symm.trans ((congrArg
        (((X.slice.map (SimplexCategory.δ p).op).app (op k)).app (op ⦋0⦌)) hz).trans
          (h₂.trans (const_app_vertex _ z))))
    obtain ⟨s₁, rfl⟩ := exists_hom_family h₀
    have hz₁ : s₁.app _ l = m.app _ z := Subtype.ext hz
    refine (hm.exists_lift l z hz₁ fun i hi k' f hf => ?_).imp fun t ht => ?_
    · obtain ⟨v, hv⟩ := hs i.succ hi ((MultiSimplex.cons n).map (X := (⦋1⦌, k')) (Y := (⦋1⦌, k))
        (𝟙 _, f)) ⟨hf.1, fun i' hi' => by
          cases i' using Fin.cases with
          | zero => exact inferInstanceAs (IsIso (𝟙 (⦋1⦌ : SimplexCategory)))
          | succ i' => exact hf.2 i' fun h => hi' (congrArg Fin.succ h)⟩
      refine ⟨_, eq_const_of_comp_eq (hι k') (v := v) ?_ l⟩
      exact (Category.assoc _ _ _).trans ((congrArg (s₁ ≫ ·) ((homι x y).naturality f.op)).trans
        ((Category.assoc _ _ _).symm.trans hv))
    · rw [← ht]
      exact (Category.assoc _ _ _).symm

end Hom

variable {X : MultiSimplicialSpace.{u} n} {k : MultiSimplex n} {H : SSet.{u}}
  {m : H ⟶ X.obj (op k)} (hm : IsCellInclusion X m)

include hm

/-- An edge with constant sides between two cells is an edge of the space of cells. -/
theorem exists_edge {z z' : H _⦋0⦌} (E : SSet.Edge (m.app _ z) (m.app _ z'))
    (hE : ∀ i, k i ≠ ⦋0⦌ → HasConstantSides X i (SSet.yonedaEquiv.symm E.edge)) :
    ∃ E' : SSet.Edge z z', m.app _ E'.edge = E.edge := by
  have := hm.mono
  have hi (p) : Function.Injective (m.app p) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app m).1 this p)
  obtain ⟨t, ht⟩ := hm.exists_lift (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 1)) z
    E.src_eq hE
  have h : m.app _ (SSet.yonedaEquiv t) = E.edge :=
    (congrArg SSet.yonedaEquiv ht).trans (Equiv.apply_symm_apply _ _)
  exact ⟨SSet.Edge.mk (SSet.yonedaEquiv t)
    (hi _ ((SSet.δ_naturality_apply m 1 _).trans ((congrArg _ h).trans E.src_eq)))
    (hi _ ((SSet.δ_naturality_apply m 0 _).trans ((congrArg _ h).trans E.tgt_eq))), h⟩

/-- Two cells are homotopic if an edge with constant sides joins them. -/
theorem π₀_mk_eq {z z' : H _⦋0⦌} (E : SSet.Edge (m.app _ z) (m.app _ z'))
    (hE : ∀ i, k i ≠ ⦋0⦌ → HasConstantSides X i (SSet.yonedaEquiv.symm E.edge)) :
    SSet.π₀.mk z = SSet.π₀.mk z' :=
  (hm.exists_edge E hE).elim fun E' _ => SSet.π₀.sound E'

end IsCellInclusion

end PrTensor.AlgebraPoints
