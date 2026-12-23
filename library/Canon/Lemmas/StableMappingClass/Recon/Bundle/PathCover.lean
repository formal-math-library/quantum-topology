/-
Singular simplices of a space with classes of paths from the base point.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Action
import Canon.Topology.Covering.Galois
import Mathlib.Analysis.Convex.Contractible

/-!
# Simplices with classes of paths

A simplex of the path cover of `(Y, y₀)` is a singular simplex of `Y` with a class of paths from
`y₀` to each of its points, changing along a segment by the image of the segment.  The
fundamental group acts freely on it, and every simplicial group acting on the space acts on it.

## Main definitions

* `StableMappingClass.Recon.PathCover y₀`: the simplicial set.
* `StableMappingClass.Recon.PathCover.deck`: the action of the fundamental group.
* `StableMappingClass.Recon.PointAction.moveLift`: the action of the moving elements.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open StableMappingClass.Classifying

noncomputable section

namespace StableMappingClass.Recon

instance (d : SimplexCategoryᵒᵖ) : ContractibleSpace (Simp d) :=
  (convex_stdSimplex ℝ _).contractibleSpace ⟨_, single_mem_stdSimplex ℝ (0 : Fin (d.unop.len + 1))⟩

/-- The class of the paths between two points of a simplex. -/
def segClass {d : SimplexCategoryᵒᵖ} (s t : Simp d) : Path.Homotopic.Quotient s t :=
  .mk (PathConnectedSpace.somePath s t)

/-- There is one class of paths between two points of a simplex. -/
theorem eq_segClass {d : SimplexCategoryᵒᵖ} {s t : Simp d} (p : Path.Homotopic.Quotient s t) :
    p = segClass s t := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => exact Path.Homotopic.Quotient.eq.2 (SimplyConnectedSpace.paths_homotopic _ _)

variable {Y : Type} [TopologicalSpace Y] (y₀ : Y)

/-- A simplex with classes of paths from the base point to its points. -/
@[ext]
structure LiftedSimplex (d : SimplexCategoryᵒᵖ) where
  /-- The points with their classes. -/
  toFun : Simp d → Σ y : Y, Path.Homotopic.Quotient y₀ y
  continuous_point : Continuous fun s => (toFun s).1
  compat : ∀ s t, (toFun t).2 = (toFun s).2.trans
    ((segClass s t).map ⟨fun s => (toFun s).1, continuous_point⟩)

namespace LiftedSimplex

variable {y₀} {d d' : SimplexCategoryᵒᵖ}

/-- The underlying singular simplex. -/
def point (L : LiftedSimplex y₀ d) : C(Simp d, Y) :=
  ⟨fun s => (L.toFun s).1, L.continuous_point⟩

/-- The class at a point. -/
def cls (L : LiftedSimplex y₀ d) (s : Simp d) : Path.Homotopic.Quotient y₀ (L.point s) :=
  (L.toFun s).2

/-- Restriction along an operator. -/
def comp (θ : d ⟶ d') (L : LiftedSimplex y₀ d) : LiftedSimplex y₀ d' where
  toFun s := L.toFun (simpMap θ s)
  continuous_point := L.continuous_point.comp (simpMap θ).continuous
  compat s t := by
    refine (L.compat (simpMap θ s) (simpMap θ t)).trans ?_
    refine congrArg (Path.Homotopic.Quotient.trans _) ?_
    rw [← eq_segClass ((segClass s t).map (simpMap θ)), ← Path.Homotopic.Quotient.map_comp]
    rfl

/-- A lifted simplex is given by its singular simplex and one class. -/
theorem ext_of_eq {L L' : LiftedSimplex y₀ d} (s : Simp d) (hp : L.point = L'.point)
    (hs : L.toFun s = L'.toFun s) : L = L' := by
  refine LiftedSimplex.ext (funext fun t => ?_)
  rcases L with ⟨f, hf, cf⟩
  rcases L' with ⟨f', hf', cf'⟩
  have key : ∀ (σ σ' : C(Simp d, Y)) (a : Path.Homotopic.Quotient y₀ (σ s))
      (a' : Path.Homotopic.Quotient y₀ (σ' s)), σ = σ' → HEq a a' →
      (⟨σ t, a.trans ((segClass s t).map σ)⟩ : Σ y : Y, Path.Homotopic.Quotient y₀ y) =
        ⟨σ' t, a'.trans ((segClass s t).map σ')⟩ := by
    rintro σ _ a a' rfl h
    rw [eq_of_heq h]
  have e : ∀ (h : Simp d → Σ y : Y, Path.Homotopic.Quotient y₀ y) (b : Path.Homotopic.Quotient y₀
      (h t).1), (h t).2 = b → h t = ⟨(h t).1, b⟩ := fun h b hb => Sigma.ext rfl (heq_of_eq hb)
  exact ((e f _ (cf s t)).trans (key ⟨_, hf⟩ ⟨_, hf'⟩ _ _ hp (Sigma.ext_iff.1 hs).2)).trans
    (e f' _ (cf' s t)).symm

/-- The lifted simplex with a given class at one point. -/
def ofClass (σ : C(Simp d, Y)) (s : Simp d) (τ : Path.Homotopic.Quotient y₀ (σ s)) :
    LiftedSimplex y₀ d where
  toFun t := ⟨σ t, τ.trans ((segClass s t).map σ)⟩
  continuous_point := σ.continuous
  compat t u := by
    show τ.trans ((segClass s u).map σ) = _
    rw [← eq_segClass ((segClass s t).trans (segClass t u)),
      Path.Homotopic.Quotient.trans_assoc]
    refine congrArg _ ?_
    generalize segClass s t = p
    generalize segClass t u = q
    induction p, q using Path.Homotopic.Quotient.ind₂ with
    | mk p q =>
      simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map]
      rw [Path.map_trans]

end LiftedSimplex

/-- The simplices with classes of paths, as a simplicial set. -/
def PathCover : SSet.{0} where
  obj d := LiftedSimplex y₀ d
  map θ := ↾(LiftedSimplex.comp θ)
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun (L : LiftedSimplex y₀ d) => ?_
    exact LiftedSimplex.ext (funext fun s => congrArg L.toFun (DFunLike.congr_fun (simpMap_id d) s))
  map_comp {d d' d''} θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun (L : LiftedSimplex y₀ d) => ?_
    exact LiftedSimplex.ext
      (funext fun s => congrArg L.toFun (DFunLike.congr_fun (simpMap_comp θ θ') s))

namespace PathCover

variable {y₀} {d d' : SimplexCategoryᵒᵖ}

/-- The action of a loop at the base point. -/
def deck (γ : FundamentalGroup Y y₀) (L : LiftedSimplex y₀ d) : LiftedSimplex y₀ d where
  toFun s := ⟨(L.toFun s).1, (γ⁻¹).trans (L.toFun s).2⟩
  continuous_point := L.continuous_point
  compat s t :=
    (congrArg (Path.Homotopic.Quotient.trans (γ⁻¹ : FundamentalGroup Y y₀)) (L.compat s t)).trans
      (Path.Homotopic.Quotient.trans_assoc _ _ _).symm

/-- The action of one. -/
theorem deck_one (L : LiftedSimplex y₀ d) : deck 1 L = L :=
  LiftedSimplex.ext (funext fun s => Sigma.ext rfl (heq_of_eq (by
    show ((1 : FundamentalGroup Y y₀)⁻¹).trans _ = _
    rw [inv_one, FundamentalGroup.one_def, Path.Homotopic.Quotient.refl_trans])))

/-- The action of a product. -/
theorem deck_mul (γ γ' : FundamentalGroup Y y₀) (L : LiftedSimplex y₀ d) :
    deck (γ * γ') L = deck γ (deck γ' L) :=
  LiftedSimplex.ext (funext fun s => Sigma.ext rfl (heq_of_eq (by
    show ((γ * γ')⁻¹).trans _ = (γ⁻¹).trans ((γ'⁻¹).trans _)
    rw [mul_inv_rev, FundamentalGroup.mul_def, Path.Homotopic.Quotient.trans_assoc])))

/-- The action commutes with the operators. -/
theorem comp_deck (θ : d ⟶ d') (γ : FundamentalGroup Y y₀) (L : LiftedSimplex y₀ d) :
    (deck γ L).comp θ = deck γ (L.comp θ) :=
  rfl

/-- The loops act freely. -/
theorem eq_one_of_deck_eq {γ : FundamentalGroup Y y₀} {L : LiftedSimplex y₀ d}
    (h : deck γ L = L) : γ = 1 := by
  obtain ⟨s⟩ : Nonempty (Simp d) := inferInstance
  have h2 : (γ⁻¹).trans (L.toFun s).2 = (L.toFun s).2 :=
    eq_of_heq (Sigma.ext_iff.1 (congrFun (congrArg LiftedSimplex.toFun h) s)).2
  have h3 := congrArg (fun p => Path.Homotopic.Quotient.trans p (L.toFun s).2.symm) h2
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at h3
  exact inv_eq_one.1 h3

/-- Lifted simplices over the same simplex differ by a loop. -/
theorem exists_deck_eq {L L' : LiftedSimplex y₀ d} (h : L.point = L'.point) :
    ∃ γ, deck γ L = L' := by
  obtain ⟨s⟩ : Nonempty (Simp d) := inferInstance
  have hs : (L.toFun s).1 = (L'.toFun s).1 := DFunLike.congr_fun h s
  refine ⟨(FundamentalGroup.fromPath ((L'.toFun s).2.trans
    ((L.toFun s).2.symm.cast hs.symm rfl)))⁻¹, LiftedSimplex.ext_of_eq s h ?_⟩
  show (⟨(L.toFun s).1, _⟩ : Σ y : Y, Path.Homotopic.Quotient y₀ y) = L'.toFun s
  rw [inv_inv]
  generalize L'.toFun s = q at hs
  rcases q with ⟨z, q⟩
  obtain rfl : (L.toFun s).1 = z := hs
  refine Sigma.ext rfl (heq_of_eq ?_)
  show (q.trans _).trans _ = q
  rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

/-- Every simplex has a lift when the space is path connected. -/
theorem exists_lift [PathConnectedSpace Y] (σ : C(Simp d, Y)) :
    ∃ L : LiftedSimplex y₀ d, L.point = σ := by
  obtain ⟨s⟩ : Nonempty (Simp d) := inferInstance
  exact ⟨LiftedSimplex.ofClass σ s (.mk (PathConnectedSpace.somePath y₀ (σ s))), rfl⟩

end PathCover

namespace PointAction

variable {E Q : SSet.{0}} {G : Type} [Group G] {A : SimplicialAction E Q G} {y₀}
  (P : PointAction A y₀) {d d' : SimplexCategoryᵒᵖ}

/-- The motion at one point of the simplex. -/
def moveAt (d : SimplexCategoryᵒᵖ) (a : A.sym.obj d) (s : Simp d) : C(Y, Y) :=
  (P.move d a).comp ((ContinuousMap.const Y s).prodMk (.id Y))

/-- A path in the product of a simplex with `Y`, moved, has the class of moving its second part at
the start and following the moved simplex. -/
theorem map_trans_eq (a : A.sym.obj d) {σ : C(Simp d, Y)} {s t : Simp d}
    (τ : Path.Homotopic.Quotient y₀ (σ s)) :
    ((τ.trans ((segClass s t).map σ)).map (P.moveAt d a t)).cast (P.move_base d a t).symm rfl =
      ((τ.map (P.moveAt d a s)).cast (P.move_base d a s).symm rfl).trans
        ((segClass s t).map (P.moveSimplex d a σ)) := by
  let p := PathConnectedSpace.somePath s t
  induction τ using Path.Homotopic.Quotient.ind with
  | mk τ =>
    have hseg : segClass s t = Path.Homotopic.Quotient.mk p := rfl
    rw [hseg]
    simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_trans]
    -- in the product of the simplex and the space the two paths have homotopic parts
    have h1 : Path.Homotopic ((Path.refl t).prod (τ.trans (p.map σ.continuous)))
        ((p.symm.prod (Path.refl y₀)).trans
          (((Path.refl s).prod τ).trans (p.prod (p.map σ.continuous)))) := by
      rw [Path.trans_prod_eq_prod_trans, Path.trans_prod_eq_prod_trans]
      refine Path.Homotopic.Quotient.eq.1 ?_
      rw [← Path.Homotopic.prod_lift, ← Path.Homotopic.prod_lift]
      refine congrArg₂ _ ((eq_segClass _).trans (eq_segClass _).symm) ?_
      exact (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.refl_trans _)).symm
    let A := (τ.trans (p.map σ.continuous)).map (P.moveAt d a t).continuous
    let C := ((τ.map (P.moveAt d a s).continuous).cast (P.move_base d a s).symm rfl).trans
      (p.map (P.moveSimplex d a σ).continuous)
    have h3 := (Path.Homotopic.map h1 (P.move d a)).pathCast (P.move_base d a t).symm
      (rfl : P.move d a (t, σ t) = P.move d a (t, σ t))
    refine Path.Homotopic.Quotient.eq.2 ?_
    rw [Path.map_trans, Path.map_trans] at h3
    have e1 : (((Path.refl t).prod (τ.trans (p.map σ.continuous))).map
        (P.move d a).continuous).cast (P.move_base d a t).symm rfl =
          A.cast (P.move_base d a t).symm rfl := Path.ext (funext fun u => rfl)
    have e2 : ((((p.symm.prod (Path.refl y₀)).map (P.move d a).continuous).trans
        ((((Path.refl s).prod τ).map (P.move d a).continuous).trans
          ((p.prod (p.map σ.continuous)).map (P.move d a).continuous))).cast
            (P.move_base d a t).symm rfl) = (Path.refl y₀).trans C := by
      rw [Path.cast_trans _ _ _ (P.move_base d a s).symm, Path.cast_trans _ _ _ rfl]
      exact congrArg₂ Path.trans (Path.ext (funext fun u => P.move_base d a _))
        (congrArg₂ Path.trans (Path.ext rfl) (Path.ext rfl))
    exact (e1 ▸ e2 ▸ h3).trans (Path.Homotopic.refl_trans C)

/-- The action on lifted simplices. -/
def moveLift (d : SimplexCategoryᵒᵖ) (a : A.sym.obj d) (L : LiftedSimplex y₀ d) :
    LiftedSimplex y₀ d where
  toFun s := ⟨P.move d a (s, (L.toFun s).1),
    ((L.toFun s).2.map (P.moveAt d a s)).cast (P.move_base d a s).symm rfl⟩
  continuous_point := (P.move d a).continuous.comp (continuous_id.prodMk L.continuous_point)
  compat s t := by
    refine Eq.trans ?_ (P.map_trans_eq a (σ := L.point) (t := t) (L.toFun s).2)
    exact congrArg (fun q => (Path.Homotopic.Quotient.map q (P.moveAt d a t)).cast _ _)
      (L.compat s t)

/-- Equality of two moved classes, point by point. -/
theorem sigma_cast_map_eq {f f' : C(Y, Y)} (h : f y₀ = y₀) (h' : f' y₀ = y₀)
    (hf : ∀ y, f y = f' y) {y : Y} (τ : Path.Homotopic.Quotient y₀ y) :
    (⟨f y, (τ.map f).cast h.symm rfl⟩ : Σ z : Y, Path.Homotopic.Quotient y₀ z) =
      ⟨f' y, (τ.map f').cast h'.symm rfl⟩ := by
  obtain rfl : f = f' := ContinuousMap.ext hf
  rfl

/-- Moving by one. -/
theorem moveLift_one (L : LiftedSimplex y₀ d) : P.moveLift d 1 L = L :=
  LiftedSimplex.ext (funext fun s => by
    refine (sigma_cast_map_eq (f := P.moveAt d 1 s) (f' := .id Y) (P.move_base d 1 s) rfl
      (fun y => P.move_one d s y) (L.toFun s).2).trans (Sigma.ext rfl (heq_of_eq ?_))
    show ((L.toFun s).2.map (.id Y)).cast _ _ = (L.toFun s).2
    generalize (L.toFun s).2 = τ
    induction τ using Path.Homotopic.Quotient.ind
    rfl)

/-- Moving by a product. -/
theorem moveLift_mul (a b : A.sym.obj d) (L : LiftedSimplex y₀ d) :
    P.moveLift d (a * b) L = P.moveLift d a (P.moveLift d b L) :=
  LiftedSimplex.ext (funext fun s => by
    refine (sigma_cast_map_eq (f := P.moveAt d (a * b) s)
      (f' := (P.moveAt d a s).comp (P.moveAt d b s))
      (P.move_base d _ s) (by
        show P.move d a (s, P.move d b (s, y₀)) = y₀
        rw [P.move_base, P.move_base])
      (fun y => P.move_mul d a b s y) (L.toFun s).2).trans (Sigma.ext rfl (heq_of_eq ?_))
    show ((L.toFun s).2.map _).cast _ _ =
      ((((L.toFun s).2.map (P.moveAt d b s)).cast _ _).map (P.moveAt d a s)).cast _ _
    generalize (L.toFun s).2 = τ
    induction τ using Path.Homotopic.Quotient.ind
    rfl)

/-- Moving commutes with the operators. -/
theorem comp_moveLift (θ : d ⟶ d') (a : A.sym.obj d) (L : LiftedSimplex y₀ d) :
    (P.moveLift d a L).comp θ = P.moveLift d' (A.sym.map θ a) (L.comp θ) :=
  LiftedSimplex.ext (funext fun s =>
    (sigma_cast_map_eq (f := P.moveAt d' (A.sym.map θ a) s) (f' := P.moveAt d a (simpMap θ s))
      (P.move_base d' _ s) (P.move_base d a _)
      (fun y => P.move_map θ a s y) (L.toFun (simpMap θ s)).2).symm)

/-- Moving turns the action of a loop into that of its image. -/
theorem moveLift_deck (a : A.sym.obj d) (γ : FundamentalGroup Y y₀) (L : LiftedSimplex y₀ d) :
    P.moveLift d a (PathCover.deck γ L) =
      PathCover.deck (P.hom (A.component d a) γ) (P.moveLift d a L) :=
  LiftedSimplex.ext (funext fun s => Sigma.ext rfl (heq_of_eq (by
    show ((Path.Homotopic.Quotient.trans _ _).map (P.moveAt d a s)).cast _ _ =
      Path.Homotopic.Quotient.trans ((P.hom (A.component d a) γ)⁻¹ : FundamentalGroup Y y₀)
        (((L.toFun s).2.map _).cast _ _)
    rw [← map_inv, P.hom_component d a s]
    erw [FundamentalGroup.mapOfEq_apply]
    generalize (γ⁻¹ : FundamentalGroup Y y₀) = δ
    generalize (L.toFun s).2 = τ
    induction δ, τ using Path.Homotopic.Quotient.ind₂ with
    | mk p q =>
      exact congrArg Path.Homotopic.Quotient.mk ((congrArg
        (fun r : Path (P.moveAt d a s y₀) (P.moveAt d a s _) =>
          r.cast (P.move_base d a s).symm rfl)
        (Path.map_trans (f := P.moveAt d a s) (x := y₀) (y := y₀) p q
          (P.moveAt d a s).continuous)).trans
          (Path.cast_trans _ _ _ (P.move_base d a s).symm _)))))

end PointAction

end StableMappingClass.Recon
