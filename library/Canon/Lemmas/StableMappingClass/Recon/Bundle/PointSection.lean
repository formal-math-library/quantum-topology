/-
The section of a fixed point over a smaller action.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Classifying

/-!
# The section of a fixed point

Let a second action map to that of a point action, and let the images fix a point, moving a class
of paths to it by loops given with the images on the classes by a homomorphism to the group of
the bundle.  The orbits of the constant simplices at the point form a map to the total space,
and the classifying maps commute with it and the homomorphism up to homotopy.

## Main definitions

* `StableMappingClass.Recon.PointAction.sectionAt`: the map.

## Main results

* `StableMappingClass.Recon.PointAction.nonempty_homotopy_sectionAt`: on the groups it is the
  homomorphism.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open StableMappingClass.Classifying

noncomputable section

namespace StableMappingClass.Recon

variable {Y : Type} [TopologicalSpace Y] {y₀ : Y}

/-- Composites with one class read at equal end points are equal. -/
theorem trans_cast_heq {a b z z' : Y} (w : Path.Homotopic.Quotient a b) {b' : Y}
    (T : Path.Homotopic.Quotient b' z) (hb : b = b') (h : z = z') :
    HEq (w.trans (T.cast hb h.symm)) (w.trans (T.cast hb rfl)) := by
  subst h
  rfl

namespace LiftedSimplex

/-- The constant lifted simplex with a given class. -/
def const {y : Y} (τ : Path.Homotopic.Quotient y₀ y) (d : SimplexCategoryᵒᵖ) :
    LiftedSimplex y₀ d where
  toFun _ := ⟨y, τ⟩
  continuous_point := continuous_const
  compat s t := by
    show τ = τ.trans ((segClass s t).map (.const _ y))
    generalize segClass s t = p
    induction p using Path.Homotopic.Quotient.ind with
    | mk p =>
      refine (Path.Homotopic.Quotient.trans_refl τ).symm.trans (congrArg _ ?_)
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

end LiftedSimplex

namespace PointAction

variable {E Q E' Q' : SSet.{0}} {G G' : Type} [Group G] [Group G'] {A : SimplicialAction E Q G}
  (P : PointAction A y₀) (A' : SimplicialAction E' Q' G') (u : E' ⟶ E)
  (σ : ∀ d, A'.sym.obj d → A.sym.obj d)
  (hu : ∀ d a x, u.app d (A'.act d a x) = A.act d (σ d a) (u.app d x))
  {y : Y} (hy : ∀ d a s, P.move d (σ d a) (s, y) = y)

include hu hy in
/-- Simplices with the same image give the same orbit at the point. -/
theorem orbit_const_eq {d : SimplexCategoryᵒᵖ} {x x' : E'.obj d}
    (h : A'.proj.app d x = A'.proj.app d x') :
    P.orbit (u.app d x) (.const _ y) = P.orbit (u.app d x') (.const _ y) := by
  obtain ⟨a, rfl⟩ := (A'.orbit d x x').1 h
  exact P.orbit_eq_iff.2 ⟨σ d a, (hu d a x).symm, ContinuousMap.ext fun s => hy d a s⟩

include hu hy in
/-- **The section of a fixed point.** -/
def sectionAt : Q' ⟶ P.total where
  app d := ↾fun q => P.orbit (u.app d (A'.surjective d q).choose) (.const _ y)
  naturality d d' θ := by
    ext q
    show _ = P.orbit (E.map θ (u.app d (A'.surjective d q).choose)) (.const _ y)
    rw [← NatTrans.naturality_apply u θ]
    refine P.orbit_const_eq A' u σ hu hy ?_
    refine (A'.surjective d' _).choose_spec.trans ?_
    rw [NatTrans.naturality_apply A'.proj θ, (A'.surjective d q).choose_spec]
    rfl

/-- The value on an orbit. -/
theorem sectionAt_proj {d : SimplexCategoryᵒᵖ} (x : E'.obj d) :
    (P.sectionAt A' u σ hu hy).app d (A'.proj.app d x) = P.orbit (u.app d x) (.const _ y) :=
  P.orbit_const_eq A' u σ hu hy (A'.surjective d _).choose_spec

/-- **The section on the groups**, when a class of paths to the point moves by the loops of a
homomorphism over the map of the actions. -/
theorem nonempty_homotopy_sectionAt [PathConnectedSpace Y] (χ : G' →* P.bundleGroup)
    (hr : ∀ d a, (χ (A'.component d a)).right = A.component d (σ d a))
    (τ : Path.Homotopic.Quotient y₀ y)
    (hτ : ∀ d a s, (τ.map (P.moveAt d (σ d a) s)).cast (P.move_base d (σ d a) s).symm
        (hy d a s).symm = (FundamentalGroup.toPath (χ (A'.component d a)).left).trans τ)
    {f' : Q' ⟶ barSSet G'} (hf' : A'.freeQuotient.IsClassifying f')
    {f : P.total ⟶ barSSet P.bundleGroup} (hf : P.lifted.freeQuotient.IsClassifying f) :
    Nonempty (SSet.Homotopy (f' ≫ barMap χ) (P.sectionAt A' u σ hu hy ≫ f)) := by
  let u' : E' ⟶ E ⊗ PathCover y₀ :=
    { app := fun d => ↾fun x => (u.app d x, LiftedSimplex.const τ d)
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        show ((u.app d' (E'.map θ x), LiftedSimplex.const τ d') :
            E.obj d' × LiftedSimplex y₀ d') =
          (E.map θ (u.app d x), (LiftedSimplex.const τ d).comp θ)
        exact Prod.ext (NatTrans.naturality_apply u θ x) rfl }
  refine A'.nonempty_homotopy_natural P.lifted χ
    (fun d a => (⟨(χ (A'.component d a)).left, σ d a⟩ : P.liftedSym d))
    (fun d a => SemidirectProduct.ext rfl (hr d a).symm) u' (P.sectionAt A' u σ hu hy) ?_
    (fun d a x => Prod.ext (hu d a x) ?_) hf' hf
  · ext d x
    exact P.sectionAt_proj A' u σ hu hy x
  · refine LiftedSimplex.ext (funext fun s => ?_)
    refine (Sigma.ext (hy d a s).symm ?_ : (⟨y, τ⟩ : Σ z : Y, Path.Homotopic.Quotient y₀ z) =
      ⟨P.move d (σ d a) (s, y), _⟩)
    have h : Path.Homotopic.Quotient.trans
        ((χ (A'.component d a)).left⁻¹ : FundamentalGroup Y y₀)
        ((τ.map (P.moveAt d (σ d a) s)).cast (P.move_base d (σ d a) s).symm (hy d a s).symm) = τ :=
      by
        rw [hτ, ← Path.Homotopic.Quotient.trans_assoc, FundamentalGroup.inv_def]
        exact (congrArg (·.trans τ) (Path.Homotopic.Quotient.symm_trans _)).trans
          (Path.Homotopic.Quotient.refl_trans τ)
    refine (heq_of_eq h.symm).trans ?_
    exact trans_cast_heq _ _ _ (hy d a s)

end PointAction

end StableMappingClass.Recon
