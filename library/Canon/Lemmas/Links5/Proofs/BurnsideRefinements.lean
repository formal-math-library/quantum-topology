/-
The published restrictions and suspensions of diagrams in the Burnside category.
-/
import Canon.Lemmas.Burnside.RefinementRestrict
import Canon.Lemmas.Burnside.RefinementSuspend
import Canon.Published5.Burnside.RealizationSuspension
import Canon.Published5.Burnside.Restriction

/-!
# Restrictions and suspensions of diagrams in the Burnside category

The restriction of a diagram in the Burnside category to a convex family of subsets, the restriction
and the suspension of its spatial refinements, and the homeomorphism from the suspension of a
realisation to the realisation of the suspension are defined twice: in `Canon/Published5/Burnside/`
as they are published and in `Canon/Lemmas/Burnside/` as the proofs use them.  The two definitions
of the restrictions are equal.  Those of the suspensions differ by the place of the new coordinate
of the boxes and the spheres: it is the first one in the published definitions and the last one in
the proofs.

## Main definitions

* `Links5.permuteWedge σ`: the permutation `σ` of the coordinates of the spheres of a wedge.

## Main results

* `Links5.burnside_restrict_eq`: the restrictions of a diagram.
* `Links5.refinement_restrict_eq`: the restrictions of a spatial refinement.
* `Links5.suspendBoxes_corner_eq`, `Links5.suspend_map_permuteWedge`: the suspensions of a spatial
  refinement.
* `Links5.realizationSuspensionHomeomorph_eq`: the homeomorphisms of the realisations.
-/

open CategoryTheory Bicategory Burnside BoxMap HomotopyCoherentDiagram

universe w₁ w₂ v₁ v₂ u₁ u₂ u

namespace Links5

/-- Strictly unitary lax functors that agree on all cells are equal when their structure maps of
composites are. -/
theorem strictlyUnitaryLaxFunctor_ext {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂}
    [Bicategory.{w₂, v₂} C] {F G : StrictlyUnitaryLaxFunctor B C}
    (h : F.toPrelaxFunctor = G.toPrelaxFunctor)
    (hc : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), HEq (F.mapComp f g) (G.mapComp f g)) :
    F = G := by
  obtain ⟨⟨P, i, c⟩, hid, hi⟩ := F
  obtain ⟨⟨P', i', c'⟩, hid', hi'⟩ := G
  obtain rfl : P = P' := h
  obtain rfl : i = i' := funext fun a => (hi a).trans (hi' a).symm
  obtain rfl : @c = @c' := by
    funext a b d f g
    exact eq_of_heq (hc f g)
  rfl

variable {C : Type u₁} [Category.{v₁} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}} {k : ℕ}
  {P : ∀ c : C, Set (F.obj ⟨c⟩).carrier}

/-- The two conditions on a family of subsets are equivalent. -/
theorem isConvex_iff_isConvexFamily :
    Published5.Burnside.IsConvex F (fun b => P b.as) ↔ IsConvexFamily F P :=
  ⟨fun h _ _ _ f g a b hab ha hb => h f.toLoc g.toLoc ⟨(b, a), hab⟩ ha hb,
    fun h _ _ _ f g p hs ht => h f.as g.as p.1.2 p.1.1 p.2 hs ht⟩

/-- **The two restrictions of a diagram in the Burnside category are equal.** -/
theorem burnside_restrict_eq (hP : IsConvexFamily F P) :
    Published5.Burnside.restrict (isConvex_iff_isConvexFamily.2 hP) = restrict F P hP :=
  strictlyUnitaryLaxFunctor_ext rfl fun _ _ => heq_of_eq (Correspondence.hom_ext fun _ => rfl)

/-- A spatial refinement is determined by its little boxes. -/
theorem spatialRefinement_ext {G : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}}
    (h : F = G) {R : SpatialRefinement F k} {S : SpatialRefinement G k}
    (hB : HEq R.boxes S.boxes) : h ▸ R = S := by
  subst h
  obtain ⟨⟨m⟩, B, hm⟩ := R
  obtain ⟨⟨m'⟩, B', hm'⟩ := S
  obtain rfl : B = B' := eq_of_heq hB
  obtain rfl : @m = @m' := by
    funext x y p
    exact ContinuousMap.ext fun q => (hm p q.1 q.2).trans (hm' p q.1 q.2).symm
  rfl

/-- **The two restrictions of a spatial refinement are equal**, over the equality of the
restricted diagrams. -/
theorem refinement_restrict_eq (R : SpatialRefinement F k) (hP : IsConvexFamily F P) :
    burnside_restrict_eq hP ▸ Published5.Burnside.SpatialRefinement.restrict
      (isConvex_iff_isConvexFamily.2 hP) R = R.restrict hP :=
  spatialRefinement_ext _ HEq.rfl

/-- The map of a wedge of spheres that permutes the coordinates of each sphere. -/
def permuteCoord {X : Type u} (σ : Equiv.Perm (Fin k)) : C(Wedge X k, Wedge X k) where
  toFun := Published5.liftWedge Wedge.base (fun x q => Wedge.mk x (q ∘ σ)) fun x q ⟨j, hj⟩ =>
    Wedge.mk_eq_base x ⟨σ.symm j, by simpa using hj⟩
  continuous_toFun := continuous_quot_lift _ (continuous_sum_dom.2 ⟨continuous_sigma fun x =>
    (Wedge.continuous_mk x).comp (continuous_pi fun j => continuous_apply (σ j)), continuous_const⟩)

/-- The homeomorphism of a wedge of spheres that permutes the coordinates of each sphere. -/
def permuteWedge {X : Type u} (σ : Equiv.Perm (Fin k)) : Wedge X k ≃ₜ Wedge X k where
  toFun := permuteCoord σ
  invFun := permuteCoord σ.symm
  left_inv z := by
    induction z using Wedge.ind with
    | hbase => rfl
    | hmk x q => exact congrArg (Wedge.mk x) (funext fun j => congrArg q (σ.apply_symm_apply j))
  right_inv z := by
    induction z using Wedge.ind with
    | hbase => rfl
    | hmk x q => exact congrArg (Wedge.mk x) (funext fun j => congrArg q (σ.symm_apply_apply j))

/-- Disjoint box maps commute with permutations of the coordinates of the boxes and the spheres. -/
theorem induced_permuteWedge {A : Type*} [Finite A] {X : Type u} {Y : Type w₁} {s : A → X}
    {t : A → Y} {e e' : Config k s} {σ : Equiv.Perm (Fin k)}
    (h : ∀ a, e'.lower a = e.lower a ∘ σ ∧ e'.upper a = e.upper a ∘ σ) (z : Wedge X k) :
    induced s t e' (permuteWedge σ z) = permuteWedge σ (induced s t e z) := by
  induction z using Wedge.ind with
  | hbase => rfl
  | hmk x q =>
    change induced s t e' (Wedge.mk x (q ∘ σ)) = _
    by_cases hx : ∃ a, s a = x ∧ ∀ j, e.lower a j < q j ∧ (q j : ℝ) < e.upper a j
    · obtain ⟨a, rfl, hq⟩ := hx
      rw [induced_mk_of_mem s t e a q hq, induced_mk_of_mem s t e' a (q ∘ σ) fun j => by
        rw [(h a).1, (h a).2]
        exact hq (σ j), (h a).1, (h a).2]
      rfl
    · rw [induced_mk_of_forall_not s t e x q fun a ha hq => hx ⟨a, ha, hq⟩]
      exact induced_mk_of_forall_not s t e' x (q ∘ σ) fun a ha hq => hx ⟨a, ha, fun j => by
        have := hq (σ.symm j)
        rw [(h a).1, (h a).2] at this
        simpa using this⟩

/-- **The boxes of the two suspensions of a spatial refinement** differ by the place of the new
coordinate. -/
theorem suspendBoxes_corner_eq (R : SpatialRefinement F k) {x y : C} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) (a) :
    (R.suspendBoxes p t).lower a =
        (Published5.Burnside.SpatialRefinement.suspendBoxes R.boxes p t).lower a ∘
          finRotate (k + 1) ∧
      (R.suspendBoxes p t).upper a =
        (Published5.Burnside.SpatialRefinement.suspendBoxes R.boxes p t).upper a ∘
          finRotate (k + 1) :=
  ⟨Fin.snoc_eq_cons_rotate _ _, Fin.snoc_eq_cons_rotate _ _⟩

/-- **The diagrams of the two suspensions of a spatial refinement** are conjugate by the
homeomorphisms that move the first coordinate of the spheres to the last place. -/
theorem suspend_map_permuteWedge (R : SpatialRefinement F k) {x y : C} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) (z : Wedge (F.obj ⟨x⟩).carrier (k + 1)) :
    R.suspend.diagram.map p (t, permuteWedge (finRotate (k + 1)) z) =
      permuteWedge (finRotate (k + 1))
        ((Published5.Burnside.SpatialRefinement.suspend R).diagram.map p (t, z)) :=
  induced_permuteWedge (suspendBoxes_corner_eq R p t) z

/-- **The two homeomorphisms from the suspension of the realisation** differ by the homeomorphism of
the realisations of the two suspensions. -/
theorem realizationSuspensionHomeomorph_eq {n : ℕ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}
    (R : SpatialRefinement F k) :
    R.realizationSuspensionHomeomorph =
      (Published5.Burnside.SpatialRefinement.realizationSuspensionHomeomorph R).trans
        ((Published5.Burnside.SpatialRefinement.suspend R).realizationHomeomorph R.suspend
          (fun _ => permuteWedge (finRotate (k + 1))) (fun _ => rfl)
          (suspend_map_permuteWedge R)) := by
  refine Homeomorph.ext fun z => ?_
  induction z using Quot.ind with
  | mk z =>
    obtain ⟨z, r⟩ := z
    induction z using Hocolim.induction_on with
    | base => rfl
    | @mk x y p t a =>
      cases x with
      | star => rfl
      | vertex v =>
        change Wedge _ k at a
        induction a using Wedge.ind with
        | hbase => rfl
        | hmk x q =>
          exact congrArg (fun q => Hocolim.mk (CubePlus.extend R.suspend.diagram) p t
            (Wedge.mk x q)) (Fin.snoc_eq_cons_rotate q r)

end Links5
