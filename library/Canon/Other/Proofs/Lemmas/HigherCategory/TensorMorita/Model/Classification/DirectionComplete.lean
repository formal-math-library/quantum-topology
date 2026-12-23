import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ClassificationHom
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DirectionEnds
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ObjectComponents

/-!
# Completeness in later directions

In an `n`-fold Segal space a direction over a vanishing earlier index is constant, hence complete,
and degenerate objects meet every component there. The spaces of morphisms of an injectively
fibrant space are Segal spaces along each direction along which it is one.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.MultiSimplicialSpace

variable {n : ℕ} {Z : MultiSimplicialSpace.{u} n}

/-- In an `n`-fold Segal space a direction over a vanishing earlier index is complete: it is
constant. -/
theorem isCompleteSegalSpace_direction_of_zero (hZ : Z.IsNFoldSegalSpace) {i j : Fin n}
    (hji : j < i) (k : MultiSimplex n) (hk : k j = ⦋0⦌) :
    (Z.direction i k).IsCompleteSegalSpace := by
  let K := Z.obj (op ((directionFunctor i k).obj ⦋0⦌))
  let F : (Functor.const SimplexCategoryᵒᵖ).obj K ⟶ Z.direction i k :=
    { app := fun a ↦ Z.map ((directionFunctor i k).map (SimplexCategory.const a.unop ⦋0⦌ 0)).op
      naturality := fun a b f ↦ by
        refine (Category.id_comp _).trans (Eq.trans ?_ (Z.map_comp _ _))
        refine congrArg Z.map (Eq.trans ?_ (op_comp ..))
        exact congrArg Quiver.Hom.op ((congrArg (directionFunctor i k).map
          (Subsingleton.elim _ _)).trans ((directionFunctor i k).map_comp _ _)) }
  refine (isCompleteSegalSpace_const K (hZ.isKan _)).of_levelwise (F := F) (fun a ↦ ?_)
    fun _ ↦ hZ.isKan _
  refine isWeakEquivalence_map_of_zero hZ (i := j) _ ?_ ?_ fun l hl ↦ ?_
  · exact (directionFunctor_obj_of_ne hji.ne _).trans hk
  · exact (directionFunctor_obj_of_ne hji.ne _).trans hk
  · have hne : l ≠ i := (hl.trans_lt hji).ne
    exact ⟨_, (directionFunctor_map_of_ne hne _).trans (eqToHom_trans _ _)⟩

/-- Where degeneracy is a weak equivalence, objects meeting every component give vertices meeting
every component. -/
theorem exists_π₀_mk_degenerate {k : MultiSimplex n}
    (h : IsWeakEquivalence (Z.map (MultiSimplex.toZero k).op)) {S : Set Z.Object}
    (hS : ∀ z : Z.Object, ∃ x ∈ S, SSet.π₀.mk x = SSet.π₀.mk z) (v : (Z.obj (op k)) _⦋0⦌) :
    ∃ x ∈ S, SSet.π₀.mk (degenerate x k) = SSet.π₀.mk v := by
  obtain ⟨c, hc⟩ := h.bijective_mapπ₀.2 (SSet.π₀.mk v)
  obtain ⟨z, rfl⟩ := c.mk_surjective
  obtain ⟨x, hx, e⟩ := hS z
  refine ⟨x, hx, ((SSet.mapπ₀_mk (Z.map (MultiSimplex.toZero k).op) x).symm.trans ?_).trans hc⟩
  exact congrArg (SSet.mapπ₀ _) e

/-- A direction only depends on the other indices. -/
theorem direction_congr (Z : MultiSimplicialSpace.{u} n) (i : Fin n) {k k' : MultiSimplex n}
    (h : ∀ l, l ≠ i → k l = k' l) : Z.direction i k = Z.direction i k' := by
  rw [← direction_update Z i k ⦋0⦌, ← direction_update Z i k' ⦋0⦌]
  refine congrArg (Z.direction i) (funext fun l ↦ ?_)
  by_cases hl : l = i
  · subst hl
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hl, Function.update_of_ne hl, h l hl]

/-- Degeneracy onto an index of zeros is an isomorphism. -/
theorem isWeakEquivalence_map_toZero_of_eq_zero (Z : MultiSimplicialSpace.{u} n)
    {k : MultiSimplex n} (h : ∀ l, k l = ⦋0⦌) :
    IsWeakEquivalence (Z.map (MultiSimplex.toZero k).op) := by
  obtain rfl : k = MultiSimplex.zero n := funext h
  have : IsIso (MultiSimplex.toZero (MultiSimplex.zero n)) :=
    (isIso_pi_iff _).2 fun l ↦ by
      exact ⟨𝟙 (⦋0⦌ : SimplexCategory), Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _,
        Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _⟩
  exact IsWeakEquivalence.of_isIso _

/-- In an `n`-fold Segal space degeneracy is a weak equivalence where the first index vanishes. -/
theorem isWeakEquivalence_map_toZero {Z : MultiSimplicialSpace.{u} (n + 1)}
    (hZ : Z.IsNFoldSegalSpace) {k : MultiSimplex (n + 1)} (hk : k 0 = ⦋0⦌) :
    IsWeakEquivalence (Z.map (MultiSimplex.toZero k).op) := by
  refine isWeakEquivalence_map_of_zero hZ _ (i := 0) hk rfl fun l hl ↦ ?_
  obtain rfl := Fin.le_zero_iff.1 hl
  have : Subsingleton (k 0 ⟶ MultiSimplex.zero (n + 1) 0) := by
    rw [hk]
    exact inferInstanceAs (Subsingleton ((⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌))
  exact ⟨hk, Subsingleton.elim _ _⟩

variable {X : MultiSimplicialSpace.{u} (n + 1)}

/-- Where degeneracy is a weak equivalence on the lines over the objects, the points of objects
meeting every component meet every component there. -/
theorem exists_π₀_mk_objectPoint {j : Fin n} {k : MultiSimplex n}
    (h : IsWeakEquivalence (X.map (MultiSimplex.toZero
      ((directionFunctor j.succ ((MultiSimplex.cons n).obj (⦋0⦌, k))).obj ⦋0⦌)).op))
    {S : Set X.Object} (hS : ∀ z : X.Object, ∃ x ∈ S, SSet.π₀.mk x = SSet.π₀.mk z)
    (v : ((laterLine j k X ⦋0⦌) _⦋0⦌) _⦋0⦌) :
    ∃ x ∈ S, SSet.π₀.mk (SimplicialSpace.pointVertex (objectPoint x)) = SSet.π₀.mk v := by
  obtain ⟨x, hx, e⟩ := exists_π₀_mk_degenerate h hS v
  refine ⟨x, hx, (congrArg SSet.π₀.mk ?_).trans e⟩
  refine Eq.trans ?_ (SSet.yonedaEquiv_const
    (degenerate x ((directionFunctor j.succ ((MultiSimplex.cons n).obj (⦋0⦌, k))).obj ⦋0⦌)))
  rfl

/-- The spaces of morphisms are Segal along a direction along which the space itself is, at the
first indices zero and one. -/
theorem isSegalSpace_direction_hom (hX : IsInjectivelyFibrant X) {j : Fin n} {k : MultiSimplex n}
    (h₀ : (laterLine j k X ⦋0⦌).IsSegalSpace) (h₁ : (laterLine j k X ⦋1⦌).IsSegalSpace)
    (x y : X.Object) : ((Hom x y).direction j k).IsSegalSpace :=
  .of_isPullback (isPullback_homLine x y)
    (SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration
        (isInjectiveFibration_endsMap j k hX))
    (isDiscretelyFibrant_direction hX _ _) SimplicialSpace.isDiscretelyFibrant_point
    (isDiscretelyFibrant_endsBase hX) h₁
    (isCompleteSegalSpace_const (discreteSSet PUnit) inferInstance).toIsSegalSpace
    (isSegalSpace_endsBase hX h₀)

/-- The spaces of morphisms of a space which is Segal along a later direction are so along the
corresponding one. -/
theorem isSegalAlong_hom (hX : IsInjectivelyFibrant X) {j : Fin n} (h : IsSegalAlong j.succ X)
    (x y : X.Object) : IsSegalAlong j (Hom x y) where
  isDiscretelyFibrant k := isDiscretelyFibrant_direction (isInjectivelyFibrant_hom x y hX) j k
  isSegalSpace _ := isSegalSpace_direction_hom hX (h.isSegalSpace _) (h.isSegalSpace _) x y

/-- A space which is Segal along the first direction has Segal lines in it. -/
theorem IsSegalAlong.isSegalSpace_slice (h : IsSegalAlong (0 : Fin (n + 1)) X)
    (k : (MultiSimplex n)ᵒᵖ) : SimplicialSpace.IsSegalSpace (X.slice.flip.obj k) :=
  (h.isSegalSpace ((MultiSimplex.cons n).obj (⦋0⦌, k.unop))).of_levelwise
    (F := ((directionFirstIso X).app (op ((MultiSimplex.cons n).obj (⦋0⦌, k.unop)))).inv)
    (fun a ↦ @IsWeakEquivalence.of_isIso _ _ _ (((directionFirstIso X).app
      (op ((MultiSimplex.cons n).obj (⦋0⦌, k.unop)))).symm.app a).isIso_hom)
    fun a ↦ @kanComplex_of_iso _ _ (((directionFirstIso X).app
      (op ((MultiSimplex.cons n).obj (⦋0⦌, k.unop)))).symm.app a) ((h.isSegalSpace _).isKan a)

end Canon.MultiSimplicialSpace
