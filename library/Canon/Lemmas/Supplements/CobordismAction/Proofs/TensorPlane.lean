import Canon.FusionFieldTheory.Proofs.Extension.ArrowTarget
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.Supplements.CobordismAction.Proofs.ForcedSquares

/-!
# The plane of tensor factors and morphisms

Fix all indices of a `Γ`-object but the number of tensor factors and the first direction.  This is
a bisimplicial space whose edges are objects, composed by their tensor product, and whose squares
are morphisms.  For a target with duals its rows are complete Segal spaces and all its edges are
adjointable, whatever the other indices.  So two cancelling configurations of bordisms force a
duality of objects in every theory.

## Main definitions

* `CobordismSingularities.tensorPlane`

## Main results

* `CobordismSingularities.isAdjointable_tensorPlane`
* `CobordismSingularities.isUnitSquare_tensorPlane`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra CobordismLow
open SSet.modelCategoryQuillen SemiCartesianMonoidalCategory
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace CobordismSingularities

variable {N : ℕ}

/-- The bisimplicial space of a `Γ`-object with level `(n, a)` over `n` tensor factors and with `a`
in the first direction, the other indices those of `k`. -/
def tensorPlane (k : Fin (N + 1) → SimplexCategory) :
    (SegalGamma ⥤ NUpleSimplicialSpace.{0} (N + 1)) ⥤
      SimplicialObject (SimplicialObject SSet.{0}) :=
  (Functor.whiskeringLeft _ _ _).obj SegalGamma.ofSimplex ⋙
    (Functor.whiskeringRight _ _ _).obj ((Functor.whiskeringLeft _ _ _).obj (sliceFunctor 0 k).op)

variable (k : Fin (N + 1) → SimplexCategory) {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (N + 1)}

/-- The rows are complete Segal spaces. -/
theorem isCompleteSegalSpace_tensorPlane_row (hC : IsSymmetricMonoidalComplete C)
    (a : SimplexCategoryᵒᵖ) : IsCompleteSegalSpace (((tensorPlane k).obj C).obj a) :=
  FusionFieldTheory.isCompleteSegalSpace_slice (hC.2 (SegalGamma.ofSimplex.obj a)) 0 k

/-- The columns are Segal spaces, composed by the tensor product. -/
theorem isSegalSpace_tensorPlane_column (hC : IsSymmetricMonoidalComplete C)
    (b : SimplexCategoryᵒᵖ) : IsSegalSpace ((tensorPlane k).obj C ⋙ (evaluation _ _).obj b) :=
  hC.1.isSegalSpace_ofSimplex_comp_evaluation (fun m K => (hC.2 m).2.1 K.unop)
    ((sliceFunctor 0 k).obj b.unop)

/-- Surjective changes of indices act on injectively fibrant diagrams by fibrations. -/
theorem fibration_map_of_epi {M : ℕ} {Z : Local.Diagram M} (hF : Canon.IsInjectivelyFibrant Z)
    {d d' : Local.Index M} (f : d ⟶ d') [Epi f] : Fibration (Z.map f) := by
  have : Mono (Local.corepMap f) := (NatTrans.mono_iff_mono_app _).2 fun d =>
    (NatTrans.mono_iff_mono_app _).2 fun l => (mono_iff_injective _).2 fun g g' e =>
      (cancel_epi f).1 e
  exact (fibration_iff _).2
    (((fibrations SSet).arrow_mk_iso_iff (Arrow.isoMk (mapSpace.evalCorep _ Z)
      (mapSpace.evalCorep _ Z) (mapSpace.precomp_corepMap f Z).symm)).1
      ((fibration_iff _).1 (Canon.mapSpace.fibration_precomp (Local.corepMap f) hF)))

/-- Over no tensor factor the ends of edges are chosen freely. -/
theorem rlp_tensorPlane {Z : Local.Diagram (N + 1)} (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) (j : Fin 2) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((((tensorPlane k).obj (Functor.curry.obj Z)) _⦋0⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op) := by
  let Y := (tensorPlane k).obj (Functor.curry.obj Z)
  let s : op ⦋1⦌ ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op
  have : IsSplitEpi s := ⟨⟨⟨(SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op, by
    rw [← op_comp]; exact congrArg Quiver.Hom.op (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)⟩⟩⟩
  have hfib : Fibration ((Y _⦋0⦌).map s) := fibration_map_of_epi hF
    ((Prod.sectR (C := SegalGamma) (0 : ℕ) _).map ((sliceFunctor 0 k).op.map s))
  have hp : ∀ b, IsWeakEquivalence (toUnit ((Y _⦋0⦌).obj b)) := fun b =>
    hZ.1.isWeakEquivalence_toUnit_obj_zero ((sliceFunctor 0 k).op.obj b)
  have hw : IsWeakEquivalence ((Y _⦋0⦌).map s) :=
    .of_comp_right (hp _) ((congrArg IsWeakEquivalence (toUnit_unique _ _)).mp (hp _))
  have : SSet.KanComplex ((Y _⦋0⦌) _⦋1⦌) := hF.kanComplex_obj _
  have : SSet.KanComplex ((Y _⦋0⦌) _⦋0⦌) := hF.kanComplex_obj _
  exact ((Bridge.isWeakEquivalence_iff _).2 hw).rlp_of_fibration

/-- The 1- and 2-morphisms of the bar construction. -/
theorem cells_one_deloopingSpace (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (N + 1)) :
    (deloopingSpace C).cells 1 = (tensorPlane (zeroIndex (N + 1))).obj C := by
  have h : cellIndexFunctor 1 (N + 2) ⋙ unconsFunctor (N + 1) =
      (𝟭 _).prod (sliceFunctor 0 (zeroIndex (N + 1))) :=
    congrArg (Functor.prod' (CategoryTheory.Prod.fst SimplexCategory SimplexCategory))
      (show cellIndexFunctor 1 (N + 2) ⋙ Functor.pi' (fun j : Fin (N + 1) =>
          Pi.eval (fun _ : Fin (N + 2) => SimplexCategory) j.succ) =
        CategoryTheory.Prod.snd _ _ ⋙ sliceFunctor 0 (zeroIndex (N + 1)) from
          Functor.pi_ext _ _ (Fin.cases rfl fun _ => rfl))
  refine Eq.trans ?_ (Functor.curry_obj_uncurry_obj _)
  change Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
    (cellIndexFunctor 1 (N + 2) ⋙ unconsFunctor (N + 1)).op ⋙
      (prodOpEquiv SimplexCategory).functor ⋙ Functor.uncurry.obj (SegalGamma.ofSimplex ⋙ C)) = _
  rw [h]
  rfl

/-- The degeneracies in all directions but the first. -/
def sliceToZero : sliceFunctor 0 k ⟶ sliceFunctor 0 (zeroIndex (N + 1)) :=
  NatTrans.pi' (Fin.cases (𝟙 (𝟭 SimplexCategory)) fun j =>
    ((Functor.const SimplexCategory).map ((k j.succ).const ⦋0⦌ 0)))

/-- **The objects of a target with duals are adjointable**, whatever the other indices: up to paths
they are degenerate in the other directions. -/
theorem isAdjointable_tensorPlane {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (N + 1)}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) (hB : IsSymmetricMonoidalComplete B)
    (F : C ⟶ B) (hF : ∀ m K, IsWeakEquivalence ((F.app m).app K))
    (f : levelPoint ((tensorPlane k).obj B) 1) : IsAdjointable ((tensorPlane k).obj B) f := by
  let Y := (tensorPlane (zeroIndex (N + 1))).obj C
  have hA := hD.1
  unfold AdmitsAdjoints at hA
  rw [cells_one_deloopingSpace] at hA
  -- without further indices
  have key : ∀ g : levelPoint Y 1, IsAdjointable Y g := fun g => by
    refine ⟨Set.univ, trivial, fun g _ => ?_⟩
    have path : ∀ {x : HoArrow (Y _⦋1⦌)}, x.IsIso → SSet.π₀.mk x.src = SSet.π₀.mk x.tgt :=
      fun hx => π₀_eq_of_isIso_arrow (isCompleteSegalSpace_tensorPlane_row _ hC _) _ hx
    obtain ⟨⟨l, ω, hω, -, e, he, hs, ht⟩, ⟨r, ω', hω', ⟨e', he', hs', ht'⟩, -⟩⟩ := hA g
    have h := path he
    have h' := path he'
    rw [hs, ht] at h
    rw [hs', ht'] at h'
    exact ⟨⟨ω', hω', h'.symm, trivial⟩, ω, hω, h.symm, trivial⟩
  let φ : Y ⟶ (tensorPlane k).obj B := (tensorPlane (zeroIndex (N + 1))).map F ≫
    Functor.whiskerLeft (SegalGamma.ofSimplex ⋙ B)
      ((Functor.whiskeringLeft _ _ SSet.{0}).map (NatTrans.op (sliceToZero k)))
  have hφ : IsWeakEquivalence ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)) :=
    (hF _ _).comp (CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular (i := 0)
      (fun l => (hB.2 (1 : ℕ)).1.2 0 l) ((sliceToZero k).app ⦋0⦌)
      (fun m hm => absurd hm (Fin.not_lt_zero m)) rfl rfl)
  obtain ⟨u, hu⟩ := hφ.bijective_mapπ₀.2 (SSet.π₀.mk f)
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective u
  rw [SSet.mapπ₀_mk] at hu
  exact ((key t).map φ).congr hu

/-- **Two configurations force a duality of objects.**  Every theory with values in a target with
duals sends the corner of two cancelling configurations, over one and two tensor factors, to the
unit of an adjunction, that is, to a coevaluation of two dual objects. -/
theorem isUnitSquare_tensorPlane (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} (N + 1)} (f : T ⟶ Functor.curry.obj (Local.model C))
    {z z' : levelPoint ((tensorPlane k).obj T) 3}
    {U V U' V' : ((((tensorPlane k).obj T) _⦋2⦌) _⦋1⦌) _⦋0⦌}
    {s s' : ((((tensorPlane k).obj T) _⦋1⦌) _⦋2⦌) _⦋0⦌} (h : IsConfiguration 1 2 2 0 z U V s)
    (h' : IsConfiguration 2 1 0 2 z' U' V' s')
    (hj : AreCornersJoined (((((tensorPlane k).obj T).δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) U')
      (((((tensorPlane k).obj T).δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) U)
      (triangleOf _ z' 0 1 2) (triangleOf _ z 1 2 3)) :
    IsUnitSquare
      (fun a => (isCompleteSegalSpace_tensorPlane_row k
        (Local.isSymmetricMonoidalComplete_curry_model hC) a).1)
      (isSegalSpace_tensorPlane_column k (Local.isSymmetricMonoidalComplete_curry_model hC))
      (((((tensorPlane k).map f).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
        (((((tensorPlane k).obj T).δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) U))
      (mapPoint ((tensorPlane k).map f) (triangleOf _ z 1 2 3)) := by
  have hM := Local.isSymmetricMonoidalComplete_curry_model hC
  refine isUnitSquare_of_configurations _ _
    (rlp_tensorPlane k (Local.isInjectivelyFibrant_model
      (Local.isTarget_of_isSymmetricMonoidalComplete hC)) hM)
    (isCompleteSegalSpace_tensorPlane_row k hM)
    (isAdjointable_tensorPlane k hC hD hM (Functor.currying.unitIso.hom.app C ≫
      Functor.curry.map (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))) fun m K => ?_)
    ((tensorPlane k).map f) h h' hj
  exact (isWeakEquivalence_of_isIso _).comp ((Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ (m, K)))

end CobordismSingularities
