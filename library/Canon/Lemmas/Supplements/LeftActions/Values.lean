import Canon.Lemmas.InfinityCat.CatElements.JointEquivalence
import Canon.Lemmas.Supplements.LeftActions.Cylinder

/-!
# Left-tensored infinity-categories and left action objects

A left action object among infinity-categories (Lurie, *Higher algebra*, Definition 4.2.2.2) is a
diagram `χ` on `N(Δᵒᵖ) × Δ¹` with two properties.  At the end `1` of `Δ¹` the functors from the
value at `[n]` to the values at its `n` intervals are jointly an equivalence.  The functors from the
value at `([n], 0)` to those at `([n], 1)` and, along the last vertex, at `([0], 0)` are jointly an
equivalence.  These diagrams are exactly the ones that classify a left-tensored infinity-category.

## Main results

* `Supplements.LeftActions.isLeftTensored_iff_functor`
* `Supplements.LeftActions.exists_isLeftTensored_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
open coCartesianArrowsOver

noncomputable section

namespace Supplements.LeftActions

section Functors

variable {K : SSet.{u}} (D : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})

/-- The functor that a diagram of infinity-categories gives an edge. -/
abbrev functorOf {x y : K _⦋0⦌} (e : Edge x y) :
    (CatInfty.obj (D.app _ ⟨x⟩)).obj ⟶ (CatInfty.obj (D.app _ ⟨y⟩)).obj :=
  (CatInfty.functor ((Ulift.edgeUp e).map D)).hom

/-- If functors associated to edges out of one vertex are jointly an equivalence, so are those that
the diagram gives these edges. -/
theorem isEquivalence_pi_functorOf {ι : Type} [Fintype ι] {s : K _⦋0⦌} {t : ι → K _⦋0⦌}
    (a : ∀ i, Edge s (t i))
    {F : ∀ i, (fibre (catElements.proj D) s : SSet.{u}) ⟶ fibre (catElements.proj D) (t i)}
    (hF : ∀ i, IsAssociatedFunctor (catElements.proj D) (a i) (F i))
    (h : IsEquivalence (Pi.lift F)) : IsEquivalence (Pi.lift fun i => functorOf D (a i)) := by
  obtain ⟨β, hβ, hc⟩ := exists_fibre_equivalence D
  have : ∀ i, Quasicategory (fibre (catElements.proj D) (t i) : SSet.{u}) := fun i => (hβ _).2.1
  refine (isEquivalence_pi_map (fun i => β (t i)) fun i => hβ _).of_comp_right ?_
  have e₁ : β s ≫ Pi.lift F = Pi.lift fun i => β s ≫ F i := Pi.hom_ext _ _ fun i => by simp
  have e₂ := (hβ s).comp h
  rw [e₁] at e₂
  rw [show (Pi.lift fun i => functorOf D (a i)) ≫ (Pi.lift fun i => Pi.π _ i ≫ β (t i)) =
      Pi.lift fun i => functorOf D (a i) ≫ β (t i) from Pi.hom_ext _ _ fun i => by simp]
  exact e₂.of_areNaturallyEquivalent (AreNaturallyEquivalent.pi_lift fun i => hc (a i) (F i) (hF i))

/-- The same for two edges. -/
theorem isEquivalence_lift_functorOf {s t t' : K _⦋0⦌} (a : Edge s t) (a' : Edge s t')
    {F : (fibre (catElements.proj D) s : SSet.{u}) ⟶ fibre (catElements.proj D) t}
    {F' : (fibre (catElements.proj D) s : SSet.{u}) ⟶ fibre (catElements.proj D) t'}
    (hF : IsAssociatedFunctor (catElements.proj D) a F)
    (hF' : IsAssociatedFunctor (catElements.proj D) a' F') (h : IsEquivalence (lift F F')) :
    IsEquivalence (lift (functorOf D a) (functorOf D a')) := by
  obtain ⟨β, hβ, hc⟩ := exists_fibre_equivalence D
  have : Quasicategory (fibre (catElements.proj D) t : SSet.{u}) := (hβ _).2.1
  have : Quasicategory (fibre (catElements.proj D) t' : SSet.{u}) := (hβ _).2.1
  refine (LanglandsTheory.isEquivalence_tensorHom (hβ t) (hβ t')).of_comp_right ?_
  have e := (hβ s).comp h
  rw [comp_lift] at e
  rw [lift_map]
  exact e.of_areNaturallyEquivalent ((hc a F hF).prod_lift (hc a' F' hF'))

end Functors

section Edges

variable {K : SSet.{u}} {x y : K _⦋0⦌}

/-- The edge of the cylinder `K × Δ¹` with the components `e` and `i ≤ j`. -/
def cylinderEdge (e : Edge x y) {i j : Fin 2} (h : i ≤ j) :
    Edge (X := K ⊗ Δ[1]) (x, stdSimplex.obj₀Equiv.symm i) (y, stdSimplex.obj₀Equiv.symm j) :=
  Edge.mk (e.edge, stdSimplex.edge 1 i j h)
    (Prod.ext e.src_eq (stdSimplex.obj₀Equiv.injective rfl))
    (Prod.ext e.tgt_eq (stdSimplex.obj₀Equiv.injective rfl))

/-- The vertices at one end of the cylinder. -/
theorem arrowEnd_app (x : K _⦋0⦌) (i : Fin 2) :
    (cylinderArrows K ≫ arrowEnd _ i).app _ x = (x, stdSimplex.obj₀Equiv.symm i) := by
  rw [cylinderArrows_arrowEnd]
  exact Prod.ext rfl (stdSimplex.obj₀Equiv.injective rfl)

/-- The edges at one end of the cylinder. -/
theorem map_arrowEnd_edge (e : Edge x y) (i : Fin 2) :
    (e.map (cylinderArrows K ≫ arrowEnd _ i)).edge = (cylinderEdge e (le_refl i)).edge := by
  rw [Edge.map_edge, cylinderArrows_arrowEnd]
  refine Prod.ext rfl (stdSimplex.objEquiv.injective ?_)
  ext k
  fin_cases k <;> rfl

/-- The edges from one end of the cylinder to the other. -/
theorem edgeAt_edge (x : K _⦋0⦌) :
    (edgeAt (cylinderArrows K) x).edge = (cylinderEdge (Edge.id x) zero_le_one).edge := by
  refine (ihomEdge_app (cylinderArrows K) x).trans ?_
  rw [MonoidalClosed.uncurry_curry]
  refine Prod.ext (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => K.map φ.op x) (Subsingleton.elim _ _))
    (stdSimplex.objEquiv.injective ?_)
  ext k
  fin_cases k <;> rfl

end Edges

variable (χ : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1 ⊗ Δ[1]) ⟶ CatInfty.{u})

/-- The functors of a diagram at the cells of the end `1`. -/
theorem isEquivalence_pi_functorOf_cells_iff (n : ℕ) :
    IsEquivalence (Pi.lift fun c : DeltaN.Cell fun _ : Fin 1 => ⦋n⦌ => functorOf χ
      ((NDelta.cellEdge _ c).map (cylinderArrows (NDelta.{u} 1) ≫ arrowEnd _ 1))) ↔
    IsEquivalence (Pi.lift fun c : DeltaN.Cell fun _ : Fin 1 => ⦋n⦌ =>
      functorOf χ (cylinderEdge (NDelta.cellEdge _ c) (le_refl 1))) :=
  ⟨isEquivalence_pi_functor_congr (congrArg (χ.app _ ⟨·⟩) (arrowEnd_app _ 1)) fun _ =>
      congrArg (χ.app _ ⟨·⟩) (map_arrowEnd_edge _ 1),
    isEquivalence_pi_functor_congr (congrArg (χ.app _ ⟨·⟩) (arrowEnd_app _ 1).symm) fun _ =>
      congrArg (χ.app _ ⟨·⟩) (map_arrowEnd_edge _ 1).symm⟩

/-- The functors of a diagram at the edges from `([n], 0)`. -/
theorem isEquivalence_lift_functorOf_edges_iff (n : ℕ) :
    IsEquivalence (lift
      (functorOf χ (edgeAt (cylinderArrows (NDelta.{u} 1)) (NDelta.pt fun _ => ⦋n⦌)))
      (functorOf χ ((NDelta.lastVertexEdge n).map
        (cylinderArrows (NDelta.{u} 1) ≫ arrowEnd _ 0)))) ↔
    IsEquivalence (lift
      (functorOf χ (cylinderEdge (Edge.id (NDelta.pt fun _ => ⦋n⦌)) zero_le_one))
      (functorOf χ (cylinderEdge (NDelta.lastVertexEdge n) (le_refl 0)))) := by
  have h₁ := congrArg (χ.app _ ⟨·⟩) (edgeAt_edge (NDelta.pt.{u} fun _ : Fin 1 => ⦋n⦌))
  have h₂ := congrArg (χ.app _ ⟨·⟩) (map_arrowEnd_edge (NDelta.lastVertexEdge.{u} n) 0)
  exact ⟨isEquivalence_lift_functor_congr h₁ h₂,
    isEquivalence_lift_functor_congr h₁.symm h₂.symm⟩

/-- The last part of the elements of a diagram is a monoidal infinity-category exactly if the
functors of the diagram at the end `1` satisfy Segal's condition. -/
theorem isDeltaMonoidal_lastPart_iff : IsDeltaMonoidal 1 (lastPart.proj (catElements.proj χ)) ↔
    ∀ n : ℕ, IsEquivalence (Pi.lift fun c : DeltaN.Cell fun _ : Fin 1 => ⦋n⦌ =>
      functorOf χ (cylinderEdge (NDelta.cellEdge _ c) (le_refl 1))) := by
  have hP := isCoCartesianFibration_catElementsProj χ
  have hpb := isPullback_lastPart (catElements.proj χ)
  have hL := isCoCartesianFibration_lastPart hP
  have := hL.1
  constructor
  · intro hT n
    obtain ⟨F, hF, hE⟩ := hT.segal fun _ => ⦋n⦌
    choose G hG using fun c => IsAssociatedFunctor.exists_of_isCoCartesianFibration hP
      ((NDelta.cellEdge (fun _ : Fin 1 => ⦋n⦌) c).map (cylinderArrows _ ≫ arrowEnd _ 1))
    refine (isEquivalence_pi_functorOf_cells_iff χ n).1 (isEquivalence_pi_functorOf χ _ hG ?_)
    have e := hE.of_areNaturallyEquivalent (AreNaturallyEquivalent.pi_lift fun c =>
      (hF c).areNaturallyEquivalent hL rfl ((hG c).of_isPullback hpb (NDelta.cellEdge _ c)))
    have h₁ : (Pi.lift fun c => (fibreIsoOfIsPullback hpb (NDelta.pt fun _ => ⦋n⦌)).hom ≫ G c ≫
        (fibreIsoOfIsPullback hpb (NDelta.corolla 1)).inv) =
      (fibreIsoOfIsPullback hpb _).hom ≫ Pi.lift G ≫
        Pi.lift fun c => Pi.π _ c ≫ (fibreIsoOfIsPullback hpb (NDelta.corolla 1)).inv :=
      Pi.hom_ext _ _ fun c => by
        rw [Pi.lift_π, Category.assoc, Category.assoc, Pi.lift_π, ← Category.assoc (Pi.lift G),
          Pi.lift_π]
    rw [h₁] at e
    have := hP.1
    exact (isEquivalence_pi_map _ fun _ => isEquivalence_of_isIso _).of_comp_right
      ((isEquivalence_of_isIso _).of_comp_left e)
  · refine fun h => ⟨hL, fun I => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, I = fun _ => ⦋n⦌ :=
      ⟨(I 0).len, funext fun k => by rw [Subsingleton.elim k 0]⟩
    choose F hF using fun c => IsAssociatedFunctor.exists_of_isCoCartesianFibration hP
      ((NDelta.cellEdge (fun _ : Fin 1 => ⦋n⦌) c).map (cylinderArrows _ ≫ arrowEnd _ 1))
    exact exists_isAssociatedFunctor_of_isPullback hpb (NDelta.cellEdge _) F hF
      (isEquivalence_pi_lift_of_functor _ _ ((isEquivalence_pi_functorOf_cells_iff χ n).2 (h n)) hF)

/-- **Left-tensored infinity-categories are classified by the left action objects.**  Let the map
`r` over `p` be classified by a diagram `χ` of infinity-categories.  It is a left-tensored
infinity-category exactly if `χ` is a left action object. -/
theorem isLeftTensored_iff_functor {T M : SSet.{u}} {p : T ⟶ NDelta.{u} 1} {r : M ⟶ T}
    (h : IsAssociatedMap (catElements.proj χ) p r) (hr : InfinityCat.IsIsofibration r) :
    IsLeftTensored p r ↔
      (∀ n : ℕ, IsEquivalence (Pi.lift fun c : DeltaN.Cell fun _ : Fin 1 => ⦋n⦌ =>
        functorOf χ (cylinderEdge (NDelta.cellEdge _ c) (le_refl 1)))) ∧
      ∀ n : ℕ, IsEquivalence (lift
        (functorOf χ (cylinderEdge (Edge.id (NDelta.pt fun _ => ⦋n⦌)) zero_le_one))
        (functorOf χ (cylinderEdge (NDelta.lastVertexEdge n) (le_refl 0)))) := by
  have hP := isCoCartesianFibration_catElementsProj χ
  rw [isLeftTensored_iff hP h hr, isDeltaMonoidal_lastPart_iff]
  refine and_congr_right fun _ => forall_congr' fun n => ⟨?_, fun hE => ?_⟩
  · rintro ⟨G, H, hG, hH, hE⟩
    exact (isEquivalence_lift_functorOf_edges_iff χ n).1
      (isEquivalence_lift_functorOf χ _ _ hG hH hE)
  · obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hP
      (edgeAt (cylinderArrows (NDelta.{u} 1)) (NDelta.pt fun _ => ⦋n⦌))
    obtain ⟨H, hH⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hP
      ((NDelta.lastVertexEdge n).map (cylinderArrows (NDelta.{u} 1) ≫ arrowEnd _ 0))
    exact ⟨G, H, hG, hH, isEquivalence_lift_of_functor _ _ _
      ((isEquivalence_lift_functorOf_edges_iff χ n).2 hE) hG hH⟩

/-- **A diagram of infinity-categories classifies a left-tensored infinity-category exactly if it is
a left action object.** -/
theorem exists_isLeftTensored_iff :
    (∃ (T M : SSet.{u}) (p : T ⟶ NDelta.{u} 1) (r : M ⟶ T),
      IsLeftTensored p r ∧ IsAssociatedMap (catElements.proj χ) p r) ↔
      (∀ n : ℕ, IsEquivalence (Pi.lift fun c : DeltaN.Cell fun _ : Fin 1 => ⦋n⦌ =>
        functorOf χ (cylinderEdge (NDelta.cellEdge _ c) (le_refl 1)))) ∧
      ∀ n : ℕ, IsEquivalence (lift
        (functorOf χ (cylinderEdge (Edge.id (NDelta.pt fun _ => ⦋n⦌)) zero_le_one))
        (functorOf χ (cylinderEdge (NDelta.lastVertexEdge n) (le_refl 0)))) := by
  have := quasicategory_nDelta_one.{u}
  have hP := isCoCartesianFibration_catElementsProj χ
  refine ⟨fun ⟨T, M, p, r, hr, h⟩ => (isLeftTensored_iff_functor χ h hr.isIsofibration).1 hr,
    fun h => ⟨_, _, _, _, ?_, transportArrows.isAssociatedMap_target hP⟩⟩
  exact (isLeftTensored_iff_functor χ (transportArrows.isAssociatedMap_target hP)
    (transportArrows.isIsofibration_target hP)).2 h

end Supplements.LeftActions
