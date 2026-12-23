import Canon.Lemmas.CobordismProgram.CalabiYau.DiscModel
import Canon.Lemmas.CobordismProgram.CalabiYau.RingLift
import Canon.Lemmas.CobordismProgram.CalabiYau.RoundDiscs.Base
import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.Lemmas.HigherFusion.Condensation.DiscreteTargets
import Canon.Lemmas.StandardForms.AnySize.FamilyValues

/-!
# Families of endomorphisms of the free module of rank one

For a commutative monoid `M`, the target `CobordismProgram.ringTarget M` has one object and one
1-morphism, the free module of rank one, and its 2-morphisms are the elements of `M`. A family of
endomorphisms of the unit of this target is determined by its elements over the vertices of the
base. Over a path connected base any two round discs are joined by moving discs, so a value that
depends only on the component of a disc is the same for all discs.

## Main results

* `StandardForms.AnySize.bijective_traceCell`: the endomorphisms of the unit are the elements
  of `M`.
* `StandardForms.AnySize.traceFamily_ext`: families with the same elements over all vertices are
  equal.
* `StandardForms.AnySize.subsingleton_π₀_roundDiscs`: over a path connected base the round discs
  are connected.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Bundle CobordismProgram
open CobordismLurie (liftGamma liftSSet)
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace StandardForms.AnySize

variable {M : Type w} [CommMonoid M]

/-- The endomorphisms of the unit are the traces. -/
theorem bijective_traceCell : Function.Bijective (traceCell (M := M)) := by
  have hm : cellTop.2.unop = fun _ => ⦋1⦌ := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have hb := boxSubmonoid.eval_corner_bijective (A := Additive M) hm
  have key : ∀ r : M, boxSubmonoid.eval (A := Additive M) (m := cellTop.2.unop) (fun _ => 0)
      (fun _ => Fin.last _) ((show Fin 1 → boxSubmonoid (Additive M) cellTop.2.unop from
        traceCell r) 0) = Additive.ofMul r := by
    intro r
    show (if ∀ i, (GridVertex.map cellTopToSquare fun _ => 0) i <
      (GridVertex.map cellTopToSquare fun _ => Fin.last _) i then Additive.ofMul r else 0) = _
    exact if_pos (Fin.forall_fin_two.2 ⟨by decide, by decide⟩)
  constructor
  · intro r r' h
    exact Additive.ofMul.injective ((key r).symm.trans ((congrArg (fun u => boxSubmonoid.eval
      (A := Additive M) (m := cellTop.2.unop) (fun _ => 0) (fun _ => Fin.last _)
        ((show Fin 1 → boxSubmonoid (Additive M) cellTop.2.unop from u) 0)) h).trans (key r')))
  · intro u
    refine ⟨(boxSubmonoid.eval (A := Additive M) (m := cellTop.2.unop) (fun _ => 0)
      (fun _ => Fin.last _) ((show Fin 1 → boxSubmonoid (Additive M) cellTop.2.unop from u) 0)).toMul,
      funext fun (n : Fin 1) => hb.1 ?_⟩
    obtain rfl : n = 0 := Subsingleton.elim _ _
    exact key _

/-- Two families of endomorphisms of the unit with the same endomorphism over each vertex are
equal. -/
theorem traceFamily_ext {K : SSet.{w}}
    {φ ψ : (coherentNat ((Functor.const (Ends × UnitalArrowShape)).obj K)
      (unitalCellIndex ⋙ Functor.uncurry.obj (CobordismProgram.ringTarget M))) _⦋0⦌}
    (h : ∀ k : K _⦋0⦌, (familyAt (CobordismProgram.ringTarget M) discTop k).app _ φ =
      (familyAt (CobordismProgram.ringTarget M) discTop k).app _ ψ) : φ = ψ := by
  refine Subtype.ext (HigherFusion.coherentFamily_ext_of_evalAt (V := unitalCellIndex ⋙
    Functor.uncurry.obj (CobordismProgram.ringTarget M) ⋙ (evaluation _ _).obj (op ⦋0⦌))
      φ.2 ψ.2 fun d x => ?_)
  by_cases hd : d.1 ≠ none ∨ d.2.obj.2 ≠ none
  · obtain ⟨i, hi⟩ := exists_len_eq_zero d hd
    exact NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun p =>
      CobordismProgram.ringTarget.eq_of_len_eq_zero hi (L := L) _ _)
  · obtain rfl : d = discTop := by
      obtain ⟨b, ⟨g, a⟩, hw⟩ := d
      push Not at hd
      obtain ⟨rfl, rfl⟩ := hd
      obtain rfl : g = 1 := by simpa using hw
      rfl
    exact SSet.yonedaEquiv.injective (h x)

/-- The endomorphism of the trace `r` over a vertex is `r`. -/
theorem familyAt_traceCellFaces {K : SSet.{w}} (r : M) (k : K _⦋0⦌) :
    (familyAt (CobordismProgram.ringTarget M) discTop k).app _
      (coherentNat.ofNatTrans (traceCellFaces r)) = traceCell r := by
  refine (coherentNat.evalAt_ofNatTrans (traceCellFaces r (K := K)) discTop k).trans ?_
  show ((Functor.uncurry.obj (CobordismProgram.ringTarget M)).map (topHom discTop)).app _
    (traceCell r) = _
  rw [show topHom discTop = 𝟙 cellTop from Prod.ext rfl (squareIndex.map_id _),
    CategoryTheory.Functor.map_id]
  rfl

/-- Below the 2-morphisms there is only the unit, so coherent transformations are equal there. -/
theorem subsingleton_coherentNat_ringTarget {D : Type} [SmallCategory D] (F : D ⥤ SSet.{w})
    (Φ : D ⥤ SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ) :
    Subsingleton ((coherentNat F (Φ ⋙ Functor.uncurry.obj
      (CobordismProgram.ringTarget M ⋙ truncation 1 1))).obj L) :=
  ⟨fun _ _ => Subtype.ext (funext fun _ => funext fun _ => NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => CobordismProgram.ringTarget.eq_of_len_eq_zero
      (d := (_, _)) (i := (1 : Fin 2)) rfl _ _))⟩

section Connected

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]

/-- Over a path connected base any two round discs are joined by moving discs. -/
theorem subsingleton_π₀_roundDiscs [PathConnectedSpace X] :
    Subsingleton (SSet.π₀ (roundDiscs E : SSet.{0})) := by
  refine ⟨fun a b => isWeakEquivalence_roundDiscsBase.bijective_mapπ₀.1 ?_⟩
  induction SSet.mapπ₀ (roundDiscsBase E) a with | _ x
  induction SSet.mapπ₀ (roundDiscsBase E) b with | _ y
  obtain ⟨σ, hx, hy⟩ := (extSing.exists_edge_iff_joined ((show C(ExtSimplex 0, X) from x)
    (ExtSimplex.vertex 0)) ((show C(ExtSimplex 0, X) from y) (ExtSimplex.vertex 0))).2
      (PathConnectedSpace.joined _ _)
  have h : ∀ z : C(ExtSimplex 0, X), ContinuousMap.const _ (z (ExtSimplex.vertex 0)) = z := fun z =>
    ContinuousMap.ext fun s => congrArg z (ExtSimplex.eq_vertex_zero s).symm
  exact SSet.π₀.sound (.mk σ
    ((extSing_δ_one_edge σ).trans ((congrArg (ContinuousMap.const _) hx).trans (h x)))
    ((extSing_δ_zero_edge σ).trans ((congrArg (ContinuousMap.const _) hy).trans (h y))))

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- There is a round disc. -/
theorem exists_roundDisc [Nonempty X] : Nonempty ((roundDiscs E : SSet.{0}) _⦋0⦌) := by
  obtain ⟨p⟩ := ‹Nonempty X›
  have := FiniteDimensional.of_finrank_eq_succ (RoundDiscs.finrank_fibre (E := E) p)
  exact ⟨modelDisc p ((stdOrthonormalBasis ℝ (E p)).reindex (finCongr (RoundDiscs.finrank_fibre p)))⟩

end Connected

/-- A map from a lifted connected space to a discrete one is constant. -/
theorem app_eq_of_subsingleton_π₀ {K : SSet.{0}} [Subsingleton (SSet.π₀ K)] {S : Type w}
    (h : liftSSet.{w} K ⟶ discrete.obj S) (k k' : K _⦋0⦌) :
    h.app (op ⦋0⦌) (ULift.up k) = h.app (op ⦋0⦌) (ULift.up k') := by
  let v (L : SimplexCategoryᵒᵖ) (p : K.obj L) : S := h.app L (ULift.up p)
  have hv : ∀ {L L' : SimplexCategoryᵒᵖ} (g : L ⟶ L') (p : K.obj L), v L' (K.map g p) = v L p :=
    fun {L} _ g p => NatTrans.naturality_apply h g (@ULift.up.{w, 0} (K.obj L) p)
  let q : K ⟶ discrete.obj Prop :=
    { app := fun L => ↾fun p => v L p = v _ k'
      naturality := fun L L' g => ConcreteCategory.hom_ext _ _ fun p =>
        congrArg (fun s => s = v _ k') (hv g p) }
  exact (congrArg (discreteHomEquiv q) (Subsingleton.elim (SSet.π₀.mk k) (SSet.π₀.mk k'))).mpr rfl

end StandardForms.AnySize
