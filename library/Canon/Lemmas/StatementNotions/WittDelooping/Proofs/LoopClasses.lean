import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Assembly.Delooping
import Canon.Lemmas.StatementNotions.Supercohomology.Loops.Product
import Canon.Lemmas.StatementNotions.WittDelooping.Proofs.LoopSpace

/-!
# Classes of maps to the loops of a superspace

The classes of maps from `X` to the loops of a superspace at a fixed point are the automorphisms of
the constant map from `X`.  They are natural in all maps up to coherent homotopy.  So they commute
for every `X` if they do so for one universal pair of maps.

## Main definitions

* `StatementNotions.autEquiv`: the classes of maps to the loops as automorphisms.

## Main results

* `StatementNotions.autEquiv_mapSpacePre`, `StatementNotions.autEquiv_comp`: they are natural.
* `StatementNotions.commute_aut_constMap`: they commute if those of a universal pair do.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  HigherCat HigherFusion FurtherProofs
open CobordismProgram (loopToHoPullback isIso_loopToHoPullback lift_const_loopEval)
open MultifusionClassification (mapSpaceComp)
open SSet (loopEval whiskerRight_loopLift_loopEval)

noncomputable section

namespace StatementNotions

section Edges

universe u

variable {Y : SSet.{u}} (ℓ : 𝟙_ SSet.{u} ⟶ Y)

/-- A loop as a map from the interval. -/
def loopPath (ω : (SSet.SymmetricSpectrum.loopLevel Y ℓ) _⦋0⦌) : Δ[1] ⟶ Y :=
  CartesianMonoidalCategory.lift (SSet.const ω) (𝟙 _) ≫ loopEval

theorem δ_loopPath (ω : (SSet.SymmetricSpectrum.loopLevel Y ℓ) _⦋0⦌) (i : Fin 2) :
    Y.δ i (SSet.yonedaEquiv (loopPath ℓ ω)) = ℓ.app _ PUnit.unit := by
  have h : SSet.stdSimplex.δ i ≫ loopPath ℓ ω = SSet.const ω ≫ toUnit _ ≫ ℓ := by
    rw [← lift_const_loopEval ℓ i.rev, loopPath, ← Category.assoc, comp_lift, ← Category.assoc,
      comp_lift, SSet.comp_const, SSet.comp_const, Category.comp_id, Category.comp_id]
    refine congrArg (fun f => CartesianMonoidalCategory.lift (SSet.const ω) f ≫ loopEval) ?_
    match i with
    | 0 => exact SSet.stdSimplex.δ_zero_eq_const
    | 1 => exact SSet.stdSimplex.δ_one_eq_const
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, h]
  rfl

/-- A loop as an edge. -/
def loopEdge (ω : (SSet.SymmetricSpectrum.loopLevel Y ℓ) _⦋0⦌) :
    SSet.Edge (ℓ.app _ PUnit.unit : Y _⦋0⦌) (ℓ.app _ PUnit.unit) :=
  .mk (SSet.yonedaEquiv (loopPath ℓ ω)) (δ_loopPath ℓ ω 1) (δ_loopPath ℓ ω 0)

theorem loopClass_loopToHoPullback (ω : (SSet.SymmetricSpectrum.loopLevel Y ℓ) _⦋0⦌) :
    loopClass ((loopToHoPullback ℓ).app _ ω) = edgeHom (loopEdge ℓ ω) := by
  refine congrArg edgeHom (SSet.Edge.ext (congrArg SSet.yonedaEquiv ?_))
  rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, loopToHoPullback, hoPullback.mk_path,
    pathSpace.toHom, uncurry_natural_left, uncurry_curry, SSet.yonedaEquiv_symm_zero]
  rfl

variable [SSet.KanComplex Y]

/-- The classes of loops are the endomorphisms in the homotopy category. -/
def loopEdgeEquiv : SSet.π₀ (SSet.SymmetricSpectrum.loopLevel Y ℓ) ≃
    (hoVertex (ℓ.app _ PUnit.unit : Y _⦋0⦌) ⟶ hoVertex (ℓ.app _ PUnit.unit)) :=
  have := isIso_loopToHoPullback ℓ
  .ofBijective (π₀LoopClass _ _ ∘ SSet.mapπ₀ (loopToHoPullback ℓ))
    ((bijective_π₀LoopClass _ _).comp (isWeakEquivalence_of_isIso _).bijective_mapπ₀)

theorem loopEdgeEquiv_mk (ω : (SSet.SymmetricSpectrum.loopLevel Y ℓ) _⦋0⦌) :
    loopEdgeEquiv ℓ (SSet.π₀.mk ω) = edgeHom (loopEdge ℓ ω) :=
  loopClass_loopToHoPullback ℓ ω

end Edges

variable {W : Superspace.{1}} [SSet.KanComplex W.X]
  (o : Superspace.lift.obj (classifyingSuperspace .point) ⟶ W) {X X' : Superspace.{1}}

/-- A map to the loops as a loop in the space of maps. -/
def mapEdge (a : (Superspace.mapSpace X (loopSuperspace o)) _⦋0⦌) :
    SSet.Edge (Superspace.toMapSpace (collapse X ≫ o)) (Superspace.toMapSpace (collapse X ≫ o)) :=
  loopEdge (mapVertex o X) ((toMapLoops o X).app _ a)

theorem edge_mapEdge (a : (Superspace.mapSpace X (loopSuperspace o)) _⦋0⦌) : (mapEdge o a).edge =
    SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const a) (𝟙 _) ≫ mapEval o X) := by
  refine congrArg SSet.yonedaEquiv (Eq.trans ?_ (congrArg
    (CartesianMonoidalCategory.lift (SSet.const a) (𝟙 _) ≫ ·)
      (whiskerRight_loopLift_loopEval (mapEval o X) (mapEval_boundary o X))))
  rfl

variable (X) in
/-- **The classes of maps to the loops** are the automorphisms of the constant map. -/
def autEquiv : SSet.π₀ (Superspace.mapSpace X (loopSuperspace o)) ≃ Aut (constMap o X) :=
  have := kanComplex_mapSpace X (Y := W)
  have := isIso_toMapLoops o X
  have h (m : constMap o X ⟶ constMap o X) : IsIso m := isIso_of_kanComplex m
  ((Equiv.ofBijective _ (isWeakEquivalence_of_isIso (toMapLoops o X)).bijective_mapπ₀).trans
    (loopEdgeEquiv (mapVertex o X))).trans
    { toFun := fun m => @asIso _ _ (constMap o X) (constMap o X) m (h m)
      invFun := fun m => m.hom
      left_inv := fun _ => rfl
      right_inv := fun _ => Iso.ext rfl }

theorem autEquiv_mk_hom (a : (Superspace.mapSpace X (loopSuperspace o)) _⦋0⦌) :
    (autEquiv o X (SSet.π₀.mk a)).hom = edgeHom (mapEdge o a) :=
  have := kanComplex_mapSpace X (Y := W)
  loopEdgeEquiv_mk _ _

theorem edge_mapEdge_app {F : Superspace.mapSpace X W ⟶ Superspace.mapSpace X' W}
    {F' : Superspace.mapSpace X (loopSuperspace o) ⟶ Superspace.mapSpace X' (loopSuperspace o)}
    (h : (F' ▷ Δ[1]) ≫ mapEval o X' = mapEval o X ≫ F)
    (a : (Superspace.mapSpace X (loopSuperspace o)) _⦋0⦌) :
    (mapEdge o (F'.app _ a)).edge = F.app _ (mapEdge o a).edge := by
  rw [edge_mapEdge, edge_mapEdge, ← SSet.yonedaEquiv_comp, Category.assoc, ← h, ← Category.assoc,
    lift_whiskerRight, SSet.const_comp]

/-- The classes are natural in morphisms of superspaces. -/
theorem autEquiv_mapSpacePre (f : X' ⟶ X)
    (x : SSet.π₀ (Superspace.mapSpace X (loopSuperspace o))) :
    autEquiv o X' (SSet.mapπ₀ (Superspace.mapSpacePre f (loopSuperspace o)) x) =
      (mapCatPre f W).mapAut (constMap o X) (autEquiv o X x) := by
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective x
  refine Iso.ext ((autEquiv_mk_hom o _).trans (.trans (congrArg edgeHom (SSet.Edge.ext
    (edge_mapEdge_app o (F := Superspace.mapSpacePre f W) (mapSpace_hom_ext fun n ⟨a, t⟩ x =>
      ?_) a))) (congrArg (mapCatPre f W).map (autEquiv_mk_hom o a)).symm))
  exact (mapEval_value o X' _ t x).trans (mapEval_value o X a t (x.1, f.hom.app n x.2)).symm

variable [SSet.KanComplex X.X]

/-- The pullback along a map up to coherent homotopy. -/
def mapSpaceAlong (δ : (Superspace.mapSpace X' X) _⦋0⦌) (Y : Superspace.{1})
    [SSet.KanComplex Y.X] : Superspace.mapSpace X Y ⟶ Superspace.mapSpace X' Y :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.const δ) ≫ mapSpaceComp X'

/-- The pullback of maps and homotopies along a map up to coherent homotopy. -/
abbrev mapCatAlong (δ : (Superspace.mapSpace X' X) _⦋0⦌) (Y : Superspace.{1})
    [SSet.KanComplex Y.X] : MapCat X Y ⥤ MapCat X' Y :=
  (SSet.hoFunctor.map (mapSpaceAlong δ Y)).toFunctor

/-- **The classes are natural** in maps up to coherent homotopy. -/
theorem autEquiv_comp (a : (Superspace.mapSpace X (loopSuperspace o)) _⦋0⦌)
    (δ : (Superspace.mapSpace X' X) _⦋0⦌) :
    autEquiv o X' (SSet.π₀.mk ((mapSpaceComp X').app _ (a, δ))) =
      (mapCatAlong δ W).mapAut (constMap o X) (autEquiv o X (SSet.π₀.mk a)) := by
  have h : (mapSpaceComp X').app _ (a, δ) = (mapSpaceAlong δ (loopSuperspace o)).app _ a :=
    congrArg (fun d => (mapSpaceComp X').app _ (a, d)) (SSet.const_app_vertex δ a).symm
  rw [h]
  refine Iso.ext ((autEquiv_mk_hom o _).trans (.trans (congrArg edgeHom (SSet.Edge.ext
    (edge_mapEdge_app o (F := mapSpaceAlong δ W) (mapSpace_hom_ext fun n ⟨a, t⟩ x => ?_) a)))
      (congrArg (mapCatAlong δ W).map (autEquiv_mk_hom o a)).symm))
  exact (mapEval_value o X' _ t x).trans (mapEval_value o X a t _).symm

omit [SSet.KanComplex X.X] in
/-- The restriction along a weak equivalence is injective on automorphisms of constant maps. -/
theorem mapAut_mapCatPre_injective (f : X' ⟶ X) (hf : IsEquivariantWeakEquivalence f) :
    Function.Injective ((mapCatPre f W).mapAut (constMap o X)) := by
  have h : (mapCatPre f W).mapAut (constMap o X) ∘ autEquiv o X =
      autEquiv o X' ∘ SSet.mapπ₀ (Superspace.mapSpacePre f (loopSuperspace o)) :=
    funext fun x => (autEquiv_mapSpacePre o f x).symm
  refine (Function.Injective.of_comp_iff' _ (autEquiv o X).bijective).1 ?_
  rw [h]
  exact (autEquiv o X').injective.comp
    (isWeakEquivalence_mapSpacePre f hf (loopSuperspace o)).bijective_mapπ₀.injective

omit [SSet.KanComplex X.X] in
/-- **The loops commute** if they do so for a universal pair. -/
theorem commute_aut_constMap {T : Superspace.{1}} {f g : T ⟶ loopSuperspace o}
    (hT : IsEquivariantWeakEquivalence (Superspace.prodLift f g))
    (h : Commute (autEquiv o T (SSet.π₀.mk (Superspace.toMapSpace f)))
      (autEquiv o T (SSet.π₀.mk (Superspace.toMapSpace g))))
    (a b : Aut (constMap o X)) : Commute a b := by
  obtain ⟨x, rfl⟩ := (autEquiv o X).surjective a
  obtain ⟨y, rfl⟩ := (autEquiv o X).surjective b
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
  let p := Superspace.prodFst (loopSuperspace o) (loopSuperspace o)
  let q := Superspace.prodSnd (loopSuperspace o) (loopSuperspace o)
  have hpq : Commute (autEquiv o _ (SSet.π₀.mk (Superspace.toMapSpace p)))
      (autEquiv o _ (SSet.π₀.mk (Superspace.toMapSpace q))) := by
    refine Commute.of_map (f := (mapCatPre (Superspace.prodLift f g) W).mapAut _)
      (mapAut_mapCatPre_injective o (Superspace.prodLift f g) hT) ?_
    have hf := autEquiv_mapSpacePre o (Superspace.prodLift f g)
      (SSet.π₀.mk (Superspace.toMapSpace p))
    have hg := autEquiv_mapSpacePre o (Superspace.prodLift f g)
      (SSet.π₀.mk (Superspace.toMapSpace q))
    exact (congrArg₂ (· * ·) hf hg).symm.trans (h.eq.trans (congrArg₂ (· * ·) hg hf))
  have hx := autEquiv_comp o (Superspace.toMapSpace p) (Superspace.pair x y)
  have hy := autEquiv_comp o (Superspace.toMapSpace q) (Superspace.pair x y)
  exact (congrArg₂ (· * ·) hx hy).trans ((hpq.map _).eq.trans (congrArg₂ (· * ·) hy hx).symm)

end StatementNotions
