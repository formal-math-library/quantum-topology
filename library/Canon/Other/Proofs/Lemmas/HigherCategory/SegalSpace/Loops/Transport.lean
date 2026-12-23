import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic
import Canon.Other.Proofs.Lemmas.HigherCategory.Diagram.Path
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Fibrant
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Segal

/-!
# Invariance of loops at the unit

A levelwise weak equivalence induces one on loops at the unit, and in an injectively fibrant
diagram the loops at two units in one component are equivalent: both receive a levelwise weak
equivalence from the loops of the paths at a path between them.

## Main results

* `Canon.GammaSpace.isLevelwiseWeakEquivalence_symmetricMonoidalLoopsMap`
* `Canon.GammaSpace.exists_strictLoops_equiv_of_π₀_eq`
* `Canon.MultiSimplicialSpace.isLevelwiseWeakEquivalence_loopsMap_of_square`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial
open CartesianMonoidalCategory (fst lift)

universe u

namespace Canon

open MultiSimplicialSpace in
/-- In a commutative square with weak equivalences of injectively fibrant spaces as sides, the
bottom is a weak equivalence on loops when the top is. -/
theorem MultiSimplicialSpace.isLevelwiseWeakEquivalence_loopsMap_of_square
    {k : ℕ} {X X' Y Y' : MultiSimplicialSpace.{u} (k + 1)} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {p : X ⟶ X'} {q : Y ⟶ Y'} (hX : IsInjectivelyFibrant X) (hX' : IsInjectivelyFibrant X')
    (hY : IsInjectivelyFibrant Y) (hY' : IsInjectivelyFibrant Y')
    (hp : IsLevelwiseWeakEquivalence p) (hq : IsLevelwiseWeakEquivalence q)
    (w : p ≫ f' = f ≫ q) (c : X.Object)
    (hf : IsLevelwiseWeakEquivalence (loopsMap (k := k) (n := 1) f c)) :
    IsLevelwiseWeakEquivalence (loopsMap (k := k) (n := 1) f' (Object.map p c)) := by
  have comp : ∀ {U V W : MultiSimplicialSpace.{u} (k + 1)} (g : U ⟶ V) (g' : V ⟶ W)
      (d : U.Object),
      loopsMap (k := k) (n := 1) (g ≫ g') d = loopsMap (k := k) (n := 1) g d ≫
        loopsMap (k := k) (n := 1) g' (Object.map g d) := fun g g' d ↦
    NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦
      ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl)
  have h : IsLevelwiseWeakEquivalence (loopsMap (k := k) (n := 1) (p ≫ f') c) := by
    rw [w, comp]
    exact fun j ↦ (hf j).comp
      (isLevelwiseWeakEquivalence_loopsMapTo hY hY' hq (rfl : Object.map q _ = _) j)
  rw [comp] at h
  exact fun j ↦ (IsWeakEquivalence.comp_iff_right
    (isLevelwiseWeakEquivalence_loopsMapTo hX hX' hp (rfl : Object.map p c = _) j)).1 (h j)

namespace GammaSpace

variable {k : ℕ} {A B : GammaSpace.{u} (k + 1)}

/-- A levelwise weak equivalence of injectively fibrant diagrams induces one on strict loops. -/
theorem isLevelwiseWeakEquivalence_strictLoopsMap (F : A ⟶ B) (hF : IsLevelwiseWeakEquivalence F)
    (hA : IsInjectivelyFibrant A) (hB : IsInjectivelyFibrant B)
    {e : (A.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌}
    {e' : (B.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌}
    (he : (F.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e = e') :
    IsLevelwiseWeakEquivalence (strictLoopsMap (k := k) (n := 1) F he) := fun y ↦
  MultiSimplicialSpace.isLevelwiseWeakEquivalence_loopsMapTo (F := (Functor.curry.map F).app y.1)
    (hA.gammaLevel y.1) (hB.gammaLevel y.1) (fun p ↦ hF (y.1, p))
    ((map_levelUnit F e y.1).trans (congrArg (B.levelUnit · y.1) he)) y.2

open MultiSimplicialSpace in
/-- Loops at the unit are compared at each level. -/
theorem isLevelwiseWeakEquivalence_strictLoopsMap_of_level (F : A ⟶ B)
    (e : (A.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌)
    {e' : (B.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌}
    (he : (F.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e = e')
    (H : ∀ m, IsLevelwiseWeakEquivalence
      (loopsMap (k := k) (n := 1) ((Functor.curry.map F).app m) (A.levelUnit e m))) :
    IsLevelwiseWeakEquivalence (strictLoopsMap (k := k) (n := 1) F he) := fun y ↦ by
  have key : ∀ {c' : (B.levels.obj y.1).Object}
      (h : Object.map ((Functor.curry.map F).app y.1) (A.levelUnit e y.1) = c'),
      IsWeakEquivalence ((loopsMapTo (k := k) (n := 1) ((Functor.curry.map F).app y.1) h).app
        y.2) := by
    rintro _ rfl
    exact H y.1 y.2
  exact key ((map_levelUnit F e y.1).trans (congrArg (B.levelUnit · y.1) he))

/-- A levelwise weak equivalence of diagrams of Kan complexes induces one on loops at the
unit. -/
theorem isLevelwiseWeakEquivalence_symmetricMonoidalLoopsMap (F : A ⟶ B)
    (hF : IsLevelwiseWeakEquivalence F) (hA : ∀ p, SSet.KanComplex (A.obj p))
    (hB : ∀ p, SSet.KanComplex (B.obj p)) (e : (A.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌) :
    IsLevelwiseWeakEquivalence (symmetricMonoidalLoopsMap (k := k) (n := 1) F e) :=
  isLevelwiseWeakEquivalence_strictLoopsMap _
    (InjectiveReplacement.isLevelwiseWeakEquivalence_map hF)
    (InjectiveReplacement.isInjectivelyFibrant hA) (InjectiveReplacement.isInjectivelyFibrant hB) _

/-- In an injectively fibrant diagram the loops at units in one component are equivalent. -/
theorem exists_strictLoops_equiv_of_π₀_eq (hA : IsInjectivelyFibrant A)
    {e e' : (A.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌}
    (h : SSet.π₀.mk e = SSet.π₀.mk e') :
    ∃ w : A.strictLoops (k := k) (n := 1) e ⟶ A.strictLoops (k := k) (n := 1) e',
      IsLevelwiseWeakEquivalence w := by
  let x₀ : SegalGamma × (MultiSimplex (k + 1))ᵒᵖ := (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)
  have := hA.kanComplex_obj x₀
  obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq (X := A.obj x₀) h
  let q : (Δ[0] : SSet.{u}) ⟶ (pathDiagram A).obj x₀ :=
    curry (fst _ _ ≫ SSet.yonedaEquiv.symm E.edge)
  let γ : ((pathDiagram A).obj x₀) _⦋0⦌ := SSet.yonedaEquiv q
  have hq : ∀ (i j : Fin 2), j = 1 - i →
      ((pathDiagram.eval A i).app x₀).app (op ⦋0⦌) γ =
        SimplicialObject.δ (A.obj x₀) j E.edge := by
    intro i j hij
    have e₁ : q ≫ (pathDiagram.eval A i).app x₀ =
        SSet.yonedaEquiv.symm (SimplicialObject.δ (A.obj x₀) j E.edge) := by
      rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
      refine (comp_evalVertex q _).trans ?_
      rw [uncurry_curry, ← Category.assoc, CartesianMonoidalCategory.lift_fst]
      refine congrArg (· ≫ _) (SSet.yonedaEquiv.injective ?_)
      subst hij
      fin_cases i <;> decide
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv e₁).trans (Equiv.apply_symm_apply _ _))
  have hK : ∀ p, SSet.KanComplex (A.obj p) := fun p ↦ hA.kanComplex_obj p
  have h₀ := isLevelwiseWeakEquivalence_strictLoopsMap (k := k) (pathDiagram.eval A 0)
    (pathDiagram.isLevelwiseWeakEquivalence_eval hK 0) (pathDiagram.isInjectivelyFibrant hA) hA
    ((hq 0 1 rfl).trans E.src_eq)
  have h₁ := isLevelwiseWeakEquivalence_strictLoopsMap (k := k) (pathDiagram.eval A 1)
    (pathDiagram.isLevelwiseWeakEquivalence_eval hK 1) (pathDiagram.isInjectivelyFibrant hA) hA
    ((hq 1 0 rfl).trans E.tgt_eq)
  obtain ⟨g, hg, -⟩ := exists_levelwise_inverse h₀
    (isInjectivelyFibrant_strictLoops _ _ (pathDiagram.isInjectivelyFibrant hA))
  exact ⟨g ≫ strictLoopsMap (pathDiagram.eval A 1) ((hq 1 0 rfl).trans E.tgt_eq),
    fun y ↦ (hg y).comp (h₁ y)⟩

end GammaSpace

end Canon
