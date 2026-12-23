/-
Functors that take algebras in sets to their centres and forget equivalences.
-/
import Canon.Models.FurtherNotions.SetEndomorphisms.EnvelopeHochschild
import Canon.Models.FurtherNotions.SetEndomorphisms.UnderlyingSets

/-!
# Centres of algebras in sets, without the equivalences

A functor that takes every algebra to its centre stays one if all equivalences of an algebra with
itself are made to act on the centre as the identity.

## Main definitions and results

* `FurtherNotions.SetEndomorphisms.toChosenVertex`: the map that collapses components.
* `FurtherNotions.SetEndomorphisms.exists_centres_mapAt_eq_self`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  ChainFactorization FactorizationHomology

noncomputable section

namespace FurtherNotions.SetEndomorphisms

/-- Every simplex goes to a chosen vertex of its component. -/
def toChosenVertex (K : SSet.{u}) : K ⟶ K where
  app Δ := ↾fun x => K.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
    (Function.surjInv π₀.mk_surjective (π₀.mk (K.map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op x)))
  naturality Δ Δ' g := by
    ext x
    have h : π₀.mk (K.map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op x) =
        π₀.mk (K.map (SimplexCategory.const ⦋0⦌ Δ'.unop 0).op (K.map g x)) := by
      have key (i : Fin 2) (φ : ⦋0⦌ ⟶ Δ.unop) (hφ : SimplexCategory.δ i ≫ SimplexCategory.mkOfLe 0
          (g.unop.toOrderHom 0) (Fin.zero_le _) = φ) : K.δ i (K.map (SimplexCategory.mkOfLe 0
            (g.unop.toOrderHom 0) (Fin.zero_le _)).op x) = K.map φ.op x := by
        subst hφ
        exact (K.map_comp_apply _ _ x).symm
      refine π₀.sound (Edge.mk _ (key 1 _ ?_) ((key 0 _ ?_).trans (K.map_comp_apply g _ x)))
      · ext i; fin_cases i; rfl
      · ext i; fin_cases i; rfl
    refine (congrArg (fun c => K.map (SimplexCategory.const Δ'.unop ⦋0⦌ 0).op
      (Function.surjInv π₀.mk_surjective c)) h.symm).trans ?_
    exact K.map_comp_apply (SimplexCategory.const Δ.unop ⦋0⦌ 0).op g _

/-- Loops become constant. -/
theorem map_toChosenVertex {K : SSet.{u}} {x : K _⦋0⦌} (e : Edge x x) :
    e.map (toChosenVertex K) = Edge.id _ :=
  eq_id_of_degenerate _ (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => K.map φ.op _)
    (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- A vertex stays in its component. -/
theorem mk_toChosenVertex {K : SSet.{u}} (x : K _⦋0⦌) :
    π₀.mk ((toChosenVertex K).app _ x) = π₀.mk x := by
  have h (y : K _⦋0⦌) : K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y :=
    (congrArg (fun φ : ⦋0⦌ ⟶ ⦋0⦌ => K.map φ.op y)
      (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans (K.map_id_apply _ y)
  exact (congrArg π₀.mk (h _)).trans ((Function.surjInv_eq π₀.mk_surjective _).trans
    (congrArg π₀.mk (h x)))

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {d : ℕ}

/-- Algebras over the little cubes in one component are naturally equivalent. -/
theorem areNaturallyEquivalentOver_of_mk_eq (hq : IsCoCartesianFibration q)
    {Z Z' : (core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) _⦋0⦌}
    (h : π₀.mk Z = π₀.mk Z') :
    AreNaturallyEquivalentOver q ((homVertexEquiv _ V).symm Z.1.1)
      ((homVertexEquiv _ V).symm Z'.1.1) := by
  have := hq.1
  have key {x y : (core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) _⦋0⦌}
      (e : Edge x y) := FurtherTheory.SetCentres.areNaturallyEquivalentOver_of_isInvertibleEdge
    (FunTensor (cubeFamilies.proj.{u} d) q).ι (homVertexEquiv _ _ (cubeFamilies.proj d))
    ((congrArg (Subcomplex.homOfLE (inf_le_left : FunTensor _ q ≤ _) ≫ ·)
      (fibre_ι_comp _ _)).trans (comp_const _ _)) (e := e.map (core _).ι)
    (isInvertibleEdge_of_edge_eq (Functor.map_id_apply _ _ _) (e.edge.2 (𝟙 _)))
  rw [π₀.mk_eq_mk_iff] at h
  induction h with
  | rel x y h => exact key h.some
  | refl x => exact key (Edge.id x)
  | symm x y _ h => exact CatTransfer.areNaturallyEquivalentOver_symm hq h
  | trans x y z _ _ h h' => exact CatTransfer.areNaturallyEquivalentOver_trans hq h h'

/-- There is a functor that takes every algebra over the little `0`-cubes in sets to its centre and
every equivalence of an algebra with itself to one that is the identity of the set of the centre. -/
theorem exists_centres_mapAt_eq_self :
    ∃ HC : (core (FunTensor (cubeFamilies.proj.{1} 0) TypeProd.proj : SSet.{1}) : SSet.{1}) ⟶
        (core (FunTensor (cubeFamilies.proj.{1} 1) TypeProd.proj : SSet.{1}) : SSet.{1}),
      (∀ B, IsEnvelopeHigherCentre TypeProd.proj 0 B.1 (HC.app _ B).1) ∧
        ∀ {B} (e : Edge B B) z, mapAt (HC ≫ underlyingSets 1) e z = z := by
  have hq := TypeProd.isCoCartesianFibration_proj
  obtain ⟨HC, S, -, -, hSc, hE⟩ := exists_isEnvelopeHochschildCohomology
  refine ⟨toChosenVertex _ ≫ HC, fun B => ?_, fun e z => ?_⟩
  · obtain ⟨F, hF, hS⟩ := hSc B
    refine ⟨F, hF, CatTransfer.areNaturallyEquivalentOver_trans hq ?_
      (CatTransfer.areNaturallyEquivalentOver_comp_left _ (areNaturallyEquivalentOver_of_mk_eq hq
        (Z := HC.app _ B) ?_))⟩
    · have h := CatTransfer.areNaturallyEquivalentOver_comp_left (lift (𝟙 _) (SSet.const B)) hE
      rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry,
        ← homVertexEquiv_symm_app_eq_lift_comp_uncurry] at h
      rw [← hS]
      exact (congrArg₂ (AreNaturallyEquivalentOver _) (homVertexEquiv_symm_pre_app _ _)
        (homVertexEquiv_symm_pre_app _ _)).mp h
    · exact (mapπ₀_mk HC B).symm.trans ((congrArg (mapπ₀ HC) (mk_toChosenVertex B).symm).trans
        (mapπ₀_mk HC _))
  · have h := (congrArg (fun e => e.map (HC ≫ underlyingSets 1)) (map_toChosenVertex e)).trans
      (Edge.map_id _ _)
    exact ConcreteCategory.congr_hom ((congrArg nerve.homEquiv h).trans (nerve.homEquiv_id _)) z

end FurtherNotions.SetEndomorphisms

end
