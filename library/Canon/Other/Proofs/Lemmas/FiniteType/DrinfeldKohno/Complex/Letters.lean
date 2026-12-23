import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.FormalLink
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.LetterWord
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.Model

/-!
# The coloured sum with a fixed first factor

In the sum over colours with one colour more for the fixed first factor the projections and the
units of the other colours are units. The classical space of the letters consists of the singular
vectors of a tensor power that are fixed by given operators at the first place and at the others.
The letters preserve it, and a trace there is the trace on all singular vectors after the product
of the operators.

## Main definitions

* `Canon.WeightRepresentation.colourWeight`, `Canon.WeightRepresentation.movingPair`.
* `Canon.WeightRepresentation.letterSpace`: the classical space of the letters.

## Main results

* `Canon.WeightRepresentation.wordOperator_letterWord_mem_letterSpace`
* `Canon.WeightRepresentation.trace_restrict_letterSpace`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.WeightRepresentation

universe u

section Colours

variable {I : Type} {D : CartanDatum I} {S : Type u} [CommRing S] {q : Sˣ}
  (P : (I → ℤ) → WeightRepresentation D.weightLattice q) {R : Type} (l : I → ℤ) (wt : R → I → ℤ)

/-- The weights of the colours with one colour more, of weight `l`. -/
abbrev colourWeight : Option R → I → ℤ := fun c => c.elim l wt

/-- A pair of the other colours among all colours. -/
def movingPair (u : ColourPair wt) : ColourPair (colourWeight l wt) :=
  ⟨(some u.1.1, some u.1.2), u.2⟩

variable [Fintype R] [DecidableEq R]

/-- The projection on the fixed summand is the unit of its colour. -/
theorem fixedProj_comp_fixedIncl :
    fixedProj (fun c => P (colourWeight l wt c)) ≫ fixedIncl (fun c => P (colourWeight l wt c)) =
      colourUnit P (colourWeight l wt) ⟨(none, none), rfl⟩ :=
  (colourUnit_self P (colourWeight l wt) none).symm

/-- The projection on the other summands is the sum of the units of their colours. -/
theorem movingProj_comp_movingIncl :
    movingProj (fun c => P (colourWeight l wt c)) ≫
        movingIncl (fun c => P (colourWeight l wt c)) =
      ∑ r, colourUnit P (colourWeight l wt) (movingPair l wt ⟨(r, r), rfl⟩) := by
  refine (Finset.sum_congr rfl fun r _ =>
    (colourUnit_self P (colourWeight l wt) (some r))).trans ?_ |>.symm
  refine hom_ext ?_
  let lin : ((piRep fun c => P (colourWeight l wt c)) ⟶ piRep fun c => P (colourWeight l wt c)) →+
      Module.End S (piRep fun c => P (colourWeight l wt c)).space :=
    { toFun := Hom.toLinearMap, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change lin _ = _
  rw [map_sum]
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.sum_apply]
  simp only [movingIncl, piDesc, comp_toLinearMap, LinearMap.comp_apply, LinearMap.sum_apply]
  rfl

/-- The units of the other colours are those of their sum. -/
theorem movingIncl_comp_colourUnit (u : ColourPair wt) :
    movingIncl (fun c => P (colourWeight l wt c)) ≫
        colourUnit P (colourWeight l wt) (movingPair l wt u) =
      colourUnit P wt u ≫ movingIncl (fun c => P (colourWeight l wt c)) := by
  refine hom_ext (LinearMap.ext fun x => ?_)
  change (piIncl (fun c => P (colourWeight l wt c)) (some u.1.2)).toLinearMap
      ((eqToHom (congrArg P u.2)).toLinearMap
        ((movingIncl (fun c => P (colourWeight l wt c))).toLinearMap x (some u.1.1))) =
    (movingIncl (fun c => P (colourWeight l wt c))).toLinearMap
      ((piIncl (fun r => P (wt r)) u.1.2).toLinearMap
        ((eqToHom (congrArg P u.2)).toLinearMap (x u.1.1)))
  rw [movingIncl_apply_some (fun c => P (colourWeight l wt c)) x u.1.1]
  exact (piDesc_single (fun r => piIncl (fun c => P (colourWeight l wt c)) (some r)) u.1.2 _).symm

/-- A unit of the other colours passes through their sum. -/
theorem colourUnit_movingPair (u : ColourPair wt) :
    colourUnit P (colourWeight l wt) (movingPair l wt u) =
      movingProj (fun c => P (colourWeight l wt c)) ≫ colourUnit P wt u ≫
        movingIncl (fun c => P (colourWeight l wt c)) := by
  refine hom_ext (LinearMap.ext fun x => ?_)
  exact (piDesc_single (fun r => piIncl (fun c => P (colourWeight l wt c)) (some r)) u.1.2 _).symm

/-- The projection on the other summands commutes with their units. -/
theorem movingProj_comp_movingIncl_comm (u : ColourPair wt) :
    (movingProj (fun c => P (colourWeight l wt c)) ≫
        movingIncl (fun c => P (colourWeight l wt c))) ≫
        colourUnit P (colourWeight l wt) (movingPair l wt u) =
      colourUnit P (colourWeight l wt) (movingPair l wt u) ≫
        movingProj (fun c => P (colourWeight l wt c)) ≫
          movingIncl (fun c => P (colourWeight l wt c)) := by
  have h : ∀ z, (movingProj fun c => P (colourWeight l wt c)).toLinearMap
      ((movingIncl fun c => P (colourWeight l wt c)).toLinearMap z) = z := fun z =>
    funext (movingIncl_apply_some (fun c => P (colourWeight l wt c)) z)
  rw [colourUnit_movingPair]
  refine hom_ext (LinearMap.ext fun x => ?_)
  change (movingIncl fun c => P (colourWeight l wt c)).toLinearMap
      ((colourUnit P wt u).toLinearMap ((movingProj fun c => P (colourWeight l wt c)).toLinearMap
        ((movingIncl fun c => P (colourWeight l wt c)).toLinearMap
          ((movingProj fun c => P (colourWeight l wt c)).toLinearMap x)))) =
    (movingIncl fun c => P (colourWeight l wt c)).toLinearMap
      ((movingProj fun c => P (colourWeight l wt c)).toLinearMap
        ((movingIncl fun c => P (colourWeight l wt c)).toLinearMap ((colourUnit P wt u).toLinearMap
          ((movingProj fun c => P (colourWeight l wt c)).toLinearMap x))))
  exact (congrArg (fun z => (movingIncl fun c => P (colourWeight l wt c)).toLinearMap
    ((colourUnit P wt u).toLinearMap z)) (h _)).trans (congrArg _ (h _)).symm

end Colours

section Space

open SerreAlgebra FiniteType KZ

variable {I : Type} [DecidableEq I] (D : CartanDatum I) {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  [LieRingModule (D.lieAlgebra ℂ) Y] [LieModule ℂ (D.lieAlgebra ℂ) Y] (π₀ πZ : Module.End ℂ Y)
  (N : ℕ) (ν : I → ℤ)

/-- The operator `π₀` at the first place and `πZ` at the others. -/
def placesMap : Module.End ℂ (⨂[ℂ] _ : Fin (N + 1), Y) :=
  PiTensorProduct.map (Fin.cons π₀ fun _ => πZ)

/-- The singular vectors of weight `ν` that are fixed by `π₀` at the first place with `πZ` at the
others. -/
def letterSpace : Submodule ℂ (⨂[ℂ] _ : Fin (N + 1), Y) :=
  classicalSingular D Y (N + 1) ν ⊓ LinearMap.eqLocus (placesMap π₀ πZ N) LinearMap.id

variable {D π₀ πZ N ν}

theorem mem_letterSpace {x : ⨂[ℂ] _ : Fin (N + 1), Y} :
    x ∈ letterSpace D π₀ πZ N ν ↔
      x ∈ classicalSingular D Y (N + 1) ν ∧ placesMap π₀ πZ N x = x :=
  Iff.rfl

variable [FiniteDimensional ℂ Y]

/-- The letters preserve their space. -/
theorem wordOperator_letterWord_mem_letterSpace {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ}
    (ht : IsQuasitriangularTensor t) {z : ℂ} (hz : z ∈ braidDomain Y (N + 1) t)
    (h₀ : ∀ x, Commute π₀ (LieModule.toEnd ℂ (D.lieAlgebra ℂ) Y x))
    (hZ : ∀ x, Commute πZ (LieModule.toEnd ℂ (D.lieAlgebra ℂ) Y x)) {U : Type}
    {γ : U → Module.End ℂ Y} (hγ : ∀ u x, Commute (γ u) (LieModule.toEnd ℂ (D.lieAlgebra ℂ) Y x))
    (hπγ : ∀ u, Commute πZ (γ u)) (a : TwistLetter N U) :
    ∀ v ∈ letterSpace D π₀ πZ N ν,
      wordOperator t (letterPlace γ) (letterWord a) z v ∈ letterSpace D π₀ πZ N ν := by
  intro v hv
  obtain ⟨hs, hp⟩ := mem_letterSpace.1 hv
  have hd : ∀ x, Commute (blockLie D Y Finset.univ x)
      (wordOperator t (letterPlace γ) (letterWord a) z) := fun x => by
    rw [blockLie_apply]
    exact commute_diagonal_wordOperator ht hz x
      (fun p => commute_diagonal_letterPlace hγ p x) _
  refine mem_letterSpace.2 ⟨mem_classicalSingular.2 ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
  · rw [← Module.End.mul_apply, (hd _).eq, Module.End.mul_apply,
      (mem_classicalSingular.1 hs).1 i, map_smul]
  · rw [← Module.End.mul_apply, (hd _).eq, Module.End.mul_apply,
      (mem_classicalSingular.1 hs).2 i, map_zero]
  · have h : Commute (placesMap π₀ πZ N) (wordOperator t (letterPlace γ) (letterWord a) z) :=
      commute_map_wordOperator_letterWord hz (fun b x => by
          cases b using Fin.cases with
          | zero => simpa using h₀ x
          | succ b => simpa using hZ x)
        (fun b b' => by simp) (fun b u => by simpa using hπγ u) a
    rw [← Module.End.mul_apply, h.eq, Module.End.mul_apply, hp]

/-- A trace on the space of the letters is the trace on all singular vectors after `π₀` at the
first place and `πZ` at the others, when these are idempotents. -/
theorem trace_restrict_letterSpace (h₀ : IsIdempotentElem π₀) (hZ : IsIdempotentElem πZ)
    {A : Module.End ℂ (⨂[ℂ] _ : Fin (N + 1), Y)}
    (hA : ∀ v ∈ letterSpace D π₀ πZ N ν, A v ∈ letterSpace D π₀ πZ N ν)
    (hP : ∀ v ∈ classicalSingular D Y (N + 1) ν,
      placesMap π₀ πZ N v ∈ classicalSingular D Y (N + 1) ν)
    (hAP : ∀ v ∈ classicalSingular D Y (N + 1) ν,
      (A * placesMap π₀ πZ N) v ∈ classicalSingular D Y (N + 1) ν) :
    LinearMap.trace ℂ (classicalSingular D Y (N + 1) ν)
        ((A * placesMap π₀ πZ N).restrict hAP) =
      LinearMap.trace ℂ (letterSpace D π₀ πZ N ν) (A.restrict hA) := by
  have hidem : ∀ v, placesMap π₀ πZ N (placesMap π₀ πZ N v) = placesMap π₀ πZ N v := fun v => by
    rw [← Module.End.mul_apply, placesMap, ← PiTensorProduct.map_mul]
    congr 2
    exact funext fun b => by cases b using Fin.cases <;> simp [h₀.eq, hZ.eq]
  let j := Submodule.inclusion (p := letterSpace D π₀ πZ N ν) fun _ h => (mem_letterSpace.1 h).1
  let f : classicalSingular D Y (N + 1) ν →ₗ[ℂ] letterSpace D π₀ πZ N ν :=
    ((A * placesMap π₀ πZ N).comp (Submodule.subtype _)).codRestrict _ fun v =>
      hA _ (mem_letterSpace.2 ⟨hP v v.2, hidem v⟩)
  have h₁ : (A * placesMap π₀ πZ N).restrict hAP = j ∘ₗ f :=
    LinearMap.ext fun v => Subtype.ext rfl
  have h₂ : A.restrict hA = f ∘ₗ j := LinearMap.ext fun v => Subtype.ext (by
    change A v = A (placesMap π₀ πZ N v)
    rw [(mem_letterSpace.1 v.2).2])
  rw [h₁, h₂, LinearMap.trace_comp_comm']

end Space

end Canon.WeightRepresentation

end
