import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.MarkedDescent.RelativeNerveLevelwise
import Canon.Lemmas.SSet.HomSpaceNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty

/-!
# Contractible spaces of sections of a left fibration

A left fibration is local along a map from the empty set exactly when its space of sections over
the target is contractible.  So contractibility passes along maps along which the fibration is
local, and to a relative nerve from its levels.

## Main results

* `SatakeTheory.isLocalAlong_iff_trivialFibrations`: locality along a map from the empty set;
* `SatakeTheory.trivialFibrations_toUnit_iff_of_isLocalAlong`: sections over the two ends of a local
  map;
* `SatakeTheory.trivialFibrations_toUnit_of_isLocalAlong_comp`: sections over a retract;
* `SatakeTheory.trivialFibrations_toUnit_of_contraction`: sections over an object that contracts;
* `SatakeTheory.trivialFibrations_toUnit_desc`: sections over a relative nerve.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
  InfinityCat InfinityCat.RelativeNerveShift

noncomputable section

namespace SatakeTheory

variable {B : SSet.{u}} {W : Over B}

/-- **Left fibrations are local along a map from the empty set when their sections are
contractible.** -/
theorem isLocalAlong_iff_trivialFibrations (hW : leftFibrations W.hom) {T T' : Over B} (g : T ⟶ T')
    (hT : ¬ T.left.Nonempty) :
    IsLocalAlong g W ↔ trivialFibrations (toUnit (mapOver T'.hom W.hom)) := by
  have hT' (X : SSet.{u}) : IsInitial (T.left ⊗ X) :=
    isInitialOfNotNonempty fun ⟨x⟩ => hT ⟨x.1⟩
  have : Mono g.left := ⟨fun a _ _ => (isInitialOfNotNonempty fun ⟨x⟩ =>
    hT ⟨a.app _ x⟩).hom_ext _ _⟩
  have ht : IsTerminal (mapOver T.hom W.hom) := IsTerminal.ofUniqueHom
    (fun X => mapOver.curry T.hom W.hom ((hT' X).to _) ((hT' X).hom_ext _ _))
    fun X m => mapOver.hom_ext _ _ ((hT' X).hom_ext _ _)
  have : IsIso (toUnit (mapOver T.hom W.hom)) :=
    isIso_of_isTerminal ht (isTerminalTensorUnit (C := SSet.{u})) _
  rw [← restricts_iff_isLocalAlong hW, LeftLocalization.Restricts, trivialFibrations,
    ← toUnit_unique (LeftLocalization.restr g W ≫ toUnit (mapOver T.hom W.hom)) (toUnit _)]
  exact (MorphismProperty.cancel_right_of_respectsIso
    (MorphismProperty.monomorphisms SSet.{u}).rlp _ _).symm

theorem not_nonempty_initial : ¬ (⊥_ SSet.{u}).Nonempty := fun ⟨x⟩ =>
  ((initial.to ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).app _ x).2

/-- Sections over the two ends of a local map are contractible together. -/
theorem trivialFibrations_toUnit_iff_of_isLocalAlong (hW : leftFibrations W.hom) {T T' : Over B}
    {g : T ⟶ T'} (hg : IsLocalAlong g W) :
    trivialFibrations (toUnit (mapOver T'.hom W.hom)) ↔
      trivialFibrations (toUnit (mapOver T.hom W.hom)) := by
  let e : Over.mk (initial.to B) ⟶ T := Over.homMk (initial.to _) (initialIsInitial.hom_ext _ _)
  rw [← isLocalAlong_iff_trivialFibrations hW (e ≫ g) not_nonempty_initial,
    ← isLocalAlong_iff_trivialFibrations hW e not_nonempty_initial]
  exact ⟨fun h => hg.of_comp_right h, fun h => h.comp hg⟩

/-- **Sections over a retract up to locality are contractible.** -/
theorem trivialFibrations_toUnit_of_isLocalAlong_comp (hW : leftFibrations W.hom) {T T' : Over B}
    (f : T ⟶ T') (g : T' ⟶ T) (h : IsLocalAlong (f ≫ g) W)
    (hT' : trivialFibrations (toUnit (mapOver T'.hom W.hom))) :
    trivialFibrations (toUnit (mapOver T.hom W.hom)) := by
  have := hW.kanComplex_mapOver T.hom
  have := hW.kanComplex_mapOver T'.hom
  let e : Over.mk (initial.to B) ⟶ T' := Over.homMk (initial.to _) (initialIsInitial.hom_ext _ _)
  have he := (isLocalAlong_iff_trivialFibrations hW e not_nonempty_initial).2 hT'
  have h' : IsLocalAlong (g ≫ f) W := he.of_comp_left
    ((isLocalAlong_iff_trivialFibrations hW (e ≫ g ≫ f) not_nonempty_initial).2 hT')
  refine (trivialFibrations_toUnit_iff_of_isLocalAlong (g := f) hW ?_).1 hT'
  rw [isLocalAlong_iff_isEquivalence_precomp, precomp_comp, isEquivalence_iff_isWeakEquivalence]
    at h h'
  rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence]
  exact h.of_comp_of_comp h'

/-- **Sections over an object that contracts to another one.**  Let `W` be local along the
projection `c` of a cylinder with ends `e₀` and `e₁`, and `h` a homotopy from a map that factors
through `T'` to the identity of `T`. -/
theorem trivialFibrations_toUnit_of_contraction (hW : leftFibrations W.hom) {T T₁ T' : Over B}
    {c : T₁ ⟶ T} (hc : IsLocalAlong c W) {e₀ e₁ : T ⟶ T₁} (he₀ : e₀ ≫ c = 𝟙 T)
    (he₁ : e₁ ≫ c = 𝟙 T) {h : T₁ ⟶ T} (h₁ : e₁ ≫ h = 𝟙 T) {j : T ⟶ T'} {r : T' ⟶ T}
    (h₀ : e₀ ≫ h = j ≫ r) (hT' : trivialFibrations (toUnit (mapOver T'.hom W.hom))) :
    trivialFibrations (toUnit (mapOver T.hom W.hom)) := by
  have hid := isLocalAlong_of_isIso hW (𝟙 T)
  have hloc (e : T ⟶ T₁) (he : e ≫ c = 𝟙 T) : IsLocalAlong e W := hc.of_comp_right (he ▸ hid)
  have hh : IsLocalAlong h W := (hloc e₁ he₁).of_comp_left (h₁ ▸ hid)
  exact trivialFibrations_toUnit_of_isLocalAlong_comp hW j r (h₀ ▸ (hloc e₀ he₀).comp hh) hT'

/-- **Sections over a relative nerve are contractible when those over its levels are.** -/
theorem trivialFibrations_toUnit_desc {I : Type u} [SmallCategory I] {P : I ⥤ SSet.{u}}
    {K : SSet.{u}} [Quasicategory B] (hW : leftFibrations W.hom)
    (ε : P ⟶ (Functor.const I).obj K) (v : K ⟶ B)
    (h : ∀ i, trivialFibrations (toUnit (mapOver (ε.app i ≫ v) W.hom))) :
    trivialFibrations (toUnit (mapOver (desc ε ≫ v) W.hom)) := by
  let P' : I ⥤ SSet.{u} := (Functor.const I).obj (⊥_ SSet.{u})
  let α : P' ⟶ P :=
    { app := fun i => initial.to _
      naturality := fun i j f => initialIsInitial.hom_ext _ _ }
  have hP' : ¬ (Export.relativeNerve P').Nonempty := fun ⟨s⟩ => not_nonempty_initial
    ⟨(show Export.RelativeNerveSimplex P' ⦋0⦌ from s).family ⦋0⦌ (𝟙 _)⟩
  exact (isLocalAlong_iff_trivialFibrations (T := Over.mk (desc (α ≫ ε) ≫ v))
    (T' := Over.mk (desc ε ≫ v)) hW _ hP').1 (isLocalAlong_map_of_forall hW α ε v fun i =>
      (isLocalAlong_iff_trivialFibrations hW _ not_nonempty_initial).2 (h i))

end SatakeTheory

end
