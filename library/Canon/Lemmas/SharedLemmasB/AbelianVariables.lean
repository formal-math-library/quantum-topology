/-
The variables of a theory with one component as fields of abelian BF theory.
-/
import Canon.FieldTheory.BVBFV.AbelianBF
import Canon.FieldTheory.BVBFV.FeynmanData
import Canon.Lemmas.FieldTheory.BVBFV.BoundaryDerivative
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorSquare

/-!
# Fields of abelian BF theory as variables of a perturbed theory

The states of perturbed theories are functionals of the coordinates of residual fields and of the
composite boundary fields. For one component, the residual coordinates are the classes of dual bases
and the composite fields with one letter are the boundary fields of abelian BF theory; longer words
do not occur there. So a functional of the fields of abelian BF theory is one of these variables,
and the two differentials of the boundary fields agree.

* `SharedLemmasB.abelianVariables`: the linear map of the variables to the fields.
* `SharedLemmasB.derivation_comap_abelianVariables`: it respects the differential.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace SharedLemmasB

open BVBFV

universe u u' w

/-- A linear map that respects two vector fields respects their derivations. -/
theorem derivation_comap {W : GradedSpace.{u}} {W' : GradedSpace.{u'}} {R : Type w} [CommRing R]
    {s : ℤ} (J : GradedMap W' W 0) (L : GradedMap W W s) (L' : GradedMap W' W' s)
    (h : ∀ x, (L'.apply x).flatMap J.apply = (J.apply x).flatMap L.apply) (f : List W.Point → R) :
    derivation L' (comap J f) = comap J (derivation L f) := by
  let D : (List W'.Point → R) →+ List W'.Point → R :=
    AddMonoidHom.mk' (derivation L') (derivation_add L')
  have hJ : ∀ (g : List W.Point → R) x, insertion x (comap J g) =
      ((J.apply x).map fun z => comap J (insertion z g)).sum := fun g x => funext fun m => by
    rw [Pi.list_sum_apply, List.map_map]
    exact comap_cons J g x m
  funext l
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    have hD : derivation L' (insertion x (comap J f)) l =
        ((J.apply x).map fun z => comap J (derivation L (insertion z f)) l).sum := by
      rw [hJ]
      show D _ l = _
      rw [map_list_sum, List.map_map, Pi.list_sum_apply, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun z _ => ih _)
    have hz : ∀ z ∈ J.apply x, comap J (insertion z (derivation L f)) l =
        ((L.apply z).map fun y => comap J (insertion y f) l).sum +
          koszulSign R s (W'.degree x.1) * comap J (derivation L (insertion z f)) l := by
      intro z hz
      have e : insertion z (derivation L f) = ((L.apply z).map fun y => insertion y f).sum +
          koszulSign R s (W'.degree x.1) • derivation L (insertion z f) := funext fun m => by
        rw [Pi.add_apply, Pi.list_sum_apply, List.map_map, Pi.smul_apply, smul_eq_mul]
        refine (derivation_cons L f z m).trans ?_
        rw [J.degree_of_mem_apply hz, add_zero]
        rfl
      let C : (List W.Point → R) →+ List W'.Point → R :=
        AddMonoidHom.mk' (comap J) (comap_add J)
      rw [e, comap_add, comap_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine congrArg (· + _) ?_
      show C _ l = _
      rw [map_list_sum, List.map_map, Pi.list_sum_apply, List.map_map]
      rfl
    rw [derivation_cons, comap_cons, List.map_congr_left hz, List.sum_map_add,
      List.sum_map_mul_left, hD]
    refine congrArg (· + _) ?_
    have e := congrArg (fun a => (a.map fun y => comap J (insertion y f) l).sum) (h x)
    simp only [List.flatMap_def, List.map_flatten, List.map_map, List.sum_flatten] at e
    simp only [comap_cons]
    exact e

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P} (c : ResidualBases gf)

/-- The forms on a part of the boundary, as boundary fields of abelian BF theory. -/
def sideField (s : Set P.N) (q : ℕ) : sideForms n P.N s q →ₗ[ℝ] formsOn P s q where
  toFun α := ⟨α.1, α.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The variables of a theory with one component as fields of abelian BF theory: a residual
coordinate is a class of the dual bases, a composite field with one letter is a boundary field and
the longer words have no image. -/
def abelianVariables : GradedMap (c.gaugeData.variables Unit) (stateFields P) 0 where
  components
    | Sum.inl (true, _, r) => [⟨Sum.inl ⟨1 - (r.1 : ℕ)⟩,
        LinearMap.toSpanSingleton ℝ (ResidualFields P _) (residualA P r.1 (c.basisA r.1 r.2))⟩]
    | Sum.inl (false, _, r) => [⟨Sum.inl ⟨(n : ℤ) - 1 - (n + 1 - r.1 : ℕ)⟩,
        LinearMap.toSpanSingleton ℝ (ResidualFields P _)
          (residualB P (n + 1 - r.1) (c.basisB r.1 r.2))⟩]
    | Sum.inr (true, I, q) =>
        if I.1.length = 1 then [⟨Sum.inr (Sum.inl q), sideField P.aPart q⟩] else []
    | Sum.inr (false, I, q) =>
        if I.1.length = 1 then [⟨Sum.inr (Sum.inr q), sideField P.aPartᶜ q⟩] else []
  degree_eq
    | Sum.inl (true, _, r), _, h => by
      obtain rfl := List.mem_singleton.1 h
      show (1 : ℤ) - ((r.1 : ℕ) : ℤ) = 1 - ((r.1 : ℕ) : ℤ) + 0
      ring
    | Sum.inl (false, _, r), _, h => by
      obtain rfl := List.mem_singleton.1 h
      have := r.1.2
      show (n : ℤ) - 1 - ((n + 1 - r.1 : ℕ) : ℤ) = ((r.1 : ℕ) : ℤ) - 2 + 0
      omega
    | Sum.inr (true, I, q), _, h => by
      by_cases hI : I.1.length = 1
      · simp only [hI, if_true] at h
        obtain rfl := List.mem_singleton.1 h
        show (1 : ℤ) - q = compositeDegree n true I.1.length - q + 0
        simp [hI, compositeDegree]
      · simp [hI] at h
    | Sum.inr (false, I, q), _, h => by
      by_cases hI : I.1.length = 1
      · simp only [hI, if_true] at h
        obtain rfl := List.mem_singleton.1 h
        show (n : ℤ) - 1 - q = compositeDegree n false I.1.length - q + 0
        simp [hI, compositeDegree]
      · simp [hI] at h

/-- The signed differential of a boundary field. -/
theorem sideField_signedDerivative {s : Set P.N} (hs : IsClopen s) (r : ℤ) (q : ℕ)
    (α : sideForms n P.N s q) :
    sideField s (q + 1) (signedDerivative s r q α) =
      ((r.negOnePow : ℤˣ) : ℤ) • formsOnDeriv P s hs q (sideField s q α) := by
  refine Subtype.ext (funext fun y => ?_)
  show (signedDerivative s r q α).1 y = _
  rw [signedDerivative_apply hs.1, ← Int.cast_smul_eq_zsmul ℝ]
  rfl

/-- The map respects the differentials of the boundary fields. -/
theorem derivation_comap_abelianVariables {R : Type*} [CommRing R]
    (f : List (stateFields P).Point → R) :
    derivation (boundaryMap c.gaugeData P.isClopen_aPart) (comap (abelianVariables c) f) =
      comap (abelianVariables c) (derivation (boundaryDerivative P) f) := by
  refine derivation_comap _ _ _ (fun x => ?_) f
  rcases x with ⟨⟨_ | _, _, r⟩ | ⟨_ | _, I, q⟩, v⟩
  · rfl
  · rfl
  · by_cases hI : I.1.length = 1
    · simp only [GradedMap.apply, abelianVariables, boundaryMap, boundaryDerivative, hI, if_true,
        List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        show compositeDegree n false 1 = n - 1 by simp [compositeDegree]]
      exact congrArg (fun z => [(⟨Sum.inr (Sum.inr (q + 1)), z⟩ : (stateFields P).Point)])
        (sideField_signedDerivative P.isClopen_aPart.compl _ q v)
    · simp only [GradedMap.apply, abelianVariables, boundaryMap, hI, if_false, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  · by_cases hI : I.1.length = 1
    · simp only [GradedMap.apply, abelianVariables, boundaryMap, boundaryDerivative, hI, if_true,
        List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        show compositeDegree n true 1 = 1 by simp [compositeDegree]]
      exact congrArg (fun z => [(⟨Sum.inr (Sum.inl (q + 1)), z⟩ : (stateFields P).Point)])
        (sideField_signedDerivative P.isClopen_aPart _ q v)
    · simp only [GradedMap.apply, abelianVariables, boundaryMap, hI, if_false, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]

end SharedLemmasB
