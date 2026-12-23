/-
The face of a collapse at an interior point as an integral over the sphere of relative positions.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Smooth
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.HiddenSwap
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ModelDeterminant
import Canon.Lemmas.Supplements.BVBFV.RelativePositions
import Canon.Lemmas.Supplements.BVBFV.RelativeSlices
import Canon.Lemmas.Supplements.Manifold.SphereSlices
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.SliceTransport

/-!
# The sphere of relative positions

Points of a manifold that come together at an interior point have relative positions, up to
translations and scalings: the points of a sphere.  The limit of a product of constant forms and of
forms on pairs of the points is constant along rays, so its integral over the sphere is the
difference of its integrals over the planes where the first coordinate is `1` and `-1`.  This is the
contribution of the face as it is written by slices.

## Main definitions

* `Supplements.collapseForms`: the limits of the forms.
* `Supplements.planeValue`: their product on a plane.
* `Supplements.sphereIntegral`: the integral of their product over the sphere.

## Main results

* `Supplements.integral_sphere_eq_planes`: the integral over a sphere by those over two planes.
* `Supplements.integrable_planeValue`: the integrals over the planes converge.
* `Supplements.sphereIntegral_eq_sub`: **the integral over the sphere by those over two planes.**
* `Supplements.sphereIntegral_eq_markedFace`: **the face as an integral over the sphere.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function MeasureTheory Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

open _root_.BVBFV _root_.QuantisationTheory.BVBFV

variable {n m j q N : ℕ}

/-- A form with fixed first vectors is a form in the others. -/
theorem exists_form_append {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ : V [⋀^Fin (q + N)]→L[ℝ] ℝ) (v : Fin q → V) :
    ∃ β : V [⋀^Fin N]→L[ℝ] ℝ, ∀ w, β w = γ (Fin.append v w) :=
  ⟨{ toFun := fun w => γ (Fin.append v w)
     map_update_add' := fun w i x y => by simp only [append_update_natAdd, γ.map_update_add]
     map_update_smul' := fun w i c x => by simp only [append_update_natAdd, γ.map_update_smul]
     map_eq_zero_of_eq' := fun w i k h hik =>
      γ.map_eq_zero_of_eq _ (i := Fin.natAdd q i) (j := Fin.natAdd q k) (by simpa using h)
        (by simpa using hik)
     cont := γ.cont.comp <| continuous_pi fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa only [Fin.append_left] using continuous_const
      · simpa only [Fin.append_right] using continuous_apply i }, fun _ => rfl⟩

/-- A form with fixed last vectors is a form in the others. -/
theorem exists_form_append_left {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ : V [⋀^Fin (q + N)]→L[ℝ] ℝ) (v : Fin N → V) :
    ∃ β : V [⋀^Fin q]→L[ℝ] ℝ, ∀ w, β w = γ (Fin.append w v) :=
  ⟨{ toFun := fun w => γ (Fin.append w v)
     map_update_add' := fun w i x y => by simp only [append_update_castAdd, γ.map_update_add]
     map_update_smul' := fun w i c x => by simp only [append_update_castAdd, γ.map_update_smul]
     map_eq_zero_of_eq' := fun w i k h hik =>
      γ.map_eq_zero_of_eq _ (i := Fin.castAdd N i) (j := Fin.castAdd N k) (by simpa using h)
        (by simpa using hik)
     cont := γ.cont.comp <| continuous_pi fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa only [Fin.append_left] using continuous_apply i
      · simpa only [Fin.append_right] using continuous_const }, fun _ => rfl⟩

/-- **The integral over the sphere by two planes**, those where the first coordinate is `1` and
`-1`. -/
theorem integral_sphere_eq_planes {N : ℕ}
    {α : EuclideanSpace ℝ (Fin (N + 1)) → EuclideanSpace ℝ (Fin (N + 1)) [⋀^Fin N]→L[ℝ] ℝ}
    (hα : ∀ ε : ℝ, ε ≠ 0 → ∀ᵐ y : EuclideanSpace ℝ (Fin N), ∀ r : ℝ, 0 < r → ∀ c : Fin N → ℝ,
      α (r • WithLp.toLp 2 (Fin.cons ε y)) (fun i => r • (EuclideanSpace.single i.succ 1 -
        c i • WithLp.toLp 2 (Fin.cons ε y))) =
      α (WithLp.toLp 2 (Fin.cons ε y)) fun i => EuclideanSpace.single i.succ 1)
    (hint : ∀ ε : ℝ, ε ≠ 0 → Integrable fun y : EuclideanSpace ℝ (Fin N) =>
      α (WithLp.toLp 2 (Fin.cons ε y)) fun i => EuclideanSpace.single i.succ 1) :
    Manifold.integral (𝓡 N) (Manifold.sphereOrientation N)
        (Manifold.pullback (𝓡 N) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1)))
          (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1 → _) α) =
      (∫ y : EuclideanSpace ℝ (Fin N),
          α (WithLp.toLp 2 (Fin.cons 1 y)) fun i => EuclideanSpace.single i.succ 1) -
        ∫ y : EuclideanSpace ℝ (Fin N),
          α (WithLp.toLp 2 (Fin.cons (-1) y)) fun i => EuclideanSpace.single i.succ 1 := by
  let a : EuclideanSpace ℝ (Fin (N + 1)) := EuclideanSpace.single 0 1
  have hσ : ∀ (s : Bool) (y : EuclideanSpace ℝ (Fin N)), (bif s then a else -a) +
      horizontalLift N y = WithLp.toLp 2 (Fin.cons (bif s then 1 else -1) y) :=
    fun s y => PiLp.ext fun i => by
      cases s <;> refine Fin.cases ?_ (fun i => ?_) i <;> simp [a]
  have hε : ∀ s : Bool, (bif s then 1 else -1 : ℝ) ≠ 0 := by simp
  have h := integral_sphere_eq_sub (a := a) (J := horizontalLift N) (α := α) ?_ (fun s => ?_)
    fun s => ?_
  · refine h.trans (congrArg₂ (· - ·) ?_ ?_) <;> refine integral_congr_ae (.of_forall fun y => ?_)
    · exact (congrArg₂ (fun u w => α u w) (hσ true y) (funext horizontalLift_single_one))
    · exact (congrArg₂ (fun u w => α u w) (hσ false y) (funext horizontalLift_single_one))
  · refine Eq.trans (congrArg _ (funext fun i => ?_)) (Basis.det_self _)
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [a, horizontalLift_single_one]
  · simpa only [hσ, horizontalLift_single_one] using hα _ (hε s)
  · simpa only [hσ, horizontalLift_single_one] using hint _ (hε s)

variable {P : PolarisedManifold n} {η : P.PairForm m} {x : P.M}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ}

/-- **The limit form of an edge kills radial vectors.** -/
theorem edgeLimit_radial (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (hη : IsSmoothOnTwoPoints P η)
    (hα : IsClusterEdgeLimit η x α) (w : EuclideanSpace ℝ (Fin (n + 1))) (hw : w ≠ 0)
    (v : Fin m → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) (i : Fin m)
    (c : ℝ) (hv : v i = (0, c • w)) : α w v = 0 := by
  obtain ⟨β, hrad, hβ⟩ := exists_clusterEdgeLimit hη hx
  have hw' : (0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) w ≠
    ContinuousLinearMap.id ℝ _ w := hw.symm
  have h := congrArg (fun f => f v) (tendsto_nhds_unique (tendsto_pullback_collapse hx hα _ _ hw')
    (tendsto_pullback_collapse hx hβ _ _ hw'))
  refine Eq.trans ?_ (hrad w hw v i c hv)
  simpa using h

section Rays

/-- The base point and the difference of the relative positions of the ends of an edge. -/
private def edgeDifference (e : Fin (j + 2) × Fin (j + 2)) :
    EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((relativePoint e.2 - relativePoint e.1).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Constant forms of the base and the limit forms of the edges. -/
private def relativeForms (α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ)
    (A : List (HomForm (EuclideanSpace ℝ (Fin (n + 1)))))
    (L : List (Fin (j + 2) × Fin (j + 2))) (u : RelativePositions n j) :
    List (HomForm (EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j)) :=
  A.map (·.comp (ContinuousLinearMap.fst ℝ _ _)) ++ L.map fun e =>
    ⟨m, (α (relativePoints u e.2 - relativePoints u e.1)).compContinuousLinearMap
      (edgeDifference e)⟩

variable {A : List (HomForm (EuclideanSpace ℝ (Fin (n + 1))))}
  {L : List (Fin (j + 2) × Fin (j + 2))}

/-- **The limit product is constant along rays**, and it does not see radial vectors. -/
private theorem wedgeValue_relativeForms_smul (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    (hη : IsSmoothOnTwoPoints P η) (hα : IsClusterEdgeLimit η x α) {u : RelativePositions n j}
    (hu : ∀ e ∈ L, relativePoints u e.1 ≠ relativePoints u e.2) {r : ℝ} (hr : 0 < r)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) (c : Fin N → ℝ)
    (w : Fin N → RelativePositions n j) :
    wedgeValue (relativeForms α A L (r • u))
        (Fin.append (fun i => (v i, 0)) fun i => (0, r • (w i - c i • u))) =
      wedgeValue (relativeForms α A L u) (Fin.append (fun i => (v i, 0)) fun i => (0, w i)) := by
  let X := EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j × ℝ
  let b : X →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := ContinuousLinearMap.fst ℝ _ _
  let w₀ : X →L[ℝ] RelativePositions n j :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let c₀ : X →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let z : Fin (q + N) → X := Fin.append (fun i => (v i, 0, 0)) fun i => (0, w i, c i)
  have hzl : ∀ i, z (Fin.castAdd N i) = (v i, 0, 0) := fun i => Fin.append_left _ _ i
  have hzr : ∀ i, z (Fin.natAdd q i) = (0, w i, c i) := fun i => Fin.append_right _ _ i
  have h1 : Fin.append (fun i => (v i, 0)) (fun i => (0, r • (w i - c i • u))) =
      b.prod (r • (w₀ - c₀.smulRight u)) ∘ z :=
    funext fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [comp_apply, hzl, Fin.append_left]
        exact Prod.ext rfl (show 0 = r • ((0 : RelativePositions n j) - (0 : ℝ) • u) by simp)
      · rw [comp_apply, hzr, Fin.append_right]
        rfl
  have h2 : Fin.append (fun i => (v i, 0)) (fun i => (0, w i)) = b.prod w₀ ∘ z :=
    funext fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [comp_apply, hzl, Fin.append_left]
        rfl
      · rw [comp_apply, hzr, Fin.append_right]
        rfl
  rw [h1, h2, ← wedgeValue_map_comp, ← wedgeValue_map_comp, relativeForms, relativeForms,
    List.map_append, List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
  congr 2
  refine List.map_congr_left fun e he => Sigma.ext rfl (heq_of_eq ?_)
  set p := relativePoints u e.2 - relativePoints u e.1 with hp
  have hp0 : p ≠ 0 := sub_ne_zero.2 (hu e he).symm
  let d : RelativePositions n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    relativePoint e.2 - relativePoint e.1
  have hd : d u = p := by simp [d, hp]
  have hrp : relativePoints (r • u) e.2 - relativePoints (r • u) e.1 = r • p := by
    simp only [← relativePoint_apply, map_smul, hp, smul_sub]
  refine Eq.trans ?_ (Union.comp_eq_of_sub_radial (edgeLimit_radial hx hη hα) hp0
    (T := b.prod (d.comp w₀ - c₀.smulRight p)) (T' := (edgeDifference e).comp (b.prod w₀))
    fun z => ⟨-c₀ z, ?_⟩)
  · rw [← edgeLimit_smul hx hα hp0 hr]
    ext z
    show α (relativePoints (r • u) e.2 - relativePoints (r • u) e.1) _ = α (r • p) _
    rw [hrp]
    refine congrArg _ (funext fun i => Prod.ext rfl ?_)
    show d (r • (w₀ (z i) - c₀ (z i) • u)) = r • (d (w₀ (z i)) - c₀ (z i) • p)
    rw [map_smul, map_sub, map_smul, hd]
  · refine Prod.ext (by simp [edgeDifference]) ?_
    show d (w₀ z) - c₀ z • p = d (w₀ z) + -c₀ z • p
    rw [neg_smul, sub_eq_add_neg]

end Rays

/-- Constant forms of the base and the limit of a form on pairs at the ends of each edge. -/
abbrev collapseForms (η : P.PairForm m) (x : P.M)
    (A : List (HomForm (EuclideanSpace ℝ (Fin (n + 1)))))
    (L : List (Fin (j + 2) × Fin (j + 2))) (u : RelativePositions n j) :
    List (HomForm (EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j)) :=
  A.map (·.comp (ContinuousLinearMap.fst ℝ _ _)) ++ L.map fun e =>
    ⟨m, limUnder (𝓝[>] (0 : ℝ)) fun t =>
      Manifold.pullback 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j)
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (fun z => (collapsingPoints x t z e.1, collapsingPoints x t z e.2)) η (0, u)⟩

/-- The product of forms on a plane of relative positions, where the first coordinate is `ε`. -/
abbrev planeValue (B : RelativePositions n j →
      List (HomForm (EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j)))
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin (j * (n + 1) + n))) : ℝ :=
  wedgeValue (B (WithLp.toLp 2 (Fin.cons ε y)))
    (Fin.append (fun i => (v i, 0)) fun i => (0, EuclideanSpace.single i.succ 1))

/-- The integral of a product of forms over the sphere of relative positions. -/
abbrev sphereIntegral (B : RelativePositions n j →
      List (HomForm (EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j)))
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  Manifold.integral (𝓡 (j * (n + 1) + n)) (Manifold.sphereOrientation (j * (n + 1) + n))
    (Manifold.pullback (𝓡 (j * (n + 1) + n)) 𝓘(ℝ, RelativePositions n j)
      (Subtype.val : Metric.sphere (0 : RelativePositions n j) 1 → RelativePositions n j) fun u =>
        formOfValues fun w : Fin (j * (n + 1) + n) → RelativePositions n j =>
          wedgeValue (B u) (Fin.append (fun i => (v i, 0)) fun i => (0, w i)))

variable {A : List (HomForm (EuclideanSpace ℝ (Fin (n + 1))))}
  {L : List (Fin (j + 2) × Fin (j + 2))}

/-- At distinct points the limits are the limit forms of the edges. -/
private theorem relativeForms_eq_collapseForms (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    (hα : IsClusterEdgeLimit η x α) (hL : ∀ e ∈ L, e.1 ≠ e.2) {u : RelativePositions n j}
    (hu : Injective (relativePoints u)) : collapseForms η x A L u = relativeForms α A L u :=
  congrArg (_ ++ ·) (List.map_congr_left fun e he => Sigma.ext rfl (heq_of_eq
    (tendsto_pullback_collapsingPoints hx hα (hu.ne (hL e he))).limUnder_eq))

variable {η : P.PairForm n} {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
  {B : RelativePositions n j →
    List (HomForm (EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j))}

/-- **The planes are the slices.** -/
private theorem planeValue_relativeForms {κ : EuclideanSpace ℝ (Fin (j * (n + 1) + n)) ≃L[ℝ]
      ConfigurationVector n j 1} {π : Equiv.Perm (Fin (j * (n + 1) + n))}
    (hπ : Equiv.Perm.sign π = 1)
    (hκ : ∀ (ε : ℝ) (y : EuclideanSpace ℝ (Fin (j * (n + 1) + n))),
      relativePoints (n := n) (j := j) (WithLp.toLp 2 (Fin.cons ε y)) = interiorRelative ε (κ y))
    (hκπ : ∀ i, κ (EuclideanSpace.single (π i) 1) =
      interiorFrame n j (Fin.cast (by rw [one_mul]) i))
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin (j * (n + 1) + n))) :
    planeValue (relativeForms α A L) v ε y =
      markedValue α α A (L.map (Prod.mk false)) v ε (κ y) := by
  set u : RelativePositions n j := WithLp.toLp 2 (Fin.cons ε y) with hu
  let J := horizontalLift (j * (n + 1) + n)
  let Λ : InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((J.comp κ.symm.toContinuousLinearMap).comp (ContinuousLinearMap.snd ℝ _ _))
  obtain ⟨β, hβ⟩ := exists_form_append
    (wedgeForm (q + (j * (n + 1) + n)) (relativeForms α A L u)) fun i => (v i, 0)
  have h1 : planeValue (relativeForms α A L) v ε y =
      β ((fun i => (0, EuclideanSpace.single i.succ 1)) ∘ π) := by
    refine Eq.trans ?_ (β.toAlternatingMap.map_perm _ π).symm
    rw [hπ, one_smul]
    exact ((hβ _).trans (wedgeForm_apply _ _)).symm
  have hJ : ∀ a (z : ConfigurationVector n j 1),
      relativePoint a (J (κ.symm z)) = interiorRelativeDeriv a z := by
    intro a z
    have h2 : ∀ y, relativePoint a (J y) = interiorRelative 0 (κ y) a := fun y => by
      rw [← hκ, relativePoint_apply]
      exact congrArg (relativePoints · a)
        (PiLp.ext fun i => by refine Fin.cases ?_ (fun i => ?_) i <;> rfl)
    have h3 := interiorRelative_add 0 0 z a
    have h4 := h2 0
    rw [map_zero, map_zero, map_zero] at h4
    rw [h2, κ.apply_symm_apply, ← zero_add z, h3, ← h4, zero_add, zero_add]
  have hforms : (relativeForms α A L u).map (·.comp Λ) =
      A.map (·.comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n j 1))) ++
        (L.map (Prod.mk false)).map (markedItemForm α α ε (κ y)) := by
    rw [relativeForms, List.map_append, List.map_map, List.map_map, List.map_map]
    refine congrArg (_ ++ ·) (List.map_congr_left fun e _ => Sigma.ext rfl (heq_of_eq ?_))
    ext z
    show α (relativePoints u e.2 - relativePoints u e.1) _ =
      α (interiorRelative ε (κ y) e.2 - interiorRelative ε (κ y) e.1) _
    rw [hκ]
    exact congrArg _ (funext fun i => Prod.ext rfl (congrArg₂ (· - ·) (hJ e.2 _) (hJ e.1 _)))
  rw [h1, hβ, wedgeForm_apply, markedValue, ← hforms, wedgeValue_map_comp,
    wedgeValue_congr_cast _ (show q + (j * (n + 1) + n) = q + (j * (n + 1) + 1 * n) by
      rw [one_mul])]
  refine congrArg _ (funext fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [comp_apply, comp_apply, Fin.append_left]
    refine Eq.trans ?_ (congrArg Λ (Fin.append_left _ _ i)).symm
    exact Prod.ext rfl (by simp [Λ])
  · rw [comp_apply, comp_apply, Fin.append_right]
    refine Eq.trans ?_ (congrArg Λ (Fin.append_right _ _ (Fin.cast (by rw [one_mul]) i))).symm
    refine Prod.ext rfl ?_
    show EuclideanSpace.single (π i).succ 1 = J (κ.symm (interiorFrame n j _))
    rw [← hκπ, κ.symm_apply_apply, horizontalLift_single_one]

/-- Almost everywhere on a plane the points are distinct. -/
theorem ae_injective_relativePoints {ε : ℝ} (hε : ε ≠ 0) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin (j * (n + 1) + n)),
      Injective (relativePoints (n := n) (j := j) (WithLp.toLp 2 (Fin.cons ε y))) := by
  obtain ⟨κ, π, -, hκ, -, hm⟩ := exists_planeEquiv n j
  filter_upwards [hm.quasiMeasurePreserving.ae
    (eventuallyEq_univ.1 (interiorDomain_ae_eq_univ hε))] with y hy
  rw [hκ]
  exact hy

variable (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (hη : IsSmoothOnTwoPoints P η)
  (hL : ∀ e ∈ L, e.1 ≠ e.2)
  (hB : ∀ u, Injective (relativePoints u) → B u = collapseForms η x A L u)
  (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)))

include hx hL hB in
/-- The integrals over the planes are those over the slices. -/
private theorem planeValue_slice (hα : IsClusterEdgeLimit η x α) {ε : ℝ} (hε : ε ≠ 0) :
    (Integrable (planeValue B v ε) ↔
      IntegrableOn (markedValue α α A (L.map (Prod.mk false)) v ε) (interiorDomain ε)) ∧
    ∫ y, planeValue B v ε y =
      ∫ u in interiorDomain ε, markedValue α α A (L.map (Prod.mk false)) v ε u := by
  obtain ⟨κ, π, hπ, hκ, hκπ, hm⟩ := exists_planeEquiv n j
  have h : planeValue B v ε =ᵐ[volume]
      markedValue α α A (L.map (Prod.mk false)) v ε ∘ κ := by
    filter_upwards [ae_injective_relativePoints hε] with y hy
    rw [planeValue, hB _ hy, relativeForms_eq_collapseForms hx hα hL hy]
    exact planeValue_relativeForms hπ hκ hκπ v ε y
  have hemb : MeasurableEmbedding κ := κ.toHomeomorph.measurableEmbedding
  rw [integrable_congr h, hm.integrable_comp_emb hemb, integral_congr_ae h]
  refine ⟨?_, (hm.integral_comp hemb _).trans ?_⟩
  · rw [← integrableOn_univ, integrableOn_congr_set_ae (interiorDomain_ae_eq_univ hε).symm]
  · rw [← setIntegral_univ, setIntegral_congr_set (interiorDomain_ae_eq_univ hε).symm]

include hx hη hL hB

/-- **The integrals over the planes converge.** -/
theorem integrable_planeValue {ε : ℝ} (hε : ε ≠ 0) : Integrable (planeValue B v ε) := by
  obtain ⟨α, -, hα⟩ := exists_clusterEdgeLimit hη hx
  refine (planeValue_slice hx hL hB v hα hε).1.2
    (integrableOn_markedValue hx hη hη hα hα (fun e he => ?_) A v ε)
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  exact hL e' he'

/-- **The integral over the sphere** is the difference of those over two planes. -/
theorem sphereIntegral_eq_sub :
    sphereIntegral B v = (∫ y, planeValue B v 1 y) - ∫ y, planeValue B v (-1) y := by
  obtain ⟨α, -, hα⟩ := exists_clusterEdgeLimit hη hx
  let F : RelativePositions n j → RelativePositions n j [⋀^Fin (j * (n + 1) + n)]→L[ℝ] ℝ := fun u =>
    formOfValues fun w => wedgeValue (B u) (Fin.append (fun i => (v i, 0)) fun i => (0, w i))
  have hF : ∀ u, Injective (relativePoints u) → ∀ w, F u w =
      wedgeValue (relativeForms α A L u) (Fin.append (fun i => (v i, 0)) fun i => (0, w i)) := by
    intro u hu w
    obtain ⟨β, hβ⟩ := exists_form_append
      (wedgeForm (q + (j * (n + 1) + n)) (relativeForms α A L u)) fun i => (v i, 0)
    have h : ∀ w : Fin (j * (n + 1) + n) → RelativePositions n j,
        β.compContinuousLinearMap (ContinuousLinearMap.inr ℝ _ _) w =
          wedgeValue (B u) (Fin.append (fun i => (v i, 0)) fun i => (0, w i)) := fun w => by
      rw [hB u hu, relativeForms_eq_collapseForms hx hα hL hu]
      exact (hβ _).trans (wedgeForm_apply _ _)
    rw [show F u = _ from formOfValues_eq _ h, h, hB u hu,
      relativeForms_eq_collapseForms hx hα hL hu]
  have hplane : ∀ ε : ℝ, ε ≠ 0 → (fun y : EuclideanSpace ℝ (Fin (j * (n + 1) + n)) =>
      F (WithLp.toLp 2 (Fin.cons ε y)) fun i => EuclideanSpace.single i.succ 1) =ᵐ[volume]
        planeValue B v ε := fun ε hε => by
    filter_upwards [ae_injective_relativePoints hε] with y hy
    rw [hF _ hy, planeValue, hB _ hy, relativeForms_eq_collapseForms hx hα hL hy]
  refine (integral_sphere_eq_planes (α := F) (fun ε hε => ?_) fun ε hε => ?_).trans ?_
  · filter_upwards [ae_injective_relativePoints hε] with y hy r hr c
    have hr' : Injective (relativePoints (r • (WithLp.toLp 2 (Fin.cons ε y) :
        RelativePositions n j))) := fun b b' h => hy (by
      simp only [← relativePoint_apply, map_smul] at h ⊢
      exact smul_right_injective _ hr.ne' h)
    rw [hF _ hr', hF _ hy]
    exact wedgeValue_relativeForms_smul hx hη hα (fun e he => hy.ne (hL e he)) hr v c _
  · exact (integrable_congr (hplane ε hε)).2 (integrable_planeValue hx hη hL hB v hε)
  · exact congrArg₂ (· - ·) (integral_congr_ae (hplane 1 one_ne_zero))
      (integral_congr_ae (hplane (-1) (neg_ne_zero.2 one_ne_zero)))

/-- **The face as an integral over the sphere.** -/
theorem sphereIntegral_eq_markedFace (hα : IsClusterEdgeLimit η x α) :
    sphereIntegral B v = markedFace α α A (L.map (Prod.mk false)) v := by
  rw [sphereIntegral_eq_sub hx hη hL hB, (planeValue_slice hx hL hB v hα one_ne_zero).2,
    (planeValue_slice hx hL hB v hα (neg_ne_zero.2 one_ne_zero)).2, markedFace]

end Supplements
