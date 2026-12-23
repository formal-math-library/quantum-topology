/-
The supermanifold of a vector bundle.
-/
import Canon.Supergeometry.Supermanifold
import Canon.Lemmas.ExteriorAlgebra.Supercommute
import Canon.Lemmas.Published5.SmoothExterior
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The supermanifold of a vector bundle

A real or complex vector bundle `E` of rank `q` over a manifold `X` of dimension `p` gives a real or
complex supermanifold `ΠE` of dimension `p|q`, whose functions are the smooth sections of the
exterior algebra of the dual bundle. The dual bundle is given by the ranges of a smooth family `P`
of idempotent matrices, as every bundle over a manifold can be.

## Main definitions

* `Published5.BundleReversal.exteriorSections P U`: the sections over `U` of the exterior algebra of
  the bundle of the ranges of `P`.
* `Published5.BundleReversal.bundleEquiv`: over a small chart they are the functions of a
  superdomain.
* `Published5.BundleReversal.reversal`: the supermanifold.

## Main results

* `Published5.BundleReversal.existsUnique_restrict`: the sections form a sheaf.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Published5.BundleReversal

open SmoothExterior

variable {𝕜 : Type} [RCLike 𝕜] {a b c : ℕ}

section Idempotent

variable {m q : ℕ}

/-- The map that intertwines two idempotents. -/
def intertwiner {R : Type*} [Ring R] (P P₀ : R) : R :=
  P * P₀ + (1 - P) * (1 - P₀)

theorem intertwiner_self {R : Type*} [Ring R] {P : R} (h : P * P = P) : intertwiner P P = 1 := by
  simp only [intertwiner, mul_sub, sub_mul, h, one_mul, mul_one]
  abel

theorem mul_intertwiner {R : Type*} [Ring R] {P P₀ : R} (h : P * P = P) (h₀ : P₀ * P₀ = P₀) :
    P * intertwiner P P₀ = intertwiner P P₀ * P₀ := by
  simp only [intertwiner, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, h, one_mul, mul_one]
  simp only [mul_assoc, h₀]
  abel

/-- An idempotent of rank `q` factors through `𝕜^q`. -/
theorem exists_factorization {P₀ : (Fin m → 𝕜) →L[𝕜] (Fin m → 𝕜)} (h : P₀ * P₀ = P₀)
    (hq : Module.finrank 𝕜 (LinearMap.range P₀.toLinearMap) = q) :
    ∃ (F : (Fin q → 𝕜) →L[𝕜] (Fin m → 𝕜)) (K : (Fin m → 𝕜) →L[𝕜] (Fin q → 𝕜)),
      K ∘L F = ContinuousLinearMap.id 𝕜 _ ∧ F ∘L K = P₀ := by
  have e : LinearMap.range P₀.toLinearMap ≃L[𝕜] (Fin q → 𝕜) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hq, Module.finrank_fin_fun])
  have hP : ∀ v, P₀ (P₀ v) = P₀ v := fun v => DFunLike.congr_fun h v
  refine ⟨(Submodule.subtypeL _).comp e.symm.toContinuousLinearMap,
    e.toContinuousLinearMap.comp (P₀.codRestrict _ fun v => LinearMap.mem_range_self _ v), ?_, ?_⟩
  · ext1 c
    obtain ⟨w, hw⟩ := (e.symm c).2
    refine (congrArg e (Subtype.ext ?_)).trans (e.apply_symm_apply c)
    change P₀ (e.symm c).1 = (e.symm c).1
    rw [← hw]
    exact hP w
  · ext1 v
    change (e.symm (e _)).1 = P₀ v
    rw [e.symm_apply_apply]
    rfl

end Idempotent

/-- The maps of exterior algebras of two continuous linear maps, one after the other. -/
theorem map_map (S : (Fin b → 𝕜) →L[𝕜] (Fin c → 𝕜)) (T : (Fin a → 𝕜) →L[𝕜] (Fin b → 𝕜))
    (w : ExteriorAlgebra 𝕜 (Fin a → 𝕜)) :
    ExteriorAlgebra.map S.toLinearMap (ExteriorAlgebra.map T.toLinearMap w) =
      ExteriorAlgebra.map (S ∘L T).toLinearMap w :=
  DFunLike.congr_fun (ExteriorAlgebra.map_comp_map T.toLinearMap S.toLinearMap) w

theorem map_id (w : ExteriorAlgebra 𝕜 (Fin a → 𝕜)) :
    ExteriorAlgebra.map (ContinuousLinearMap.id 𝕜 (Fin a → 𝕜)).toLinearMap w = w :=
  DFunLike.congr_fun (ExteriorAlgebra.map_id (R := 𝕜) (M := Fin a → 𝕜)) w

section Bundle

open Supermanifold (chartPreimage)

universe u

variable {p m q : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin p)) X]
  (P : X → (Fin m → 𝕜) →L[𝕜] (Fin m → 𝕜))

/-- The sections over `U` of the exterior algebra of the bundle of the ranges of a family of
idempotents. -/
def exteriorSections (U : Opens X) : Subalgebra 𝕜 (U → ExteriorAlgebra 𝕜 (Fin m → 𝕜)) :=
  SmoothExterior.algebra 𝕜 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) U m ⊓
    { carrier := {w | ∀ y : U, ExteriorAlgebra.map (P y).toLinearMap (w y) = w y}
      mul_mem' := fun hv hw y => by rw [Pi.mul_apply, map_mul, hv y, hw y]
      add_mem' := fun hv hw y => by rw [Pi.add_apply, map_add, hv y, hw y]
      algebraMap_mem' := fun r y => AlgHom.commutes _ r }

variable {P} [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ X]
  (hP : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p))
    𝓘(ℝ, (Fin m → 𝕜) →L[𝕜] (Fin m → 𝕜)) ∞ P) (hPP : ∀ x, P x * P x = P x)

include hP in
omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ X] in
theorem contMDiff_intertwiner (x₀ : X) : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p))
    𝓘(ℝ, (Fin m → 𝕜) →L[𝕜] (Fin m → 𝕜)) ∞ fun y => intertwiner (P y) (P x₀) := by
  have h : ContDiff 𝕜 ∞ fun T : (Fin m → 𝕜) →L[𝕜] (Fin m → 𝕜) => intertwiner T (P x₀) :=
    (contDiff_id.mul contDiff_const).add ((contDiff_const.sub contDiff_id).mul contDiff_const)
  exact (h.restrict_scalars ℝ).comp_contMDiff hP

/-- A chart at a point, on whose domain the ranges of the idempotents are those at the point. -/
def bundleChart (x₀ : X) : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin p)) :=
  (chartAt (EuclideanSpace ℝ (Fin p)) x₀).restrOpen {y | IsUnit (intertwiner (P y) (P x₀))}
    (Units.isOpen.preimage (contMDiff_intertwiner hP x₀).continuous)

/-- The domain of the chart. -/
def bundleSource (x₀ : X) : Opens X :=
  ⟨(bundleChart hP x₀).source, (bundleChart hP x₀).open_source⟩

/-- The image of the chart. -/
def bundleTarget (x₀ : X) : Opens (EuclideanSpace ℝ (Fin p)) :=
  ⟨(bundleChart hP x₀).target, (bundleChart hP x₀).open_target⟩

/-- The chart as a homeomorphism. -/
def bundleHomeomorph (x₀ : X) : bundleSource hP x₀ ≃ₜ bundleTarget hP x₀ :=
  (bundleChart hP x₀).toHomeomorphSourceTarget

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ X] in
include hPP in
theorem mem_bundleSource (x₀ : X) : x₀ ∈ bundleSource hP x₀ :=
  ⟨mem_chart_source _ x₀, by
    show IsUnit (intertwiner (P x₀) (P x₀))
    rw [intertwiner_self (hPP x₀)]
    exact isUnit_one⟩

variable {x₀ : X} {V : Opens (EuclideanSpace ℝ (Fin p))}

/-- The points of the manifold with given coordinates. -/
def ofCoords (hV : V ≤ bundleTarget hP x₀) (z : V) : chartPreimage (bundleHomeomorph hP x₀) V :=
  ⟨(bundleChart hP x₀).symm z, (bundleHomeomorph hP x₀).symm ⟨z, hV z.2⟩, by simp, rfl⟩

/-- The coordinates of points of the manifold. -/
def toCoords (y : chartPreimage (bundleHomeomorph hP x₀) V) : V :=
  ⟨bundleChart hP x₀ y, by
    obtain ⟨_, z, hz, rfl⟩ := y
    exact hz⟩

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ X] in
theorem mem_source (y : chartPreimage (bundleHomeomorph hP x₀) V) :
    y.1 ∈ (bundleChart hP x₀).source := by
  obtain ⟨_, z, hz, rfl⟩ := y
  exact z.2

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ X] in
theorem toCoords_ofCoords (hV : V ≤ bundleTarget hP x₀) (z : V) :
    toCoords hP (ofCoords hP hV z) = z :=
  Subtype.ext ((bundleChart hP x₀).right_inv (hV z.2))

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ X] in
theorem ofCoords_toCoords (hV : V ≤ bundleTarget hP x₀)
    (y : chartPreimage (bundleHomeomorph hP x₀) V) : ofCoords hP hV (toCoords hP y) = y :=
  Subtype.ext ((bundleChart hP x₀).left_inv (mem_source hP y))

theorem contMDiff_ofCoords (hV : V ≤ bundleTarget hP x₀) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞
      (ofCoords hP hV) := by
  refine (ContMDiff.subtypeVal_comp_iff _ _).1 fun z => ?_
  refine (contMDiffAt_subtype_iff (f := (bundleChart hP x₀).symm) (x := z)).2 ?_
  exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin p))) (x := x₀)).contMDiffAt
    ((chartAt (EuclideanSpace ℝ (Fin p)) x₀).open_target.mem_nhds (hV z.2).1)

theorem contMDiff_toCoords :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞
      (toCoords hP (x₀ := x₀) (V := V)) := by
  refine (ContMDiff.subtypeVal_comp_iff _ _).1 fun y => ?_
  refine (contMDiffAt_subtype_iff (f := bundleChart hP x₀) (x := y)).2 ?_
  exact (contMDiffOn_chart (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin p))) (x := x₀)).contMDiffAt
    ((chartAt (EuclideanSpace ℝ (Fin p)) x₀).open_source.mem_nhds (mem_source hP y).1)

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ X] in
theorem isUnit_intertwiner (y : chartPreimage (bundleHomeomorph hP x₀) V) :
    IsUnit (intertwiner (P y.1) (P x₀)) :=
  (mem_source hP y).2

variable {F : (Fin q → 𝕜) →L[𝕜] (Fin m → 𝕜)} {K : (Fin m → 𝕜) →L[𝕜] (Fin q → 𝕜)}

theorem contMDiff_inverse (hV : V ≤ bundleTarget hP x₀)
    (K : (Fin m → 𝕜) →L[𝕜] (Fin q → 𝕜)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, (Fin m → 𝕜) →L[𝕜] (Fin q → 𝕜)) ∞
      fun z : V => K ∘L Ring.inverse (intertwiner (P (ofCoords hP hV z).1) (P x₀)) := fun z => by
  obtain ⟨b, hb⟩ := isUnit_intertwiner hP (ofCoords hP hV z)
  have h1 : ContDiffAt 𝕜 ∞ Ring.inverse (intertwiner (P (ofCoords hP hV z).1) (P x₀)) :=
    hb ▸ contDiffAt_ringInverse 𝕜 b
  have h2 := ContDiffAt.comp_contMDiffAt
    (f := fun z : V => intertwiner (P (ofCoords hP hV z).1) (P x₀)) (x := z)
    (h1.restrict_scalars ℝ) (((contMDiff_intertwiner hP x₀).comp contMDiff_subtype_val).comp
      (contMDiff_ofCoords hP hV) z)
  exact ((ContinuousLinearMap.compL 𝕜 (Fin m → 𝕜) (Fin m → 𝕜) (Fin q → 𝕜) K).restrictScalars
    ℝ).contMDiff.contMDiffAt.comp z h2

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ X] in
theorem contMDiff_frame (F : (Fin q → 𝕜) →L[𝕜] (Fin m → 𝕜)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, (Fin q → 𝕜) →L[𝕜] (Fin m → 𝕜)) ∞
      fun y : chartPreimage (bundleHomeomorph hP x₀) V => intertwiner (P y.1) (P x₀) ∘L F :=
  (((ContinuousLinearMap.compL 𝕜 (Fin q → 𝕜) (Fin m → 𝕜) (Fin m → 𝕜)).flip F).restrictScalars
    ℝ).contMDiff.comp ((contMDiff_intertwiner hP x₀).comp contMDiff_subtype_val)

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin p)) X]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ X] in
include hPP in
theorem idempotent_comp_frame (hKF : K ∘L F = ContinuousLinearMap.id 𝕜 _)
    (hFK : F ∘L K = P x₀) (y : X) :
    P y ∘L (intertwiner (P y) (P x₀) ∘L F) = intertwiner (P y) (P x₀) ∘L F := by
  have hF : P x₀ ∘L F = F := by
    rw [← hFK, ContinuousLinearMap.comp_assoc, hKF, ContinuousLinearMap.comp_id]
  have h : P y ∘L intertwiner (P y) (P x₀) = intertwiner (P y) (P x₀) ∘L P x₀ :=
    mul_intertwiner (hPP y) (hPP x₀)
  rw [← ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_assoc, hF]

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin p)) X]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ X] in
include hPP in
theorem frame_comp_inverse (hFK : F ∘L K = P x₀) {y : X}
    (hy : IsUnit (intertwiner (P y) (P x₀))) :
    (intertwiner (P y) (P x₀) ∘L F) ∘L (K ∘L Ring.inverse (intertwiner (P y) (P x₀))) = P y := by
  have h : intertwiner (P y) (P x₀) ∘L P x₀ = P y ∘L intertwiner (P y) (P x₀) :=
    (mul_intertwiner (hPP y) (hPP x₀)).symm
  have h1 : intertwiner (P y) (P x₀) ∘L Ring.inverse (intertwiner (P y) (P x₀)) =
      ContinuousLinearMap.id 𝕜 _ := Ring.mul_inverse_cancel _ hy
  rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc F K, hFK,
    ← ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_assoc, h1,
    ContinuousLinearMap.comp_id]

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ X] [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin p)) X] in
theorem inverse_comp_frame (hKF : K ∘L F = ContinuousLinearMap.id 𝕜 _) {y : X}
    (hy : IsUnit (intertwiner (P y) (P x₀))) :
    (K ∘L Ring.inverse (intertwiner (P y) (P x₀))) ∘L (intertwiner (P y) (P x₀) ∘L F) =
      ContinuousLinearMap.id 𝕜 _ := by
  have h1 : Ring.inverse (intertwiner (P y) (P x₀)) ∘L intertwiner (P y) (P x₀) =
      ContinuousLinearMap.id 𝕜 _ := Ring.inverse_mul_cancel _ hy
  rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc _ _ F, h1,
    ContinuousLinearMap.id_comp, hKF]

/-- The sections over a chart as functions of a superdomain. -/
def bundleEquiv (hV : V ≤ bundleTarget hP x₀) (hKF : K ∘L F = ContinuousLinearMap.id 𝕜 _)
    (hFK : F ∘L K = P x₀) :
    exteriorSections (p := p) P (chartPreimage (bundleHomeomorph hP x₀) V) ≃ₐ[𝕜]
      SmoothExterior.algebra 𝕜 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) V q where
  toFun w := ⟨fun z => ExteriorAlgebra.map
      (K ∘L Ring.inverse (intertwiner (P (ofCoords hP hV z).1) (P x₀))).toLinearMap
        (w.1 (ofCoords hP hV z)),
    SmoothExterior.map_mem (contMDiff_inverse hP hV K)
      (SmoothExterior.comp_mem w.2.1 (contMDiff_ofCoords hP hV))⟩
  invFun v := ⟨fun y => ExteriorAlgebra.map (intertwiner (P y.1) (P x₀) ∘L F).toLinearMap
      (v.1 (toCoords hP y)),
    SmoothExterior.map_mem (contMDiff_frame hP F)
      (SmoothExterior.comp_mem v.2 (contMDiff_toCoords hP)), fun y => by
      rw [map_map, idempotent_comp_frame hPP hKF hFK y.1]⟩
  left_inv w := Subtype.ext (funext fun y => by
    have h : ∀ y', y' = y → ExteriorAlgebra.map (intertwiner (P y.1) (P x₀) ∘L F).toLinearMap
        (ExteriorAlgebra.map (K ∘L Ring.inverse (intertwiner (P y'.1) (P x₀))).toLinearMap
          (w.1 y')) = w.1 y := by
      rintro _ rfl
      rw [map_map, frame_comp_inverse hPP hFK (isUnit_intertwiner hP _)]
      exact w.2.2 _
    exact h _ (ofCoords_toCoords hP hV y))
  right_inv v := Subtype.ext (funext fun z => by
    have h : ∀ z', z' = z → ExteriorAlgebra.map (K ∘L Ring.inverse
        (intertwiner (P (ofCoords hP hV z).1) (P x₀))).toLinearMap
        (ExteriorAlgebra.map (intertwiner (P (ofCoords hP hV z).1) (P x₀) ∘L F).toLinearMap
          (v.1 z')) = v.1 z := by
      rintro _ rfl
      rw [map_map, inverse_comp_frame hKF (isUnit_intertwiner hP _), map_id]
    exact h _ (toCoords_ofCoords hP hV z))
  map_mul' v w := Subtype.ext (funext fun z => map_mul _ _ _)
  map_add' v w := Subtype.ext (funext fun z => map_add _ _ _)
  commutes' r := Subtype.ext (funext fun z => AlgHom.commutes _ r)

variable (P) in
/-- The parity of sections of the exterior algebra. -/
def parity (U : Opens X) : exteriorSections (p := p) P U ≃ₐ[𝕜] exteriorSections (p := p) P U :=
  AlgEquiv.ofBijective
    { toFun := fun w => ⟨fun y => CliffordAlgebra.involute (w.1 y),
        SmoothExterior.involute_mem w.2.1, fun y =>
          (ExteriorAlgebra.involute_map _ _).symm.trans (congrArg _ (w.2.2 y))⟩
      map_one' := Subtype.ext (funext fun _ => map_one CliffordAlgebra.involute)
      map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul CliffordAlgebra.involute _ _)
      map_zero' := Subtype.ext (funext fun _ => map_zero CliffordAlgebra.involute)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add CliffordAlgebra.involute _ _)
      commutes' := fun r => Subtype.ext (funext fun _ =>
        AlgHom.commutes CliffordAlgebra.involute r) }
    (Function.Involutive.bijective fun _ =>
      Subtype.ext (funext fun _ => CliffordAlgebra.involute_involutive _))

/-- The restriction of sections to a smaller open set. -/
def restrict {U V : Opens X} (h : U ≤ V) :
    exteriorSections (p := p) P V →ₐ[𝕜] exteriorSections (p := p) P U where
  toFun w := ⟨w.1 ∘ Opens.inclusion h, SmoothExterior.comp_mem w.2.1 (contMDiff_inclusion h),
    fun y => w.2.2 (Opens.inclusion h y)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ X] in
/-- The sections form a sheaf. -/
theorem existsUnique_restrict {ι : Type*} (U : ι → Opens X)
    (s : ∀ i, exteriorSections (p := p) P (U i))
    (hs : ∀ i j, restrict (inf_le_left : U i ⊓ U j ≤ U i) (s i) =
      restrict (inf_le_right : U i ⊓ U j ≤ U j) (s j)) :
    ∃! w : exteriorSections (p := p) P (iSup U), ∀ i, restrict (le_iSup U i) w = s i := by
  have hag : ∀ i j (x : X) (hi : x ∈ U i) (hj : x ∈ U j),
      (s i).1 ⟨x, hi⟩ = (s j).1 ⟨x, hj⟩ := fun i j x hi hj =>
    congrFun (congrArg Subtype.val (hs i j)) ⟨x, hi, hj⟩
  have hU : ((iSup U : Opens X) : Set X) ⊆ ⋃ i, (U i : Set X) := by
    rw [Opens.coe_iSup]
  let w : ↥(iSup U) → ExteriorAlgebra 𝕜 (Fin m → 𝕜) :=
    Set.iUnionLift (fun i => (U i : Set X)) (fun i => (s i).1) hag ((iSup U : Opens X) : Set X) hU
  have hw : ∀ i, w ∘ Opens.inclusion (le_iSup U i) = (s i).1 := fun i => funext fun y =>
    Set.iUnionLift_of_mem (S := fun i => (U i : Set X)) (f := fun i => (s i).1) (hf := hag)
      (hT := hU) (Opens.inclusion (le_iSup U i) y) y.2
  refine ⟨⟨w, SmoothExterior.mem_of_cover fun i => hw i ▸ (s i).2.1, fun y => ?_⟩,
    fun i => Subtype.ext (hw i), fun v hv => Subtype.ext (funext fun y => ?_)⟩
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 y.2
    have h := congrFun (hw i) ⟨y.1, hi⟩
    exact (congrArg _ h).trans (((s i).2.2 ⟨y.1, hi⟩).trans h.symm)
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 y.2
    exact (congrFun (congrArg Subtype.val (hv i)) ⟨y.1, hi⟩).trans
      (congrFun (hw i) ⟨y.1, hi⟩).symm

variable (P) in
/-- The superalgebra of sections of the exterior algebra of a bundle. -/
def sectionAlgebra (U : Opens X) : SuperCommAlgebra.{u} where
  carrier := exteriorSections (p := p) P U
  parity := (parity P U).restrictScalars ℝ
  parity_parity _ := Subtype.ext (funext fun _ => CliffordAlgebra.involute_involutive _)
  even_comm _ w h := Subtype.ext (funext fun y =>
    (ExteriorAlgebra.commute_of_involute_eq_self (w.1 y)
      (congrFun (congrArg Subtype.val h) y)).symm)
  odd_comm _ w h := Subtype.ext (funext fun y =>
    ((ExteriorAlgebra.mul_eq_mul_involute_of_involute_eq_neg
      (CliffordAlgebra.involute (w.1 y)) (congrFun (congrArg Subtype.val h) y)).trans
        (congrArg _ (CliffordAlgebra.involute_involutive _))).symm)

/-- The supermanifold whose functions are the sections of the exterior algebra of a vector
bundle. -/
def reversal [T2Space X] [SecondCountableTopology X]
    (hP : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p))
      𝓘(ℝ, (Fin m → 𝕜) →L[𝕜] (Fin m → 𝕜)) ∞ P) (hPP : ∀ x, P x * P x = P x)
    (hq : ∀ x, Module.finrank 𝕜 (LinearMap.range (P x).toLinearMap) = q) :
    Supermanifold.{u} 𝕜 where
  space := X
  evenDim := p
  oddDim := q
  functions := sectionAlgebra P
  constants := (Algebra.ofId 𝕜 (exteriorSections (p := p) P ⊤)).restrictScalars ℝ
  restrict h :=
    { toAlgHom := (restrict (p := p) (P := P) h).restrictScalars ℝ, map_parity := fun _ => rfl }
  restrict_refl _ _ := rfl
  restrict_restrict _ _ _ := rfl
  glue U s hs := existsUnique_restrict (p := p) (P := P) U s hs
  locallyTrivial x₀ := by
    obtain ⟨F, K, hKF, hFK⟩ := exists_factorization (hPP x₀) (hq x₀)
    exact ⟨bundleSource hP x₀, bundleTarget hP x₀, bundleHomeomorph hP x₀,
      mem_bundleSource hP hPP x₀, fun V hV => (bundleEquiv hP hPP hV hKF hFK).toRingEquiv,
      fun V hV c => (bundleEquiv hP hPP hV hKF hFK).commutes c,
      fun V hV w => funext fun z => (ExteriorAlgebra.involute_map _ _).symm,
      fun V V' h h' w z => rfl⟩

end Bundle

end Published5.BundleReversal
