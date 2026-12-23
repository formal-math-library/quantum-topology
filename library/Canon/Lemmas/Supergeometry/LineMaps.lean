/-
Constant maps and the projection to time on families of super Euclidean lines.
-/
import Canon.Supergeometry.EuclideanLine.Map
import Canon.Lemmas.Supergeometry.Calculus
import Canon.Lemmas.Supergeometry.TangentPath
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Maps on families of lines built from smooth functions of time

The constant maps, the maps from the base, and for a smooth function `k` the map
`(x, t, θ) ↦ k(t)`, which is near a set of points the constant zero as soon as `k` vanishes near
the times of the set.

## Main results

* `Supermanifold.LineWitness.eqNear_timeMap`: the locality.
* `Supermanifold.LineWitness.pullback_timeMap_translate`: the effect of an isometry on the time.
-/

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Supermanifold

theorem body_add {S : Supermanifold.{u}} (a b : S.functions ⊤) (x : S.space) :
    body (a + b) x = body a x + body b x := by
  simp [body]

theorem body_mul {S : Supermanifold.{u}} (a b : S.functions ⊤) (x : S.space) :
    body (a * b) x = body a x * body b x := by
  simp [body]

theorem body_algebraMap {S : Supermanifold.{u}} (r : ℝ) (x : S.space) :
    body (algebraMap ℝ (S.functions ⊤) r) x = r := by
  simp [body]

/-- An odd function has body zero. -/
theorem body_of_parity_eq_neg {S : Supermanifold.{u}} {a : S.functions ⊤}
    (ha : (S.functions ⊤).parity a = -a) (x : S.space) : body a x = 0 := by
  have h := S.chartEval_parity x (S.mem_chartDomain x) (V := ⊤) trivial a
  rw [ha, map_neg] at h
  have h' := congrArg ExteriorAlgebra.algebraMapInv h
  rw [map_neg, show ExteriorAlgebra.algebraMapInv (CliffordAlgebra.involute
      (S.chartEval x (S.mem_chartDomain x) (V := ⊤) trivial a)) =
    ExteriorAlgebra.algebraMapInv (S.chartEval x (S.mem_chartDomain x) (V := ⊤) trivial a) from by
      generalize S.chartEval x (S.mem_chartDomain x) (V := ⊤) trivial a = w
      induction w using ExteriorAlgebra.induction with
      | algebraMap r => simp
      | ι v => simp [CliffordAlgebra.involute_ι, ExteriorAlgebra.algebraMapInv]
      | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]] at h'
  exact CharZero.neg_eq_self_iff.mp h'

namespace LineWitness

open SuperCommAlgebra (LinePoint LineIsometry)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [FiniteDimensional ℝ E]
  [I.Boundaryless] [T2Space X] [SecondCountableTopology X] {S : Supermanifold.{u}}

variable (I) in
/-- The constant map at a point. -/
def constant (S : Supermanifold.{u}) (x : X) :
    MapToManifold I X S where
  pullback :=
    { toFun := fun f => algebraMap ℝ _ (f x)
      map_one' := map_one _
      map_mul' := fun _ _ => map_mul _ _ _
      map_zero' := map_zero _
      map_add' := fun _ _ => map_add _ _ _
      commutes' := fun _ => rfl }
  parity_pullback _ := AlgEquiv.commutes _ _

/-- Maps from the base, constant along the line. -/
def ofBase (φ : MapToManifold I X S) : LineMap I X S where
  onPoints f _ := φ.comp f
  natural h f _ := MapToManifold.ext (AlgHom.ext fun _ => onGlobal_comp f h _)

/-- The map to the line given by an even function. -/
def toLine {S : Supermanifold.{0}} (a : S.functions ⊤) (ha : (S.functions ⊤).parity a = a) :
    MapToManifold 𝓘(ℝ) ℝ S where
  pullback := smoothEval a
  parity_pullback f := parity_smoothEval a ha f

/-- The projection `S × ℝ^{1|1} → ℝ` to the time, followed by a smooth function. -/
def timeMap (S : Supermanifold.{0}) (g : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) : LineMap 𝓘(ℝ) ℝ S where
  onPoints _ p := (toLine p.time p.parity_time).push g
  natural h _ p := MapToManifold.ext (AlgHom.ext fun k =>
    (onGlobal_smoothEval h p.time (k.comp g)).symm)

/-- The projection moved by an isometry reads off the shifted time. -/
theorem pullback_timeMap_translate {S T : Supermanifold.{0}} (g : LineIsometry (S.functions ⊤))
    (f : Supermanifold.Hom T S) (p : LinePoint (T.functions ⊤)) :
    (((timeMap S lineCoord).translate g).onPoints f p).pullback lineCoord =
      f.onGlobal g.shift + p.time +
        f.onGlobal g.translation * (f.onGlobal g.sign * p.odd) :=
  smoothEval_lineCoord _

/-- The point of `ℝ^{1|1}` over the superpoint at a given time. -/
def pointAt (r : ℝ) : LinePoint (oddPoint.functions ⊤) :=
  ⟨algebraMap ℝ _ r, 0, AlgEquiv.commutes _ _, by rw [map_zero, neg_zero]⟩

theorem body_pointAt (r : ℝ) (x : oddPoint.space) : body (pointAt r).time x = r :=
  body_algebraMap r x

theorem algebraMap_oddPoint_injective :
    Function.Injective (algebraMap ℝ (oddPoint.functions ⊤)) := fun a b h => by
  have hx := congrArg (fun w => ExteriorAlgebra.algebraMapInv (w.1 ⟨0, ⟨⟨0, trivial⟩, trivial, rfl⟩⟩))
    (show (algebraMap ℝ (domainAlgebra 0 1 _)) a = algebraMap ℝ _ b from h)
  exact (ExteriorAlgebra.algebraMap_leftInverse _ a).symm.trans
    (hx.trans (ExteriorAlgebra.algebraMap_leftInverse _ b))

/-- The value of `k(t)` at a numerical time. -/
theorem pullback_timeMap_pointAt (k : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) (r : ℝ) :
    ((timeMap oddPoint k).onPoints (Supermanifold.Hom.id oddPoint) (pointAt r)).pullback lineCoord =
      algebraMap ℝ _ (k r) := by
  let ev : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] oddPoint.functions ⊤ :=
    { toFun := fun f => algebraMap ℝ _ (f r)
      map_one' := map_one _
      map_mul' := fun _ _ => map_mul _ _ _
      map_zero' := map_zero _
      map_add' := fun _ _ => map_add _ _ _
      commutes' := fun _ => rfl }
  exact (DFunLike.congr_fun (eq_smoothEval ev) k).symm

/-- A smooth function of time that vanishes near a set of times gives a map that is zero near
the set. -/
theorem eqNear_timeMap {S : Supermanifold.{0}} (k : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) {U : Set ℝ}
    (hU : IsOpen U) (hk : ∀ t ∈ U, k t = 0) {K : Set (S.space × ℝ)} (hK : ∀ q ∈ K, q.2 ∈ U) :
    (timeMap S k).EqNear (ofBase (constant 𝓘(ℝ) S (0 : ℝ))) K := by
  refine ⟨Prod.snd ⁻¹' U, hU.preimage continuous_snd, hK, fun {T} f p hp => ?_⟩
  refine MapToManifold.ext (AlgHom.ext fun j => ?_)
  show smoothEval p.time (j.comp k) = f.onGlobal (algebraMap ℝ _ (j 0))
  rw [show f.onGlobal (algebraMap ℝ _ (j 0)) = algebraMap ℝ _ (j 0) from
    f.onGlobal.toAlgHom.commutes _]
  refine T.ext_chartEval fun x₀ q hq _ => ?_
  have hb : ExteriorAlgebra.algebraMapInv
      (T.chartEval x₀ hq (Opens.mem_top q) p.time) = body p.time q :=
    T.algebraMapInv_chartEval p.time x₀ hq _
  rw [chartEval_smoothEval, AlgHom.commutes, ← taylorEval_const
    (T.chartEval x₀ hq (Opens.mem_top q) p.time) (j 0)]
  show taylorEval _ _ = taylorEval _ _
  have hev : (fun t => j (k t)) =ᶠ[𝓝 (body p.time q)] fun _ => j 0 :=
    Filter.eventually_of_mem (hU.mem_nhds (hp q)) fun t ht => congrArg j (hk t ht)
  simp only [taylorEval, taylorSeries, hb]
  congr 3
  funext i
  exact congrArg _ (Filter.EventuallyEq.iteratedDeriv_eq i hev)

/-- A smooth function of time that is somewhere not zero gives a map that is not the constant
zero. -/
theorem timeMap_ne_constant (k : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) {r : ℝ} (hk : k r ≠ 0) :
    timeMap oddPoint k ≠ ofBase (constant 𝓘(ℝ) oddPoint (0 : ℝ)) := fun h => by
  have e := pullback_timeMap_pointAt k r
  rw [h] at e
  exact hk (algebraMap_oddPoint_injective (e.symm.trans
    (AlgHom.commutes (Supermanifold.Hom.id oddPoint).onGlobal.toAlgHom (0 : ℝ))))

/-- A smooth function that is one near `c` and vanishes at distance `1` or more. -/
def bumpAt (c : ℝ) : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ :=
  let χ : ContDiffBump c := ⟨2⁻¹, 1, by norm_num, by norm_num⟩
  ⟨χ, contMDiff_iff_contDiff.mpr χ.contDiff⟩

theorem bumpAt_self (c : ℝ) : bumpAt c c = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (by simp)

theorem bumpAt_eq_zero {c t : ℝ} (h : 1 ≤ |t - c|) : bumpAt c t = 0 :=
  ContDiffBump.zero_of_le_dist _ (by simpa [Real.dist_eq] using h)

/-- Two different constant maps agree near no set of times containing zero. -/
theorem not_eqNear_constant : ¬ (ofBase (constant 𝓘(ℝ) oddPoint (0 : ℝ))).EqNear
    (ofBase (constant 𝓘(ℝ) oddPoint (1 : ℝ))) {q | q.2 = 0} := by
  rintro ⟨W, -, hW, h⟩
  have e := h (Supermanifold.Hom.id oddPoint) (pointAt 0) fun x => hW (body_pointAt 0 x)
  have e' := DFunLike.congr_fun (congrArg MapToManifold.pullback e) lineCoord
  have h0 : ∀ r : ℝ, ((ofBase (constant 𝓘(ℝ) oddPoint r)).onPoints
      (Supermanifold.Hom.id oddPoint) (pointAt 0)).pullback lineCoord = algebraMap ℝ _ r :=
    fun r => AlgHom.commutes (Supermanifold.Hom.id oddPoint).onGlobal.toAlgHom r
  rw [h0, h0] at e'
  exact zero_ne_one (algebraMap_oddPoint_injective e')

end LineWitness

end Supermanifold

end
