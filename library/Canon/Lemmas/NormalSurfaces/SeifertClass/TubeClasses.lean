/-
The classes of the loops on the boundary torus of a fibred tube.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.SolidTori
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.FundamentalGroup.TorusFreeLoop
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred
import Canon.Lemmas.Manifold3.SlopeCurve

/-!
# The classes on the boundary torus of a tube

In the coordinates `(u, w)` of the boundary torus of a fibred tube of type `(p, α)` the meridian
has the class `(1, 0)` and the fibre, in the positive direction of the circle, the class `(p, α)`.
If `a α - β p = 1`, the meridian is the `α`-th power of the class `(a, β)` times the `-β`-th
power of the fibre.

## Main results

* `NormalSurfaces.SeifertClass.torusClass`: the class with given winding numbers.
* `NormalSurfaces.SeifertClass.torusClass_meridian`: the meridian from the curve and the fibre.
* `NormalSurfaces.SeifertClass.boundaryMap`: the boundary torus in a set that contains it.
* `NormalSurfaces.SeifertClass.representsLoop_meridianIn`: the meridian of the open tube.
-/

open Set Function Manifold3 FundamentalGroup
open scoped Manifold unitInterval

noncomputable section

universe u

namespace NormalSurfaces.SeifertClass

/-- The class of the torus at `x` with winding numbers `a` and `b`. -/
def torusClass (x : Circle × Circle) (a b : ℤ) : FundamentalGroup (Circle × Circle) x :=
  (torusEquiv x.1 x.2).symm (Multiplicative.ofAdd a, Multiplicative.ofAdd b)

/-- The winding numbers of a class of the torus. -/
theorem torusEquiv_torusClass (x : Circle × Circle) (a b : ℤ) :
    torusEquiv x.1 x.2 (torusClass x a b) =
      (Multiplicative.ofAdd a, Multiplicative.ofAdd b) :=
  (torusEquiv x.1 x.2).apply_symm_apply _

/-- The classes multiply by adding winding numbers. -/
theorem torusClass_mul (x : Circle × Circle) (a b a' b' : ℤ) :
    torusClass x a b * torusClass x a' b' = torusClass x (a + a') (b + b') :=
  (map_mul (torusEquiv x.1 x.2).symm _ _).symm

/-- The powers multiply winding numbers. -/
theorem torusClass_zpow (x : Circle × Circle) (a b k : ℤ) :
    torusClass x a b ^ k = torusClass x (k * a) (k * b) :=
  (map_zpow (torusEquiv x.1 x.2).symm _ k).symm.trans
    (congrArg _ (Prod.ext (by rw [Prod.pow_fst, ← ofAdd_zsmul, smul_eq_mul])
      (by rw [Prod.pow_snd, ← ofAdd_zsmul, smul_eq_mul])))

/-- The relation between meridian, section and fibre: if `a α - β p = 1`, the class `(1, 0)` is
the `α`-th power of `(a, β)` times the `-β`-th power of `(p, α)`. -/
theorem torusClass_meridian (x : Circle × Circle) {a β p α : ℤ} (h : a * α - β * p = 1) :
    torusClass x 1 0 = torusClass x a β ^ α * torusClass x p α ^ (-β) := by
  rw [torusClass_zpow, torusClass_zpow, torusClass_mul]
  congr 1 <;> linarith

/-- The classes of the torus do not depend on the base point. -/
theorem mulEquivOfPath_torusClass {x y : Circle × Circle} (q : Path x y) (a b : ℤ) :
    fundamentalGroupMulEquivOfPath q (torusClass x a b) = torusClass y a b := by
  refine (torusEquiv y.1 y.2).injective ?_
  rw [torusEquiv_torusClass]
  have h := torusEquiv_torusClass x a b
  exact Prod.ext
    (((congrArg _ (map_fundamentalGroupMulEquivOfPath ContinuousMap.fst q _)).trans
      (Circle.fundamentalGroupEquiv_mulEquivOfPath _ _)).trans (congrArg Prod.fst h))
    (((congrArg _ (map_fundamentalGroupMulEquivOfPath ContinuousMap.snd q _)).trans
      (Circle.fundamentalGroupEquiv_mulEquivOfPath _ _)).trans (congrArg Prod.snd h))

/-- The straight loop at `x` with winding numbers `a` and `b`. -/
def slopePath (x : Circle × Circle) (a b : ℤ) : Path x x where
  toFun t := (x.1 * Circle.exp (2 * Real.pi * (t : ℝ)) ^ a,
    x.2 * Circle.exp (2 * Real.pi * (t : ℝ)) ^ b)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The class of the straight loop. -/
theorem mk_slopePath (x : Circle × Circle) (a b : ℤ) :
    fromPath (Path.Homotopic.Quotient.mk (slopePath x a b)) = torusClass x a b := by
  obtain ⟨s, hs⟩ := Circle.exp_surjective x.1
  obtain ⟨t, ht⟩ := Circle.exp_surjective x.2
  refine (torusEquiv x.1 x.2).injective ?_
  rw [torusEquiv_torusClass]
  refine (torusEquiv_apply_eq_iff (slopePath x a b)
    ⟨fun u => s + a * (u : ℝ) * (2 * Real.pi), by fun_prop⟩
    ⟨fun u => t + b * (u : ℝ) * (2 * Real.pi), by fun_prop⟩
    (fun u => ?_) (fun u => ?_) a b).2 ⟨by simp, by simp⟩
  · show Circle.exp (s + a * (u : ℝ) * (2 * Real.pi)) = x.1 * Circle.exp _ ^ a
    rw [Circle.exp_add, hs, ← Circle.exp_zsmul, zsmul_eq_mul]
    ring_nf
  · show Circle.exp (t + b * (u : ℝ) * (2 * Real.pi)) = x.2 * Circle.exp _ ^ b
    rw [Circle.exp_add, ht, ← Circle.exp_zsmul, zsmul_eq_mul]
    ring_nf

/-- The class of a closed curve on the torus has its degrees as winding numbers. -/
theorem circleClass_eq_torusClass (γ : C(Circle, Circle × Circle)) :
    circleClass γ = torusClass (γ 1) (Circle.degree (ContinuousMap.fst.comp γ))
      (Circle.degree (ContinuousMap.snd.comp γ)) := by
  refine (torusEquiv (γ 1).1 (γ 1).2).injective ?_
  rw [torusEquiv_torusClass]
  exact (Torus.representsLoop_iff_torusEquiv γ _).1 (representsLoop_circleClass γ)

variable {M : Type u} [TopologicalSpace M] {S : SeifertFibration M} (V : S.FibredTube)

/-- The boundary torus is continuous. -/
theorem continuous_boundaryPoint : Continuous V.boundaryPoint :=
  V.isClosedEmbedding.continuous.comp
    (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd)

/-- The boundary torus in a set that contains it. -/
def boundaryMap {A : Set M} (h : ∀ x, V.boundaryPoint x ∈ A) : C(Circle × Circle, A) :=
  ⟨fun x => ⟨V.boundaryPoint x, h x⟩, (continuous_boundaryPoint V).subtype_mk h⟩

/-- The positive fibre and the meridian of a tube of multiplicity one at the point `(1, 1)`, in
the form in which a marked presentation takes them. -/
theorem exists_torusLoops {A : Set M} (hA : ∀ x, V.boundaryPoint x ∈ A) (hα : V.α = 1) :
    ∃ f m : Path (boundaryMap V hA (1, 1)) (boundaryMap V hA (1, 1)),
      (∀ t : I, (f t : M) = V.boundaryPoint
        (Circle.exp (2 * Real.pi * (t : ℝ)) ^ V.p, Circle.exp (2 * Real.pi * (t : ℝ)))) ∧
      (∀ t : I, (m t : M) = V.boundaryPoint (Circle.exp (2 * Real.pi * (t : ℝ)), 1)) ∧
      fromPath (Path.Homotopic.Quotient.mk f) =
        FundamentalGroup.map (boundaryMap V hA) _ (torusClass (1, 1) V.p V.α) ∧
      fromPath (Path.Homotopic.Quotient.mk m) =
        FundamentalGroup.map (boundaryMap V hA) _ (torusClass (1, 1) 1 0) := by
  refine ⟨(slopePath (1, 1) V.p V.α).map (boundaryMap V hA).continuous,
    (slopePath (1, 1) 1 0).map (boundaryMap V hA).continuous, fun t => ?_, fun t => ?_, ?_, ?_⟩
  · show V.boundaryPoint _ = _
    simp [slopePath, hα]
  · show V.boundaryPoint _ = _
    simp [slopePath]
  · rw [← mk_slopePath]
    rfl
  · rw [← mk_slopePath]
    rfl

/-- The set holds the boundary torus when it holds the tube off its core. -/
theorem boundaryPoint_mem {A : Set M}
    (hA : ∀ x : Metric.closedBall (0 : ℂ) 1 × Circle, (x.1 : ℂ) ≠ 0 → V.toFun x ∈ A)
    (x : Circle × Circle) : V.boundaryPoint x ∈ A :=
  hA _ (Circle.coe_ne_zero x.1)

/-- The class `(1, 0)` of the boundary torus represents the meridian of the open tube, so a
homomorphism kills the one exactly when it kills the other. -/
theorem representsLoop_meridianIn {A : Set M}
    (hA : ∀ x : Metric.closedBall (0 : ℂ) 1 × Circle, (x.1 : ℂ) ≠ 0 → V.toFun x ∈ A)
    (hc : Continuous V.openTube) (hoff : ∀ a, V.openTube a ∈ A ↔ a.1 ≠ 0) (x : Circle × Circle) :
    RepresentsLoop (FundamentalGroup.map (boundaryMap V (boundaryPoint_mem V hA)) x
      (torusClass x 1 0)) (meridianIn hc hoff) := by
  let c : C(Circle, Circle × Circle) := ⟨fun z => (z ^ (1 : ℤ), z ^ (0 : ℤ)),
    Torus.continuous_slopeMap 1 0⟩
  have h1 : RepresentsLoop (torusClass x 1 0) c := by
    refine (Torus.representsLoop_iff_torusEquiv c _).2 ?_
    rw [torusEquiv_torusClass, Torus.loopClass_slopeMap]
    rfl
  refine (h1.map _).of_homotopic ?_
  let r : I → ℝ := fun s => (1 - (s : ℝ)) + (s : ℝ) * (√2)⁻¹
  have h2 : (√2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)
  have h3 : 0 < (√2)⁻¹ := by positivity
  have hr : ∀ s, 0 < r s ∧ r s ≤ 1 := fun s =>
    ⟨by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1, s.2.2]⟩
  have hn : ∀ (s : I) (z : Circle), ‖((r s : ℂ)) * (z : ℂ)‖ = r s := fun s z => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (hr s).1.le]
  refine ⟨{
    toFun := fun y => ⟨V.toFun (⟨(r y.1 : ℂ) * (y.2 : ℂ),
      mem_closedBall_zero_iff.2 ((hn y.1 y.2).le.trans (hr y.1).2)⟩, 1), hA _ <|
        norm_ne_zero_iff.1 ((hn y.1 y.2).trans_ne (hr y.1).1.ne')⟩
    continuous_toFun := (V.isClosedEmbedding.continuous.comp
      (((by fun_prop : Continuous fun y : I × Circle => (r y.1 : ℂ) * (y.2 : ℂ)).subtype_mk
        _).prodMk continuous_const)).subtype_mk _
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_ }⟩
  · refine Subtype.ext (congrArg V.toFun (Prod.ext (Subtype.ext ?_) ?_)) <;> simp [r, c]
  · refine Subtype.ext (congrArg V.toFun (Prod.ext (Subtype.ext ?_) rfl))
    simp [r, SeifertFibration.FibredTube.discCoord, discMap, Circle.norm_coe,
      one_add_one_eq_two]

end NormalSurfaces.SeifertClass
