/-
The classes of maps of the torus to the circle, and the two coordinate loops.
-/
import Canon.Lemmas.Links3.Topology.InducedClass

/-!
# The classes of maps of the torus to the circle

The first cohomology of the torus `S¹ × S¹` is free on the classes of the two projections.

## Main results

* `Published3.inducedClassOfMap_mk_eq`: the class at a loop, from a lift to the line.
* `Published3.exists_eq_torusMapClass`: every class is a combination of those of the projections.
* `Published3.torusMapClass_firstLoop`, `Published3.torusMapClass_secondLoop`: the values of such a
  combination on the two coordinate loops.
* `Published3.class_solidTorus_firstLoop`: a map that extends over the solid torus has the value
  zero on the first loop.
-/

open unitInterval

noncomputable section

namespace Published3

universe u

/-- If the continuous function `Γ` on the interval is an angle of `f ∘ γ` that grows by `2πk`, the
class of `f` has the value `k` on the loop `γ`. -/
theorem inducedClassOfMap_mk_eq {N : Type u} [TopologicalSpace N] (f : C(N, Circle)) {x : N}
    (γ : Path x x) (Γ : C(I, ℝ)) (hΓ : ∀ s, Circle.exp (Γ s) = f (γ s)) (k : ℤ)
    (hk : Γ 1 = Γ 0 + k * (2 * Real.pi)) :
    Circle.inducedClassOfMap f x (FundamentalGroup.Concat.mk γ) = Multiplicative.ofAdd k :=
  (inducedClassOfMap_apply f x _).trans
    ((Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map f.continuous) Γ hΓ k).2 hk)

/-- The loop that runs once counterclockwise around the circle. -/
def turnLoop : Path (1 : Circle) 1 where
  toFun s := Circle.exp (2 * Real.pi * s)
  source' := by simp
  target' := by simp

/-- The loop of the torus along the first circle. -/
def firstLoop : Path ((1, 1) : Circle × Circle) (1, 1) := turnLoop.prod (.refl 1)

/-- The loop of the torus along the second circle. -/
def secondLoop : Path ((1, 1) : Circle × Circle) (1, 1) := (Path.refl 1).prod turnLoop

/-- The class of the `m`-th power of the first coordinate times the `n`-th of the second. -/
def torusMapClass (m n : ℤ) :
    FundamentalGroup.Concat (Circle × Circle) (1, 1) →* Multiplicative ℤ :=
  Circle.inducedClassOfMap ContinuousMap.fst (1, 1) ^ m *
    Circle.inducedClassOfMap ContinuousMap.snd (1, 1) ^ n

/-- The class of the first projection on the first loop. -/
theorem class_fst_firstLoop : Circle.inducedClassOfMap ContinuousMap.fst ((1, 1) : Circle × Circle)
    (FundamentalGroup.Concat.mk firstLoop) = Multiplicative.ofAdd 1 :=
  inducedClassOfMap_mk_eq _ _ ⟨fun s => 2 * Real.pi * s, by fun_prop⟩ (fun _ => rfl) 1 (by simp)

/-- The class of the second projection on the first loop. -/
theorem class_snd_firstLoop : Circle.inducedClassOfMap ContinuousMap.snd ((1, 1) : Circle × Circle)
    (FundamentalGroup.Concat.mk firstLoop) = Multiplicative.ofAdd 0 :=
  inducedClassOfMap_mk_eq _ _ (.const _ 0) (fun _ => by exact Circle.exp_zero) 0 (by simp)

/-- The class of the first projection on the second loop. -/
theorem class_fst_secondLoop :
    Circle.inducedClassOfMap ContinuousMap.fst ((1, 1) : Circle × Circle)
      (FundamentalGroup.Concat.mk secondLoop) = Multiplicative.ofAdd 0 :=
  inducedClassOfMap_mk_eq _ _ (.const _ 0) (fun _ => by exact Circle.exp_zero) 0 (by simp)

/-- The class of the second projection on the second loop. -/
theorem class_snd_secondLoop :
    Circle.inducedClassOfMap ContinuousMap.snd ((1, 1) : Circle × Circle)
      (FundamentalGroup.Concat.mk secondLoop) = Multiplicative.ofAdd 1 :=
  inducedClassOfMap_mk_eq _ _ ⟨fun s => 2 * Real.pi * s, by fun_prop⟩ (fun _ => rfl) 1 (by simp)

/-- The value of a class of the torus on the first loop. -/
theorem torusMapClass_firstLoop (m n : ℤ) :
    torusMapClass m n (FundamentalGroup.Concat.mk firstLoop) = Multiplicative.ofAdd m := by
  simp [torusMapClass, class_fst_firstLoop, class_snd_firstLoop, ← ofAdd_zsmul]

/-- The value of a class of the torus on the second loop. -/
theorem torusMapClass_secondLoop (m n : ℤ) :
    torusMapClass m n (FundamentalGroup.Concat.mk secondLoop) = Multiplicative.ofAdd n := by
  simp [torusMapClass, class_fst_secondLoop, class_snd_secondLoop, ← ofAdd_zsmul]

/-- Every class of the torus is a combination of those of the two projections. -/
theorem exists_eq_torusMapClass
    (φ : FundamentalGroup.Concat (Circle × Circle) (1, 1) →* Multiplicative ℤ) :
    ∃ m n : ℤ, φ = torusMapClass m n := by
  let ψ : FundamentalGroup (Circle × Circle) (1, 1) →* Multiplicative ℤ :=
    { toFun := fun γ => φ (MulOpposite.op γ)
      map_one' := map_one φ
      map_mul' := fun γ δ => by rw [MulOpposite.op_mul, map_mul, mul_comm] }
  obtain ⟨ψ₁, ψ₂, h⟩ := FundamentalGroup.exists_eq_mul_of_prod (1 : Circle) (1 : Circle) ψ
  obtain ⟨m, rfl⟩ := MonoidHom.exists_eq_zpow_of_bijective
    (Circle.fundamentalGroupEquiv 1).toMonoidHom (Circle.fundamentalGroupEquiv 1).bijective ψ₁
  obtain ⟨n, rfl⟩ := MonoidHom.exists_eq_zpow_of_bijective
    (Circle.fundamentalGroupEquiv 1).toMonoidHom (Circle.fundamentalGroupEquiv 1).bijective ψ₂
  refine ⟨m, n, MonoidHom.ext fun γ => ?_⟩
  have h1 := inducedClassOfMap_apply ContinuousMap.fst ((1, 1) : Circle × Circle) γ
  have h2 := inducedClassOfMap_apply ContinuousMap.snd ((1, 1) : Circle × Circle) γ
  refine (h γ.unop).trans ?_
  rw [torusMapClass, MonoidHom.mul_apply, MonoidHom.zpow_apply, MonoidHom.zpow_apply, h1, h2]
  rfl

/-- The torus as the boundary of the solid torus `D² × S¹`. -/
def solidTorusBoundary : C(Circle × Circle, Metric.closedBall (0 : ℂ) 1 × Circle) where
  toFun p := (⟨p.1, by simp [(Circle.norm_coe p.1).le]⟩, p.2)

/-- A map of the solid torus to the circle has the value zero on the boundary of a meridian disc. -/
theorem class_solidTorus_firstLoop (f : C(Metric.closedBall (0 : ℂ) 1 × Circle, Circle)) :
    Circle.inducedClassOfMap (f.comp solidTorusBoundary) (1, 1)
      (FundamentalGroup.Concat.mk firstLoop) = 1 := by
  let j : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1 × Circle) :=
    ⟨fun z => (z, 1), by fun_prop⟩
  let c : C(Circle, Metric.closedBall (0 : ℂ) 1) := 
    ⟨fun z => ⟨z, by simp [(Circle.norm_coe z).le]⟩, by fun_prop⟩
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have h := DFunLike.congr_fun (inducedClassOfMap_eq_one (f.comp j) (c 1))
    (FundamentalGroup.Concat.mk (turnLoop.map c.continuous))
  rw [MonoidHom.one_apply] at h
  exact h

end Published3
