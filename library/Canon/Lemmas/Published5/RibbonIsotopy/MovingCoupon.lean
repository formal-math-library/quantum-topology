/-
A flat coupon without ribbons over the open unit square that moves sideways.
-/
import Canon.Lemmas.FurtherNotions.CouponTurn.SystemValue
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Data
import Canon.Lemmas.RibbonGraph.Diagrams
import Canon.Lemmas.RibbonGraph.Surface.Diagram
import Canon.RibbonGraph.Monoidal

/-!
# A flat coupon that moves sideways

* `Published5.RibbonIsotopyWitness.coupon`: the coupon at a time.
* `Published5.RibbonIsotopyWitness.data_coupon`: what it consists of.
* `Published5.RibbonIsotopyWitness.coupon_inj`: its colour and the time can be read from it.
* `Published5.RibbonIsotopyWitness.fst_of_mem_support`: where its points lie.
* `Published5.RibbonIsotopyWitness.forgetParameters_ne`: the first and the last coupon do not only
  differ by their parameters.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB FurtherNotions.RibbonGraphB.SurfaceDiagram
open FurtherNotions.CouponTurn
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace Published5.RibbonIsotopyWitness

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The lower left corner of the coupon at the time `t`. -/
def corner (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + t / 10, 1 / 4, 1 / 3)

/-- From the time `0` to the time `1` the coupon lies in the cube. -/
theorem corner_mem (t : unitInterval) : corner t ∈ openCube ∧
    ((corner t).1, (corner t).2.1 + 1 / 2, (corner t).2.2 + 1 / 3) ∈ openCube := by
  have h := t.2
  rw [mem_Icc] at h
  simp only [corner, openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> first | linarith | norm_num

/-- The coupon coloured `f` at the time `t`, over the open unit square of the plane. -/
def coupon (f : 𝟙_ C ⟶ 𝟙_ C) (t : unitInterval) : SurfaceDiagram openSquareOpens
    (Boundary.empty : Boundary C).toSurface (Boundary.empty : Boundary C).toSurface :=
  (Diagram.floatingAt rfl rfl (corner t) (corner_mem t).1 (corner_mem t).2 f).toSurface

/-- The square of the coupon at the time `t`. -/
def square (t : ℝ) (q : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  ((1 / 2 + t / 10, 1 / 4 + 1 / 2 * q.1), 1 / 3 + 1 / 3 * q.2)

/-- The square moves smoothly, if the time does. -/
theorem contMDiff_square {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ)
    (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ fun p : ℝ × ℝ × ℝ => square (τ p.1) p.2 := by
  refine ContMDiff.prodMk (contMDiff_iff_contDiff.2 ?_) (contMDiff_iff_contDiff.2 (by fun_prop))
  exact (contDiff_const.add ((hτ.comp contDiff_fst).div_const 10)).prodMk (by fun_prop)

/-- The coupon consists of the graph with one coupon, its colour and its square. -/
theorem data_coupon (f : 𝟙_ C ⟶ 𝟙_ C) (t : unitInterval) : data (coupon f t) =
    ⟨couponGraph, ⟨fun r => r.elim0, fun _ => f⟩, fun r _ => r.elim0, fun r _ => r.elim0,
      fun _ => square t⟩ :=
  congrArg₂ (fun a a' => (⟨couponGraph, ⟨fun r => r.elim0, fun _ => f⟩, a, a', fun _ => square t⟩ :
    Data C (ℝ × ℝ))) (funext fun r => r.elim0) (funext fun r => r.elim0)

/-- The colour of the coupon and the time can be read from it. -/
theorem coupon_inj {f f' : 𝟙_ C ⟶ 𝟙_ C} {t t' : unitInterval} (h : coupon f t = coupon f' t') :
    f = f' ∧ t = t' := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj ((data_coupon f t).symm.trans
    ((congrArg data h).trans (data_coupon f' t')))).2)
  have h5 : Arrow.mk f = Arrow.mk f' :=
    congrArg (fun x : couponGraph.Colouring C => Arrow.mk (x.coupon (0 : Fin 1))) h1
  refine ⟨Arrow.mk_injective _ _ h5, Subtype.ext ?_⟩
  have h3 := congrFun (congrFun (Prod.mk.inj (Prod.mk.inj h2).2).2 (0 : Fin 1)) 0
  have h4 : 1 / 2 + (t : ℝ) / 10 = 1 / 2 + (t' : ℝ) / 10 := congrArg (fun z => z.1.1) h3
  linarith

/-- The points of the coupon at the time `t` have the first coordinate `1 / 2 + t / 10`. -/
theorem fst_of_mem_support {f : 𝟙_ C ⟶ 𝟙_ C} {t : unitInterval} {z : (ℝ × ℝ) × ℝ}
    (hz : z ∈ (coupon f t).support) : z.1.1 = 1 / 2 + (t : ℝ) / 10 := by
  rcases hz with hz | hz
  · obtain ⟨r, -⟩ := mem_iUnion.1 hz
    exact Fin.elim0 r
  · obtain ⟨c, q, -, rfl⟩ := mem_iUnion.1 hz
    rfl

/-- The coupon has the point with the parameters `0` and `0`. -/
theorem square_mem_support (f : 𝟙_ C ⟶ 𝟙_ C) (t : unitInterval) :
    square t 0 ∈ (coupon f t).support :=
  .inr (mem_iUnion.2 ⟨(0 : Fin 1), 0, by simp [unitSquare, Prod.le_def], rfl⟩)

/-- The coupons at the times `0` and `1` do not only differ by their parameters. -/
theorem forgetParameters_ne (f : 𝟙_ C ⟶ 𝟙_ C) :
    forgetParameters (coupon f 0).figure ≠ forgetParameters (coupon f 1).figure := fun h => by
  have h1 : (1 / 2 + (0 : ℝ) / 10) = 1 / 2 + (1 : ℝ) / 10 := fst_of_mem_support
    (FurtherNotions.SurfaceDeformation.support_eq_of_forgetParameters_eq h ▸ square_mem_support f 0)
  norm_num at h1

end Published5.RibbonIsotopyWitness

end
