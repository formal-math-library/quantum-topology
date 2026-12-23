/-
The plaquette operator absorbs a loop around its vertex that is joined to a strand it crosses.
-/
import Canon.Lemmas.StringNet.CouponAt
import Canon.Lemmas.StringNet.CouponNest
import Canon.Lemmas.StringNet.CouponRetract
import Canon.Lemmas.StringNet.CouponTrace
import Canon.Lemmas.StringNet.LoopCompose
import Canon.Lemmas.StringNet.LoopPassing
import Canon.Lemmas.StringNet.PlaquetteAlgebra

/-!
# The plaquette operator absorbs a loop joined to a strand

Let a loop around a vertex `p` of a cell decomposition be joined to a strand of a coloured graph
that it crosses, by an endomorphism of the loop and the strand. In the string-net space of the
surface without the vertices this graph and the graph without the loop, with the partial trace
of the endomorphism on the strand, are different vectors; the relations of the closed surface
identify them. This file proves that the plaquette operator `B_p` of a spherical fusion
category already takes them to the same vector.

## Main results

* `StringNet.plaquette_loopCoupon`: the operator `B_p` absorbs a loop around `p` joined to a
  strand that it crosses.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- **The operator `B_p` absorbs a loop around `p` joined to a strand that it crosses.** Let a
loop coloured `A` around the vertex `p` be joined to the strand across the dart `d₀` at `p` by an
endomorphism `φ` of `Aᘁ ⊗ X`, where `X` is the colour of the strand. The operator `B_p` takes
the class of this graph and the class of the graph without the loop, in which the partial trace
of `φ` over `Aᘁ` is put on the strand, to the same vector. -/
theorem plaquette_loopCoupon (hbase : ∀ f, M.face (base f) = f) {p : V} {d₀ : D}
    (hv : M.vert d₀ = p) (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) (A : C)
    (φ : (Aᘁ : C) ⊗ leg M o X d₀ ⟶ (Aᘁ : C) ⊗ leg M o X d₀) :
    plaquette k M o base p (loopCoupon k o base hv X ψ A φ) =
      plaquette k M o base p (mk k M o base X fun f =>
        ψ f ≫ listMap (legAt o X d₀ (traceLeft A (leg M o X d₀) φ)) (walk M (base f))) := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hC : IsFusion k C := inferInstance
  let Ψ : ∀ T : C, ((Tᘁ : C) ⊗ leg M o X d₀ ⟶ (Tᘁ : C) ⊗ leg M o X d₀) →ₗ[k]
      space k C M o base := fun T =>
    { toFun := loopCoupon k o base hv X ψ T
      map_add' := loopCoupon_add k o base hv X ψ hbase T
      map_smul' := loopCoupon_smul k o base hv X ψ hbase T }
  have key := sum_scalarDim_smul_nestCoupon_eq k hC A (leg M o X d₀) Ψ
    (fun ι π h θ => loopCoupon_splitMono k o base hv X ψ ι π h θ) φ
  have hP : ∀ x : space k C M o base, plaquette k M o base p x =
      (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ •
        ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out •
          loops k M o base (loopAt p i.out) x := by
    intro x
    rw [plaquette, finsum_eq_sum_of_fintype (fun i : SimpleClass C =>
      PivotalCategoryB.scalarDim k i.out • loops k M o base (loopAt p i.out))]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  rw [hP, hP]
  congr 1
  have hL : ∀ i : SimpleClass C,
      loops k M o base (loopAt p i.out) (loopCoupon k o base hv X ψ A φ) =
        Ψ (A ⊗ i.out) (nestCoupon A i.out (leg M o X d₀) φ) :=
    fun i => loops_loopAt_loopCoupon k o base hv X ψ A i.out φ
  have hR : ∀ j : SimpleClass C,
      loops k M o base (loopAt p j.out) (mk k M o base X fun f =>
        ψ f ≫ listMap (legAt o X d₀ (traceLeft A (leg M o X d₀) φ)) (walk M (base f))) =
        Ψ j.out (((j.out)ᘁ : C) ◁ traceLeft A (leg M o X d₀) φ) :=
    fun j => (loopCoupon_whiskerLeft k o base hv X ψ j.out _).symm
  simp only [hL, hR]
  exact key

end StringNet
