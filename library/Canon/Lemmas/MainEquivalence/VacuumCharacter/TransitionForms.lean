import Canon.Lemmas.MainEquivalence.Atlas.FramedPoints
import Canon.Lemmas.MainEquivalence.VacuumCharacter.OrbitFunctions

/-!
# Linear forms of the coordinates of a transition

A linear form on the functions on the overlap of two charts, for each simple root, gives a function
of the transitions of points of `Bun_N`. If the forms vanish on the functions that extend to a
chart, the values are natural for maps of points.

## Main definitions and results

* `LanglandsStatement.transitionForm`: the function.
* `LanglandsStatement.FramedPoint.map_transitionForm`: it is natural.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra HopfAlgebra.BorelTorus PositiveGradedBialgebra
open BunUnipotent BunUnipotent.Cospan
open Multiplicative (ofAdd)
open scoped TensorProduct

namespace LanglandsStatement

section

variable {k : Type u} [Field k] {R₀ R A B : CommAlgCat.{u} k}

/-- Linear forms are natural in the algebra. -/
theorem lid_rTensor_chartFunctor (f : A ⟶ B) (l : Module.Dual k R) (z : R ⊗[k] A) :
    TensorProduct.lid k B (l.rTensor B (Algebra.TensorProduct.map (AlgHom.id k R) f.hom z)) =
      f (TensorProduct.lid k A (l.rTensor A z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => exact (map_smul f.hom (l x) y).symm

/-- A linear form that vanishes on the functions from a chart. -/
theorem lid_rTensor_mul_chartMap {b : R₀ ⟶ R} {l : Module.Dual k R} {τ : R}
    (h : ∀ o, l (τ * b o) = 0) (z : R₀ ⊗[k] A) : TensorProduct.lid k A
      (l.rTensor A (τ ⊗ₜ 1 * Algebra.TensorProduct.map b.hom (AlgHom.id k A) z)) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, mul_add, map_add, map_add, hx, hy, add_zero]
  | tmul x y =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    exact (congrArg (· • y) (h x)).trans (zero_smul k y)

end

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ} {R₀ R₁ R : CommAlgCat.{u} k}

/-- **The sum of linear forms** of the coordinates `a` of the simple roots at a point of the radical
over the overlap of two charts. -/
def transitionForm (l : P.simpleRoots → Module.Dual k R) (a : P.simpleRoots → H ⧸ P.borel)
    {A : CommAlgCat.{u} k} (g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A)) : A :=
  ∑ᶠ α, TensorProduct.lid k A ((l α).rTensor A (pointHom g (P.radicalRestriction (a α))))

/-- The function commutes with maps of algebras. -/
theorem map_transitionForm [Finite P.simpleRoots] {l : P.simpleRoots → Module.Dual k R}
    {a : P.simpleRoots → H ⧸ P.borel} {A B : CommAlgCat.{u} k} (f : A ⟶ B)
    (g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A)) :
    f (transitionForm l a g) =
      transitionForm l a (pointsMap k _ ((chartFunctor R).map f).hom g) :=
  (f.hom.toRingHom.toAddMonoidHom.map_finsum (Set.toFinite _)).trans (finsum_congr fun α ↦
    (lid_rTensor_chartFunctor (R := R) f (l α) (pointHom g _)).symm)

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Finite P.simpleRoots] {l : P.simpleRoots → Module.Dual k R} {ξ a : P.simpleRoots → H ⧸ P.borel}
  (hG : IsReductive k H) (ha : ∀ α, IsSimpleRootCoordinate P α.1 (ξ α) (a α))

include hG ha in
/-- The function is additive. -/
theorem transitionForm_mul {A : CommAlgCat.{u} k}
    (g g' : Points k (H ⧸ P.radical) ((chartFunctor R).obj A)) :
    transitionForm l a (g * g') = transitionForm l a g + transitionForm l a g' := by
  rw [transitionForm, transitionForm, transitionForm, ← finsum_add_distrib (Set.toFinite _)
    (Set.toFinite _)]
  refine finsum_congr fun α ↦ ?_
  rw [(ha α).pointHom_radical_mul hG, map_add, map_add]

variable {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.toBorelTorus.torusGroup C}
  {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R} {c : TwoCharts Λ C F R₀ R₁ R a₀ a₁}
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} {Y Y' : FramedPoint r c}
  (hinj : Function.Injective P.productHom) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
  (hl : ∀ α o₀ o₁, l α (a₀ o₀ - c.point (ofAdd α.1) * a₁ o₁) = 0)

include hG ha hinj hr hl in
/-- **The values are natural**, if the forms vanish on the functions that extend to a chart. -/
theorem FramedPoint.map_transitionForm (m : Y.point ⟶ Y'.point) :
    m.borel.map (transitionForm l a Y.transition) = transitionForm l a Y'.transition := by
  obtain ⟨q, ⟨-, hq⟩, -⟩ := existsUnique_isArrow hinj hr m
  let B := Y'.point.borel.algebra
  let g : Points k (H ⧸ P.radical) ((chartFunctor R).obj Y.point.borel.algebra) := Y.transition
  let g' : Points k (H ⧸ P.radical) ((chartFunctor R).obj B) := Y'.transition
  have e : pointsMap k _ ((chartMap a₀).app B).hom q.1 * g' =
      pointsMap k _ ((chartFunctor R).map m.borel.map).hom g *
        (CharacterAction.conjugation P.isNormalised_radical).act (chartCharacter c.point B)
          (pointsMap k _ ((chartMap a₁).app B).hom q.2) := hq
  refine (LanglandsStatement.map_transitionForm m.borel.map g).trans (finsum_congr fun α ↦ ?_)
  let v : R ⊗[k] B →ₗ[k] B := (TensorProduct.lid k B).toLinearMap ∘ₗ (l α).rTensor B
  have h₀ (z : R₀ ⊗[k] B) : v ((chartMap a₀).app B z) = 0 := by
    have := lid_rTensor_mul_chartMap (b := a₀) (l := l α) (τ := 1)
      (fun o ↦ by simpa using hl α o 0) z
    rwa [← Algebra.TensorProduct.one_def, one_mul] at this
  have h₁ (z : R₁ ⊗[k] B) : v (chartCharacter c.point B (ofAdd α.1) * (chartMap a₁).app B z) = 0 :=
    lid_rTensor_mul_chartMap (fun o ↦ by simpa using hl α 0 o) z
  have e' := congrArg (fun g ↦ v (pointHom g (P.radicalRestriction (a α)))) e
  simp only [(ha α).pointHom_radical_mul hG, (ha α).pointHom_act hG, map_add] at e'
  have := (congrArg (· + _) (h₀ (pointHom q.1 _)).symm).trans (e'.trans (congrArg (_ + ·)
    (h₁ (pointHom q.2 _))))
  rw [zero_add, add_zero] at this
  exact this.symm

end LanglandsStatement

end
