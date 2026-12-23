import Canon.Lemmas.MainEquivalence.Torsors.PointParameter
import Canon.Lemmas.MainEquivalence.Torsors.TransitionFrames
import Canon.Lemmas.MainEquivalence.Torsors.UnitPoints
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.KilledAt

/-!
# Changed torus bundles and orbits at a point

Let a torus bundle on a curve be glued on two charts by a point of the torus.  If we multiply this
point by a cocharacter of a coordinate at a point of the second chart, then the bundles with the new
torus bundle come from those with the old one by the loops of the orbit of this cocharacter.

## Main result

* `SatakeTheory.MainEquivalence.exists_orbitDiscFrame`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open BunUnipotent LanglandsStatement.TorusFrame
open ClassicalLanglands.Picard (TwoChartCover)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {ι : Type u} {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b : D.P.Base}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  (hev : ∀ x l, D.P.toLinearMap x l = l x)

include hlpos hev

/-- Bundles whose transitions differ by the universal point of an orbit, with a function on the
charts as the uniformiser, come from each other by the universal loop of the orbit. -/
theorem exists_discFrame_hasTransition {F : SchemeTorsor P.torusGroup X} (w : TorusFrame F)
    (q : PointParameter ht (R₀ := .of k w.curve.A₀) (R₁ := .of k w.curve.A₁) w.cover.ι₀ w.cover.ι₁)
    {τ : w.curve.Aˣ} (hq : w.curve.i₁ q.parameter = τ) {E₀ : BunPoint X (hopfGroup k H)}
    {g₀ : Points k H (E₀.algebra ⊗[k] w.curve.A)} (h₀ : w.cover.HasTransition E₀
      (pointsMap k H (Algebra.TensorProduct.comm k E₀.algebra w.curve.A).toAlgHom g₀)) :
    ∃ r : DiscFrame ht E₀, ∀ {κ : Λ →+ ℤ} {E : BunPoint X (hopfGroup k H)}
      {g : Points k H (E.algebra ⊗[k] w.curve.A)} (_ : w.cover.HasTransition E
        (pointsMap k H (Algebra.TensorProduct.comm k E.algebra w.curve.A).toAlgHom g))
      (θ : MvPolynomial (D.OrbitIndex b b.height κ) E₀.algebra →ₐ[k] E.algebra)
      (_ : pointsMap k H (Algebra.TensorProduct.map (θ.comp (IsScalarTower.toAlgHom k _ _))
          (AlgHom.id k _)) g₀ * D.unitPoint b (Algebra.TensorProduct.includeLeft.comp θ) (Units.map
        (Algebra.TensorProduct.includeRight : w.curve.A →ₐ[k] _).toMonoidHom τ) = g)
      (G : Glueing ((r.offPoint.push (toOrbit D b b.height κ r.offPoint.algebra)).move
        (loopSection k H _ (D.orbitPoint b b.height κ r.offPoint.algebra)))),
      ∃ v : G.toBun ⟶ E, v.map = CommAlgCat.ofHom θ := by
  have hr := TorusFrame.exists_discFrame w q h₀
  obtain ⟨r, hr⟩ := hr
  refine ⟨r, fun {κ E g} h θ hg G ↦ ?_⟩
  have hS := nonempty_punctureAlgebra w.twoCharts q E.algebra
  obtain ⟨S⟩ := hS
  have h₁ (y) : S.restrict.hom (S.const.hom y) = 1 ⊗ₜ[k] y :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom S.const_restrict) y
  have h₂ : S.restrict.hom S.parameter = τ.1 ⊗ₜ[k] 1 :=
    S.restrict_parameter.trans (congrArg (· ⊗ₜ[k] _) hq)
  exact hr (toOrbit D b b.height κ _) (D.orbitPoint b b.height κ _) G (CommAlgCat.ofHom θ) h
    S (D.map_unitPoint_laurent b hlpos hev (α := S.const.hom) (s := S.parameter)
      S.laurent_const S.laurent_parameter θ)
    ((D.map_comm_mul_unitPoint b g₀ θ h₁ h₂).trans (congrArg _ hg))

variable (ht) {C : TwoChartCover X.hom} {γ : Multiplicative Λ →* C.toTwoChartCurve.A}
  {τ : C.toTwoChartCurve.Aˣ}

/-- **Bundles glued by changed points of the torus** are changed by the loops of an orbit. -/
theorem exists_orbitDiscFrame (hτ : IsChartCoordinate C t τ) {a₀ : BunUnipotentPoint P X _}
    {g₀ : Points k H (a₀.borel.algebra ⊗[k] C.toTwoChartCurve.A)}
    (h₀ : (TorusFrame.ofPoint P C γ).IsGluedBy a₀ g₀) :
    ∃ r : DiscFrame ht a₀.groupPoint, ∀ {κ : Λ →+ ℤ} {a : BunUnipotentPoint P X _}
      {g : Points k H (a.borel.algebra ⊗[k] C.toTwoChartCurve.A)}
      (_ : (TorusFrame.ofPoint P C (movePoint γ τ κ)).IsGluedBy a g)
      (θ : MvPolynomial (D.OrbitIndex b b.height κ) a₀.borel.algebra →ₐ[k] a.borel.algebra)
      (_ : pointsMap k H (Algebra.TensorProduct.map (θ.comp (IsScalarTower.toAlgHom k _ _))
          (AlgHom.id k _)) g₀ * D.unitPoint b (Algebra.TensorProduct.includeLeft.comp θ) (Units.map
        (Algebra.TensorProduct.includeRight : C.toTwoChartCurve.A →ₐ[k] _).toMonoidHom τ) = g)
      (G : Glueing ((r.offPoint.push (toOrbit D b b.height κ r.offPoint.algebra)).move
        (loopSection k H _ (D.orbitPoint b b.height κ r.offPoint.algebra)))),
      ∃ v : G.toBun ⟶ a.groupPoint, v.map = CommAlgCat.ofHom θ := by
  have hq := hτ.exists_pointParameter ht
  obtain ⟨q, hq⟩ := hq
  have hr := exists_discFrame_hasTransition hlpos hev (ofPoint P C γ) q hq h₀.hasTransition
  obtain ⟨r, hr⟩ := hr
  exact ⟨r, fun {κ a g} h θ hg G ↦ hr h.hasTransition θ hg G⟩

end SatakeTheory.MainEquivalence

end
