import Canon.LanglandsStatement.BunUnipotent
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Cover
import Canon.Lemmas.ClassicalLanglands.BunG.Family
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Basic

/-!
# Frames of a torus bundle on two charts of a curve

Sections of a torus bundle on two charts of a curve differ on the overlap by a point of the torus.
The bundles for the Borel subgroup with this torus bundle have sections over them, which differ by a
point of the Borel subgroup.  Such points are the products of root elements for functions on the
overlap, in particular for bases of the first cohomology of the lines of the positive roots.

## Main definitions

* `LanglandsStatement.TorusFrame`: sections of a torus bundle on two charts.
* `LanglandsStatement.TorusFrame.IsGluedBy`: a bundle glued by a point of the Borel subgroup.
* `LanglandsStatement.TorusFrame.gluing`: the point given by functions on the overlap.
* `LanglandsStatement.TorusFrame.RootCocycles`: bases of the first cohomology of the lines.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open HopfAlgebra HopfAlgebra.BorelTorus TensorProduct ClassicalLanglands
open ClassicalLanglands.Picard (TwoChartCover)
open Multiplicative (ofAdd)

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **A frame of a torus bundle**: sections on two charts of the curve. -/
structure TorusFrame (F : SchemeTorsor P.torusGroup X) where
  /-- The charts. -/
  cover : TwoChartCover X.hom
  /-- The section on the first chart. -/
  sect₀ : (Spec (.of cover.toTwoChartCurve.A₀)).asOver (Spec (.of k)) ⟶ F.tot
  /-- The section on the second chart. -/
  sect₁ : (Spec (.of cover.toTwoChartCurve.A₁)).asOver (Spec (.of k)) ⟶ F.tot
  /-- The point of the torus by which they differ. -/
  point : Multiplicative Λ →* cover.toTwoChartCurve.A
  sect₀_proj : sect₀ ≫ F.proj = cover.ι₀
  sect₁_proj : sect₁ ≫ F.proj = cover.ι₁
  transition : algHomEquivSpec cover.toTwoChartCurve.i₁ ≫ sect₁ =
    lift (algHomEquivSpec cover.toTwoChartCurve.i₀ ≫ sect₀)
      (algHomEquivSpec (AddMonoidAlgebra.lift k _ Λ point)) ≫ F.act

namespace TorusFrame

variable {F : SchemeTorsor P.torusGroup X} (w : TorusFrame F)

/-- The curve given by the charts. -/
abbrev curve : Picard.TwoChartCurve k := w.cover.toTwoChartCurve

/-- The functions on the overlap that are trivial cocycles of the line of a character. -/
def coboundaries (α : Λ) : Submodule k w.curve.A :=
  LinearMap.range w.curve.i₀.toLinearMap ⊔
    LinearMap.range (LinearMap.mulLeft k (w.point (ofAdd α)) ∘ₗ w.curve.i₁.toLinearMap)

/-- A point of `Bun_{N,F}` is **glued by** the point `γ` of the group over the overlap: its bundle for
the Borel subgroup has sections over those of the frame that differ by `γ`. -/
def IsGluedBy (a : BunUnipotentPoint P X F)
    (γ : Points k H (a.borel.algebra ⊗[k] w.curve.A)) : Prop :=
  ∃ (g : H ⧸ P.borel →ₐ[k] a.borel.algebra ⊗[k] w.curve.A)
    (e₀ : (Spec (.of (a.borel.algebra ⊗[k] w.curve.A₀))).asOver (Spec (.of k)) ⟶
      a.borel.torsor.tot)
    (e₁ : (Spec (.of (a.borel.algebra ⊗[k] w.curve.A₁))).asOver (Spec (.of k)) ⟶
      a.borel.torsor.tot),
    Points.ofAlgHom k H (g.comp (Ideal.Quotient.mkₐ k P.borel)) = γ ∧
      e₀ ≫ a.borel.torsor.proj = w.cover.chart₀ a.borel.algebra ∧
      e₁ ≫ a.borel.torsor.proj = w.cover.chart₁ a.borel.algebra ∧
      e₀ ≫ a.toFixed = algHomEquivSpec Algebra.TensorProduct.includeRight ≫ w.sect₀ ∧
      e₁ ≫ a.toFixed = algHomEquivSpec Algebra.TensorProduct.includeRight ≫ w.sect₁ ∧
      algHomEquivSpec ((w.curve.res₁ a.borel.algebra).restrictScalars k) ≫ e₁ =
        lift (algHomEquivSpec ((w.curve.res₀ a.borel.algebra).restrictScalars k) ≫ e₀)
          (algHomEquivSpec g) ≫ a.borel.torsor.act

variable {ι Y : Type u} [AddCommGroup Y] (D : CellDatum k H ι Λ Y) {R : Type u} [CommRing R]
  [Algebra k R]

/-- The product of the root elements of multiples of functions on the overlap, times the point of the
torus by which the sections differ. -/
def gluing {n : ℕ} (i : Fin n → ι) (f : Fin n → w.curve.A) (x : Fin n → R) :
    Points k H (R ⊗[k] w.curve.A) :=
  (List.ofFn fun j ↦ D.x (i j) (x j ⊗ₜ[k] f j)).prod *
    D.tor ((Algebra.TensorProduct.includeRight : w.curve.A →ₐ[k] R ⊗[k] w.curve.A).toMonoidHom.comp
      w.point)

/-- **Cocycles of the positive roots**: functions on the overlap that are bases of the first
cohomology of their lines. -/
structure RootCocycles where
  /-- The number of the cocycles. -/
  number : ℕ
  /-- Their roots. -/
  index : Fin number → ι
  root_mem : ∀ i, D.P.root (index i) ∈ P.positiveRoots
  /-- The cocycles. -/
  value : Fin number → w.curve.A
  span_sup_coboundaries : ∀ j, D.P.root j ∈ P.positiveRoots →
    Submodule.span k (value '' {i | index i = j}) ⊔ w.coboundaries (D.P.root j) = ⊤
  eq_zero_of_mem_coboundaries : ∀ j, ∀ c : Fin number → k, (∀ i, index i ≠ j → c i = 0) →
    ∑ i, c i • value i ∈ w.coboundaries (D.P.root j) → c = 0

end TorusFrame

end LanglandsStatement
