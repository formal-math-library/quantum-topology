import Canon.Lemmas.LanglandsSatake.Graph.AdaptedFrame
import Canon.Lemmas.LanglandsStatement.Satake.WindowEquations
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.WindowRows

/-!
# Regular coefficients of the loops of a chart

On the chart of the subspaces complementary to the classes of `g t⁻¹ k[t⁻¹]ⁿ` the loop of a
point of the affine Grassmannian given by the translate of the opposite big cell has coefficients
that are polynomials in the coordinates of the chart, as the projection along these classes is.

## Main definitions

* `LanglandsSatake.chartFrame`, `LanglandsSatake.chartProjection`: the point of the chart and
  the projection to it.
* `LanglandsSatake.columnCoefficient`, `LanglandsSatake.sectionRow`: the coefficients and the
  classes of the multiples of the columns.

## Main results

* `LanglandsSatake.exists_loop_sectionRow`: their values are those of a loop.
-/

noncomputable section

open Matrix LaurentSeries LanglandsStatement MvPolynomial

open AlgebraicGeometry (LoopGroup ArcGroup)

universe u

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {b : ℕ} {d : ρ.AmbientDim b} (J : ∀ j, Fin (d j) → ρ.Slots j b)
  (G : ∀ j, Matrix.GeneralLinearGroup (ρ.Slots j b) k) (j : Fin ρ.count)

/-- The functions on a chart. -/
abbrev ChartRing : Type u := MvPolynomial (Grassmannian.ProductVariables J) k

/-- The universal matrix of a chart in given frames. -/
def chartFrame : Matrix (Fin (d j)) (ρ.Slots j b) (ChartRing ρ J) :=
  Grassmannian.productNormal J k j * (G j : Matrix (ρ.Slots j b) (ρ.Slots j b) k).map C

/-- The projection to the universal subspace of a chart. -/
def chartProjection (w : ρ.Slots j b → ChartRing ρ J) : ρ.Slots j b → ChartRing ρ J :=
  frameProjection (J j) ((↑(G j)⁻¹ : Matrix (ρ.Slots j b) (ρ.Slots j b) k).map C)
    (chartFrame ρ J G j) w

/-- The universal matrix at a point. -/
theorem map_chartFrame (x : Grassmannian.ProductVariables J → k) :
    (chartFrame ρ J G j).map (eval x) =
      ρ.pointMatrix J x j * (G j : Matrix (ρ.Slots j b) (ρ.Slots j b) k) := by
  rw [chartFrame, Matrix.map_mul, Matrix.map_map]
  congr 1
  ext p q
  simp

/-- The projection at a point. -/
theorem eval_chartProjection (x : Grassmannian.ProductVariables J → k)
    (w : ρ.Slots j b → ChartRing ρ J) :
    eval x ∘ chartProjection ρ J G j w =
      frameProjection (J j) (↑(G j)⁻¹ : Matrix (ρ.Slots j b) (ρ.Slots j b) k)
        (ρ.pointMatrix J x j * (G j : Matrix (ρ.Slots j b) (ρ.Slots j b) k)) (eval x ∘ w) := by
  funext p
  rw [Function.comp_apply, chartProjection, map_frameProjection, map_chartFrame, Matrix.map_map]
  congr
  ext r s
  simp

variable {g : LoopGroup k H k} {N : ℕ} (hg : ρ.IsBounded N g) (hN : N ≤ b)

/-- The coefficient of `tᵉ` in a place of the loop of a chart. -/
def columnCoefficient (a c : Fin (ρ.size j)) (e : ℤ) : ChartRing ρ J :=
  C ((ρ.matrix g j a c).coeff e) - ∑ p : ρ.Slots j b,
    (C (windowClass ρ b j (fun i => ρ.matrix g j i c) p) -
        chartProjection ρ J G j (C ∘ windowClass ρ b j (fun i => ρ.matrix g j i c)) p) *
      C ((oppositeLift ρ g b j hg hN (Pi.single p 1) a).coeff e)

/-- The class of `tⁱ` times a column of the loop of a chart. -/
def sectionRow (c : Fin (ρ.size j)) (i : ℤ) : ρ.Slots j b → ChartRing ρ J :=
  fun q => columnCoefficient ρ J G j hg hN q.down.1 c ((q.down.2.1 : ℤ) - b - i)

variable {μ : H →ₗ[k] k}

/-- The coefficients of a chart at the point of a loop are those of a loop with the same class,
the translate by `g` of one with values, inverse included, in `k[t⁻¹]`. -/
theorem exists_loop_sectionRow (hμ : RightComodule.IsNormalizedIntegral μ)
    (hJ : ∀ j, Function.Injective (J j))
    (hG : ∀ j w, w ∈ oppositeClasses ρ g b j ↔
      ∀ i, (w ᵥ* (↑(G j)⁻¹ : Matrix (ρ.Slots j b) (ρ.Slots j b) k)) (J j i) = 0)
    (x : Grassmannian.ProductVariables J → k) {γ : LoopGroup k H k} (hγ : ρ.IsBounded N γ)
    (hx : ∀ j, ρ.window b γ j = Submodule.span k
      (Set.range (ρ.pointMatrix J x j * (G j : Matrix (ρ.Slots j b) (ρ.Slots j b) k)).row)) :
    ∃ y : LoopGroup k H k, γ⁻¹ * y ∈ (ArcGroup.toLoopGroup k H k).range ∧ ρ.IsBounded N y ∧
      (∀ j a c, ρ.matrix (g⁻¹ * y) j a c ∈ polarSubalgebra k ∧
        ρ.matrix (g⁻¹ * y)⁻¹ j a c ∈ polarSubalgebra k) ∧
      (∀ j, ρ.window b y j = ρ.window b γ j) ∧
      (∀ j a c e, eval x (columnCoefficient ρ J G j hg hN a c e) = (ρ.matrix y j a c).coeff e) ∧
      ∀ j c i, eval x ∘ sectionRow ρ J G j hg hN c i =
        translateClass ρ y j b (Pi.single c (HahnSeries.single i 1)) := by
  have hγb : ρ.IsBounded b γ := fun j a c m hm => hγ j a c m (by omega)
  let p : ∀ j, Fin (ρ.size j) → ρ.Slots j b → k := fun j c =>
    frameProjection (J j) (↑(G j)⁻¹ : Matrix (ρ.Slots j b) (ρ.Slots j b) k)
      (ρ.pointMatrix J x j * (G j : Matrix (ρ.Slots j b) (ρ.Slots j b) k))
      (windowClass ρ b j fun i => ρ.matrix g j i c)
  have hP := fun j => ρ.pointMatrix_submatrix hJ x j
  obtain ⟨y, harc, hpol, hy⟩ := exists_loop_of_window hμ hg hN hγb
    (fun j => hx j ▸ disjoint_span_frame (hG j) (hP j)) p
    (fun j c => hx j ▸ (frameProjection_spec (hG j) (hP j) _).1)
    (fun j c => (frameProjection_spec (hG j) (hP j) _).2.1)
  have hyN : ρ.IsBounded N y := by
    obtain ⟨η, hη⟩ := harc
    have := hγ.arc_mul_mul_arc 1 η
    rwa [map_one, _root_.one_mul, hη, mul_inv_cancel_left] at this
  have hwin : ∀ j, ρ.window b γ j = ρ.window b y j :=
    (window_eq_iff ρ hγb fun j a c m hm => hyN j a c m (by omega)).2 harc
  have hcol : ∀ j a c e,
      eval x (columnCoefficient ρ J G j hg hN a c e) = (ρ.matrix y j a c).coeff e := by
    intro j a c e
    rw [hy, columnCoefficient, map_sub, eval_C, HahnSeries.coeff_sub]
    congr 1
    conv_rhs => rw [pi_eq_sum_univ' (windowClass ρ b j (fun i => ρ.matrix g j i c) - p j c),
      map_sum, Finset.sum_apply, HahnSeries.coeff_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [map_mul, map_sub, eval_C, map_smul, Pi.smul_apply, HahnSeries.coeff_smul,
      smul_eq_mul, Pi.sub_apply]
    congr 2
    exact (congrFun (eval_chartProjection ρ J G j x _) r).trans
      (congrArg (fun v => frameProjection _ _ _ v r) (funext fun s => eval_C _))
  refine ⟨y, harc, hyN, hpol, fun j => (hwin j).symm, hcol, fun j c i => funext fun q => ?_⟩
  rw [translateClass_single, Function.comp_apply, sectionRow, hcol]

end SatakePackage.LanglandsSatake
