import Canon.Lemmas.ClassicalLanglands.ChernClass.TwoCharts
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.Twist
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineChart

/-!
# The first Chern class of the twisting sheaves on the projective line

On the projective line over a field of characteristic zero the first Chern class of `𝒪(m)` is not
zero for `m ≠ 0`: the frames on the two charts differ by the `m`-th power of the coordinate.

* `SatakeTheory.hasFrames_twist`: the twisting sheaves are line bundles.
* `SatakeTheory.chernClass_twist_ne_zero`: the result.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry ClassicalLanglands
  HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra sectionsAlgebra

namespace SatakeTheory

section Frames

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (D : ProjectiveChartData X.hom) (m : ℕ)

/-- The generator of a twisting sheaf on a chart is a frame. -/
theorem isFrame_twistGenerator (j : D.index) : IsFrame (D.twist m) (D.twistGenerator m j) :=
  fun _ h => D.bijective_smul_twistGenerator m h

/-- The twisting sheaves are line bundles. -/
theorem hasFrames_twist : HasFrames (D.twist m) := fun x => by
  obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (D.iSup_chart.ge (show x ∈ (⊤ : X.left.Opens) from trivial))
  exact ⟨D.chart j, hj, _, isFrame_twistGenerator D m j⟩

end Frames

variable (k : Type u) [Field k]

/-- The charts of the projective line. -/
abbrev projectiveLineCharts : ProjectiveChartData (projectiveLine k).hom :=
  projectiveSpaceChartData 1 k

/-- The functions on a chart of the projective line are the polynomials in its coordinate. -/
def chartFunctions (i : Fin 2) :
    Polynomial k ≃ₐ[k] Γ((projectiveLine k).left, (projectiveLineCharts k).chart i) :=
  (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.trans <|
    AlgEquiv.ofRingEquiv (f := (projectiveLine.chartEquiv k i).trans
      (Proj.basicOpenIsoAway (grading 1 k) (MvPolynomial.X i)
        (coordinate_mem 1 k i) one_pos).commRingCatIsoToRingEquiv) fun a =>
      (congrArg (Proj.basicOpenIsoAway (grading 1 k) (MvPolynomial.X i)
        (coordinate_mem 1 k i) one_pos).commRingCatIsoToRingEquiv
          (MvPolynomial.eval₂Hom_C _ _ a)).trans (baseHom_projectiveSpaceToBase 1 k i a).symm

/-- The variable goes to the coordinate. -/
theorem chartFunctions_X (i : Fin 2) :
    chartFunctions k i Polynomial.X = coordinateRatio 1 k i (i + 1) := by
  have h : (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm Polynomial.X = MvPolynomial.X 0 := by simp
  have h' : projectiveLine.chartEquiv k i (MvPolynomial.X 0) = coordinateFraction 1 k i (i + 1) :=
    MvPolynomial.eval₂Hom_X' _ _ _
  refine Eq.trans ?_ (congrArg (Proj.basicOpenIsoAway (grading 1 k) (MvPolynomial.X i)
    (coordinate_mem 1 k i) one_pos).commRingCatIsoToRingEquiv h')
  rw [← h]
  rfl

/-- **On the projective line the first Chern class of `𝒪(m)` is not zero for `m ≠ 0`.** -/
theorem chernClass_twist_ne_zero [CharZero k] {m : ℕ} (hm : m ≠ 0) :
    chernClass (projectiveLine k) ((projectiveLineCharts k).twist m)
      (hasFrames_twist (projectiveLineCharts k) m) ≠ 0 := by
  let D := projectiveLineCharts k
  let o : D.index := (0 : Fin 2)
  let l : D.index := (1 : Fin 2)
  let c : ∀ i : D.index, Frame (D.twist m) ⊤ := fun i =>
    Frame.mk ⟨D.chart i, D.isAffineOpen_chart i⟩ le_top (D.twistGenerator m i)
      (isFrame_twistGenerator D m i)
  let W : (projectiveLine k).left.affineOpens :=
    ⟨(projectiveLine k).left.basicOpen (D.ratio o l), (D.isAffineOpen_chart o).basicOpen _⟩
  have hW : W.1 = D.chart o ⊓ D.chart l := D.basicOpen_ratio o l
  have h0 : W.1 ≤ D.chart o := hW.le.trans inf_le_left
  have h1 : W.1 ≤ D.chart l := hW.le.trans inf_le_right
  have hst : restrictSections (projectiveLine k) h1 (D.ratio l o) *
      restrictSections (projectiveLine k) h0 (D.ratio o l) = 1 :=
    (D.ratio_mul_res h1 h0 l).trans (by rw [D.ratio_self, map_one])
  let g : Γ((projectiveLine k).left, W.1)ˣ :=
    Units.mkOfMulEqOne (restrictSections (projectiveLine k) h0 (D.ratio o l))
      (restrictSections (projectiveLine k) h1 (D.ratio l o)) ((mul_comm _ _).trans hst) ^ m
  have e0 : chartFunctions k 0 Polynomial.X = D.ratio o l := chartFunctions_X k 0
  have e1 : chartFunctions k 1 Polynomial.X = D.ratio l o := chartFunctions_X k 1
  have hg : (g : Γ((projectiveLine k).left, W.1)) =
      restrictSections (projectiveLine k) h0 (D.ratio o l) ^ m := Units.val_pow_eq_pow_val _ _
  refine chernClass_ne_zero_of_two_charts (hasFrames_twist D m) (c o) (c l) (chartFunctions k 0)
    (chartFunctions k 1) W (congrArg (projectiveLine k).left.basicOpen e0.symm) h0 h1
    ((congrArg₂ (· * ·) (congrArg (restrictSections _ h1) e1)
      (congrArg (restrictSections _ h0) e0)).trans hst) g ?_ 1 m one_ne_zero
    (by exact_mod_cast hm) m 0 (by simp) ?_
  · refine (D.res_twistGenerator m h0 h1).trans (congrArg (· • _) ?_)
    exact (map_pow (restrictSections (projectiveLine k) h0) _ m).trans hg.symm
  · rw [pow_zero, mul_one, map_one, one_mul, hg]
    exact congrArg (fun z => restrictSections (projectiveLine k) h0 z ^ m) e0.symm

end SatakeTheory
