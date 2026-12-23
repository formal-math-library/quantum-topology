/-
A genus one knot whose zero surgery has a solution of level zero and none of level one half.
-/
import Canon.Lemmas.FurtherTheory.ChargeChern.MeridianRelations
import Canon.Lemmas.FurtherTheory.RhoInvariant.BaseFilling
import Canon.Lemmas.Knot.AlexanderOne.SeifertBilinear
import Canon.Lemmas.Knot.AlgebraicallySlice.SquareDeterminant
import Canon.Lemmas.Knot.CrowellMurasugi.SurfaceMatrixSize
import Canon.Lemmas.Knot.CurveLoop

/-!
# A genus one knot that is not algebraically slice, with a solution of level zero

The knot on two plumbed bands with linking numbers `-2` and `-1` has the Seifert matrix
`!![-2, -1; 0, -1]`, so its determinant is `7` and it is not algebraically slice.  Its zero surgery
bounds a `0`-solution with second homology of rank two.

## Main results

* `MixedLemmas.HalfSolvable.exists_isSeifertMatrix_det_eq`: the determinant of a genus one knot from
  two curves on its surface.
* `MixedLemmas.HalfSolvable.exists_isSolution_zero_not_isAlgebraicallySlice`: the knot.
-/

open Set Filter Metric Topology Knot AlgebraicTopology CategoryTheory
open FarTopology.Rank.Base FurtherTheory.Rho
open scoped Manifold ContDiff Real

noncomputable section

namespace MixedLemmas.HalfSolvable

/-- **The determinant of a genus one knot.**  Let two smooth closed curves on a Seifert surface of
genus one have linking numbers `A` with their push-offs, where `A - Aᵀ` has determinant one.  Then
some Seifert matrix `S` of the knot has the determinant of `A + Aᵀ` as that of `S + Sᵀ`. -/
theorem exists_isSeifertMatrix_det_eq {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hor : IsSeifertMatrix.IsOrientedSurface k F ν) (hF : Surface.IsOfType F 1 1 0)
    (c : Fin 2 → C(Circle, F))
    (hc : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (c i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : (A - A.transpose).det = 1)
    (hlk : ∃ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
      curveLinkingNumber (fun t => (c i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (IsSeifertMatrix.pushOff ν ε
          fun t => (c j (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) = A i j) :
    ∃ S : Matrix (Fin 2) (Fin 2) ℤ, IsSphereSeifertMatrix k.toSphere S ∧
      (S + S.transpose).det = (A + A.transpose).det := by
  obtain ⟨S, hS⟩ := hor.exists_onSurface_of_isOfType (m := 0) hF
  refine ⟨S, ?_, ?_⟩
  · obtain ⟨F, ν, a, hF, hν, hunit, ho, hsm, hb, hS⟩ :=
      IsSeifertMatrix.exists_curves one_pos (S := S) ⟨F, ν, hor, hS⟩
    exact ⟨k, F, ν, Link.IsotopicB.refl _, ⟨hF, hν, hunit, ho⟩, a, S, 1, hsm, hb, hS,
      by rw [Matrix.det_one]; exact isUnit_one, by simp⟩
  obtain ⟨x₀, a, b, hsm, hb, hS'⟩ := hS
  choose γ hγ hbγ using hb
  have : PathConnectedSpace F := hF.pathConnectedSpace
  obtain ⟨-, hint, hedge, hν, hunit, ho⟩ := hor
  choose u hu using fun i => FurtherTheory.ChargeChern.exists_representsLoop x₀ (c i)
  have h1 := eventually_curveLinkingNumber_eq_toLinearMap₂
    (isCompact_iff_compactSpace.2 hF.compactSpace) hint hedge hν hunit
    (fun γ w h h' => (ho γ w h h').1) a γ hγ hsm b hbγ S hS' c u hu hc
  obtain ⟨ε, h2, h3⟩ := (hlk.and_eventually h1).exists
  set P : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j => b.repr (Additive.ofMul (Abelianization.of (u j))) i with hP
  have hAP : A = P.transpose * S * P := by
    ext i j
    rw [← h2 i j, h3 i j, Matrix.toLinearMap₂_apply]
    simp [hP, Fin.sum_univ_two, Matrix.mul_apply]
    ring
  have hd : ∀ B : Matrix (Fin 2) (Fin 2) ℤ, (P.transpose * B * P).det = P.det ^ 2 * B.det :=
    fun B => by rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hAt : A.transpose = P.transpose * S.transpose * P := by
    rw [hAP]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have h4 : P.det ^ 2 * (S - S.transpose).det = 1 := by
    rw [← hd, ← hA, hAt, hAP, Matrix.mul_sub, Matrix.sub_mul]
  have h5 : P.det ^ 2 = 1 :=
    (Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h4)).resolve_right (by nlinarith [sq_nonneg P.det])
  rw [hAt, hAP, ← Matrix.add_mul, ← Matrix.mul_add, hd, h5, one_mul]

/-- **A knot that is not algebraically slice, with a `0`-solution of rank two.** -/
theorem exists_isSolution_zero_not_isAlgebraicallySlice :
    ∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K) (W : Type)
      (_ : TopologicalSpace W) (i : C(T.ZeroSurgerySpace, W)),
      ¬ IsAlgebraicallySlice K ∧ T.IsZeroFramed ∧ TopManifold.IsSolution 0 i ∧
        Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) = 2 := by
  obtain ⟨k, F, ν, hor, e, σ, he, hσ, hlk⟩ := exists_twistedSurface (-2) (-1)
  obtain ⟨T, δ, β, r, hT, hδ, hβ, hrim, htor, hpush, hinj⟩ := exists_cutBand hor e he
  obtain ⟨η, hη, hηδ, sx, sy, hovals, -⟩ :=
    exists_baseTubes hor e hσ (ε₀ := 1) hlk hδ hpush hinj
  obtain ⟨K₀, T₀, ρ₀, s₀, hρ₀b, hρ₀, -, -, hs₀, -, -, hs₀b, -, htube₀, hlk₀, -⟩ :=
    hovals 0 (η / 32) (by linarith) (by rw [abs_zero]; linarith)
  obtain ⟨W, tW, j, j₂, p, i, z, μ, ψ, -, -, -, -, -, -, -, hrank, hsol, -⟩ :=
    exists_baseModel hT β hβ r hrim htor T₀ (by rw [hlk₀]; rfl) hρ₀ hρ₀b hs₀
      (fun y => (hs₀b y).2.2) htube₀
  refine ⟨k.toSphere, T, W, tW, i, fun hslice => ?_, hT, hsol, hrank⟩
  -- the two core curves, as maps of the circle
  have hlev : ∀ (i : Fin 2) (t : ℝ),
      torusPoint (![(0, t), (t - π / 2, π)] i) 0 < Surface.StandardCut.level 1 := fun i t => by
    fin_cases i
    · exact torusPoint_zero_lt_level (Or.inl (by norm_num))
    · exact torusPoint_zero_lt_level (Or.inr (by norm_num))
  have hcont : ∀ i : Fin 2, ContDiff ℝ ∞ fun t : ℝ => (![(0, t), (t - π / 2, π)] i : ℝ × ℝ) :=
    fun i => by fin_cases i <;> simp <;> fun_prop
  let γ : Fin 2 → ℝ → F := fun i t => e ⟨torusPoint (![(0, t), (t - π / 2, π)] i),
    torusPoint_mem _, (hlev i t).le⟩
  have hγσ : ∀ i t, (γ i t : EuclideanSpace ℝ (Fin 3)) = σ (![(0, t), (t - π / 2, π)] i) :=
    fun i t => (hσ _ (hlev i t)).1.symm
  have hγc : ∀ i, Continuous (γ i) := fun i => e.continuous.comp
    ((contDiff_torusPoint.continuous.comp (hcont i).continuous).subtype_mk _)
  have hγp : ∀ i, Function.Periodic (γ i) (2 * π) := fun i t => by
    refine congrArg e (Subtype.ext ?_)
    fin_cases i
    · exact (torusPoint_add_two_pi 0 t).2
    · show torusPoint (t + 2 * π - π / 2, π) = torusPoint (t - π / 2, π)
      rw [show t + 2 * π - π / 2 = t - π / 2 + 2 * π by ring, (torusPoint_add_two_pi _ _).1]
  obtain ⟨S, hS, hdet⟩ := exists_isSeifertMatrix_det_eq hor
    ((Surface.StandardCut.isOfType_carrier 1).of_homeomorph e)
    (fun i => curveLoop (γ i) (hγc i) (hγp i))
    (fun i => by
      simp only [curveLoop_exp, hγσ]
      exact contDiff_iff_contDiffAt.2 fun t =>
        (hσ _ (hlev i t)).2.1.comp t (hcont i).contDiffAt)
    (A := !![-2, -1; 0, -1]) (by simp [Matrix.det_fin_two])
    (hlk.mono fun ε h i j => by
      simp only [curveLoop_exp, hγσ]
      fin_cases i <;> fin_cases j
      exacts [h.1, h.2.2.1, h.2.2.2, h.2.1]).frequently
  obtain ⟨d, hd⟩ := hslice.exists_natAbs_det_eq_sq hS
  rw [hdet] at hd
  have h7 : d ^ 2 = 7 := by rw [← hd]; simp [Matrix.det_fin_two]
  have h3 : d < 3 := by nlinarith
  interval_cases d <;> simp at h7

end MixedLemmas.HalfSolvable
