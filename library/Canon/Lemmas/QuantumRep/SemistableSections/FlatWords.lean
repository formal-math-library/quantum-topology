/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.Groups.PointMatrix
import Canon.Lemmas.QuantumRep.SemistableSections.FlatPoints
import Canon.Lemmas.QuantumRep.SemistableSections.SeriesWords
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Pointed

/-!
# The two words of a flat bundle

On a curve that is covered by the upper half-plane a flat `SL(N)`-bundle is glued in two ways: by
a word of monomials in `z - i` from the analytic description, and by a word of functions on the
overlap of two charts from the algebraic one.  The values of the vacua of level `K` at the two
vectors differ by the power `K` of one number.

## Main results

* `UnitaryBundles.Cover.IsFlatAt.exists_forall_apply_eq`: the values at the two words.
-/

noncomputable section

open Filter Topology TensorProduct UpperHalfPlane
open HopfAlgebra HopfAlgebra.SpecialLinearFunctions
open FlatConnection LowDimensionalTopology.TwistedHodge LaszloLoops QuantumRep.SUn
open FurtherProofs.LaszloSection
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open scoped MatrixGroups

/-- The unit of the group has the unit matrix. -/
theorem HopfAlgebra.SpecialLinearFunctions.pointMatrix_one {k H R : Type*} [CommRing k] [CommRing H]
    [HopfAlgebra k H] [CommRing R] [Algebra k R] {n : ℕ} (e : SpecialLinearFunctions k n ≃ₐc[k] H) :
    pointMatrix e (1 : Points k H R) = 1 := by
  have h1 : IsUnit (pointMatrix e (1 : Points k H R)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (by rw [det_pointMatrix]; exact isUnit_one)
  exact h1.mul_left_cancel (by rw [← pointMatrix_mul, mul_one, mul_one])

namespace LaszloLoops

variable {N : ℕ}

/-- The adjugate of a matrix of analytic functions. -/
theorem analyticAt_adjugate {M : ℂ → Matrix (Fin N) (Fin N) ℂ} {s : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun s => M s i j) s) (i j : Fin N) :
    AnalyticAt ℂ (fun s => (M s).adjugate i j) s := by
  simp only [Matrix.adjugate_apply, Matrix.det_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ =>
    (Finset.analyticAt_fun_prod _ fun k _ => ?_).const_smul
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact analyticAt_const
  · exact h _ _

/-- Products of matrices of analytic functions. -/
theorem analyticAt_matrix_mul {M M' : ℂ → Matrix (Fin N) (Fin N) ℂ} {s : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun s => M s i j) s) (h' : ∀ i j, AnalyticAt ℂ (fun s => M' s i j) s)
    (i j : Fin N) : AnalyticAt ℂ (fun s => (M s * M' s) i j) s := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (h i k).fun_mul (h' k j)

/-- The expansion of a transvection. -/
theorem isMatrixExpansion_transvection {c : LaurentSeries ℂ} {f : ℂ → ℂ}
    (hc : c.IsExpansionAtZero f) (i j : Fin N) : IsMatrixExpansion (Matrix.transvection i j c)
      fun s => Matrix.transvection i j (f s) := fun k l => by
  refine (isMatrixExpansion_loopMatrix [] k l).add_series ?_
  simp only [Matrix.single_apply]
  split_ifs
  · exact hc
  · exact expansionPairs.zero_mem

end LaszloLoops

namespace UnitaryBundles

variable {g N : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {C : TwoChartCurve ℂ}
  {U : Cover (mirrorHom h) C} {ι' X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ (SpecialLinearFunctions ℂ N) ι' X Y}
  {idx : ι' → {p : Fin N × Fin N // p.1 ≠ p.2}}
  (hx : ∀ {S : Type} [CommRing S] [Algebra ℂ S] (a : ι') (c : S),
    pointMatrix (BialgEquiv.refl ℂ _) (D.x a c) = Matrix.transvection (idx a).1.1 (idx a).1.2 c)
  {L : C.A → LaurentSeries ℂ}

include hx in
/-- The expansion of a word of functions on the overlap. -/
theorem exists_isMatrixExpansion_word
    (hL : ∀ a (f : ℂ → ℂ), (∀ z, U.v z a = f z.1) →
      (L a).IsExpansionAtZero fun s => f (Complex.I + s))
    (W : List (ι' × ℂ ⊗[ℂ] C.A)) :
    ∃ F : ℂ → Matrix (Fin N) (Fin N) ℂ, IsMatrixExpansion (seriesMatrix
        (W.map fun p => (idx p.1, L (Algebra.TensorProduct.lid ℂ C.A p.2)))).1 F ∧
      ∀ (s : ℂ) (z : {z // z ∉ U.D₀ ∪ U.D₁}), (z.1 : ℂ) = Complex.I + s →
        F s = pointMatrix (BialgEquiv.refl ℂ _) (pointsMap ℂ (SpecialLinearFunctions ℂ N)
          (Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (U.v z) fun _ _ => .all _ _) (D.word W)) := by
  induction W with
  | nil =>
    refine ⟨fun _ => 1, isMatrixExpansion_loopMatrix [], fun s z _ => ?_⟩
    rw [CellDatum.word, List.map_nil, List.prod_nil, map_one]
    exact (pointMatrix_one _).symm
  | cons p W ih =>
    obtain ⟨F, hF, hFz⟩ := ih
    obtain ⟨n, f, hf, -⟩ := U.isChart.exists_hasPoles (Algebra.TensorProduct.lid ℂ C.A p.2)
    refine ⟨fun s => Matrix.transvection (idx p.1).1.1 (idx p.1).1.2 (f (Complex.I + s)) * F s,
      (isMatrixExpansion_transvection (hL _ f hf) _ _).mul hF, fun s z hz => ?_⟩
    have h1 : D.word (p :: W) = D.x p.1 p.2 * D.word W := List.prod_cons
    have h2 : Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (U.v z) (fun _ _ => .all _ _) p.2 =
        f (Complex.I + s) := by
      rw [← hz, ← hf z]
      exact DFunLike.congr_fun (f := Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (U.v z) _)
        (g := (U.v z).comp (Algebra.TensorProduct.lid ℂ C.A).toAlgHom)
        (Algebra.TensorProduct.ext' fun a b => by simp) p.2
    rw [h1, map_mul, pointMatrix_mul, ← hFz s z hz, pointMatrix_pointsMap, hx]
    refine congrArg (· * F s) (Matrix.ext fun i j => ?_)
    rw [← h2, Matrix.map_apply, Matrix.transvection, Matrix.transvection, Matrix.add_apply,
      Matrix.add_apply, map_add, Matrix.one_apply, Matrix.one_apply, Matrix.single_apply,
      Matrix.single_apply, apply_ite (Algebra.TensorProduct.lift _ _ _), map_one, map_zero]
    split_ifs <;> rfl

include hx in
/-- **The two words of a flat bundle**: the values of the vacua at the word that glues it on the
curve, and at the one that glues it on the half-plane. -/
theorem Cover.IsFlatAt.exists_forall_apply_eq [NeZero N] (hN : 2 ≤ N) (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) {d : ℕ} (hU : U.IsPointed d)
    (hL : ∀ a (f : ℂ → ℂ), (∀ z, U.v z a = f z.1) →
      (L a).IsExpansionAtZero fun s => f (Complex.I + s))
    {G : Type} [Group G] {ι : G →* WithConv (SpecialLinearFunctions ℂ N →ₐ[ℂ] ℂ)}
    {ρ : RelatorGroup g →* G} {T : TwoChartTorsor (SpecialLinearFunctions ℂ N) C ℂ}
    (hT : U.IsFlatAt ι ρ T (AlgHom.id ℂ ℂ)) {W : List (ι' × ℂ ⊗[ℂ] C.A)}
    (hW : T.IsGluedBy (D.word W)) {w : List (RootFactor N)}
    (hw : IsGluingOf (mirrorMarking h) (fun x => .of fun i j =>
      (ι (ρ (PresentedGroup.of x))).ofConv (entry ℂ N i j)) w) :
    ∃ χ : ℂ, χ ≠ 0 ∧ ∀ K, ∀ φ ∈ vacuaFibre hN K (mirrorMarking h),
      φ (seriesOperator hN K (W.map fun p => (idx p.1, L (Algebra.TensorProduct.lid ℂ C.A p.2)))
        (CFT.slHighestVector hN (vacuumWeight hN K))) = χ ^ K * φ (loopOrbitVector hN K w) := by
  obtain ⟨g₀, g₁, hg₀, hg₁, hmul, hγ⟩ := hT.exists_points hW
  obtain ⟨r, hr, A, B, hAB⟩ := exists_isGluingData hg hh hw
  choose n₀ f₀ hf₀ ha₀ _ using fun i j => hg₀ (entry ℂ N i j)
  choose n₁ f₁ hf₁ ha₁ _ using fun i j => hg₁ (entry ℂ N i j)
  obtain ⟨F, hF, hFz⟩ := exists_isMatrixExpansion_word hx hL W
  let e := BialgEquiv.refl ℂ (SpecialLinearFunctions ℂ N)
  let F₀ (z : ℂ) : Matrix (Fin N) (Fin N) ℂ := .of fun i j => f₀ i j z
  let F₁ (z : ℂ) : Matrix (Fin N) (Fin N) ℂ := .of fun i j => f₁ i j z
  have hF₀ (z : {z // z ∉ U.D₀}) : F₀ z.1 = pointMatrix e (g₀ z) :=
    Matrix.ext fun i j => (hf₀ i j z).symm
  have hF₁ (z : {z // z ∉ U.D₁}) : F₁ z.1 = pointMatrix e (g₁ z) :=
    Matrix.ext fun i j => (hf₁ i j z).symm
  have hoff := mem_markedOrbit_iff hg hh hU.mem_iff
  have hj := isProperCocompact_mirrorHom hg hh
  obtain ⟨S, hS, -, hD⟩ := U.isChart.exists_finite
  have hnear : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∃ z : {z // z ∉ U.D₀ ∪ U.D₁}, (z.1 : ℂ) = Complex.I + s := by
    have h1 := eventually_notMem hj hS hD I
    rw [← add_zero ((I : ℍ) : ℂ), ← map_add_left_nhdsNE, eventually_map] at h1
    exact h1.mono fun s ⟨z, hz, hs⟩ => ⟨⟨z, hz⟩, hs⟩
  have hI : I ∉ U.D₁ := fun h => Set.disjoint_left.1 U.disjoint ((hU.mem_iff I).2 ⟨1, by simp⟩) h
  have hball : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ Metric.ball (0 : ℂ) r ∧ s ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr)]
      with s hs hs' using ⟨hs', hs⟩
  have hkey : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (F s).det = 1 ∧ (F₁ (Complex.I + s) * B s).det = 1 ∧
      (F₀ (Complex.I + s) * A (Complex.I + s)).det = 1 ∧
      F s * (F₁ (Complex.I + s) * B s) =
        F₀ (Complex.I + s) * A (Complex.I + s) * loopMatrix w s := by
    filter_upwards [hnear, hball] with s ⟨z, hz⟩ hs
    have h1 := hF₀ ⟨z, fun h => z.2 (.inl h)⟩
    have h2 := hF₁ ⟨z, fun h => z.2 (.inr h)⟩
    have h3 := hFz s z hz
    have h4 := congrArg (pointMatrix e) (hγ z)
    have h5 : (A z.1).det = 1 := hAB.det_eq_one z.1 fun hm => z.2 (.inl ((hoff z.1).1 hm))
    rw [pointMatrix_mul, ← h1, ← h2, ← h3] at h4
    replace h1 := (congrArg Matrix.det h1).trans (det_pointMatrix ..)
    replace h2 := (congrArg Matrix.det h2).trans (det_pointMatrix ..)
    rw [hz] at h1 h2 h4 h5
    refine ⟨h3 ▸ det_pointMatrix .., ?_, ?_, ?_⟩
    · rw [Matrix.det_mul, h2, hAB.det_disc s hs.1, one_mul]
    · rw [Matrix.det_mul, h1, h5, one_mul]
    · rw [← mul_assoc, ← h4, hAB.eq_mul s hs.1 hs.2, mul_assoc]
  refine exists_forall_apply_seriesOperator_eq hN hg hh (F := F)
    (G := fun z => (F₀ z * A z).adjugate) (C := fun s => (F₁ (Complex.I + s) * B s).adjugate) hF
    (hkey.mono fun s hs => hs.1) (fun i j => ⟨?_, fun x z hz => ?_⟩)
    (analyticAt_adjugate (analyticAt_matrix_mul (fun i j => ?_) fun i j => ?_))
    (hkey.mono fun s hs => ?_) (hkey.mono fun s hs => ?_)
  · refine differentiableOn_adjugate (fun i j => ?_) i j
    simp only [Matrix.mul_apply]
    refine DifferentiableOn.fun_sum fun k _ => DifferentiableOn.fun_mul (fun z hz => ?_)
      (hAB.isHolomorphicOffOrbit k j)
    exact (ha₀ i k ⟨z, hz.1⟩ fun h => hz.2 ((hoff _).2 h)).differentiableAt.differentiableWithinAt
  · have hz' : z ∉ U.D₀ := fun h => hz ((hoff z).2 h)
    have h1 := congrArg (pointMatrix e) (hmul (PresentedGroup.of x) ⟨z, hz'⟩
      ⟨_, fun h => hz' ((hU.smul_mem_iff _ z).1 h)⟩ rfl)
    rw [pointMatrix_mul, ← hF₀, ← hF₀] at h1
    change (F₀ _ * A _).adjugate i j = _
    rw [hAB.map_generator x z hz, ← mul_assoc, ← mirrorHom_of hg hh]
    exact congrArg (fun M => (M * A z).adjugate i j) h1
  · exact AnalyticAt.comp_of_eq (ha₁ i j I hI) (analyticAt_const.add analyticAt_id)
      (add_zero Complex.I)
  · exact (hAB.differentiableOn_disc i j).analyticAt (Metric.ball_mem_nhds 0 hr)
  · rw [Matrix.det_adjugate, hs.2.1, one_pow]
  · obtain ⟨-, h1, h2, h3⟩ := hs
    rw [← mul_one (F s), ← one_smul ℂ (1 : Matrix (Fin N) (Fin N) ℂ), ← h1, ← Matrix.mul_adjugate,
      ← mul_assoc (F s), h3, mul_assoc, ← mul_assoc, Matrix.adjugate_mul, h2, one_smul,
      one_mul]

end UnitaryBundles
