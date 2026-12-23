/-
Gauge fixings by image charges with representatives constant along a collar.
-/
import Canon.FieldTheory.BVBFV.SymmetricPropagator
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.Parametrix
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.Representatives
import Canon.Lemmas.FieldTheoryResults.BVBFV.SymmetricParametrix
import Canon.Lemmas.FieldTheoryResults.BVBFV.TangentialPeriods

/-!
# Gauge fixings by image charges

For an embedding with a reflected map and a retraction of a collar of the boundary there is a
gauge fixing whose representatives are constant along the collar and whose propagator is, near a
pair `(z, z)` of boundary points, the mean of the charge and its transpose minus the same mean of
the image, up to one smooth form on all pairs.

## Main definitions

* `QuantisationTheory.BVBFV.meanPullback`: the mean of a pull-back of the angular form and of the
  signed transpose of the pull-back with the maps exchanged.

## Main results

* `QuantisationTheory.BVBFV.exists_meanImageParametrix`: the symmetrised parametrix.
* `QuantisationTheory.BVBFV.exists_imageGaugeFixing`: the gauge fixing.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology Manifold.BoundaryKernel
open BVBFV
open FieldTheoryResults.BVBFV (angularPullback transposeForm transposeForm_apply IsReflectedPair)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {N : ℕ} (A₀ : AngularForm.Data (𝓡∂ (n + 1)) P.M N)

/-- The mean of the pull-back of the angular form by `(x, y) ↦ (y, f x - g y)` and of the signed
transpose of that with `f` and `g` exchanged. -/
def meanPullback (f g : P.M → EuclideanSpace ℝ (Fin N)) : P.PairForm n :=
  (2⁻¹ : ℝ) •
    (angularPullback A₀ f g + (-1 : ℝ) ^ (n + 1) • transposeForm (angularPullback A₀ g f))

/-- The signed transpose exchanges the maps of a mean. -/
theorem smul_transposeForm_meanPullback (f g : P.M → EuclideanSpace ℝ (Fin N)) :
    (-1 : ℝ) ^ (n + 1) • transposeForm (meanPullback A₀ f g) = meanPullback A₀ g f := by
  have hs : ((-1 : ℝ) ^ (n + 1)) * (-1 : ℝ) ^ (n + 1) = 1 := by rw [← mul_pow]; simp
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [meanPullback, Pi.smul_apply, Pi.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  rw [transposeForm_apply]
  show (-1 : ℝ) ^ (n + 1) * (2⁻¹ *
      ((angularPullback A₀ f g x.swap fun i => ((v i).2, (v i).1)) + (-1) ^ (n + 1) *
        transposeForm (angularPullback A₀ g f) x.swap fun i => ((v i).2, (v i).1))) =
    2⁻¹ * (angularPullback A₀ g f x v +
      (-1) ^ (n + 1) * transposeForm (angularPullback A₀ f g) x v)
  rw [show (transposeForm (angularPullback A₀ g f) x.swap fun i => ((v i).2, (v i).1)) =
    angularPullback A₀ g f x v from
      transposeForm_apply (angularPullback A₀ g f) x.swap fun i => ((v i).2, (v i).1),
    transposeForm_apply]
  linear_combination (2⁻¹ : ℝ) * angularPullback A₀ g f x v * hs

/-- **The symmetrised parametrix with image charges and its germs.** -/
theorem exists_meanImageParametrix (hor : A₀.orientation = P.orientation)
    {er : P.M → EuclideanSpace ℝ (Fin N)}
    (hers : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ er)
    (hA : IsReflectedPair A₀ er A₀.e) (hB : IsReflectedPair A₀ A₀.e er) :
    ∃ (η G : P.PairForm n) (D : P.PairForm (n + 1)) (W WA WB : Set (P.M × P.M)),
      IsSmoothOnTwoPoints P η ∧ VanishesOnParts P univ η ∧
      (∀ y, (𝓡∂ (n + 1)).IsInteriorPoint y →
        Tendsto (fun r => chartSign P y *
          Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
            (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η))
          (𝓝[>] 0) (𝓝 1)) ∧
      IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D ∧
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D = 0 ∧
      (∀ q, q.1 ≠ q.2 → Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η q = D q) ∧
      (∀ q, D q ∈ productTangentialZero (P.incl '' P.aPart) (P.incl '' P.bPart) (n + 1) q) ∧
      (IsOpen W ∧ (∀ x, (𝓡∂ (n + 1)).IsInteriorPoint x → (x, x) ∈ W) ∧ Prod.swap '' W ⊆ W ∧
        IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) W G ∧
        ∀ q ∈ W, η q = meanPullback A₀ A₀.e A₀.e q + G q) ∧
      (IsOpen WA ∧ (∀ z ∈ P.aPart, (P.incl z, P.incl z) ∈ WA) ∧
        ∀ q ∈ WA, η q = meanPullback A₀ A₀.e A₀.e q - meanPullback A₀ er A₀.e q) ∧
      IsOpen WB ∧ (∀ z ∈ P.bPart, (P.incl z, P.incl z) ∈ WB) ∧
        ∀ q ∈ WB, η q = meanPullback A₀ A₀.e A₀.e q - meanPullback A₀ A₀.e er q := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  obtain ⟨η₁, γ₁, D₁, U₁, UA₁, UB₁, hs₁, hA₁, hB₁, hn₁, hD₁, hd₁, hdη₁, hDA₁, hDB₁,
      ⟨hU₁, hx₁, hγ₁, he₁⟩, ⟨hUA₁, hxA₁, heA₁⟩, hUB₁, hxB₁, heB₁⟩ :=
    exists_imageGermParametrix A₀ hor hers hA hB P.isClopen_aPart
  obtain ⟨η₂, γ₂, D₂, U₂, UA₂, UB₂, hs₂, hA₂, hB₂, hn₂, hD₂, hd₂, hdη₂, hDA₂, hDB₂,
      ⟨hU₂, hx₂, hγ₂, he₂⟩, ⟨hUA₂, hxA₂, heA₂⟩, hUB₂, hxB₂, heB₂⟩ :=
    exists_imageGermParametrix A₀ hor hers hA hB P.isClopen_aPart.compl
  rw [compl_compl] at hB₂ hDB₂ hxB₂
  set s : ℝ := (-1) ^ (n + 1) with hs
  let η : P.PairForm n := (2⁻¹ : ℝ) • (η₁ + s • transposeForm η₂)
  let D : P.PairForm (n + 1) := (2⁻¹ : ℝ) • (D₁ + s • transposeForm D₂)
  let G : P.PairForm n := (2⁻¹ : ℝ) • (γ₁ + s • transposeForm γ₂)
  let W : Set (P.M × P.M) := (U₁ ∩ U₂) ∩ Prod.swap ⁻¹' (U₁ ∩ U₂)
  have hWo : IsOpen W := (hU₁.inter hU₂).inter ((hU₁.inter hU₂).preimage continuous_swap)
  have hDT : IsSmoothForm II (transposeForm D₂) :=
    FieldTheoryResults.BVBFV.isSmoothForm_transposeForm hD₂
  have hgerm : ∀ (a b : P.M → EuclideanSpace ℝ (Fin N)) (q : P.M × P.M),
      η₁ q = angularPullback A₀ A₀.e A₀.e q - angularPullback A₀ a b q →
      η₂ q.swap = angularPullback A₀ A₀.e A₀.e q.swap - angularPullback A₀ b a q.swap →
      η q = meanPullback A₀ A₀.e A₀.e q - meanPullback A₀ a b q := fun a b q h1 h2 => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [η, meanPullback, Pi.smul_apply, Pi.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, smul_eq_mul,
      transposeForm_apply, h1]
    rw [show (η₂ q.swap fun i => ((v i).2, (v i).1)) =
        (angularPullback A₀ A₀.e A₀.e q.swap fun i => ((v i).2, (v i).1)) -
          angularPullback A₀ b a q.swap fun i => ((v i).2, (v i).1) from
      (DFunLike.congr_fun h2 _).trans (ContinuousAlternatingMap.sub_apply _ _ _)]
    ring
  refine ⟨η, G, D, W, UA₁ ∩ Prod.swap ⁻¹' UB₂, UB₁ ∩ Prod.swap ⁻¹' UA₂, ?_,
    ⟨fun z hz y _ _ => ?_, fun z hz x _ _ => ?_⟩,
    fun y hy => FieldTheoryResults.BVBFV.tendsto_integral_spherePair_mean hs₁ hs₂ hy (hn₁ y hy) (hn₂ y hy),
    (hD₁.add (hDT.const_smul s)).const_smul _, ?_, fun q hq => ?_,
    fun q => ⟨fun hq v hv => ?_, fun hq v hv => ?_⟩,
    ⟨hWo, fun x hx => ⟨⟨hx₁ x hx, hx₂ x hx⟩, hx₁ x hx, hx₂ x hx⟩,
      by rintro _ ⟨q, ⟨h, h'⟩, rfl⟩; exact ⟨h', by simpa using h⟩,
      ((hγ₁.mono fun q hq => hq.1.1).add (((hγ₂.pullback hWo
        (fun q _ => FieldTheoryResults.BVBFV.contMDiff_swap q) fun q hq => hq.2.2)).smul s)).smul _,
      fun q hq => ?_⟩,
    ⟨hUA₁.inter (hUB₂.preimage continuous_swap), fun z hz => ⟨hxA₁ z hz, hxB₂ z hz⟩,
      fun q hq => hgerm er A₀.e q (heA₁ q hq.1) (heB₂ _ hq.2)⟩,
    hUB₁.inter (hUA₂.preimage continuous_swap), fun z hz => ⟨hxB₁ z hz, hxA₂ z hz⟩,
    fun q hq => hgerm A₀.e er q (heB₁ q hq.1) (heA₂ _ hq.2)⟩
  · exact isSmoothOnTwoPointsIn_univ_iff.1 (((isSmoothOnTwoPointsIn_univ_iff.2 hs₁).add
      ((isSmoothOnTwoPointsIn_univ_iff.2
        (FieldTheoryResults.BVBFV.isSmoothOnTwoPoints_transposeForm hs₂)).smul s)).smul _)
  · simp only [η]
    rw [Manifold.pullback_smul, Manifold.pullback_add, Manifold.pullback_smul]
    simp only [Pi.smul_apply, Pi.add_apply]
    rw [hA₁ z hz y, FieldTheoryResults.BVBFV.pullback_transposeForm_fst_eq_zero (hB₂ z hz y)]
    simp
  · simp only [η]
    rw [Manifold.pullback_smul, Manifold.pullback_add, Manifold.pullback_smul]
    simp only [Pi.smul_apply, Pi.add_apply]
    rw [hB₁ z hz x, FieldTheoryResults.BVBFV.pullback_transposeForm_snd_eq_zero (hA₂ z hz x)]
    simp
  · funext q
    have hTd : Manifold.extDeriv II (transposeForm D₂) q = 0 := by
      rw [FieldTheoryResults.BVBFV.extDeriv_transposeForm (hD₂.contDiffWithinAt _), hd₂, transposeForm,
        pullback_zero]
      rfl
    simp only [D, Manifold.extDeriv_smul, Pi.smul_apply]
    rw [extDeriv_add_apply ((hD₁.contDiffWithinAt q).differentiableWithinAt (by simp))
      (((hDT.const_smul s).contDiffWithinAt q).differentiableWithinAt (by simp)),
      Manifold.extDeriv_smul, Pi.smul_apply, hTd, hd₁]
    simp
  · have hoff : ∀ {α : P.PairForm n}, IsSmoothOnTwoPoints P α →
        IsSmoothFormOn II {z : P.M × P.M | z.1 ≠ z.2} α :=
      fun hα z hz => hα.contDiffWithinAt z hz
    simp only [η, D, Manifold.extDeriv_smul, Pi.smul_apply]
    rw [(hoff hs₁).extDeriv_add ((hoff
        (FieldTheoryResults.BVBFV.isSmoothOnTwoPoints_transposeForm hs₂)).smul s) hq,
      Manifold.extDeriv_smul, Pi.smul_apply,
      FieldTheoryResults.BVBFV.extDeriv_transposeForm (hs₂.contDiffWithinAt _ fun e => hq e.symm),
      hdη₁ q hq, show transposeForm (Manifold.extDeriv II η₂) q = transposeForm D₂ q from
        pullback_congr_apply (hdη₂ _ fun e => hq e.symm)]
    rfl
  · obtain ⟨x, y⟩ := q
    obtain ⟨z, hz, rfl⟩ := hq
    refine FieldTheoryResults.BVBFV.apply_eq_zero_of_pullback_fst ?_ v hv
    simp only [D]
    rw [Manifold.pullback_smul, Manifold.pullback_add, Manifold.pullback_smul]
    simp only [Pi.smul_apply, Pi.add_apply]
    rw [hDA₁ z hz y, FieldTheoryResults.BVBFV.pullback_transposeForm_fst_eq_zero (hDB₂ z hz y)]
    simp
  · obtain ⟨x, y⟩ := q
    obtain ⟨z, hz, rfl⟩ := hq
    refine FieldTheoryResults.BVBFV.apply_eq_zero_of_pullback_snd ?_ v hv
    simp only [D]
    rw [Manifold.pullback_smul, Manifold.pullback_add, Manifold.pullback_smul]
    simp only [Pi.smul_apply, Pi.add_apply]
    rw [hDB₁ z hz x, FieldTheoryResults.BVBFV.pullback_transposeForm_snd_eq_zero (hDA₂ z hz x)]
    simp
  · refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [η, G, meanPullback, Pi.smul_apply, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, transposeForm_apply, he₁ q hq.1.1]
    rw [show (η₂ q.swap fun i => ((v i).2, (v i).1)) =
        (angularPullback A₀ A₀.e A₀.e q.swap fun i => ((v i).2, (v i).1)) +
          γ₂ q.swap fun i => ((v i).2, (v i).1) from
      (DFunLike.congr_fun (he₂ _ hq.2.2) _).trans (ContinuousAlternatingMap.add_apply _ _ _)]
    ring

/-- A form that near the diagonal of the interior is the mean of the charge plus a smooth form is
symmetric up to smooth forms. -/
theorem isSymmetricUpToSmooth_of_eq_meanPullback_add {η G : P.PairForm n} {W : Set (P.M × P.M)}
    (hW : IsOpen W) (hWd : ∀ x, (𝓡∂ (n + 1)).IsInteriorPoint x → (x, x) ∈ W)
    (hswap : MapsTo Prod.swap W W)
    (hG : IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) W G)
    (heW : ∀ q ∈ W, η q = meanPullback A₀ A₀.e A₀.e q + G q) : IsSymmetricUpToSmooth η := by
  classical
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set s : ℝ := (-1) ^ (n + 1) with hs
  set E : P.PairForm n := G - s • transposeForm G
  have hE : IsSmoothFormOn II W E :=
    hG.sub ((hG.pullback hW (fun q _ => FieldTheoryResults.BVBFV.contMDiff_swap q) hswap).smul s)
  refine ⟨fun q => if q ∈ W then E q else (η - s • transposeForm η) q,
    fun x hx => ?_, fun q hq w => ?_⟩
  · refine ((hE.congr hW fun q hq => if_pos hq) _ (hWd x hx)).contDiffAt ?_
    refine mem_of_superset (mem_interior_iff_mem_nhds.1 ?_) (extChartAt_target_subset_range (x, x))
    refine (II.isInteriorPoint_iff (x := (x, x))).1 ?_
    show (x, x) ∈ II.interior (P.M × P.M)
    rw [ModelWithCorners.interior_prod]
    exact ⟨hx, hx⟩
  · by_cases hqW : q ∈ W
    · refine (DFunLike.congr_fun (if_pos hqW) w).trans ?_
      have e1 := DFunLike.congr_fun (heW q hqW) w
      have e2 := (DFunLike.congr_fun (heW q.swap (hswap hqW)) fun i => ((w i).2, (w i).1)).trans
        (ContinuousAlternatingMap.add_apply _ _ _)
      have e3 := DFunLike.congr_fun (congrFun (smul_transposeForm_meanPullback A₀ A₀.e A₀.e) q) w
      simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, transposeForm_apply,
        smul_eq_mul, ContinuousAlternatingMap.add_apply] at e1 e3
      simp only [E, Pi.sub_apply, Pi.smul_apply, ContinuousAlternatingMap.sub_apply,
        ContinuousAlternatingMap.smul_apply, transposeForm_apply, smul_eq_mul, ← hs] at e3 ⊢
      linear_combination e3 - e1 + s * e2
    · refine (DFunLike.congr_fun (if_neg hqW) w).trans ?_
      simp only [Pi.sub_apply, Pi.smul_apply, ContinuousAlternatingMap.sub_apply,
        ContinuousAlternatingMap.smul_apply, transposeForm_apply, smul_eq_mul, ← hs]

/-- **From a parametrix to a propagator.**  For representatives vanishing near their parts of the
boundary a parametrix with tangential conditions becomes a propagator after subtraction of a
smooth form with these conditions. -/
theorem exists_isPropagator_sub {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p}
    {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p} (hA : ∀ p x, P.classA p (repA p x) = x)
    (hB : ∀ p x, P.classB p (repB p x) = x)
    (hA0 : ∀ p x, ∀ z ∈ P.incl '' P.aPart, ∀ᶠ y in 𝓝 z, (repA p x).1.1 y = 0)
    (hB0 : ∀ p x, ∀ z ∈ P.incl '' P.bPart, ∀ᶠ y in 𝓝 z, (repB p x).1.1 y = 0)
    {η : P.PairForm n} {D : P.PairForm (n + 1)} (hη : IsSmoothOnTwoPoints P η)
    (h0 : VanishesOnParts P univ η)
    (hlim : ∀ y, (𝓡∂ (n + 1)).IsInteriorPoint y →
      Tendsto (fun r => chartSign P y * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
        (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η))
        (𝓝[>] 0) (𝓝 1))
    (hD : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D)
    (hDd : Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D = 0)
    (hdη : ∀ q, q.1 ≠ q.2 → Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η q = D q)
    (hD0 : ∀ q, D q ∈ productTangentialZero (P.incl '' P.aPart) (P.incl '' P.bPart) (n + 1) q) :
    ∃ γ : P.PairForm n, IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
      VanishesOnParts P univ γ ∧ IsPropagator P repA repB (η - γ) := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  obtain ⟨m, eA, eB, hdual⟩ := P.exists_dualBases hA hB
  let a : ∀ p : Fin (n + 2), Fin (m p) → P.closedA p := fun p i => repA _ (eA p i)
  let b : ∀ p : Fin (n + 2), Fin (m p) → P.closedB (n + 1 - p) := fun p i => repB _ (eB p i)
  obtain ⟨hC, hCd⟩ := crossForm_smooth_closed a b
  have hmem := fun {k : ℕ} {A : P.PairForm k} (hA : IsSmoothForm II A) =>
    IsSmoothForm.mem_smoothFormsOn_unrestricted hA (univ : Set (P.M × P.M))
  obtain ⟨γ, hγ, hγd, hγa, hγb⟩ := P.exists_extDeriv_eq_of_pairing_eq_zero
    ((smoothForms II (P.M × P.M) (n + 1)).sub_mem hD hC)
    (funext fun z => by
      rw [extDeriv_sub_apply (P := unrestricted) (hmem hD) (hmem hC) (mem_univ z), hDd, hCd,
        Pi.zero_apply, sub_zero])
    (fun q => ⟨fun hq v hv => sub_eq_zero_of_eq (((hD0 q).1 hq v hv).trans (DFunLike.congr_fun
        (crossForm_eq_zero P a b (Or.inl fun p i => (hA0 _ _ _ hq).self_of_nhds)) v).symm),
      fun hq v hv => sub_eq_zero_of_eq (((hD0 q).2 hq v hv).trans (DFunLike.congr_fun
        (crossForm_eq_zero P a b (Or.inr fun p i => (hB0 _ _ _ hq).self_of_nhds)) v).symm)⟩)
    fun i j hij θ hθ hθd hθ0 φ hφ hφd hφ0 => by
      refine (pairing_sub_left (P₁ := unrestricted) (P₂ := unrestricted) _
        (show n + 1 + (i + j) =
            finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) by
          rw [finrank_prod, finrank_euclideanSpace_fin]; omega)
        isOpen_univ (hmem hD) (hmem hC)
        ⟨hmem (isSmoothForm_externalWedge hθ hφ), univ, isCompact_univ, subset_rfl,
          fun z hz => absurd (mem_univ z) hz⟩).trans (sub_eq_zero_of_eq ?_)
      exact (FieldTheoryResults.BVBFV.pairing_parametrix_of_vanishesOnParts hη h0 hlim hD hDd hdη (by omega)
        hθ hθd hθ0 hφ hφd hφ0).trans
          (P.pairing_crossForm_externalWedge hA hB hdual hij hθ hθd hθ0 hφ hφd hφ0).symm
  have hγv : VanishesOnParts P univ γ := by
    refine ⟨fun z hz y _ _ => ?_, fun z hz x _ _ => ?_⟩
    · ext v
      rw [pullback_apply, mfderiv_prodMap (P.smooth_incl.mdifferentiableAt (by simp))
        mdifferentiableAt_id, mfderiv_id]
      exact hγa z hz y (fun i => (v i).1) fun i => (v i).2
    · ext v
      rw [pullback_apply, mfderiv_prodMap mdifferentiableAt_id
        (P.smooth_incl.mdifferentiableAt (by simp)), mfderiv_id]
      exact hγb z hz x (fun i => (v i).2) fun i => (v i).1
  have hprop : IsPropagator P repA repB (η - γ) := by
    refine ⟨hη.sub (isSmoothOnTwoPoints_of_isSmoothForm hγ), fun z hz y hne u w => ?_,
      fun z hz x hne u w => ?_, ⟨m, eA, eB, hdual, fun x hx w => ?_⟩,
      fun y hy => tendsto_integral_spherePair_sub hη hγ hy (hlim y hy)⟩
    · have h1 := DFunLike.congr_fun (h0.1 z hz y hne (mem_univ _))
        (show Fin n → TangentSpace ((𝓡 n).prod (𝓡∂ (n + 1))) (z, y) from fun i =>
          ((u i, w i) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1))))
      rw [pullback_apply, mfderiv_prodMap (P.smooth_incl.mdifferentiableAt (by simp))
        mdifferentiableAt_id, mfderiv_id] at h1
      exact sub_eq_zero_of_eq (h1.trans (hγa z hz y u w).symm)
    · have h1 := DFunLike.congr_fun (h0.2 z hz x hne (mem_univ _))
        (show Fin n → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡 n)) (x, z) from fun i =>
          ((w i, u i) : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin n)))
      rw [pullback_apply, mfderiv_prodMap mdifferentiableAt_id
        (P.smooth_incl.mdifferentiableAt (by simp)), mfderiv_id] at h1
      exact sub_eq_zero_of_eq (h1.trans (hγb z hz x u w).symm)
    · have hoff : η ∈ smoothFormsOn (I := II) unrestricted {q : P.M × P.M | q.1 ≠ q.2} n :=
        fun q hq => ⟨hη.contDiffWithinAt q hq, trivial⟩
      rw [extDeriv_sub_apply (P := unrestricted) hoff
        (IsSmoothForm.mem_smoothFormsOn_unrestricted hγ _) hx, hdη x hx, hγd,
        show D x - (D - crossForm a b) x = crossForm a b x from sub_sub_cancel _ _]
      exact crossForm_apply a b x w
  exact ⟨γ, hγ, hγv, hprop⟩

/-- **The gauge fixing by image charges.** -/
theorem exists_imageGaugeFixing (hor : A₀.orientation = P.orientation)
    {er : P.M → EuclideanSpace ℝ (Fin N)}
    (hers : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ er)
    (hA : IsReflectedPair A₀ er A₀.e) (hB : IsReflectedPair A₀ A₀.e er) {r : P.M → P.M}
    {U : Set P.M} (hU : IsOpen U) (hbU : ∀ y, (𝓡∂ (n + 1)).IsBoundaryPoint y → y ∈ U)
    (hr : ∀ x ∈ U, ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ r x)
    (hrb : ∀ x ∈ U, (𝓡∂ (n + 1)).IsBoundaryPoint (r x))
    (hfix : ∀ y, (𝓡∂ (n + 1)).IsBoundaryPoint y → r y = y) :
    ∃ (gf : GaugeFixing P) (γ : P.PairForm n) (WA WB : Set (P.M × P.M)),
      IsSymmetricUpToSmooth gf.propagator ∧
      IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧ VanishesOnParts P univ γ ∧
      (∀ p x, (∀ z ∈ P.incl '' P.aPart, ∀ᶠ y in 𝓝 z, (gf.repA p x).1.1 y = 0) ∧
        ∀ z ∈ P.incl '' P.bPart, ∀ᶠ y in 𝓝 z, (gf.repA p x).1.1 y =
          pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r (gf.repA p x).1.1 y) ∧
      (∀ p x, (∀ z ∈ P.incl '' P.bPart, ∀ᶠ y in 𝓝 z, (gf.repB p x).1.1 y = 0) ∧
        ∀ z ∈ P.incl '' P.aPart, ∀ᶠ y in 𝓝 z, (gf.repB p x).1.1 y =
          pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r (gf.repB p x).1.1 y) ∧
      (IsOpen WA ∧ (∀ z ∈ P.aPart, (P.incl z, P.incl z) ∈ WA) ∧ ∀ q ∈ WA, gf.propagator q =
        meanPullback A₀ A₀.e A₀.e q - meanPullback A₀ er A₀.e q - γ q) ∧
      IsOpen WB ∧ (∀ z ∈ P.bPart, (P.incl z, P.incl z) ∈ WB) ∧ ∀ q ∈ WB, gf.propagator q =
        meanPullback A₀ A₀.e A₀.e q - meanPullback A₀ A₀.e er q - γ q := by
  choose repA hA' hA0 hAr using fun p =>
    exists_collarRepresentatives hU hbU hr hrb hfix P.isClopen_aPart p
  choose repB hB' hB0 hBr using fun p =>
    exists_collarRepresentatives hU hbU hr hrb hfix P.isClopen_aPart.compl p
  obtain ⟨η, G, D, W, WA, WB, hη, h0, hlim, hD, hDd, hdη, hD0, ⟨hW, hWd, hWs, hG, heW⟩,
      ⟨hWA, hWAd, heA⟩, hWB, hWBd, heB⟩ := exists_meanImageParametrix A₀ hor hers hA hB
  obtain ⟨γ, hγ, hγv, hprop⟩ :=
    exists_isPropagator_sub hA' hB' hA0 hB0 hη h0 hlim hD hDd hdη hD0
  refine ⟨⟨repA, hA', repB, hB', η - γ, hprop⟩, γ, WA, WB,
    isSymmetricUpToSmooth_of_eq_meanPullback_add A₀ hW hWd
      (fun q hq => hWs (mem_image_of_mem _ hq)) (hG.sub (hγ.isSmoothFormOn W)) fun q hq => ?_,
    hγ, hγv, fun p x => ⟨hA0 p x, hAr p x⟩, fun p x => ⟨hB0 p x, fun z hz => hBr p x z ?_⟩,
    ⟨hWA, hWAd, fun q hq => congrArg (· - γ q) (heA q hq)⟩, hWB, hWBd,
    fun q hq => congrArg (· - γ q) (heB q hq)⟩
  · show η q - γ q = _
    rw [heW q hq]
    exact add_sub_assoc _ _ _
  · rwa [compl_compl]

end QuantisationTheory.BVBFV
