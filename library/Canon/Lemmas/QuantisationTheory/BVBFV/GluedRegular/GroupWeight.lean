/-
Weights of the degrees of a group of points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.Manifold.Integral.Frame
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.SeamSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.BlockParts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Weights of the degrees of a group of points

Let a form with logarithmic corners on configurations keep a first group of points apart from the
others.  Scaling the tangent vectors at the points of the group gives such a form again: clusters
inside the group or outside it only see a constant, and a cluster which meets both sides has a
positive smallest scale, so that its normalised position extends smoothly.  In a product of top
degree with forms at the points the scaling gives a power whose exponent is fixed by the total
degree at the group, so by interpolation every function of this degree is absorbed by such forms.

## Main results

* `QuantisationTheory.BVBFV.GluedRegular.isLogForm_headScale`
* `QuantisationTheory.BVBFV.GluedRegular.IsLogForm.exists_groupWeight`
-/

open Function Module Set Filter
open FieldTheoryResults.BVBFV
open _root_.BVBFV (HomForm PowerVector wedgeValue configurationIntegral)
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedRegular

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k m D d : ℕ}

/-- The derivative of the blow-up map at distinct points, component by component. -/
theorem fderiv_blowupMap {x : Fin m → EuclideanSpace ℝ (Fin d)} (hx : Injective x)
    (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ blowupMap x v = (v, fun S i => fderiv ℝ (clusterDirection S) x v i) := by
  have h : HasFDerivAt blowupMap ((ContinuousLinearMap.id ℝ _).prod
      (ContinuousLinearMap.pi fun S => ContinuousLinearMap.pi fun i =>
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => EuclideanSpace ℝ (Fin d)) i).comp
          (fderiv ℝ (clusterDirection S) x))) x := by
    refine ((hasFDerivAt_id x).prodMk (hasFDerivAt_pi.2 fun S => hasFDerivAt_pi.2 fun i =>
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => EuclideanSpace ℝ (Fin d)) i).hasFDerivAt.comp x
        ((contDiffAt_clusterDirection S hx).differentiableAt
          (by simp)).hasFDerivAt)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    exact Prod.ext rfl (funext fun S => funext fun i => blowupMap_snd_apply y S i)
  rw [h.fderiv]
  rfl

/-- On a cluster where a scaling is constant the normalised position only sees this constant. -/
theorem fderiv_clusterDirection_blockScale {S : Finset (Fin m)} {e : Fin m → ℝ} {l : ℝ}
    (he : ∀ i ∈ S, e i = l) {x : Fin m → EuclideanSpace ℝ (Fin d)} (hx : Injective x)
    (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (clusterDirection S) x (blockScale e v) =
      l • fderiv ℝ (clusterDirection S) x v := by
  rcases le_or_gt S.card 1 with h | h
  · rw [show clusterDirection (D := d) S = fun _ => 0 from funext fun y => by
      simp [clusterDirection, clusterCLM_eq_zero_of_card_le_one h]]
    simp
  have hne : clusterCLM S x ≠ 0 := fun h0 =>
    (clusterScale_pos h hx).ne' (by rw [clusterScale_eq_norm, h0, norm_zero])
  have hlin : clusterCLM S (blockScale e v) = l • clusterCLM S v := PiLp.ext fun i => by
    rw [PiLp.smul_apply, clusterCLM_apply, clusterCLM_apply]
    by_cases hi : i ∈ S
    · simp only [centredPositions, hi, if_true, smul_sub, Finset.smul_sum]
      refine congrArg₂ _ (by rw [← he i hi]; rfl) (Finset.sum_congr rfl fun j hj => ?_)
      rw [smul_comm, ← he j hj]
      rfl
    · simp [centredPositions, hi]
  have hd : DifferentiableAt ℝ (fun w => ‖w‖⁻¹ • w) (clusterCLM S x) :=
    ((((contDiffAt_norm ℝ hne : ContDiffAt ℝ ∞ _ _).inv (norm_ne_zero_iff.2 hne)).smul
      contDiffAt_id)).differentiableAt (by simp)
  have hf := (hd.hasFDerivAt.comp x (clusterCLM (D := d) S).hasFDerivAt).fderiv
  change fderiv ℝ (clusterDirection S) x = _ at hf
  simp only [hf, ContinuousLinearMap.comp_apply, hlin, map_smul]

/-- A cluster with a positive smallest scale has a normalised position extending smoothly. -/
theorem exists_contDiff_clusterDirection (S : Finset (Fin m)) {g : ℝ} (hg : 0 < g) :
    ∃ G : (Fin m → EuclideanSpace ℝ (Fin d)) → PiLp 2 fun _ : Fin m => EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ∞ G ∧ ∀ x, g < clusterScale x S → G =ᶠ[𝓝 x] clusterDirection S := by
  let f : ℝ → ℝ := fun u => Real.smoothTransition (2 / g ^ 2 * u - 1) * (Real.sqrt u)⁻¹
  have hf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun u => by
    by_cases hu : u < g ^ 2 / 2
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds hu] with z hz
      refine mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos ?_) _
      rw [sub_nonpos, div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith
    · have h0 : 0 < u := lt_of_lt_of_le (by positivity) (not_lt.1 hu)
      exact (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt.mul
          ((Real.contDiffAt_sqrt h0.ne').inv (Real.sqrt_ne_zero'.2 h0))
  refine ⟨fun x => f (‖clusterCLM S x‖ ^ 2) • clusterCLM S x,
    (hf.comp ((contDiff_norm_sq ℝ).comp (clusterCLM S).contDiff)).smul (clusterCLM S).contDiff,
    fun x hx => ?_⟩
  rw [clusterScale_eq_norm] at hx
  filter_upwards [((clusterCLM S).continuous.norm.tendsto x).eventually
    (eventually_gt_nhds hx)] with y hy
  have h2 : g ^ 2 ≤ ‖clusterCLM S y‖ ^ 2 := pow_le_pow_left₀ hg.le hy.le 2
  simp only [f, clusterDirection, Real.sqrt_sq (norm_nonneg _)]
  rw [Real.smoothTransition.one_of_one_le, one_mul]
  rw [le_sub_iff_add_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- The scaling of the velocities of a first group of points, as a smooth family of linear maps on
the blown-up configurations in which the group keeps a distance from the other points. -/
theorem exists_blowupScale (c : ℝ) {g : ℝ} (hg : 0 < g) :
    ∃ A : BlowupSpace d (k + m) → BlowupSpace d (k + m) →L[ℝ] BlowupSpace d (k + m),
      ContDiff ℝ ∞ A ∧ ∀ x, Injective x →
        (∀ r a, g ≤ ‖x (Fin.castAdd m r) - x (Fin.natAdd k a)‖) → ∀ v,
          A (blowupMap x) (fderiv ℝ blowupMap x v) = fderiv ℝ blowupMap x
            (blockScale (Fin.append (fun _ => c) fun _ => 1) v) := by
  set e : Fin (k + m) → ℝ := Fin.append (fun _ => c) fun _ => 1
  have h : ∀ S : Finset (Fin (k + m)), ∃ B : BlowupSpace d (k + m) →
      BlowupSpace d (k + m) →L[ℝ] (Fin (k + m) → EuclideanSpace ℝ (Fin d)),
      (∀ U, ContDiff ℝ ∞ fun z => B z U) ∧ ∀ x, Injective x →
        (∀ r a, g ≤ ‖x (Fin.castAdd m r) - x (Fin.natAdd k a)‖) → ∀ v i,
          B (blowupMap x) (fderiv ℝ blowupMap x v) i =
            fderiv ℝ (clusterDirection S) x (blockScale e v) i := by
    intro S
    by_cases hS : ∃ r a, Fin.castAdd m r ∈ S ∧ Fin.natAdd k a ∈ S
    · obtain ⟨r, a, hr, ha⟩ := hS
      obtain ⟨G, hG, hGS⟩ := exists_contDiff_clusterDirection (d := d) S
        (show 0 < g / 4 by positivity)
      refine ⟨fun z => ((PiLp.continuousLinearEquiv 2 ℝ
          fun _ : Fin (k + m) => EuclideanSpace ℝ (Fin d)).toContinuousLinearMap.comp
            (fderiv ℝ G z.1)).comp ((blockScale e).comp (ContinuousLinearMap.fst ℝ _ _)),
        fun U => ?_, fun x hx hgap v i => ?_⟩
      · exact (PiLp.continuousLinearEquiv 2 ℝ
          fun _ : Fin (k + m) => EuclideanSpace ℝ (Fin d)).contDiff.comp
            (((hG.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply contDiff_const)
      · have hscale : g / 4 < clusterScale x S := by
          linarith [hgap r a, norm_sub_le_two_mul_clusterScale x hr ha]
        rw [← (hGS x hscale).fderiv_eq, fderiv_blowupMap hx]
        rfl
    · obtain ⟨l, hl⟩ : ∃ l, ∀ i ∈ S, e i = l := by
        by_cases hr : ∃ r, Fin.castAdd m r ∈ S
        · refine ⟨c, fun i => Fin.addCases (fun r _ => ?_) (fun a ha => ?_) i⟩
          · simp [e]
          · obtain ⟨r, hr⟩ := hr
            exact (hS ⟨r, a, hr, ha⟩).elim
        · exact ⟨1, fun i => Fin.addCases (fun r h => (hr ⟨r, h⟩).elim) (fun a _ => by simp [e]) i⟩
      refine ⟨fun _ => l • (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Finset (Fin (k + m)) => Fin (k + m) → EuclideanSpace ℝ (Fin d)) S).comp
            (ContinuousLinearMap.snd ℝ _ _),
        fun U => contDiff_const, fun x hx _ v i => ?_⟩
      rw [fderiv_blowupMap hx, fderiv_clusterDirection_blockScale hl hx]
      rfl
  choose B hB hBS using h
  refine ⟨fun z => ((blockScale e).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.pi fun S => B S z), contDiff_clm_apply_iff.2 fun U => ?_,
    fun x hx hgap v => ?_⟩
  · exact contDiff_const.prodMk (contDiff_pi.2 fun S => hB S U)
  · rw [fderiv_blowupMap hx (blockScale e v)]
    refine Prod.ext ?_ (funext fun S => funext fun i => hBS S x hx hgap v i)
    show blockScale e (fderiv ℝ blowupMap x v).1 = _
    rw [fderiv_blowupMap hx]

/-- In a product of top degree with forms at the points, scaling the first blocks gives the power
of the dimension of these blocks less that of the degrees in them. -/
theorem wedgeValue_headScale (c : ℝ) (a : PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ)
    (q : Fin (k + m) → ℕ) (β : ∀ i, EuclideanSpace ℝ (Fin n) [⋀^Fin (q i)]→L[ℝ] ℝ)
    (w : Fin (0 * (n + 1) + (k + m) * n) → PowerVector n (k + m)) :
    c ^ (∑ r : Fin k, q (Fin.castAdd m r)) * wedgeValue
        (⟨D, a.compContinuousLinearMap (blockScale (Fin.append (fun _ => c) fun _ => 1))⟩ ::
          List.ofFn fun i => (⟨q i, (β i).compContinuousLinearMap (ContinuousLinearMap.proj i)⟩ :
            HomForm (PowerVector n (k + m)))) w =
      c ^ (k * n) * wedgeValue (⟨D, a⟩ :: List.ofFn fun i =>
        (⟨q i, (β i).compContinuousLinearMap (ContinuousLinearMap.proj i)⟩ :
          HomForm (PowerVector n (k + m)))) w := by
  classical
  set e : Fin (k + m) → ℝ := Fin.append (fun _ => c) fun _ => 1
  set f : Fin (k + m) → HomForm (PowerVector n (k + m)) :=
    fun i => ⟨q i, (β i).compContinuousLinearMap (ContinuousLinearMap.proj i)⟩
  obtain ⟨Ω, hΩ⟩ := _root_.BVBFV.exists_alternatingMap_eq_wedgeValue
    (⟨D, a⟩ :: List.ofFn f) (0 * (n + 1) + (k + m) * n)
  have hdet : LinearMap.det (blockScale (n := n) e).toLinearMap = c ^ (k * n) := by
    rw [show (blockScale (n := n) e).toLinearMap = LinearMap.pi fun s =>
      (e s • (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)).comp (LinearMap.proj s) from rfl,
      LinearMap.det_pi]
    simp [LinearMap.det_smul, Fin.prod_univ_add, e, ← pow_mul, mul_comm n k]
  have htop : wedgeValue (⟨D, a⟩ :: List.ofFn f) (⇑(blockScale (n := n) e) ∘ w) =
      c ^ (k * n) * wedgeValue (⟨D, a⟩ :: List.ofFn f) w := by
    let b := _root_.BVBFV.seamBasis n (k + m)
    rw [← hΩ, ← hΩ, AlternatingMap.eq_smul_basis_det b Ω]
    simp only [AlternatingMap.smul_apply, smul_eq_mul]
    rw [show (⇑(blockScale (n := n) e) ∘ w) = ⇑(blockScale (n := n) e).toLinearMap ∘ w from rfl,
      Basis.det_comp, hdet]
    ring
  have hf : (List.ofFn f).map (·.comp (blockScale (n := n) e)) =
      (List.finRange (k + m)).map fun i =>
        (⟨q i, (e i ^ q i) • (f i).2⟩ : HomForm (PowerVector n (k + m))) := by
    rw [List.ofFn_eq_map, List.map_map]
    exact List.map_congr_left fun i _ => congrArg (Sigma.mk (q i))
      ((isBlockForm_proj i (β i) e).trans (by
        rw [Finset.prod_eq_single i (fun s _ hs => by simp [hs]) (by simp), Pi.single_eq_same]))
  have hprod : ((List.finRange (k + m)).map fun i => e i ^ q i).prod =
      c ^ (∑ r : Fin k, q (Fin.castAdd m r)) := by
    rw [← List.ofFn_eq_map, List.prod_ofFn, Fin.prod_univ_add]
    simp [e, Finset.prod_pow_eq_pow_sum]
  rw [← _root_.BVBFV.wedgeValue_map_comp, List.map_cons, hf] at htop
  rw [← htop, ← hprod]
  refine (_root_.BVBFV.wedgeValue_cons_congr _ ?_ (fun M u => ?_) w).symm
  · rw [_root_.BVBFV.degreeSum_map_mk, List.ofFn_eq_map, _root_.BVBFV.degreeSum_map_mk]
  · have h := _root_.BVBFV.wedgeValue_map_smul (List.finRange (k + m)) (d := q)
      (fun i => e i ^ q i) (fun i => (f i).2) [] u
    simp only [List.append_nil] at h
    rw [h, List.ofFn_eq_map]

variable {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
  [IsManifold (𝓡 n) ∞ B] [T2Space B] [CompactSpace B]
  {γ : (Fin (k + m) → B) → PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ}

omit [T2Space B] in
/-- **Scaling the vectors at a group of points kept apart from the others preserves logarithmic
corners.** -/
theorem isLogForm_headScale {S : Set B} (hS : IsClopen S) (hγ : IsLogForm γ)
    (hsupp : ∀ y, γ y ≠ 0 → (∀ r, y (Fin.castAdd m r) ∈ S) ∧ ∀ a, y (Fin.natAdd k a) ∉ S)
    (c : ℝ) :
    IsLogForm fun y => (γ y).compContinuousLinearMap
      (blockScale (Fin.append (fun _ => c) fun _ => 1)) := by
  set e : Fin (k + m) → ℝ := Fin.append (fun _ => c) fun _ => 1
  refine ⟨fun b => ?_, fun d ε hε hemb hinj => ?_⟩
  · refine ((ContinuousAlternatingMap.compContinuousLinearMapCLM (blockScale (n := n) e) :
      (PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ) →L[ℝ] _).contDiff.comp_contDiffOn
        (hγ.1 b)).congr fun u _ => ContinuousAlternatingMap.ext fun w => ?_
    show γ _ _ = γ _ _
    exact congrArg _ (funext fun p => funext fun i =>
      (map_smul (tangentCoordChange (𝓡 n) (b i) _ _) (e i) (w p i)).symm)
  obtain ⟨J, p, Θ, hΘ, hval⟩ := hγ.2 d ε hε hemb hinj
  have hc₁ := hS.isClosed.isCompact.image hemb.continuous
  have hc₀ := (hS.compl.isClosed.isCompact.image hemb.continuous).isClosed
  have hdisj : Disjoint (ε '' S) (ε '' Sᶜ) :=
    Set.disjoint_image_of_injective hemb.injective disjoint_compl_right
  obtain ⟨g, hg, hgap⟩ := Metric.exists_pos_forall_lt_edist hc₁ hc₀ hdisj
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤)
    𝓘(ℝ, EuclideanSpace ℝ (Fin d)) hc₀ hc₁.isClosed hdisj.symm
  have hfs : ContDiff ℝ ∞ (⇑f) := f.contMDiff.contDiff
  obtain ⟨A, hA, hAS⟩ := exists_blowupScale (k := k) (m := m) (d := d) c
    (show (0 : ℝ) < g from hg)
  let χ : BlowupSpace d (k + m) → ℝ := fun z =>
    (∏ r, f (z.1 (Fin.castAdd m r))) * ∏ a, (1 - f (z.1 (Fin.natAdd k a)))
  have hproj : ∀ i, ContDiff ℝ ∞ fun z : BlowupSpace d (k + m) => f (z.1 i) := fun i =>
    hfs.comp ((contDiff_apply ℝ (EuclideanSpace ℝ (Fin d)) i).comp contDiff_fst)
  have hχ : ContDiff ℝ ∞ χ :=
    (contDiff_prod fun r _ => hproj _).mul (contDiff_prod fun a _ => contDiff_const.sub (hproj _))
  refine ⟨J, p, fun j z => χ z • (Θ j z).compContinuousLinearMap (A z),
    fun j => hχ.smul (Manifold.contDiff_alternating_compContinuousLinearMap.comp
      ((hΘ j).prodMk hA)), fun y hy w => ?_⟩
  by_cases hs : (∀ r, y (Fin.castAdd m r) ∈ S) ∧ ∀ a, y (Fin.natAdd k a) ∉ S
  · have hone : χ (blowupMap (ε ∘ y)) = 1 := by
      have h1 : ∀ r, f ((blowupMap (ε ∘ y)).1 (Fin.castAdd m r)) = 1 := fun r =>
        hf1 ⟨_, hs.1 r, rfl⟩
      have h0 : ∀ a, f ((blowupMap (ε ∘ y)).1 (Fin.natAdd k a)) = 0 := fun a =>
        hf0 ⟨_, hs.2 a, rfl⟩
      simp [χ, h1, h0]
    have hdist : ∀ r a,
        (g : ℝ) ≤ ‖(ε ∘ y) (Fin.castAdd m r) - (ε ∘ y) (Fin.natAdd k a)‖ := fun r a => by
      have h := hgap _ ⟨_, hs.1 r, rfl⟩ _ ⟨_, hs.2 a, rfl⟩
      rw [edist_nndist, ENNReal.coe_lt_coe] at h
      rw [← dist_eq_norm]
      exact (NNReal.coe_lt_coe.2 h).le
    show γ y (fun a => blockScale (n := n) e (w a)) = _
    refine (hval y hy _).trans (Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) rfl ?_)
    show Θ j _ _ = χ (blowupMap (ε ∘ y)) * _
    rw [hone, one_mul]
    refine congrArg (Θ j _) (funext fun a => ?_)
    refine Eq.trans (congrArg _ (funext fun i => ?_))
      (hAS _ (hemb.injective.comp hy) hdist fun i =>
        mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ε (y i) (w a i)).symm
    exact map_smul (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ε (y i)) (e i) (w a i)
  · have h0 : γ y = 0 := not_not.1 fun h => hs (hsupp y h)
    have hχ0 : χ (blowupMap (ε ∘ y)) = 0 := by
      simp only [not_and_or, not_forall, not_not] at hs
      rcases hs with ⟨r, hr⟩ | ⟨a, ha⟩
      · exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ r) (hf0 ⟨_, hr, rfl⟩)) _
      · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ a)
          (sub_eq_zero.2 (hf1 ⟨_, ha, rfl⟩).symm))
    show γ y _ = _
    rw [h0]
    exact Eq.symm (Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _
      (mul_eq_zero_of_left (a := χ (blowupMap (ε ∘ y))) hχ0 _))

/-- **Any function of the total degree at a first group of points, kept apart from the others, is
absorbed by forms with logarithmic corners.** -/
theorem IsLogForm.exists_groupWeight (oB : Manifold.Orientation (𝓡 n) B) {S : Set B}
    (hS : IsClopen S) {γ : (Fin (k + m) → B) → PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ}
    (hγ : IsLogForm γ)
    (hsupp : ∀ y, γ y ≠ 0 → (∀ r, y (Fin.castAdd m r) ∈ S) ∧ ∀ a, y (Fin.natAdd k a) ∉ S)
    (s : ℕ → ℂ) :
    ∃ (J : ℕ) (z : Fin J → ℂ)
      (δ : Fin J → (Fin (k + m) → B) → PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ),
      (∀ j, IsLogForm (δ j)) ∧
      ∀ (q : Fin (k + m) → ℕ)
        (θ : ∀ a, (x : B) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ),
        ∑ j, z j * formIntegral oB (δ j)
            (fun y => List.ofFn fun a => ⟨q a, pointForm a (θ a) y⟩) =
          s (∑ r : Fin k, q (Fin.castAdd m r)) *
            formIntegral oB γ (fun y => List.ofFn fun a => ⟨q a, pointForm a (θ a) y⟩) := by
  classical
  let J := (k + m) * n + 1
  let δ : Fin J → (Fin (k + m) → B) → PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ := fun j y =>
    (γ y).compContinuousLinearMap
      (blockScale (Fin.append (fun _ => (j : ℝ) + 1) fun _ => 1))
  let x : Fin J → ℂ := fun j => (((j : ℝ) + 1 : ℝ) : ℂ)
  have hx : ∀ j, x j ≠ 0 := fun j => Complex.ofReal_ne_zero.2 (by positivity)
  have hxinj : Injective x := fun i j h => by
    have h' : (i : ℝ) = j := add_right_cancel (Complex.ofReal_injective h)
    exact Fin.ext (Nat.cast_injective h')
  obtain ⟨u, hu⟩ := Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (show
      (Matrix.vandermonde fun j => (x j)⁻¹).transpose.det ≠ 0 by
        rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
        exact inv_injective.comp hxinj))) fun t : Fin J => s t
  refine ⟨J, fun j => u j * ((x j) ^ (k * n))⁻¹, δ,
    fun j => isLogForm_headScale hS hγ hsupp _, fun q θ => ?_⟩
  set L : (Fin (k + m) → B) → List (HomForm (PowerVector n (k + m))) :=
    fun y => List.ofFn fun a => ⟨q a, pointForm a (θ a) y⟩
  set T := ∑ r : Fin k, q (Fin.castAdd m r)
  by_cases hT : T ≤ (k + m) * n
  swap
  · have hz : ∀ δ' : (Fin (k + m) → B) → PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ,
        formIntegral oB δ' L = 0 := fun δ' => by
      have hdeg : ∀ y, _root_.BVBFV.degreeSum ((⟨D, δ' y⟩ : HomForm (PowerVector n (k + m))) ::
          L y) ≠ 0 * (n + 1) + (k + m) * n := fun y => by
        simp only [_root_.BVBFV.degreeSum, L, List.ofFn_eq_map, _root_.BVBFV.degreeSum_map_mk]
        rw [← List.ofFn_eq_map, List.sum_ofFn, Fin.sum_univ_add]
        omega
      have h := _root_.BVBFV.configurationIntegral_mul_left (oM := emptyOrientation n) (oN := oB)
        (m := k + m) 0 fun (_ : Fin 0 → Empty) y w =>
          (wedgeValue (⟨D, δ' y⟩ :: L y) (fun r => (w r).2) : ℂ)
      simp only [zero_mul] at h
      unfold formIntegral
      simp only [_root_.BVBFV.wedgeValue_of_degreeSum_ne (hdeg _), Complex.ofReal_zero]
      exact h
    simp [hz]
  have hpow : ∀ j, x j ^ T * formIntegral oB (δ j) L = x j ^ (k * n) * formIntegral oB γ L := by
    intro j
    unfold formIntegral
    rw [← _root_.BVBFV.configurationIntegral_mul_left,
      ← _root_.BVBFV.configurationIntegral_mul_left]
    refine congrArg _ (funext fun _ => funext fun y => funext fun w => ?_)
    simp only [x, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    exact congrArg _ (wedgeValue_headScale _ (γ y) q (fun a => θ a (y a)) fun r => (w r).2)
  have hval : ∀ j, formIntegral oB (δ j) L =
      ((x j)⁻¹) ^ T * (x j ^ (k * n) * formIntegral oB γ L) := fun j => by
    rw [← hpow j, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (hx j))]
  calc ∑ j, u j * (x j ^ (k * n))⁻¹ * formIntegral oB (δ j) L
      = ∑ j, ((x j)⁻¹ ^ T * u j) * formIntegral oB γ L := Finset.sum_congr rfl fun j _ => by
        rw [hval]
        field_simp [hx j]
    _ = s T * formIntegral oB γ L := by
        rw [← Finset.sum_mul]
        refine congrArg (· * _) ?_
        exact congrFun hu ⟨T, Nat.lt_succ_of_le hT⟩

end QuantisationTheory.BVBFV.GluedRegular

end
