/-
Existence of connections on the determinant line of a spin-c structure.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Manifold.SpincFour.Connection
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A connection on the determinant line

On a closed four-manifold the determinant line of a spin-c structure has a unitary connection.
With `c = det (coordPlus l i)` the form `Im (conj c dc)` is the connection form of the frame `i`
for the flat connection of the frame `l`; a partition of unity subordinate to finitely many
frames averages these flat connections.

## Main results

* `Manifold.mfderiv_eq_I_mul_im_conj_mul`: the derivative of a map to the circle.
* `Manifold.SpincStructureFour.nonempty_determinantConnection`: the connection exists.
-/

open Bundle Matrix Module Set Filter
open scoped Manifold ContDiff Matrix Topology ComplexConjugate

noncomputable section

namespace Manifold

section Circle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {c : M → ℂ}

/-- The derivative of a map to the circle is `i` times its angular speed times the map. -/
theorem mfderiv_eq_I_mul_im_conj_mul {x : M} (hc : MDifferentiableAt I 𝓘(ℝ, ℂ) c x)
    (h1 : ∀ᶠ y in 𝓝 x, ‖c y‖ = 1) (v : TangentSpace I x) :
    (show ℂ from mfderiv I 𝓘(ℝ, ℂ) c x v) =
      Complex.I * ((conj (c x) * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) c x v)).im : ℂ) * c x := by
  have hsq : ∀ y, ‖c y‖ = 1 → conj (c y) * c y = 1 := fun y hy => by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hy]
    simp
  have hconj := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.hasMFDerivAt.comp x hc.hasMFDerivAt
  have h := hconj.mul hc.hasMFDerivAt
  have hev : ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ c) * c =ᶠ[𝓝 x] fun _ => (1 : ℂ) :=
    h1.mono hsq
  have h0 : conj (c x) * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) c x v) +
      c x * conj (show ℂ from mfderiv I 𝓘(ℝ, ℂ) c x v) = 0 := by
    have h' := h.mfderiv
    rw [hev.mfderiv_eq, mfderiv_const] at h'
    exact (congrArg (fun L : TangentSpace I x →L[ℝ] ℂ => L v) h').symm
  set D : ℂ := (show ℂ from mfderiv I 𝓘(ℝ, ℂ) c x v)
  have hre : (conj (c x) * D).re = 0 := by
    have h2 := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.zero_re] at h2 ⊢
    linarith
  have hw : conj (c x) * D = Complex.I * ((conj (c x) * D).im : ℂ) := by
    apply Complex.ext <;> simp [hre]
  rw [← hw, mul_right_comm, hsq x h1.self_of_nhds, one_mul]

variable [IsManifold I ∞ M] {L : M → ℂ →L[ℝ] ℝ} {U : Set M}

/-- The differential of a function, followed by linear maps depending smoothly on the point, is a
smooth one-form where the function and the maps are smooth. -/
theorem contDiffWithinAt_formInChart_clm_differential (hU : IsOpen U)
    (hL : ∀ y ∈ U, ContMDiffAt I 𝓘(ℝ, ℂ →L[ℝ] ℝ) ∞ L y)
    (hc : ∀ y ∈ U, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ c y) {x : M} (hx : x ∈ U) :
    ContDiffWithinAt ℝ ∞ (formInChartB I x fun y => (L y).compContinuousAlternatingMap
        (extDeriv I (fun w => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I w) (Fin 0)
          (c w)) y)) (range I) (extChartAt I x x) := by
  have hcs : ∀ y ∈ U, ContDiffWithinAt ℝ ∞ (formInChartB I y fun w =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I w) (Fin 0) (c w))
      (range I) (extChartAt I y y) := fun y hy => by
    rw [formInChart_constOfIsEmpty]
    exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).contDiff.comp_contDiffWithinAt
      (contMDiffAt_iff.1 (hc y hy)).2
  rw [formInChart_clm_comp]
  have hL' : ContDiffWithinAt ℝ ∞ (fun z => L ((extChartAt I x).symm z)) (range I)
      (extChartAt I x x) := (contMDiffAt_iff.1 (hL x hx)).2
  exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℝ
    (Fin 1)).isBoundedBilinearMap.contDiff.comp_contDiffWithinAt
      (hL'.prodMk (contDiffWithinAt_formInChart_extDeriv hU hcs hx))

end Circle

namespace SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- The determinants of the transition matrices of `S⁺` are smooth. -/
theorem contMDiffOn_det_coordPlus (i j : S.Index) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => (S.coordPlus i j y).det)
      (S.baseSet i ∩ S.baseSet j) := by
  simp only [det_fin_two]
  have hd : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℂ × ℂ => p.1.1 * p.1.2 - p.2.1 * p.2.2 :=
    (contDiff_fst.fst.mul contDiff_fst.snd).sub (contDiff_snd.fst.mul contDiff_snd.snd)
  exact hd.contMDiff.comp_contMDiffOn
    (((S.contMDiffOn_coordPlus i j 0 0).prodMk_space
      (S.contMDiffOn_coordPlus i j 1 1)).prodMk_space
      ((S.contMDiffOn_coordPlus i j 0 1).prodMk_space (S.contMDiffOn_coordPlus i j 1 0)))

/-- The determinants of the transition matrices of `S⁺` have norm one. -/
theorem norm_det_coordPlus {i j : S.Index} {x : M} (hx : x ∈ S.baseSet i ∩ S.baseSet j) :
    ‖(S.coordPlus i j x).det‖ = 1 :=
  CStarRing.norm_of_mem_unitary (det_of_mem_unitary (S.coordPlus_mem_unitaryGroup i j x hx))

/-- The angular speed of `det (coordPlus l j)` is that of `det (coordPlus l i)` plus that of
`det (coordPlus i j)`. -/
theorem im_conj_det_mul_mfderiv_add {l i j : S.Index} {x : M} (hl : x ∈ S.baseSet l)
    (hi : x ∈ S.baseSet i) (hj : x ∈ S.baseSet j) (v : TangentSpace (𝓡 4) x) :
    (conj (S.coordPlus l j x).det * (show ℂ from
        mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => (S.coordPlus l j y).det) x v)).im =
      (conj (S.coordPlus l i x).det * (show ℂ from
          mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => (S.coordPlus l i y).det) x v)).im +
        (conj (S.coordPlus i j x).det * (show ℂ from
          mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => (S.coordPlus i j y).det) x v)).im := by
  have hd : ∀ {p q : S.Index}, x ∈ S.baseSet p → x ∈ S.baseSet q →
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => (S.coordPlus p q y).det) x := fun {p q} hp hq =>
    ((S.contMDiffOn_det_coordPlus p q).contMDiffAt
      (((S.isOpen_baseSet p).inter (S.isOpen_baseSet q)).mem_nhds ⟨hp, hq⟩)).mdifferentiableAt
        (by simp)
  set a : M → ℂ := fun y => (S.coordPlus l i y).det
  set b : M → ℂ := fun y => (S.coordPlus i j y).det
  have hev : (fun y => (S.coordPlus l j y).det) =ᶠ[𝓝 x] a * b :=
    eventually_of_mem
      ((((S.isOpen_baseSet l).inter (S.isOpen_baseSet i)).inter (S.isOpen_baseSet j)).mem_nhds
        ⟨⟨hl, hi⟩, hj⟩)
      fun y hy => by
        show (S.coordPlus l j y).det = (S.coordPlus l i y).det * (S.coordPlus i j y).det
        rw [← det_mul, S.coordPlus_mul l i j y hy]
  have hsq : ∀ {p q : S.Index}, x ∈ S.baseSet p → x ∈ S.baseSet q →
      conj (S.coordPlus p q x).det * (S.coordPlus p q x).det = 1 := fun {p q} hp hq => by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      S.norm_det_coordPlus ⟨hp, hq⟩]
    simp
  have hmf : (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => (S.coordPlus l j y).det) x v) =
      a x * (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) b x v) +
        b x * (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) a x v) := by
    rw [hev.mfderiv_eq]
    exact congrArg (fun L : TangentSpace (𝓡 4) x →L[ℝ] ℂ => L v)
      ((hd hl hi).hasMFDerivAt.mul (hd hi hj).hasMFDerivAt).mfderiv
  rw [hmf, show (S.coordPlus l j x).det = a x * b x from hev.eq_of_nhds, map_mul,
    ← Complex.add_im]
  congr 1
  linear_combination
    (conj (b x) * (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) b x v)) * hsq hl hi +
      (conj (a x) * (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) a x v)) * hsq hi hj

variable [CompactSpace M] [T2Space M]

/-- **The determinant line of a spin-c structure on a closed manifold has a connection.** -/
theorem nonempty_determinantConnection : Nonempty (DeterminantConnection S) := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p => S.baseSet (S.indexAt p))
    (fun p => S.isOpen_baseSet _) fun p _ => mem_iUnion.2 ⟨p, S.mem_baseSet_at p⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 4) (M := M) isClosed_univ
    (fun p : t => S.baseSet (S.indexAt p.1)) (fun p => S.isOpen_baseSet _) fun x _ => by
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      exact mem_iUnion.2 ⟨⟨p, hp⟩, hxp⟩
  let c : t → S.Index → M → ℂ := fun p i y => (S.coordPlus (S.indexAt p.1) i y).det
  let L : t → S.Index → M → ℂ →L[ℝ] ℝ := fun p i y =>
    ρ p y • Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj (c p i y)))
  let η : t → S.Index → (y : M) → TangentSpace (𝓡 4) y [⋀^Fin 1]→L[ℝ] ℝ := fun p i y =>
    (L p i y).compContinuousAlternatingMap (extDeriv (𝓡 4)
      (fun w => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 4) w) (Fin 0)
        (c p i w)) y)
  have hη : ∀ p i, ∀ y ∈ S.baseSet i,
      ContDiffWithinAt ℝ ∞ (formInChartB (𝓡 4) y (η p i)) (range (𝓡 4))
        (extChartAt (𝓡 4) y y) := by
    intro p i y hy
    by_cases hp : y ∈ tsupport (ρ p)
    · have hW : IsOpen (S.baseSet (S.indexAt p.1) ∩ S.baseSet i) :=
        (S.isOpen_baseSet _).inter (S.isOpen_baseSet i)
      have hT : ContDiff ℝ ∞ fun q : ℝ × ℂ =>
          q.1 • Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj q.2)) :=
        contDiff_fst.smul (contDiff_const.clm_comp ((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp
          (Complex.conjCLE.contDiff.comp contDiff_snd)))
      have hc : ∀ w ∈ S.baseSet (S.indexAt p.1) ∩ S.baseSet i,
          ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (c p i) w := fun w hw =>
        (S.contMDiffOn_det_coordPlus _ i).contMDiffAt (hW.mem_nhds hw)
      exact contDiffWithinAt_formInChart_clm_differential hW
        (fun w hw => hT.contMDiff.contMDiffAt.comp w
          ((ρ p).contMDiff.contMDiffAt.prodMk_space (hc w hw)))
        hc ⟨hρ p hp, hy⟩
    · have hev : formInChartB (𝓡 4) y (η p i) =ᶠ[𝓝[range (𝓡 4)] (extChartAt (𝓡 4) y y)]
          formInChartB (𝓡 4) y (0 : (w : M) → TangentSpace (𝓡 4) w [⋀^Fin 1]→L[ℝ] ℝ) := by
        refine formInChart_eventuallyEq_of_eventuallyEq y (mem_extChartAt_target y) ?_
        rw [extChartAt_to_inv]
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hp] with w hw
        ext v
        simp [η, L, hw]
      refine ContDiffWithinAt.congr_of_eventuallyEq ?_ hev
        (hev.self_of_nhdsWithin (mem_range_self _))
      rw [formInChart_zero]
      exact contDiffWithinAt_const
  refine ⟨{ form := fun i x => ∑ p, η p i x, contDiffOn_form := ?_, mfderiv_det_coordPlus := ?_ }⟩
  · intro i x₀ z hz
    have h : ContDiffWithinAt ℝ ∞ (formInChartB (𝓡 4) ((extChartAt (𝓡 4) x₀).symm z)
        (∑ p, η p i)) (range (𝓡 4)) (extChartAt (𝓡 4) ((extChartAt (𝓡 4) x₀).symm z)
          ((extChartAt (𝓡 4) x₀).symm z)) := by
      refine Finset.sum_induction (fun p => η p i)
        (fun f => ContDiffWithinAt ℝ ∞
          (formInChartB (𝓡 4) ((extChartAt (𝓡 4) x₀).symm z) f) (range (𝓡 4))
          (extChartAt (𝓡 4) ((extChartAt (𝓡 4) x₀).symm z) ((extChartAt (𝓡 4) x₀).symm z)))
        (fun f f' hf hf' => ?_) ?_ fun p _ => hη p i _ hz.2
      · rw [formInChart_add]
        exact hf.add hf'
      · rw [formInChart_zero]
        exact contDiffWithinAt_const
    rw [show (fun x => ∑ p, η p i x) = ∑ p, η p i from
      funext fun x => (Finset.sum_apply x _ _).symm]
    exact (contDiffWithinAt_formInChart x₀ hz.1 h).mono
      (inter_subset_left.trans (extChartAt_target_subset_range x₀))
  · intro i j x hx v
    have hsum : ∑ p, ρ p x = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact ρ.sum_eq_one (mem_univ x)
    have hd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => (S.coordPlus i j y).det) x :=
      ((S.contMDiffOn_det_coordPlus i j).contMDiffAt
        (((S.isOpen_baseSet i).inter (S.isOpen_baseSet j)).mem_nhds hx)).mdifferentiableAt
          (by simp)
    set D : ℂ := (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => (S.coordPlus i j y).det) x v)
      with hD
    have hval : ∀ (p : t) (k : S.Index), x ∈ S.baseSet k → ρ p x ≠ 0 →
        η p k x ![v] = ρ p x * (conj (c p k x) * (show ℂ from
          mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (c p k) x v)).im := fun p k hk hp => by
      have hm : x ∈ S.baseSet (S.indexAt p.1) ∩ S.baseSet k :=
        ⟨hρ p (subset_tsupport _ hp), hk⟩
      have hck : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (c p k) x :=
        ((S.contMDiffOn_det_coordPlus _ k).contMDiffAt
          (((S.isOpen_baseSet _).inter (S.isOpen_baseSet k)).mem_nhds hm)).mdifferentiableAt
            (by simp)
      show L p k x (extDeriv (𝓡 4) _ x ![v]) = _
      rw [extDeriv_constOfIsEmpty_apply _ x hck v]
      rfl
    have hdiff : (∑ p, η p j x) ![v] - (∑ p, η p i x) ![v] =
        (conj (S.coordPlus i j x).det * D).im := by
      simp only [ContinuousAlternatingMap.sum_apply, ← Finset.sum_sub_distrib]
      calc ∑ p, (η p j x ![v] - η p i x ![v])
          = ∑ p, ρ p x * (conj (S.coordPlus i j x).det * D).im := by
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hp : ρ p x = 0
            · show L p j x _ - L p i x _ = _
              simp [L, hp]
            · rw [hval p j hx.2 hp, hval p i hx.1 hp, hD, ← mul_sub,
                S.im_conj_det_mul_mfderiv_add (hρ p (subset_tsupport _ hp)) hx.1 hx.2,
                add_sub_cancel_left]
        _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
    rw [hdiff]
    exact mfderiv_eq_I_mul_im_conj_mul hd
      (eventually_of_mem (((S.isOpen_baseSet i).inter (S.isOpen_baseSet j)).mem_nhds hx)
        fun y hy => S.norm_det_coordPlus hy) v

end SpincStructureFour

end Manifold

end
