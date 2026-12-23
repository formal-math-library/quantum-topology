/-
The squashed differential of the rest is bounded by a power of the width less than one.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutEdgeProduct
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SquashedReadings
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CollarReading

/-!
# The squashed bound of the differential of the rest

A half regular leaf, squashed and read in a chart of the seam, is bounded by a power of the width
less than one half at all small heights.  So the squashed kernel of two families of such leaves is
bounded by a power less than one at every pair of feet, the diagonal included; with the smooth
summands this bounds the squashed differential of the rest.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.exists_leafPullback_le`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.exists_hasSquashedBound_leafKernel`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.exists_hasSquashedBound_restDifferential`
-/

open Set Filter Function Manifold Module
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.ClusterLimit
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

section Leaf

variable {n q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] [CompactSpace S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {seam : S → M} {V : Set M} {B : S × ℝ → M}
  {p : M → S} {t : M → ℝ} {δ : ℝ}

/-- **A half regular leaf, squashed and read in a chart of the seam**, is bounded by a power of
the width less than one half at all small heights. -/
theorem IsSeamCollar.exists_leafPullback_le (h : IsSeamCollar (k := n) seam V B p t δ)
    {R : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hR : IsHalfRegularLeaf V p t R) (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    ∃ δ₀ ∈ Ioo 0 δ, ∀ s : S, ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (C θ : ℝ),
      W ∈ 𝓝 (extChartAt (𝓡 n) s s) ∧ W ⊆ (extChartAt (𝓡 n) s).target ∧ θ < 1 / 2 ∧
      ∀ (P : Z →L[ℝ] EuclideanSpace ℝ (Fin n)) (ah aw : Z →L[ℝ] ℝ) (z : Z),
        ‖P‖ ≤ 1 → ‖ah‖ ≤ 1 → ‖aw‖ ≤ 1 → P z ∈ W → |ah z| < δ₀ → aw z ∈ Ioo 0 (δ₀ / 8) →
          ‖(show Z [⋀^Fin q]→L[ℝ] ℝ from Manifold.pullback 𝓘(ℝ, Z) (𝓡∂ (n + 1))
            (fun y => B ((extChartAt (𝓡 n) s).symm (P y), signedSquash (aw y) (ah y))) R z)‖ ≤
            C * aw z ^ (-θ) := by
  choose m φ O U d F hO hs hd hφ hmap hF hord hread using hR
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover O hO
    fun s _ => mem_iUnion.2 ⟨s, hs s⟩
  obtain ⟨δ₀, hδ₀, hle⟩ : ∃ δ₀ ∈ Ioo 0 δ, ∀ x ∈ T, δ₀ ≤ d x :=
    ⟨T.fold min (δ / 2) d, ⟨Finset.lt_fold_min _ |>.2 ⟨half_pos h.pos, fun x _ => hd x⟩,
      (Finset.fold_min_le _).2 (Or.inl le_rfl) |>.trans_lt (half_lt_self h.pos)⟩,
      fun x hx => (Finset.fold_min_le _).2 (Or.inr ⟨x, hx, le_rfl⟩)⟩
  refine ⟨δ₀, hδ₀, fun s => ?_⟩
  obtain ⟨i, hi, hsi⟩ := mem_iUnion₂.1 (hT (mem_univ s))
  set e := extChartAt (𝓡 n) s
  set P₀ := e.target ∩ e.symm ⁻¹' O i
  have hP₀ : IsOpen P₀ :=
    (continuousOn_extChartAt_symm s).isOpen_inter_preimage (isOpen_extChartAt_target s) (hO i)
  obtain ⟨W, hW, hsW, hWP⟩ := exists_compact_subset hP₀
    (show e s ∈ P₀ from ⟨mem_extChartAt_target s, by rwa [mem_preimage, extChartAt_to_inv]⟩)
  have hesymm : ∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ e.target →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ e.symm x :=
    fun {x} hx => (contMDiffOn_extChartAt_symm s).contMDiffAt
      ((isOpen_extChartAt_target s).mem_nhds hx)
  set f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (m i)) := fun u => φ i (e.symm u)
  have hf : ContDiffOn ℝ ∞ f P₀ := fun u hu => (contMDiffAt_iff_contDiffAt.1
    (((hφ i).contMDiffAt ((hO i).mem_nhds hu.2)).comp u (hesymm hu.1))).contDiffWithinAt
  obtain ⟨D, hD⟩ := hW.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hP₀ (by simp)).mono hWP)
  obtain ⟨C, θ, hθ, hbound⟩ := exists_squashed_pullback_le Z (hord i)
    (hW.image_of_continuousOn (hf.continuousOn.mono hWP))
    (by rintro _ ⟨u, hu, rfl⟩; exact hmap i (hWP hu).2) δ₀ |D|
  refine ⟨W, C, θ, mem_interior_iff_mem_nhds.1 hsW, fun u hu => (hWP hu).1,
    hθ.trans_le (by simp), fun P ah aw z hP hah haw hz ha hw => ?_⟩
  have h8 : 8 * aw z < δ₀ := by linarith [hw.2]
  set σ : Z → ℝ := fun y => signedSquash (aw y) (ah y)
  have hσ : |σ z| < δ₀ := abs_signedSquash_lt hw.1 h8 ha
  have hσd : DifferentiableAt ℝ σ z :=
    ((contDiffOn_signedSquash.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (aw z, ah z) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hw.1, trivial⟩))).differentiableAt
        (by simp)).comp z (f := fun y => (aw y, ah y))
      (aw.differentiableAt.prodMk ah.differentiableAt)
  set b : Z → M := fun y => B (e.symm (P y), σ y)
  have hmem : σ z ∈ Ioo (-δ) δ := abs_lt.1 (hσ.trans hδ₀.2)
  obtain ⟨hbV, hbp, hbt⟩ := h.param_mem (e.symm (P z), σ z) ⟨trivial, hmem⟩
  have hbd : MDifferentiableAt 𝓘(ℝ, Z) (𝓡∂ (n + 1)) b z :=
    ((h.contMDiffOn_param.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨trivial, hmem⟩)).mdifferentiableAt (by simp)).comp z
      ((((hesymm (hWP hz).1).mdifferentiableAt (by simp)).comp z
        P.differentiableAt.mdifferentiableAt).prodMk hσd.mdifferentiableAt)
  have hcoord : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m i)) × (Unit → ℝ))
      (fun y => (φ i (p y), fun _ : Unit => t y)) (b z) :=
    MDifferentiableAt.prodMk_space
      ((((hφ i).contMDiffAt ((hO i).mem_nhds (show p (b z) ∈ O i by
        rw [hbp]; exact (hWP hz).2))).comp (b z)
          (h.contMDiffOn_retraction.contMDiffAt (h.isOpen.mem_nhds hbV))).mdifferentiableAt
            (by simp))
      ((contMDiffAt_pi_space.2 fun _ => h.contMDiff_height (b z)).mdifferentiableAt
        (show (∞ : WithTop ℕ∞) ≠ 0 by simp))
  have hev : (fun y => (φ i (p (b y)), fun _ : Unit => t (b y))) =ᶠ[𝓝 z]
      fun y => (f (P y), fun _ : Unit => signedSquash (aw y) (ah y)) := by
    filter_upwards [hσd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hmem)] with y hy
    obtain ⟨-, h1, h2⟩ := h.param_mem (e.symm (P y), σ y) ⟨trivial, hy⟩
    exact Prod.ext (congrArg (φ i) h1) (funext fun _ => h2)
  have hpull : (show Z [⋀^Fin q]→L[ℝ] ℝ from Manifold.pullback 𝓘(ℝ, Z) (𝓡∂ (n + 1)) b R z) =
      Manifold.pullback 𝓘(ℝ, Z) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m i)) × (Unit → ℝ))
        (fun y => (φ i (p (b y)), fun _ : Unit => t (b y))) (F i) z :=
    (Manifold.pullback_apply_congr (I := 𝓘(ℝ, Z)) (f := b) (hread i (b z)
      ⟨hbV, by rw [mem_preimage, hbp]; exact (hWP hz).2⟩
      (by rw [hbt]; exact hσ.trans_le (hle i hi)))).trans
      (pullback_pullback_at (g := b) (h := fun y => (φ i (p y), fun _ : Unit => t y))
        hcoord hbd (F i))
  rw [hpull]
  have hfd : DifferentiableAt ℝ f (P z) :=
    (hf.contDiffAt (hP₀.mem_nhds (hWP hz))).differentiableAt (by simp)
  refine hbound _ (fun y => f (P y)) aw (fun _ => ah) z hev (hfd.comp z P.differentiableAt) ?_
    ⟨P z, hz, rfl⟩ haw (fun _ => hah) ⟨hw.1, by linarith [hw.1]⟩ fun _ => hσ.le
  rw [show (fun y => f (P y)) = f ∘ P from rfl,
    (hfd.hasFDerivAt.comp z P.hasFDerivAt).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hP)
    |>.trans ((hD _ hz).trans (le_abs_self D))

end Leaf

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type*} [Fintype ι] {deg : ι → ℕ}
  (hdeg : ∀ r, deg r ≤ n + 1)
  {χ : (r : ι) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (deg r)]→L[ℝ] ℝ}
  {χ' : (r : ι) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - deg r)]→L[ℝ] ℝ}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] [CompactSpace S] {seam : S → P.M} {V : Set P.M} {B : S × ℝ → P.M}
  {p : P.M → S} {t : P.M → ℝ} {δ : ℝ} (h : IsSeamCollar (k := n) seam V B p t δ)
  (hχ : ∀ r, IsHalfRegularLeaf V p t (χ r)) (hχ' : ∀ r, IsHalfRegularLeaf V p t (χ' r))

omit [CompactSpace S] in
include h in
/-- **The squashed kernel in charts** is the sum of the products of the squashed leaves. -/
theorem IsSeamCollar.chartReading_leafKernel_apply (χ : (r : ι) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (deg r)]→L[ℝ] ℝ)
    (χ' : (r : ι) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - deg r)]→L[ℝ] ℝ)
    {s s' : S} {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ (extChartAt (𝓡 n) s).target)
    (hv : v ∈ (extChartAt (𝓡 n) s').target) {a : ℝ × ℝ × ℝ} (haδ : a ∈ heightDomain δ) :
    ∀ ξ : Fin (n + 1) → (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × (ℝ × ℝ × ℝ),
    chartReading s s' (Manifold.pullback (((𝓡 n).prod (𝓡 n)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (collarPoint B) (leafKernel deg hdeg χ χ'))
          ((u, v), a) ξ =
      ∑ r, (-1) ^ (n + (n + 1) * deg r) * wedgeAt
        (show ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × (ℝ × ℝ × ℝ))
            [⋀^Fin (deg r)]→L[ℝ] ℝ from
          Manifold.pullback 𝓘(ℝ, (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
            (ℝ × ℝ × ℝ)) (𝓡∂ (n + 1)) (fun y => B ((extChartAt (𝓡 n) s).symm y.1.1,
              signedSquash y.2.2.2 y.2.1)) (χ r) ((u, v), a))
        (show ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × (ℝ × ℝ × ℝ))
            [⋀^Fin (n + 1 - deg r)]→L[ℝ] ℝ from
          Manifold.pullback 𝓘(ℝ, (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
            (ℝ × ℝ × ℝ)) (𝓡∂ (n + 1)) (fun y => B ((extChartAt (𝓡 n) s').symm y.1.2,
              signedSquash y.2.2.2 y.2.2.1)) (χ' r) ((u, v), a))
        (ξ ∘ Fin.cast (Nat.add_sub_cancel' (hdeg r))) := by
  set E := (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × (ℝ × ℝ × ℝ)
  set pc : E → (S × S) × (ℝ × ℝ × ℝ) :=
    Prod.map (Prod.map (extChartAt (𝓡 n) s).symm (extChartAt (𝓡 n) s').symm) id
  set b₁ : E → P.M := fun y => B ((extChartAt (𝓡 n) s).symm y.1.1, signedSquash y.2.2.2 y.2.1)
  set b₂ : E → P.M := fun y => B ((extChartAt (𝓡 n) s').symm y.1.2, signedSquash y.2.2.2 y.2.2.1)
  intro ξ
  have hcold := (h.contMDiffAt_collarPoint (z := pc ((u, v), a)) haδ).mdifferentiableAt
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hsymm : ∀ {r : S} {x : EuclideanSpace ℝ (Fin n)}, x ∈ (extChartAt (𝓡 n) r).target →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ (extChartAt (𝓡 n) r).symm x :=
    fun {r x} hx => (contMDiffOn_extChartAt_symm r).contMDiffAt
      ((isOpen_extChartAt_target r).mem_nhds hx)
  have hpcd : MDifferentiableAt 𝓘(ℝ, E) (((𝓡 n).prod (𝓡 n)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) pc
      ((u, v), a) :=
    ((((hsymm hu).comp ((u, v), a) (f := fun z : E => z.1.1)
      contDiffAt_fst.fst.contMDiffAt).prodMk ((hsymm hv).comp ((u, v), a)
      (f := fun z : E => z.1.2) contDiffAt_fst.snd.contMDiffAt)).prodMk
        contDiffAt_snd.contMDiffAt).mdifferentiableAt (by simp)
  have hb₁₂ : MDifferentiableAt 𝓘(ℝ, E) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (fun y => (b₁ y, b₂ y)) ((u, v), a) := hcold.comp _ hpcd
  have hd₁ : MDifferentiableAt 𝓘(ℝ, E) (𝓡∂ (n + 1)) b₁ ((u, v), a) :=
    mdifferentiableAt_fst.comp _ hb₁₂
  have hd₂ : MDifferentiableAt 𝓘(ℝ, E) (𝓡∂ (n + 1)) b₂ ((u, v), a) :=
    mdifferentiableAt_snd.comp _ hb₁₂
  refine (DFunLike.congr_fun (pullback_pullback_at (J' := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    (g := pc) (h := collarPoint B) hcold hpcd (leafKernel deg hdeg χ χ')) ξ).trans ?_
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  rw [leafKernel_apply]
  refine Finset.sum_congr rfl fun r _ => congrArg _ ?_
  rw [show (fun y => collarPoint B (pc y)) = fun y => (b₁ y, b₂ y) from rfl,
    mfderiv_prodMk hd₁ hd₂]
  exact (crossValue_comp _ _ (mfderiv 𝓘(ℝ, E) (𝓡∂ (n + 1)) b₁ ((u, v), a))
      (mfderiv 𝓘(ℝ, E) (𝓡∂ (n + 1)) b₂ ((u, v), a)) ξ).trans
    (wedgeValue_pair _ _ (Nat.add_sub_cancel' (hdeg r)) ξ)

include h hχ hχ' in
/-- **The squashed kernel of half regular leaves** is bounded by a power of the width less than
one, the diagonal of the seam included. -/
theorem IsSeamCollar.exists_hasSquashedBound_leafKernel :
    ∃ δ₀ ∈ Ioo 0 δ, ∀ d ∈ Ioc 0 δ₀, HasSquashedBound B d (leafKernel deg hdeg χ χ') := by
  set E := (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × (ℝ × ℝ × ℝ)
  choose d₁ hd₁ hb₁ using fun r => h.exists_leafPullback_le (hχ r) E
  choose d₂ hd₂ hb₂ using fun r => h.exists_leafPullback_le (hχ' r) E
  obtain ⟨δ₀, hδ₀, hle⟩ : ∃ δ₀ ∈ Ioo 0 δ, ∀ r, δ₀ ≤ d₁ r ∧ δ₀ ≤ d₂ r :=
    ⟨Finset.univ.fold min (δ / 2) fun r => min (d₁ r) (d₂ r),
      ⟨Finset.lt_fold_min _ |>.2 ⟨half_pos h.pos, fun r _ => lt_min (hd₁ r).1 (hd₂ r).1⟩,
      (Finset.fold_min_le _).2 (Or.inl le_rfl) |>.trans_lt (half_lt_self h.pos)⟩,
      fun r => le_min_iff.1 ((Finset.fold_min_le _).2 (Or.inr ⟨r, Finset.mem_univ r, le_rfl⟩))⟩
  refine ⟨δ₀, hδ₀, fun d hd s s' => ?_⟩
  choose W C θ hW hWt hθ hb using fun r => hb₁ r s
  choose W' C' θ' hW' hWt' hθ' hb' using fun r => hb₂ r s'
  -- the exponent
  obtain ⟨Θ, hΘ, hΘle⟩ : ∃ Θ : ℝ, Θ < 1 ∧ ∀ r, θ r + θ' r ≤ Θ :=
    ⟨Finset.univ.fold max 0 fun r => θ r + θ' r, (Finset.fold_max_lt _).2
      ⟨one_pos, fun r _ => by linarith [hθ r, hθ' r]⟩,
      fun r => (Finset.le_fold_max _).2 (Or.inr ⟨r, Finset.mem_univ r, le_rfl⟩)⟩
  set c : ι → ℝ := fun r =>
    ((deg r).factorial * (n + 1 - deg r).factorial : ℝ)⁻¹ * (deg r + (n + 1 - deg r)).factorial
  refine ⟨(extChartAt (𝓡 n) s).target ∩ ⋂ r, W r, (extChartAt (𝓡 n) s').target ∩ ⋂ r, W' r,
    ∑ r, c r * |C r| * |C' r| * (1 + δ) ^ (Θ - (θ r + θ' r)), Θ,
    inter_mem (extChartAt_target_mem_nhds' (mem_extChartAt_target s)) (iInter_mem.2 hW),
    inter_mem (extChartAt_target_mem_nhds' (mem_extChartAt_target s')) (iInter_mem.2 hW'), hΘ,
    fun u hu v hv a ha => ?_⟩
  have haw : a.2.2 ∈ Ioc 0 δ := ⟨ha.2.2.1, by linarith [ha.2.2.1, ha.2.2.2, hd.2, hδ₀.2]⟩
  have haδ : a ∈ heightDomain δ := ⟨ha.1.trans (hd.2.trans_lt hδ₀.2),
    ha.2.1.trans (hd.2.trans_lt hδ₀.2), ha.2.2.1, by linarith [ha.2.2.2, hd.2, hδ₀.2]⟩
  set aw : E →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ (ℝ × ℝ × ℝ)))
  set a₁ : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ (ℝ × ℝ × ℝ))
  set a₂ : E →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ (ℝ × ℝ × ℝ)))
  set P₁ : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ (ℝ × ℝ × ℝ))
  set P₂ : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ (ℝ × ℝ × ℝ))
  set b₁ : E → P.M := fun y =>
    B ((extChartAt (𝓡 n) s).symm (P₁ y), signedSquash (aw y) (a₁ y))
  set b₂ : E → P.M := fun y =>
    B ((extChartAt (𝓡 n) s').symm (P₂ y), signedSquash (aw y) (a₂ y))
  have hkey := h.chartReading_leafKernel_apply hdeg χ χ' hu.1 hv.1 haδ
  have h1 : ∀ (L : E →L[ℝ] ℝ), (∀ ξ, |L ξ| ≤ ‖ξ‖) → ‖L‖ ≤ 1 := fun L hL =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by rw [one_mul]; exact hL ξ
  have h2 : ∀ (L : E →L[ℝ] EuclideanSpace ℝ (Fin n)), (∀ ξ, ‖L ξ‖ ≤ ‖ξ‖) → ‖L‖ ≤ 1 :=
    fun L hL =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by rw [one_mul]; exact hL ξ
  have hawn : ‖aw‖ ≤ 1 :=
    h1 _ fun ξ => (norm_snd_le ξ.2.2).trans ((norm_snd_le ξ.2).trans (norm_snd_le ξ))
  refine ContinuousAlternatingMap.opNorm_le_bound _ (mul_nonneg (Finset.sum_nonneg fun r _ =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [h.pos]) _))
    (Real.rpow_nonneg haw.1.le _)) fun ξ => ?_
  rw [hkey, Finset.sum_mul, Finset.sum_mul, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [abs_mul, abs_neg_one_pow, one_mul]
  have e₁ := hb r P₁ a₁ aw ((u, v), a)
    (h2 _ fun ξ => (norm_fst_le ξ.1).trans (norm_fst_le ξ))
    (h1 _ fun ξ => (norm_fst_le ξ.2).trans (norm_snd_le ξ)) hawn (mem_iInter.1 hu.2 r)
    (ha.1.trans_le (hd.2.trans (hle r).1))
    ⟨ha.2.2.1, ha.2.2.2.trans_le (by linarith [hd.2, (hle r).1])⟩
  have e₂ := hb' r P₂ a₂ aw ((u, v), a)
    (h2 _ fun ξ => (norm_snd_le ξ.1).trans (norm_fst_le ξ))
    (h1 _ fun ξ => (norm_fst_le ξ.2.2).trans ((norm_snd_le ξ.2).trans (norm_snd_le ξ))) hawn
    (mem_iInter.1 hv.2 r) (ha.2.1.trans_le (hd.2.trans (hle r).2))
    ⟨ha.2.2.1, ha.2.2.2.trans_le (by linarith [hd.2, (hle r).2])⟩
  rw [← Real.norm_eq_abs]
  refine le_trans (ContinuousAlternatingMap.le_opNorm _ _) ?_
  refine mul_le_mul ?_ (le_of_eq ?_) ?_ ?_
  rotate_left 2
  · exact Finset.prod_nonneg fun i _ => norm_nonneg _
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ c r by positivity)
      (abs_nonneg _)) (abs_nonneg _)) (Real.rpow_nonneg (by linarith [h.pos]) _))
      (Real.rpow_nonneg haw.1.le _)
  · refine (WedgeAlgebra.norm_wedgeAt_le _ _).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (e₁.trans (mul_le_mul_of_nonneg_right
      (le_abs_self _) (Real.rpow_nonneg haw.1.le _))) (by positivity))
      (e₂.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg haw.1.le _)))
      (norm_nonneg _) (mul_nonneg (by positivity)
        (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg haw.1.le _)))).trans ?_
    show c r * (|C r| * a.2.2 ^ (-θ r)) * (|C' r| * a.2.2 ^ (-θ' r)) ≤ _
    rw [show c r * (|C r| * a.2.2 ^ (-θ r)) * (|C' r| * a.2.2 ^ (-θ' r)) =
      c r * |C r| * |C' r| * (a.2.2 ^ (-θ r) * a.2.2 ^ (-θ' r)) by ring,
      mul_assoc (c r * |C r| * |C' r|), ← Real.rpow_add haw.1]
    refine mul_le_mul_of_nonneg_left ((rpow_le_const_mul_rpow'
      (a' := -Θ) haw ?_).trans_eq ?_) (by positivity)
    · show -Θ ≤ _
      linarith [hΘle r]
    · ring_nf
  · exact Fintype.prod_equiv (finCongr (Nat.add_sub_cancel' (hdeg r))) _ _ fun i => rfl

variable {T : P.PairForm (n + 1)} {Ω : Set (P.M × P.M)}
  {G : (x : (P.M × P.M) × (ℝ × ℝ)) → TangentSpace
    (((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).prod 𝓘(ℝ, ℝ × ℝ)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ}
  {Ω' : Set ((P.M × P.M) × (ℝ × ℝ))}

include h hχ hχ' in
/-- **The squashed differential of the rest is bounded** by a power of the width less than one. -/
theorem IsSeamCollar.exists_hasSquashedBound_restDifferential (hΩ : IsOpen Ω)
    (hmem : ∀ s s', (seam s, seam s') ∈ Ω)
    (hT : Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) Ω T) (hΩ' : IsOpen Ω')
    (hmem' : ∀ s s', ((seam s, seam s'), ((0 : ℝ), (0 : ℝ))) ∈ Ω')
    (hG : Manifold.IsSmoothFormOn (((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).prod 𝓘(ℝ, ℝ × ℝ)) Ω' G) :
    ∃ δ₀ ∈ Ioo 0 δ, ∀ d ∈ Ioc 0 δ₀,
      HasSquashedBound B d (restDifferential t (leafKernel deg hdeg χ χ') T G) := by
  obtain ⟨dC, hdC, hC⟩ := h.exists_hasSquashedBound_leafKernel hdeg hχ hχ'
  obtain ⟨dT, hdT, hT'⟩ := h.exists_hasSquashedBound_smooth hΩ hmem hT
  obtain ⟨dG, hdG, hG'⟩ := h.exists_hasSquashedBound_absolute hΩ' hmem' hG
  refine ⟨min dC (min dT dG), ⟨lt_min hdC.1 (lt_min hdT.1 hdG.1),
    (min_le_left _ _).trans_lt hdC.2⟩, fun d hd => ?_⟩
  rw [show restDifferential t (leafKernel deg hdeg χ χ') T G =
    leafKernel deg hdeg χ χ' + -T + absolutePullback t G from
      funext fun x => congrArg₂ (· + ·) (sub_eq_add_neg _ _) rfl]
  exact ((hC d ⟨hd.1, hd.2.trans (min_le_left _ _)⟩).add
    (hT' d ⟨hd.1, hd.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩).neg).add
      (hG' d ⟨hd.1, hd.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩)

end QuantisationTheory.BVBFV.SeamRegularisation

end
