/-
The squashings of a seam lifted to one side, and squashed forms as pull-backs by the lifts.
-/
import Canon.Lemmas.Manifold.HalfSpaceImageUnique
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashSide

/-!
# Squashing one side of a seam

A manifold with boundary embedded as one side of a seam is mapped to itself by the squashings of
the seam.  These maps are smooth, and a squashed form pulls back to this side as the pull-back by
them of the form there, whatever its values near the seam.

## Main results

* `StatementNotions.BVBFV.exists_squashLift`: the lift of a squashing.
* `StatementNotions.BVBFV.pullback_seamSquash_eq_pullback_squashLift`: squashed forms on one side.
-/

open Set Filter Function
open Manifold QuantisationTheory.BVBFV.SeamRegularisation Manifold.BoundaryKernel
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

/-- Where the squashed height is zero its derivative is zero. -/
theorem hasDerivAt_signedSquash_of_eq_zero {ε a : ℝ} (hε : 0 < ε) (h : signedSquash ε a = 0) :
    HasDerivAt (signedSquash ε) 0 a := by
  have hs : Differentiable ℝ fun u => squashHeight ε u 0 := fun u =>
    (((isFlat_squashHeight.1.contDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds
      (show (ε, u, (0 : ℝ)) ∈ {p : ℝ × ℝ × ℝ | 0 < p.1} from hε))).comp u
        (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))).differentiableAt
          (by simp))
  have hz : ∀ {f : ℝ → ℝ}, Differentiable ℝ f → (∀ u, 0 ≤ f u) → f a = 0 → HasDerivAt f 0 a :=
    fun {f} hf h0 ha => by
      have hm : IsLocalMin f a := Eventually.of_forall fun u => by rw [ha]; exact h0 u
      exact hm.deriv_eq_zero ▸ (hf a).hasDerivAt
  have hab : squashHeight ε a 0 = 0 ∧ squashHeight ε (-a) 0 = 0 := by
    rcases le_total 0 a with ha | ha
    · exact ⟨(signedSquash_of_nonneg hε ha).symm.trans h,
        squashHeight_of_nonpos hε (neg_nonpos.2 ha)⟩
    · exact ⟨squashHeight_of_nonpos hε ha,
        neg_eq_zero.1 ((signedSquash_of_nonpos hε ha).symm.trans h)⟩
  have h1 := hz hs (fun u => squashHeight_nonneg hε.le u 0) hab.1
  have h2 := hz (f := fun u => squashHeight ε (-u) 0) (hs.comp differentiable_neg)
    (fun u => squashHeight_nonneg hε.le _ 0) hab.2
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  exact h3

variable {k q : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {δ ε : ℝ}
  {A : Type*} {f : A → M} {j : S → A}

/-- The lift fixes the points over the seam and those outside the collar. -/
theorem squashLift_eq_self (h : IsSeamCollar (k := k) seam V B p t δ) (hi : Injective f)
    {σ : A → A} (hfσ : ∀ x, f (σ x) = seamSquash V B p t ε (f x)) {x : A}
    (hx : f x ∈ range seam ∨ f x ∉ V) : σ x = x := by
  refine hi ((hfσ x).trans ?_)
  rcases hx with ⟨s, hs⟩ | hx
  · obtain ⟨hV, hp, ht⟩ := h.param_mem (s, 0) ⟨mem_univ _, neg_neg_of_pos h.pos, h.pos⟩
    rw [h.param_zero] at hV hp ht
    rw [← hs, seamSquash, if_pos hV, hp, ht]
    simp [signedSquash, h.param_zero]
  · exact if_neg hx

/-- On the collar a squashing to the seam has the derivative of the retraction onto it. -/
theorem mfderiv_seamSquash_of_mem_seam (h : IsSeamCollar (k := k) seam V B p t δ)
    (hε : ε ∈ Ioo 0 (δ / 8)) {y : M} (hy : y ∈ V) {s : S}
    (hs : seamSquash V B p t ε y = seam s) :
    mfderiv (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (seamSquash V B p t ε) y =
      mfderiv (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (seam ∘ p) y := by
  have h0 : seamSquash V B p t ε y = B (p y, signedSquash ε (t y)) := if_pos hy
  have hlt : |signedSquash ε (t y)| < δ :=
    abs_signedSquash_lt hε.1 (by linarith [hε.2]) (h.param_inverse y hy).1
  have hσ : signedSquash ε (t y) = 0 := by
    have h1 := (h.param_mem (p y, signedSquash ε (t y)) ⟨mem_univ _, abs_lt.1 hlt⟩).2.2
    have h2 := (h.param_mem (s, 0) ⟨mem_univ _, neg_neg_of_pos h.pos, h.pos⟩).2.2
    rw [← h0, hs, ← h.param_zero s, h2] at h1
    exact h1.symm
  have hp : HasMFDerivAt (𝓡∂ (k + 1)) (𝓡 k) p y (mfderiv (𝓡∂ (k + 1)) (𝓡 k) p y) :=
    ((h.contMDiffOn_retraction.contMDiffAt (h.isOpen.mem_nhds hy)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have ht : HasMFDerivAt (𝓡∂ (k + 1)) 𝓘(ℝ) t y (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ) t y) :=
    ((h.contMDiff_height y).mdifferentiableAt (by simp)).hasMFDerivAt
  have hB : HasMFDerivAt ((𝓡 k).prod 𝓘(ℝ)) (𝓡∂ (k + 1)) B (p y, 0)
      (mfderiv ((𝓡 k).prod 𝓘(ℝ)) (𝓡∂ (k + 1)) B (p y, 0)) :=
    ((h.contMDiffOn_param.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨mem_univ _, neg_neg_of_pos h.pos, h.pos⟩)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hd : HasFDerivAt (signedSquash ε) (0 : ℝ →L[ℝ] ℝ) (t y) :=
    (hasDerivAt_signedSquash_of_eq_zero hε.1 hσ).hasFDerivAt.congr_fderiv (by ext; simp)
  have hz : HasMFDerivAt (𝓡∂ (k + 1)) 𝓘(ℝ) (fun z => signedSquash ε (t z)) y
      (0 : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ) :=
    (HasMFDerivAt.comp y (g := signedSquash ε) hd.hasMFDerivAt ht).congr_mfderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  have h1 := HasMFDerivAt.comp y (g := B) (f := fun z => (p z, signedSquash ε (t z)))
    (by rw [hσ]; exact hB) (hp.prodMk hz)
  have h2 := HasMFDerivAt.comp y (g := B) (f := fun z => (p z, (0 : ℝ))) hB
    (hp.prodMk (hasMFDerivAt_const (0 : ℝ) y))
  have e1 : seamSquash V B p t ε =ᶠ[𝓝 y] B ∘ fun z => (p z, signedSquash ε (t z)) :=
    eventually_of_mem (h.isOpen.mem_nhds hy) fun z hz => if_pos hz
  have e2 : seam ∘ p = B ∘ fun z => (p z, (0 : ℝ)) := funext fun z => (h.param_zero (p z)).symm
  rw [e1.mfderiv_eq, e2]
  exact h1.mfderiv.trans h2.mfderiv.symm

variable [CompactSpace S] [T2Space M] [TopologicalSpace A]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) A]

/-- The squashings are smooth. -/
theorem contMDiff_seamSquash (h : IsSeamCollar (k := k) seam V B p t δ) (hε : ε ∈ Ioo 0 (δ / 8)) :
    ContMDiff (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) ∞ (seamSquash V B p t ε) := fun y =>
  ((contMDiffOn_seamSquash h.param_inverse h.isOpen h.contMDiffOn_param h.param_mem
    h.contMDiffOn_retraction h.contMDiff_height).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds (show (ε, y) ∈ Ioo 0 (δ / 8) ×ˢ univ from
        ⟨hε, trivial⟩))).comp y (contMDiffAt_const.prodMk contMDiffAt_id)

/-- **A squashing lifts to one side of the seam.** -/
theorem exists_squashLift [CompactSpace A] [IsManifold (𝓡∂ (k + 1)) ∞ M]
    [IsManifold (𝓡∂ (k + 1)) ∞ A] (h : IsSeamCollar (k := k) seam V B p t δ) (hf : ContMDiff (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) ∞ f)
    (hi : Injective f) (hd : ∀ x, Injective (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) f x))
    (hfj : ∀ s, f (j s) = seam s) (hopen : IsOpen (f '' (range j)ᶜ)) (hε : ε ∈ Ioo 0 (δ / 8)) :
    ∃ σ : A → A, ContMDiff (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) ∞ σ ∧
      ∀ x, f (σ x) = seamSquash V B p t ε (f x) := by
  have key : ∀ x, ∃ x', f x' = seamSquash V B p t ε (f x) := fun x => by
    by_cases hV : f x ∈ V
    · have hside : f x ∈ f '' (range j)ᶜ ∪ range seam := by
        by_cases hx : x ∈ range j
        · obtain ⟨s, rfl⟩ := hx
          exact Or.inr ⟨s, (hfj s).symm⟩
        · exact Or.inl ⟨x, hx, rfl⟩
      rcases h.seamSquash_mem_side hopen (isCompact_range hf.continuous).isClosed
        (image_subset_range _ _) (by
          rintro _ ⟨⟨x', rfl⟩, hx'⟩
          exact ⟨x', fun ⟨s, hs⟩ => hx' ⟨s, (hfj s).symm.trans (congrArg f hs)⟩, rfl⟩)
        hε hV hside with ⟨x', -, hx'⟩ | ⟨s, hs⟩
      · exact ⟨x', hx'⟩
      · exact ⟨j s, (hfj s).trans hs⟩
    · exact ⟨x, (if_neg hV).symm⟩
  choose σ hσ using key
  exact ⟨σ, Manifold.HalfSpace.contMDiff_lift hf hi hd ((contMDiff_seamSquash h hε).comp hf) hσ, hσ⟩

/-- **A squashed form on one side is the pull-back by the lift**: of the form `θ` there, when off
the seam it pulls back to `θ` and on the seam has the value of `θ`, extended by the retraction. -/
theorem pullback_seamSquash_eq_pullback_squashLift [IsManifold (𝓡∂ (k + 1)) ∞ M]
    (h : IsSeamCollar (k := k) seam V B p t δ)
    (hf : ContMDiff (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) ∞ f)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) f x))
    (hj : ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞ j) (hfj : ∀ s, f (j s) = seam s)
    (hε : ε ∈ Ioo 0 (δ / 8)) {K : (y : M) → TangentSpace (𝓡∂ (k + 1)) y [⋀^Fin q]→L[ℝ] ℝ}
    {θ : (x : A) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hK : ∀ x ∉ range j, pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) f K x = θ x)
    (hseam : ∀ s, K (seam s) = pullback (𝓡∂ (k + 1)) (𝓡 k) p
      (pullback (𝓡 k) (𝓡∂ (k + 1)) j θ) (seam s))
    {σ : A → A} (hσ : ContMDiff (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) ∞ σ)
    (hfσ : ∀ x, f (σ x) = seamSquash V B p t ε (f x)) :
    pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) f
      (pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (seamSquash V B p t ε) K) =
      pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) σ θ := by
  have hfd := fun x => hf.mdifferentiableAt (x := x) (by simp)
  have hσd := fun x => hσ.mdifferentiableAt (x := x) (by simp)
  have hsd := fun y => (contMDiff_seamSquash h hε).mdifferentiableAt (x := y) (by simp)
  have hcomp : f ∘ σ = seamSquash V B p t ε ∘ f := funext hfσ
  funext x
  by_cases hx : σ x ∈ range j
  swap
  · rw [← pullback_comp_apply (hsd _) (hfd x), ← hcomp, pullback_comp_apply (hfd _) (hσd x)]
    exact pullback_congr_apply (hK _ hx)
  obtain ⟨s, hs⟩ := hx
  have hy : f x ∈ V := by
    by_contra hV
    have h2 := hfσ x
    rw [← hs, hfj, show seamSquash V B p t ε (f x) = f x from if_neg hV] at h2
    exact hV (h2 ▸ h.range_subset (mem_range_self s))
  have hsq : seamSquash V B p t ε (f x) = seam s := by rw [← hfσ, ← hs, hfj]
  obtain ⟨hzV, hpz, -⟩ := h.seamSquash_coordinates hε hy
  have hps : p (f x) = s := by
    rw [← hpz, hsq, ← h.param_zero s]
    exact (h.param_mem (s, 0) ⟨mem_univ _, neg_neg_of_pos h.pos, h.pos⟩).2.1
  have hpd : ∀ w ∈ V, MDifferentiableAt (𝓡∂ (k + 1)) (𝓡 k) p w := fun w hw =>
    (h.contMDiffOn_retraction.contMDiffAt (h.isOpen.mem_nhds hw)).mdifferentiableAt (by simp)
  have hjd := fun s => hj.mdifferentiableAt (x := s) (by simp)
  have hpf : MDifferentiableAt (𝓡∂ (k + 1)) (𝓡 k) (p ∘ f) x := (hpd _ hy).comp x (hfd x)
  set g : A → A := j ∘ p ∘ f with hg
  have hgd : MDifferentiableAt (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) g x := (hjd _).comp x hpf
  have hgx : g x = σ x := by rw [hg, ← hs]; exact congrArg j hps
  have hfg : f ∘ g = (seam ∘ p) ∘ f := funext fun x => hfj _
  have hseamd : MDifferentiableAt (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (seam ∘ p) (f x) := by
    rw [show seam ∘ p = (f ∘ j) ∘ p from funext fun y => (hfj _).symm]
    exact ((hfd _).comp _ (hjd _)).comp _ (hpd _ hy)
  -- the lift has the derivative of the retraction onto the seam
  have hder : (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) g x :
      EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1))) =
      mfderiv (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) σ x := by
    have e1 := mfderiv_comp x (hfd (σ x)) (hσd x)
    have e2 := mfderiv_comp x (hfd (g x)) hgd
    rw [hcomp, mfderiv_comp x (hsd _) (hfd x), mfderiv_seamSquash_of_mem_seam h hε hy hsq] at e1
    rw [hfg, mfderiv_comp x hseamd (hfd x)] at e2
    refine ContinuousLinearMap.ext fun v => hd (σ x) ?_
    have e3 := DFunLike.congr_fun (e2.symm.trans e1) v
    refine Eq.trans ?_ e3
    exact congrArg (fun z => (show EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (k + 1)) from mfderiv (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) f z)
        (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) g x v)) hgx.symm
  have hKz : pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (seamSquash V B p t ε) K (f x) =
      pullback (𝓡∂ (k + 1)) (𝓡 k) p (pullback (𝓡 k) (𝓡∂ (k + 1)) j θ) (f x) := by
    rw [pullback_congr_apply (f := seamSquash V B p t ε) (hsq.symm ▸ hseam s),
      ← pullback_comp_apply (hpd _ hzV) (hsd _)]
    exact pullback_congr_of_eventuallyEq (eventually_of_mem (h.isOpen.mem_nhds hy)
      fun w hw => (h.seamSquash_coordinates hε hw).2.1) _
  rw [pullback_congr_apply hKz, ← pullback_comp_apply (hpd _ hy) (hfd x),
    ← pullback_comp_apply (hjd _) hpf]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply, pullback_apply]
  exact congrArg₂ (fun (z : A) (w : Fin q → EuclideanSpace ℝ (Fin (k + 1))) =>
    (show EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin q]→L[ℝ] ℝ from θ z) w) hgx
      (funext fun i => DFunLike.congr_fun hder (v i))

end StatementNotions.BVBFV

end
