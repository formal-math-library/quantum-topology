/-
Bounds for the radial vector field on the normal discs of a holomorphic curve.
-/
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CylinderFrame
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscField

/-!
# The divergence of the radial vector field

The differential of the retraction and of the coordinate of the normal discs is bounded together
with its derivatives. So the divergence of the radial vector field is two up to a multiple of the
distance to the curve.

## Main results

* `SeibergWitten.VortexSurface.exists_abs_discDivergence_le`: the divergence.
-/

open AngularForm Manifold Module MonopoleFloer FurtherProofs.InstantonKnot Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {ι : Type*} {f : ι → (x : M) → TangentSpace I x}
  {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- A function is bounded on `S` together with its derivative along the field `f i`. -/
def IsBoundedOn (f : ι → (x : M) → TangentSpace I x) (i : ι) (S : Set M) (g : M → W) : Prop :=
  (∀ p ∈ S, MDifferentiableAt I 𝓘(ℝ, W) g p) ∧
    ∃ C, ∀ p ∈ S, ‖g p‖ ≤ C ∧ ‖frameDeriv f i g p‖ ≤ C

theorem IsBoundedOn.prodMk {i : ι} {S : Set M} {g : M → W} {h : M → W'} (hg : IsBoundedOn f i S g)
    (hh : IsBoundedOn f i S h) : IsBoundedOn f i S fun p => (g p, h p) := by
  obtain ⟨hg, C, hC⟩ := hg
  obtain ⟨hh, D, hD⟩ := hh
  refine ⟨fun p hp => (hg p hp).prodMk_space (hh p hp), max C D, fun p hp => ⟨?_, ?_⟩⟩
  · exact (max_le_max (hC p hp).1 (hD p hp).1)
  · have h1 : HasMFDerivAt I 𝓘(ℝ, W × W') (fun y => (g y, h y)) p
        ((mfderiv I 𝓘(ℝ, W) g p).prod (mfderiv I 𝓘(ℝ, W') h p)) :=
      ⟨(hg p hp).hasMFDerivAt.1.prodMk (hh p hp).hasMFDerivAt.1,
        (hg p hp).hasMFDerivAt.2.prodMk (hh p hp).hasMFDerivAt.2⟩
    unfold frameDeriv
    rw [h1.mfderiv]
    exact max_le_max (hC p hp).2 (hD p hp).2

theorem IsBoundedOn.comp [FiniteDimensional ℝ W] {i : ι} {S : Set M} {g : M → W}
    (hg : IsBoundedOn f i S g) {Φ : W → W'} (hΦ : ContDiff ℝ 1 Φ) :
    IsBoundedOn f i S fun p => Φ (g p) := by
  obtain ⟨hg, C, hC⟩ := hg
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : W) C).exists_bound_of_continuousOn
    hΦ.continuous.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : W) C).exists_bound_of_continuousOn
    (hΦ.continuous_fderiv one_ne_zero).continuousOn
  have hd (p : M) (hp : p ∈ S) : HasMFDerivAt I 𝓘(ℝ, W') (fun p => Φ (g p)) p
      ((fderiv ℝ Φ (g p)).comp (mfderiv I 𝓘(ℝ, W) g p)) :=
    (hΦ.differentiable one_ne_zero (g p)).hasFDerivAt.hasMFDerivAt.comp p (hg p hp).hasMFDerivAt
  refine ⟨fun p hp => (hd p hp).mdifferentiableAt, max A (|B| * |C|), fun p hp => ?_⟩
  have h1 : g p ∈ Metric.closedBall (0 : W) C := mem_closedBall_zero_iff.2 (hC p hp).1
  refine ⟨(hA _ h1).trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
  unfold frameDeriv
  rw [(hd p hp).mfderiv]
  exact ((fderiv ℝ Φ (g p)).le_opNorm _).trans (mul_le_mul ((hB _ h1).trans (le_abs_self B))
    ((hC p hp).2.trans (le_abs_self C)) (norm_nonneg _) (abs_nonneg B))

end General

section Solution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {ι : Type*} {f : ι → (x : M) → TangentSpace I x}
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The derivative of the solution of the equations for the components, where the second component
is a section of a bundle with the projection `α`. -/
theorem norm_frameDeriv_sub_leftInv_toLp_le {A : M → V →L[ℝ] WithLp 2 (W × W)} {α : M → W →L[ℝ] W}
    {X : M → V} {s : M → W} {p : M}
    (hA : MDifferentiableAt I 𝓘(ℝ, V →L[ℝ] WithLp 2 (W × W)) A p)
    (hα : MDifferentiableAt I 𝓘(ℝ, W →L[ℝ] W) α p) (hs : MDifferentiableAt I 𝓘(ℝ, W) s p)
    (hX : MDifferentiableAt I 𝓘(ℝ, V) X p) (h : ∀ᶠ q in 𝓝 p, A q (X q) = WithLp.toLp 2 (0, s q))
    (h' : ∀ q, α q (s q) = s q) {C : ℝ} (hC : 0 ≤ C) (hA0 : ∀ x, ‖x‖ ≤ C * ‖A p x‖)
    (hXC : ‖X p‖ ≤ C * ‖s p‖) (i : ι) :
    ‖frameDeriv f i X p - leftInv (A p) (WithLp.toLp 2 (0, α p (frameDeriv f i s p)))‖ ≤
      C * (‖frameDeriv f i A p‖ * C + ‖frameDeriv f i α p‖) * ‖s p‖ := by
  let J : W →L[ℝ] WithLp 2 (W × W) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ W W).symm ∘L ContinuousLinearMap.inr ℝ W W
  have hJ (w : W) : J w = WithLp.toLp 2 (0, w) := rfl
  have h1 := norm_frameDeriv_sub_leftInv_le (f := f) (s := fun q => J (s q)) hA hX h hC hA0 i
  rw [frameDeriv_clm_apply f i J hs] at h1
  have h2 : frameDeriv f i s p = frameDeriv f i α p (s p) + α p (frameDeriv f i s p) := by
    have h3 := frameDeriv_fun_bilin f i (ContinuousLinearMap.id ℝ (W →L[ℝ] W)) hα hs
    refine Eq.trans ?_ h3
    exact congrArg (fun g : M → W => frameDeriv f i g p) (funext fun q => (h' q).symm)
  have h4 : J (frameDeriv f i s p) =
      J (frameDeriv f i α p (s p)) + J (α p (frameDeriv f i s p)) := by
    rw [← map_add, ← h2]
  have h5 : ‖leftInv (A p) (J (frameDeriv f i α p (s p)))‖ ≤
      C * (‖frameDeriv f i α p‖ * ‖s p‖) := by
    refine (norm_leftInv_le hC hA0 _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [hJ, WithLp.norm_toLp_snd]
    exact ContinuousLinearMap.le_opNorm _ _
  rw [h4, map_add] at h1
  rw [← hJ]
  have h6 : frameDeriv f i X p - leftInv (A p) (J (α p (frameDeriv f i s p))) =
      (frameDeriv f i X p - (leftInv (A p) (J (frameDeriv f i α p (s p))) +
        leftInv (A p) (J (α p (frameDeriv f i s p))))) +
          leftInv (A p) (J (frameDeriv f i α p (s p))) := by abel
  rw [h6]
  have h7 : ‖frameDeriv f i A p‖ * ‖X p‖ ≤ ‖frameDeriv f i A p‖ * (C * ‖s p‖) :=
    mul_le_mul_of_nonneg_left hXC (norm_nonneg (frameDeriv f i A p))
  refine (norm_add_le _ _).trans ((add_le_add (h1.trans (mul_le_mul_of_nonneg_left h7 hC))
    h5).trans_eq ?_)
  ring

end Solution

theorem contDiff_alphaMap {n : WithTop ℕ∞} :
    ContDiff ℝ n fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) => alphaMap q.1 q.2 := by
  refine contDiff_clm_apply_iff.2 fun w => ?_
  exact (contDiff_const.sub (((imQCLM.contDiff.comp contDiff_fst).mul contDiff_const).mul
    (imQCLM.contDiff.comp contDiff_snd))).const_smul (1 / 2 : ℝ)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d : ℝ}
  {σ : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Functions with bounded derivatives. -/
theorem isBoundedOn_of_pathDerivs {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → Y → W} {S : Set (ℝ × Y)}
    (hf : ∀ p ∈ S, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun p : ℝ × Y => f p.1 p.2) p)
    {k : Fin 4} (h0 : ∃ C, ∀ p ∈ S, ‖f p.1 p.2‖ ≤ C)
    (h1 : ∃ C, ∀ p ∈ S, ‖pathDeriv e f p.1 p.2 (unit k)‖ ≤ C) :
    IsBoundedOn (cylinderFrame e) k S fun p : ℝ × Y => f p.1 p.2 := by
  obtain ⟨C, hC⟩ := h0
  obtain ⟨D, hD⟩ := h1
  refine ⟨hf, max C D, fun p hp => ⟨(hC p hp).trans (le_max_left _ _), ?_⟩⟩
  rw [← pathDeriv_unit_eq_frameDeriv (hf p hp)]
  exact (hD p hp).trans (le_max_right _ _)

/-- Smooth functions on a closed slice. -/
theorem isBoundedOn_comp_snd [CompactSpace Y] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    {n : Y → W} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ n) (S : Set (ℝ × Y)) (k : Fin 4) :
    IsBoundedOn (cylinderFrame e) k S fun p : ℝ × Y => n p.2 := by
  have h0 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => n p.2 :=
    hn.comp contMDiff_snd
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hn.continuous.continuousOn (s := univ))
  have h1 : Continuous fun y : Y => pathDeriv e (fun _ => n) 0 y (unit k) := by
    have h2 := contMDiff_frameDeriv (i := k)
      (contMDiff_totalSpace_of_isLocalFrameOn (isLocalFrameOn_product he) k) h0
    refine (h2.continuous.comp
      (by fun_prop : Continuous fun y : Y => ((0 : ℝ), y))).congr fun y => ?_
    exact (pathDeriv_unit_eq_frameDeriv (f := fun _ => n)
      (h0.mdifferentiable (by simp) (0, y)) k).symm
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn (h1.continuousOn (s := univ))
  refine ⟨fun p _ => h0.mdifferentiable (by simp) p, max C D, fun p _ =>
    ⟨(hC p.2 (mem_univ _)).trans (le_max_left _ _), ?_⟩⟩
  rw [← pathDeriv_unit_eq_frameDeriv (f := fun _ => n) (h0.mdifferentiable (by simp) p)]
  refine le_trans (le_of_eq ?_) ((hD p.2 (mem_univ _)).trans (le_max_right _ _))
  simp [pathDeriv]

/-- The differential of the retraction and of the coordinate is bounded on the tube. -/
theorem isBoundedOn_discMap [CompactSpace Y]
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hσl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e σ l t y‖ ≤ C)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
    (hd : IsRetraction e σ d foot R) (k : Fin 4) :
    IsBoundedOn (cylinderFrame e) k {p : ℝ × Y | ‖σ p.1 p.2‖ < d}
      (fun p : ℝ × Y => alphaMap (v p.1 p.2) (direction he u p.2)) ∧
    IsBoundedOn (cylinderFrame e) k {p : ℝ × Y | ‖σ p.1 p.2‖ < d} (discMap he u v σ R) := by
  set S := {p : ℝ × Y | ‖σ p.1 p.2‖ < d}
  have h1 : IsBoundedOn (cylinderFrame e) k S fun p : ℝ × Y => R p.1 p.2 :=
    isBoundedOn_of_pathDerivs (fun p hp => (hd.contMDiffAt he hσ.continuous hp).mdifferentiableAt
      (by simp)) ((hd.exists_le []).imp fun C hC p hp => hC p.1 p.2 hp)
        ((hd.exists_le [k]).imp fun C hC p hp => hC p.1 p.2 hp)
  have h2 : IsBoundedOn (cylinderFrame e) k S fun p : ℝ × Y => v p.1 p.2 :=
    isBoundedOn_of_pathDerivs (fun p _ => hv.mdifferentiable (by simp) p)
      ((hvl []).imp fun C hC p _ => hC p.1 p.2) ((hvl [k]).imp fun C hC p _ => hC p.1 p.2)
  have h3 : IsBoundedOn (cylinderFrame e) k S fun p : ℝ × Y => direction he u p.2 :=
    isBoundedOn_comp_snd he hn S k
  have h4 (j : Fin 4) : IsBoundedOn (cylinderFrame e) k S
      fun p : ℝ × Y => pathDeriv e σ p.1 p.2 (unit j) :=
    isBoundedOn_of_pathDerivs (f := fun t y => pathDeriv e σ t y (unit j))
      (fun p _ => (contMDiff_pathDeriv_unit (he := he) hσ j).mdifferentiable (by simp) p)
      ((hσl [j]).imp fun C hC p _ => hC p.1 p.2) ((hσl [k, j]).imp fun C hC p _ => hC p.1 p.2)
  refine ⟨(h2.prodMk h3).comp contDiff_alphaMap, ?_⟩
  let Φ : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) × ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (ℍ[ℝ] × ℍ[ℝ]) × (ℍ[ℝ] × ℍ[ℝ]) →
      ℍ[ℝ] →L[ℝ] SpinorPair := fun q =>
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm ∘L q.1.prod (alphaMap q.2.1.1 q.2.1.2 ∘L
      ((innerSL ℝ (unit 0)).smulRight q.2.2.1.1 + (innerSL ℝ (unit 1)).smulRight q.2.2.1.2 +
        (innerSL ℝ (unit 2)).smulRight q.2.2.2.1 + (innerSL ℝ (unit 3)).smulRight q.2.2.2.2))
  have hΦ : ContDiff ℝ 1 Φ := by
    refine contDiff_clm_apply_iff.2 fun h => ?_
    refine (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp
      ((contDiff_fst.clm_apply contDiff_const).prodMk
        ((contDiff_alphaMap.comp (contDiff_fst.comp contDiff_snd)).clm_apply ?_))
    have h5 : ContDiff ℝ 1 fun q : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) × ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ×
        (ℍ[ℝ] × ℍ[ℝ]) × (ℍ[ℝ] × ℍ[ℝ]) => q.2.2 := contDiff_snd.comp contDiff_snd
    have h7 (j : Fin 4) : ContDiff ℝ 1 fun _ : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) × ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ×
        (ℍ[ℝ] × ℍ[ℝ]) × (ℍ[ℝ] × ℍ[ℝ]) => ⟪unit j, h⟫ := contDiff_const
    exact ((((h7 0).smul (contDiff_fst.comp (contDiff_fst.comp h5))).add
      ((h7 1).smul (contDiff_snd.comp (contDiff_fst.comp h5)))).add
      ((h7 2).smul (contDiff_fst.comp (contDiff_snd.comp h5)))).add
      ((h7 3).smul (contDiff_snd.comp (contDiff_snd.comp h5)))
  have h6 : discMap he u v σ R = fun p => Φ (R p.1 p.2, (v p.1 p.2, direction he u p.2),
      (pathDeriv e σ p.1 p.2 (unit 0), pathDeriv e σ p.1 p.2 (unit 1)),
      (pathDeriv e σ p.1 p.2 (unit 2), pathDeriv e σ p.1 p.2 (unit 3))) := by
    funext p
    simp only [discMap, derivMap, Fin.sum_univ_four, Φ]
  rw [h6]
  exact (h1.prodMk ((h2.prodMk h3).prodMk (((h4 0).prodMk (h4 1)).prodMk
    ((h4 2).prodMk (h4 3))))).comp hΦ

/-- The divergence of the radial vector field. -/
def discDivergence (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ)
    (σ : ℝ → Y → ℍ[ℝ]) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (p : ℝ × Y) : ℝ :=
  ∑ k, (⟪unit k, frameDeriv (cylinderFrame e) k (discField he u v σ R) p⟫ +
    frameDivergence (isLocalFrameOn_product he) k p * ⟪unit k, discField he u v σ R p⟫)

/-- The divergences of the frame are bounded. -/
theorem exists_abs_frameDivergence_le [T2Space Y] [CompactSpace Y] : ∃ C, ∀ (k : Fin 4) (p : ℝ × Y),
    |frameDivergence (isLocalFrameOn_product he) k p| ≤ C := by
  have h1 (i : Fin 3) : ∃ C, ∀ y : Y, |frameDivergence he i y| ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((continuous_frameDivergence he i).continuousOn (s := univ))
    exact ⟨C, fun y => hC y (mem_univ y)⟩
  choose C hC using h1
  refine ⟨∑ i, |C i|, fun k p => ?_⟩
  rw [show frameDivergence (isLocalFrameOn_product he) k p =
    Fin.cases (motive := fun _ => ℝ) 0 (fun i => frameDivergence he i p.2) k from
      FurtherProofs.PropertyP.frameDivergence_cylinderFrame he k p]
  refine Fin.cases ?_ (fun i => ?_) k
  · simpa using Finset.sum_nonneg fun i _ => abs_nonneg (C i)
  · exact ((hC i p.2).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))

section Bound

variable [T2Space Y] [CompactSpace Y]
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hσl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e σ l t y‖ ≤ C)
  (hσm : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hd : IsRetraction e σ d foot R)
  (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
    ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
include hσ hσl hσm hn hn1 hv hvl hv1 hd hc

/-- **The divergence of the radial field** is two up to a multiple of the distance. -/
theorem exists_abs_discDivergence_le : ∃ C, 0 ≤ C ∧ ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d →
    foot p ∈ regularSet e σ → |discDivergence he u v σ R p - 2| ≤ C * ‖σ p.1 p.2‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_discMap hc
  obtain ⟨D, hD⟩ := exists_abs_frameDivergence_le (he := he)
  have hb := isBoundedOn_discMap (he := he) hσ hσl hn hv hvl hd
  choose B hB using fun k => (hb k).1.2
  choose A hA using fun k => (hb k).2.2
  have hU : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := isOpen_lt hσ.continuous.norm continuous_const
  have hr := isOpen_regularSet (he := he) hσ
  refine ⟨∑ k : Fin 4, (C * (|A k| * C + |B k|) + |D| * C),
    Finset.sum_nonneg fun k _ => by positivity, fun p hp hf => ?_⟩
  have hX := contMDiffAt_discField hσ hn hv hd hp (hC p hp)
  have hXC := norm_discField_le (hC p hp) hC0
  have h1 : ∀ᶠ q in 𝓝 p, discMap he u v σ R q (discField he u v σ R q) =
      WithLp.toLp 2 (0, σ q.1 q.2) := by
    filter_upwards [hU.mem_nhds hp, (hd.contMDiffOn.continuousOn.continuousAt
      (hU.mem_nhds hp)).eventually_mem (hr.mem_nhds hf)] with q hq hq'
    exact discMap_discField hσ hd hq (hC q hq) hn1 hv1 hσm hq'
  have h2 (k : Fin 4) : |⟪unit k, frameDeriv (cylinderFrame e) k (discField he u v σ R) p⟫ -
      ⟪unit k, leftInv (discMap he u v σ R p) (WithLp.toLp 2 (0, (discMap he u v σ R p
        (unit k)).snd))⟫| ≤ C * (|A k| * C + |B k|) * ‖σ p.1 p.2‖ := by
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [← unitBasis_apply k, unitBasis.norm_eq_one, one_mul, unitBasis_apply, discMap_apply,
      pathDeriv_unit_eq_frameDeriv (hσ.mdifferentiable (by simp) p)]
    refine (norm_frameDeriv_sub_leftInv_toLp_le ((hb k).2.1 p hp) ((hb k).1.1 p hp)
      (hσ.mdifferentiable (by simp) p) (hX.mdifferentiableAt (by simp)) h1 (fun q => ?_) hC0
      (hC p hp) hXC k).trans ?_
    · exact (isProj_alphaMap (hv1 q.1 q.2) (hn1 q.2)).map_id _ (hσm q.1 q.2)
    · have h4 := ((hA k p hp).2.trans (le_abs_self _))
      have h5 := ((hB k p hp).2.trans (le_abs_self _))
      gcongr
  have h3 : ∑ k, ⟪unit k, leftInv (discMap he u v σ R p) (WithLp.toLp 2 (0, (discMap he u v σ R p
      (unit k)).snd))⟫ = 2 := by
    have h4 := sum_inner_leftInv (injective_discMap (hC p hp)) (K := LinearMap.ker
      (derivMap e σ (foot p) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])) (L := lineSpace (v p.1 p.2) (direction he u p.2))
      (fun x => ?_) (fun x => ?_) (finrank_add_finrank_le (hv1 _ _) (hn1 _) hf) unitBasis
    · rw [finrank_lineSpace (hv1 _ _) (hn1 _)] at h4
      simpa only [unitBasis_apply, Nat.cast_ofNat] using h4
    · rw [discMap_apply]
      exact derivMap_foot_apply hσ hd hp x
    · rw [discMap_apply]
      exact imQ_mul_alphaPart (hv1 _ _) (hn1 _)
  have h4 (k : Fin 4) : |frameDivergence (isLocalFrameOn_product he) k p *
      ⟪unit k, discField he u v σ R p⟫| ≤ |D| * C * ‖σ p.1 p.2‖ := by
    rw [abs_mul, mul_assoc]
    refine mul_le_mul ((hD k p).trans (le_abs_self D)) ?_ (abs_nonneg _) (abs_nonneg _)
    refine ((abs_real_inner_le_norm _ _).trans ?_).trans hXC
    rw [← unitBasis_apply k, unitBasis.norm_eq_one, one_mul]
  rw [discDivergence, ← h3, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [add_sub_right_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h2 k) (h4 k))

end Bound

end SeibergWitten.VortexSurface
