/-
Paths of functions on a three-manifold that come to rest at both ends.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.PathBound
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIntegral

/-!
# Paths that come to rest

Smooth functions on `ℝ × Y` with bounded derivatives of all orders, whose derivative in the time is
exponentially small at both ends. They are closed under derivatives and smooth operations.

## Main definition

* `SeibergWitten.VortexSurface.IsSteady`: these functions.

## Main results

* `SeibergWitten.VortexSurface.IsSteady.bilin`: products.
* `SeibergWitten.VortexSurface.IsSteady.comp`: smooth functions of them.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {F G H : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {w w' : ℝ → ℝ} {S : Set (ℝ × Y)}
  {f f' : ℝ → Y → F} {g : ℝ → Y → G}

namespace HasPathBound

/-- Bounds by smaller weights. -/
theorem mono_weight {K : ℝ} (h : HasPathBound e w f S) (hw : ∀ t, 0 ≤ w t)
    (hww : ∀ t, w t ≤ K * w' t) : HasPathBound e w' f S := fun l => by
  obtain ⟨C, hC⟩ := h l
  refine ⟨|C| * K, fun p hp => (hC p hp).trans ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (hw _)).trans
    (mul_le_mul_of_nonneg_left (hww _) (abs_nonneg C))

variable [IsManifold (𝓡 3) ∞ Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  [CompactSpace Y] [T2Space Y]

include he in
/-- Smooth functions of functions with bounded derivatives. -/
theorem comp (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : ℝ × Y => f p.1 p.2)
    {Φ : F → G} {O K : Set F} (hO : IsOpen O) (hΦ : ContDiffOn ℝ ∞ Φ O) (hK : IsCompact K)
    (hKO : K ⊆ O) (hfK : ∀ t y, f t y ∈ K) (h : HasPathBound e (fun _ => 1) f S) :
    HasPathBound e (fun _ => 1) (fun t y => Φ (f t y)) S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact fun l => ⟨0, by simp⟩
  obtain ⟨m, ⟨A⟩⟩ := exists_ambient' he hS
  have hΦf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, G) ∞ fun p : ℝ × Y => Φ (f p.1 p.2) :=
    fun p => (hΦ.contDiffAt (hO.mem_nhds (hKO (hfK p.1 p.2)))).contMDiffAt.comp p (hf p)
  refine (A.hasPathBound_iff he hΦf fun _ => zero_le_one).2 fun N => ?_
  exact .comp_of_lt (isOpen_univ.prod A.isOpen_dom) A.over_subset hO hKO hΦ (A.contDiffOn_comp hf)
    (fun q _ => hKO (hfK _ _)) (fun q _ => hfK _ _) (.of_isCompact hO hΦ hK hKO) fun M _ =>
      ((A.hasPathBound_iff he hf fun _ => zero_le_one).1 h (M + 1)).fderiv

end HasPathBound

/-- The derivative in the time commutes with those along the frame. -/
theorem pathDeriv_comm [IsManifold (𝓡 3) ∞ Y]
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : ℝ × Y => f p.1 p.2)
    (k : Fin 4) (t : ℝ) (y : Y) : pathDeriv e (fun t y => pathDeriv e f t y (unit k)) t y (unit 0) =
      pathDeriv e (fun t y => pathDeriv e f t y (unit 0)) t y (unit k) := by
  refine Fin.cases rfl (fun k => ?_) k
  simp only [pathDeriv_unit_zero, pathDeriv_unit_succ]
  exact deriv_frameDeriv hf k t y

/-- Functions with bounded derivatives are those with the weight one. -/
theorem HasBoundedDerivs.hasPathBound (h : HasBoundedDerivs e f) (S : Set (ℝ × Y)) :
    HasPathBound e (fun _ => 1) f S := fun l =>
  (h.exists_norm_le l).imp fun C hC p _ => by simpa using hC p.1 p.2

/-- Smooth functions with the weight one have bounded derivatives. -/
theorem HasPathBound.hasBoundedDerivs
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : ℝ × Y => f p.1 p.2)
    (h : HasPathBound e (fun _ => 1) f univ) : HasBoundedDerivs e f :=
  ⟨hf, fun l => (h l).imp fun C hC t y => by simpa using hC (t, y) trivial⟩

/-- A smooth path of functions with bounded derivatives that comes to rest exponentially at both
ends, with all derivatives. -/
structure IsSteady (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (f : ℝ → Y → F) : Prop extends
    HasBoundedDerivs e f where
  exists_velocity : ∃ δ > 0, HasPathBound e (fun t => Real.exp (-(δ * |t|)))
    (fun t y => pathDeriv e f t y (unit 0)) univ

namespace IsSteady

variable [IsManifold (𝓡 3) ∞ Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  [CompactSpace Y] [T2Space Y]

include he

omit [T2Space Y] in
/-- Smooth functions on the three-manifold. -/
theorem const {c : Y → F} (hc : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ c) : IsSteady e fun _ => c := by
  refine ⟨hasBoundedDerivs_const he hc, 1, one_pos, fun l => ⟨0, fun p _ => ?_⟩⟩
  have h : (fun t y => VortexSurface.pathDeriv e (fun _ => c) t y (unit 0)) = fun _ _ => 0 := by
    funext t y
    simp [pathDeriv_unit_zero]
  rw [h, pathDerivs_zero]
  simp

omit [CompactSpace Y] [T2Space Y] in
/-- Derivatives. -/
theorem pathDeriv (h : IsSteady e f) (k : Fin 4) :
    IsSteady e fun t y => pathDeriv e f t y (unit k) := by
  refine ⟨h.toHasBoundedDerivs.pathDeriv he k, h.exists_velocity.imp fun δ hδ => ⟨hδ.1, ?_⟩⟩
  simp only [pathDeriv_comm h.contMDiff]
  exact hδ.2.pathDeriv k

/-- Products. -/
theorem bilin (h : IsSteady e f) (h' : IsSteady e g) (B : F →L[ℝ] G →L[ℝ] H) :
    IsSteady e fun t y => B (f t y) (g t y) := by
  have h0 := HasPathBound.bilin he h.contMDiff h'.contMDiff B (fun _ => zero_le_one)
    (fun _ => zero_le_one) (h.hasPathBound univ) (h'.hasPathBound univ)
  simp only [mul_one] at h0
  obtain ⟨δ, hδ, h1⟩ := h.exists_velocity
  obtain ⟨δ', hδ', h1'⟩ := h'.exists_velocity
  refine ⟨h0.hasBoundedDerivs (B.isBoundedBilinearMap.contDiff.comp_contMDiff
    (h.contMDiff.prodMk_space h'.contMDiff)), min δ δ', lt_min hδ hδ', ?_⟩
  have h2 (t : ℝ) (y : Y) := VortexSurface.pathDeriv_bilin (e := e) (t := t) (y := y) B
    (h.contMDiff.mdifferentiableAt (by simp)) (h'.contMDiff.mdifferentiableAt (by simp)) (unit 0)
  simp only [h2]
  have h3 := contMDiff_pathDeriv he h.contMDiff (unit 0)
  have h4 := contMDiff_pathDeriv he h'.contMDiff (unit 0)
  refine .add he (B.isBoundedBilinearMap.contDiff.comp_contMDiff (h3.prodMk_space h'.contMDiff))
    (B.isBoundedBilinearMap.contDiff.comp_contMDiff (h.contMDiff.prodMk_space h4))
    (fun _ => (Real.exp_pos _).le)
    ((HasPathBound.bilin he h3 h'.contMDiff B (fun _ => (Real.exp_pos _).le) (fun _ => zero_le_one)
      h1 (h'.hasPathBound univ)).mono_weight (K := 1)
        (fun _ => by positivity) fun t => ?_)
    ((HasPathBound.bilin he h.contMDiff h4 B (fun _ => zero_le_one) (fun _ => (Real.exp_pos _).le)
      (h.hasPathBound univ) h1').mono_weight (K := 1)
        (fun _ => by positivity) fun t => ?_) <;>
  · simp only [one_mul, mul_one]
    gcongr
    simp

/-- Sums. -/
theorem add (h : IsSteady e f) (h' : IsSteady e f') : IsSteady e fun t y => f t y + f' t y := by
  obtain ⟨δ, hδ, h1⟩ := h.exists_velocity
  obtain ⟨δ', hδ', h1'⟩ := h'.exists_velocity
  refine ⟨HasPathBound.hasBoundedDerivs (h.contMDiff.add h'.contMDiff) (.add he h.contMDiff
    h'.contMDiff (fun _ => zero_le_one) (h.hasPathBound univ) (h'.hasPathBound univ)), min δ δ',
    lt_min hδ hδ', ?_⟩
  have h2 (t : ℝ) (y : Y) := VortexSurface.pathDeriv_add (e := e) (t := t) (y := y)
    (h.contMDiff.mdifferentiableAt (by simp)) (h'.contMDiff.mdifferentiableAt (by simp)) (unit 0)
  simp only [h2]
  refine .add he (contMDiff_pathDeriv he h.contMDiff _) (contMDiff_pathDeriv he h'.contMDiff _)
    (fun _ => (Real.exp_pos _).le)
    (h1.mono_weight (K := 1) (fun _ => (Real.exp_pos _).le) fun t => ?_)
    (h1'.mono_weight (K := 1) (fun _ => (Real.exp_pos _).le) fun t => ?_) <;>
  · rw [one_mul]
    gcongr
    simp

/-- Linear images. -/
theorem clm (h : IsSteady e f) (L : F →L[ℝ] G) : IsSteady e fun t y => L (f t y) :=
  bilin he (f := fun _ _ => L) (.const he contMDiff_const) h (.id ℝ (F →L[ℝ] G))

/-- Finite sums. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → Y → F} (h : ∀ i, IsSteady e (f i)) :
    IsSteady e fun t y => ∑ i ∈ s, f i t y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const he (e := e) (contMDiff_const (c := (0 : F)))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add he ih

/-- Smooth functions of paths that come to rest. -/
theorem comp (h : IsSteady e f) {Φ : F → G} {O K : Set F} (hO : IsOpen O) (hΦ : ContDiffOn ℝ ∞ Φ O)
    (hK : IsCompact K) (hKO : K ⊆ O) (hfK : ∀ t y, f t y ∈ K) :
    IsSteady e fun t y => Φ (f t y) := by
  have hΦf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, G) ∞ fun p : ℝ × Y => Φ (f p.1 p.2) :=
    fun p => (hΦ.contDiffAt (hO.mem_nhds (hKO (hfK p.1 p.2)))).contMDiffAt.comp p (h.contMDiff p)
  have hΦ' : ContDiffOn ℝ ∞ (fderiv ℝ Φ) O := hΦ.fderiv_of_isOpen hO (by simp)
  have hΦf' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F →L[ℝ] G) ∞
      fun p : ℝ × Y => fderiv ℝ Φ (f p.1 p.2) := fun p =>
    (hΦ'.contDiffAt (hO.mem_nhds (hKO (hfK p.1 p.2)))).contMDiffAt.comp p (h.contMDiff p)
  refine ⟨HasPathBound.hasBoundedDerivs hΦf (.comp he h.contMDiff hO hΦ hK hKO hfK
    (h.hasPathBound univ)), h.exists_velocity.imp fun δ hδ => ⟨hδ.1, ?_⟩⟩
  have h2 (t : ℝ) (y : Y) := VortexSurface.pathDeriv_comp (e := e) (t := t) (y := y)
    (h.contMDiff.mdifferentiableAt (by simp))
    ((hΦ.contDiffAt (hO.mem_nhds (hKO (hfK t y)))).differentiableAt (by simp)) (unit 0)
  simp only [h2]
  have h3 := HasPathBound.bilin he hΦf' (contMDiff_pathDeriv he h.contMDiff (unit 0))
    (.id ℝ (F →L[ℝ] G)) (fun _ => zero_le_one) (fun _ => (Real.exp_pos _).le)
    (.comp he h.contMDiff hO hΦ' hK hKO hfK (h.hasPathBound univ)) hδ.2
  simp only [one_mul] at h3
  exact h3

variable {c : ℝ → Y → ℝ} {L : ℝ → Y → F →L[ℝ] G} {a b : ℝ → Y → ℍ[ℝ]}

/-- Multiples by functions. -/
theorem smul (hc : IsSteady e c) (hf : IsSteady e f) : IsSteady e fun t y => c t y • f t y :=
  bilin he hc hf (.lsmul ℝ ℝ)

/-- Values of linear maps. -/
theorem apply (hL : IsSteady e L) (hf : IsSteady e f) : IsSteady e fun t y => L t y (f t y) :=
  bilin he hL hf (.id ℝ (F →L[ℝ] G))

/-- Inner products of spinors. -/
theorem inner (ha : IsSteady e a) (hb : IsSteady e b) : IsSteady e fun t y => ⟪a t y, b t y⟫ :=
  bilin he ha hb (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := ℍ[ℝ])).toContinuousLinearMap

/-- Products of spinors. -/
theorem mul (ha : IsSteady e a) (hb : IsSteady e b) : IsSteady e fun t y => a t y * b t y :=
  bilin he ha hb (.mul ℝ ℍ[ℝ])

/-- Multiples by numbers. -/
theorem const_mul (r : ℝ) (hc : IsSteady e c) : IsSteady e fun t y => r * c t y :=
  clm he hc (.mul ℝ ℝ r)

/-- Differences. -/
theorem sub (hf : IsSteady e f) (hf' : IsSteady e f') : IsSteady e fun t y => f t y - f' t y := by
  have h := hf.add he (hf'.clm he (-.id ℝ F))
  simpa only [sub_eq_add_neg] using! h

end IsSteady

end SeibergWitten.VortexSurface
