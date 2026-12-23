/-
Bordisms whose height has no critical points.
-/
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.FurtherNotions.SingularManifold.SubmanifoldCharts
import Canon.Lemmas.Published5.CutHeight
import Canon.Lemmas.Published5.HeightFunction
import Canon.Lemmas.Published5.IsolatedFraming
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Bordisms whose height has no critical points

If a bordism is covered by the intervals of some direction, at which it is cut, then its height has
no critical points, and it is a framed function on the bordism.

## Main results

* `Published5.exists_isSmoothEmbedding_fibre`: a bordism is near each of its points an embedded copy
  of `ℝ^m`.
* `Published5.exists_framedFunctionOn_height`: the height as a framed function.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published5

open HigherBord HigherTangle

/-- A submanifold of dimension `m` is near each of its points an embedded copy of `ℝ^m`. -/
theorem exists_isSmoothEmbedding {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} {M : Set E} (hM : IsSubmanifold m M) {x : E} (hx : x ∈ M) :
    ∃ φ : EuclideanSpace ℝ (Fin m) → E, IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, E) ∞ φ ∧ φ 0 = x ∧
      ∃ O, IsOpen O ∧ range φ = M ∩ O := by
  obtain ⟨A, s, O, T, hO, hT, hxO, hs, h1, h2⟩ := exists_flatChart hM hx
  obtain ⟨hxT, hsx⟩ := h1 x ⟨hx, hxO⟩
  obtain ⟨δ, hδ, hδT⟩ := Metric.isOpen_iff.1 hT _ hxT
  let B := OpenPartialHomeomorph.univBall (A x) δ
  have hB : ContDiff ℝ ∞ B := OpenPartialHomeomorph.contDiff_univBall
  have hBmem : ∀ z, B z ∈ Metric.ball (A x) δ := fun z =>
    OpenPartialHomeomorph.univBall_target (A x) hδ ▸
      B.map_source ((OpenPartialHomeomorph.univBall_source (A x) δ).symm ▸ mem_univ z)
  have hφ : ContDiff ℝ ∞ (s ∘ B) := hs.comp_contDiff hB fun z => hδT (hBmem z)
  have hA : A ∘ s ∘ B = B := funext fun z => (h2 _ (hδT (hBmem z))).2
  refine ⟨s ∘ B, ⟨isImmersion_of_injective_mfderiv (by simp) hφ.contMDiff fun z => ?_,
    .of_comp hφ.continuous A.continuous ?_⟩, ?_, O ∩ A ⁻¹' Metric.ball (A x) δ,
    hO.inter (Metric.isOpen_ball.preimage A.continuous), ?_⟩
  · rw [mfderiv_eq_fderiv]
    have h3 : HasFDerivAt (B.symm ∘ A ∘ s ∘ B)
        ((fderiv ℝ B.symm (B z)).comp (A.comp (fderiv ℝ (s ∘ B) z))) z := by
      refine HasFDerivAt.comp z (?_ : HasFDerivAt B.symm _ ((A ∘ s ∘ B) z))
        (A.hasFDerivAt.comp z (hφ.differentiable (by simp) z).hasFDerivAt)
      rw [hA]
      exact ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := ⊤)).contDiffAt
        (Metric.isOpen_ball.mem_nhds (hBmem z))).differentiableAt (by simp) |>.hasFDerivAt
    have h4 : B.symm ∘ A ∘ s ∘ B = id := by
      rw [hA]
      exact funext fun z =>
        B.left_inv ((OpenPartialHomeomorph.univBall_source (A x) δ).symm ▸ mem_univ z)
    rw [h4] at h3
    have h5 := h3.unique (hasFDerivAt_id z)
    exact Function.LeftInverse.injective (g := fun v => fderiv ℝ B.symm (B z) (A v))
      fun v => DFunLike.congr_fun h5 v
  · rw [hA]
    exact (B.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)).isEmbedding
  · exact (congrArg s (OpenPartialHomeomorph.univBall_apply_zero _ _)).trans hsx
  · ext y
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨h3, h4⟩ := h2 _ (hδT (hBmem z))
      exact ⟨h3.1, h3.2, (mem_preimage.trans (h4.symm ▸ Iff.rfl)).2 (hBmem z)⟩
    · rintro ⟨hy, hyO, hyB⟩
      refine ⟨B.symm (A y), ?_⟩
      have h3 : B (B.symm (A y)) = A y :=
        B.right_inv ((OpenPartialHomeomorph.univBall_target (A x) hδ).symm ▸ hyB)
      exact (congrArg s h3).trans (h1 y ⟨hy, hyO⟩).2

variable {r m d l : ℕ} {k : Fin (d + 1) → ℕ}

/-- A bordism is near each of its points an embedded copy of `ℝ^m`. -/
theorem exists_isSmoothEmbedding_fibre (σ : PBordSimplex r m (d + 1) k l) (s : ExtSimplex l)
    (b : fibre σ.M s) : ∃ φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1)),
      IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))) ∞ φ ∧ φ 0 = b ∧
        ∃ O, IsOpen O ∧ range φ = fibre σ.M s ∩ O := by
  refine exists_isSmoothEmbedding (fun v hv => ?_) b.2
  obtain ⟨τ, -, hτ⟩ := σ.exists_fibre s
  have h : {y : (Fin r → ℝ) × (Fin (d + 1) → ℝ) | (y.1, y.2, ExtSimplex.vertex 0) ∈ τ.M} =
      euclid r (d + 1) ⁻¹' fibre σ.M s := by
    rw [hτ]
    rfl
  have h1 := τ.isSubmanifold_base
  rw [h] at h1
  obtain ⟨c, F, hc, hF, hF', U, hU, hvU, hMU⟩ := h1 ((euclid r (d + 1)).symm v) (by
    rwa [mem_preimage, ContinuousLinearEquiv.apply_symm_apply])
  refine ⟨c, F ∘ (euclid r (d + 1)).symm, hc.trans (euclid r (d + 1)).toLinearEquiv.finrank_eq,
    hF.comp (euclid r (d + 1)).symm.contDiff, ?_, _,
    hU.preimage (euclid r (d + 1)).symm.continuous, hvU, ?_⟩
  · rw [ContinuousLinearEquiv.comp_right_fderiv]
    exact hF'.comp (euclid r (d + 1)).symm.surjective
  · ext u
    have h2 := Set.ext_iff.1 hMU ((euclid r (d + 1)).symm u)
    rwa [mem_inter_iff, mem_preimage, ContinuousLinearEquiv.apply_symm_apply] at h2

/-- If every point of a bordism lies over an interval of some direction, then the height is a framed
function without critical points. -/
theorem exists_framedFunctionOn_height (σ : PBordSimplex r m (d + 1) k l) (s : ExtSimplex l)
    (h : ∀ b ∈ fibre σ.M s, ∃ (i : Fin (d + 1)) (j : Fin (k i + 1)),
      b (Sum.inr i) ∈ Icc ((σ.I i).a j s) ((σ.I i).b j s)) :
    ∃ F : FramedFunctionOn m (fibre σ.M s), (∀ b, F.toFun b = height b.1) ∧
      F.IsOfClass {G | ∀ x, IsRegularPoint (𝓡 m) 𝓘(ℝ) G.toFun x} := by
  have key : ∀ b : fibre σ.M s, ∃ (φ : EuclideanSpace ℝ (Fin m) → _)
      (G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m))),
      IsFramedCoordinateSystem (fun b : fibre σ.M s => height b.1) b 0 φ G ∧
        ∀ x, IsRegularPoint (𝓡 m) 𝓘(ℝ) G.toFun x := by
    intro b
    obtain ⟨φ, hφ, h0, O, hO, hr⟩ := exists_isSmoothEmbedding_fibre σ s b
    have hS : ∀ x, φ x ∈ fibre σ.M s ∩ O := fun x => hr ▸ mem_range_self x
    have hev : ∀ x, ∀ᶠ u in 𝓝 (φ x), u ∈ fibre σ.M s ↔ u ∈ range φ := fun x => by
      filter_upwards [hO.mem_nhds (hS x).2] with u hu
      rw [hr]
      exact ⟨fun h => ⟨h, hu⟩, And.left⟩
    let L : EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1)) →L[ℝ] ℝ :=
      EuclideanSpace.proj (Sum.inr (Fin.last d))
    let f : C^∞⟮𝓡 m, EuclideanSpace ℝ (Fin m); 𝓘(ℝ), ℝ⟯ :=
      ⟨L ∘ φ, (L.contDiff.comp hφ.contMDiff.contDiff).contMDiff⟩
    have hf : ∀ x, IsRegularPoint (𝓡 m) 𝓘(ℝ) f x := fun x => by
      obtain ⟨i, j, hb⟩ := h _ (hS x).1
      obtain ⟨w, hw, hw1⟩ := exists_mem_verticalPlane σ i j (x := (_, _, s)) (hS x).1 hb
      obtain ⟨u, rfl⟩ := exists_fderiv_eq_of_mem_verticalPlane σ hφ (hev x) hw
      rw [isRegularPoint_iff_fderiv_ne_zero (f.contMDiff.contDiff.differentiable (by simp) _)]
      intro h'
      have h3 : fderiv ℝ f x = L.comp (fderiv ℝ φ x) :=
        (L.hasFDerivAt.comp x (hφ.contMDiff.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
      have h4 : L (fderiv ℝ φ x u) = 0 := DFunLike.congr_fun (h3.symm.trans h') u
      exact one_ne_zero ((hw1 _ (Fin.le_last i)).symm.trans h4)
    let G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m)) :=
      { toFun := f
        isGeneralizedMorse := fun x => Or.inl (hf x)
        frame := fun x hx => (hx (hf x)).elim
        hessian_frame := fun x hx => (hx (hf x)).elim }
    refine ⟨φ, G, ⟨hφ, h0, h0 ▸ hev 0, fun x _ => rfl, funext fun i => ?_⟩, hf⟩
    exact ((congrArg _ (G.framingVector_eq_zero fun h' => (h' (hf 0)).elim)).trans
      (map_zero _)).symm
  refine ⟨⟨fun b => height b.1, 0, fun b => ?_⟩, fun _ => rfl, fun b => ?_⟩
  · obtain ⟨φ, G, h1, -⟩ := key b
    exact ⟨φ, G, h1⟩
  · obtain ⟨φ, G, h1, h2⟩ := key b
    exact ⟨φ, G, h2, h1⟩

end Published5
