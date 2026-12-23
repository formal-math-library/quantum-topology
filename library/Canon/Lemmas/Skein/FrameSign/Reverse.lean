/-
The frames of a band run backwards and turned over.
-/
import Canon.Lemmas.Skein.FrameSign.Band

/-!
# The frames of a reversed band

A band `Λ : ℝ × ℝ → M` can be run backwards and turned over: the reversed band is
`q ↦ Λ (L - q.1, -q.2)`, which sweeps out the same subset of `M` over the strip
`[0, L] × [-1, 1]`.  Both derivatives of the reversed band are the opposites of those of `Λ`, so
that its frame for a parallelization is the frame of `Λ` turned by a half turn in the plane of
its first two vectors (`Skein.FrameSign.bandFrame_reverse`).  It follows that the sign of the
curve of frames of the reversed band is the sign of the curve of frames of `Λ`, times the signs
of the two half turns of the frames of `Λ` at its two ends
(`Skein.FrameSign.seg_bandFrame_reverse`).
-/

open scoped Manifold ContDiff
open Matrix Set FundamentalGroup

noncomputable section

namespace Skein

namespace FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {τ : TangentBundle J M → Fin 3 → ℝ} {Λ : ℝ × ℝ → M}

/-- A parallelization carries the opposite of a tangent vector to the opposite vector. -/
theorem IsParallelization.map_neg (hτ : IsParallelization J τ) (x : M) (v : TangentSpace J x) :
    τ ⟨x, -v⟩ = -τ ⟨x, v⟩ := by
  rw [← neg_one_smul ℝ v, hτ.map_smul, neg_one_smul]

omit [IsManifold J ∞ M] in
/-- The derivative of a band run backwards and turned over is the opposite of the derivative of
the band. -/
theorem mfderiv_reverse {L : ℝ} {q : ℝ × ℝ}
    (hΛ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J Λ (L - q.1, -q.2)) (w : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun q : ℝ × ℝ => Λ (L - q.1, -q.2)) q w =
      -mfderiv 𝓘(ℝ, ℝ × ℝ) J Λ (L - q.1, -q.2) w := by
  let r : ℝ × ℝ → ℝ × ℝ := fun q => (L - q.1, -q.2)
  have hr : r = fun q => ((L, 0) : ℝ × ℝ) - q := by
    funext q
    ext <;> simp [r]
  have hd : DifferentiableAt ℝ r q := by
    rw [hr]
    exact (differentiableAt_const _).sub differentiableAt_id
  have h1 : fderiv ℝ r q = -ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [hr]
    exact (fderiv_const_sub _).trans (by rw [fderiv_fun_id])
  have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) J (Λ ∘ r) q =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) J Λ (r q)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) r q) :=
    mfderiv_comp q hΛ hd.mdifferentiableAt
  have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) r q w = -w := by
    rw [mfderiv_eq_fderiv, h1]
    rfl
  change mfderiv 𝓘(ℝ, ℝ × ℝ) J (Λ ∘ r) q w = _
  rw [h2]
  exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) J Λ (r q)) h3).trans (map_neg _ _)

/-- The frame of a band run backwards and turned over is the frame of the band, turned by a
half turn in the plane of its first two vectors. -/
theorem bandFrame_reverse (hτ : IsParallelization J τ) {L : ℝ} {q : ℝ × ℝ}
    (hΛ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J Λ (L - q.1, -q.2))
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J Λ (L - q.1, -q.2))) :
    bandFrame J τ (fun q : ℝ × ℝ => Λ (L - q.1, -q.2)) q =
      rot (bandFrame J τ Λ (L - q.1, -q.2)) 0 1 (by decide) Real.pi := by
  rw [bandFrame, bandFrame, mfderiv_reverse hΛ, mfderiv_reverse hΛ, hτ.map_neg, hτ.map_neg]
  exact flagFrame_neg_neg (hτ.cross_mfderiv_ne_zero hinj)

/-- The sign of the curve of frames of a band run backwards and turned over: the sign of the
curve of frames of the band, times the signs of the half turns, in the plane of their first two
vectors, of the frames of the band at its two ends. -/
theorem seg_bandFrame_reverse (hτ : IsParallelization J τ) {L : ℝ}
    (hΛ : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ Λ)
    (hinj : ∀ x ∈ uIcc 0 L, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J Λ (x, 0))) :
    seg (fun x => bandFrame J τ (fun q : ℝ × ℝ => Λ (L - q.1, -q.2)) (x, 0)) 0 L =
      seg (fun x => bandFrame J τ Λ (x, 0)) 0 L *
        seg (rot (bandFrame J τ Λ (0, 0)) 0 1 (by decide)) 0 Real.pi *
        seg (rot (bandFrame J τ Λ (L, 0)) 0 1 (by decide)) 0 Real.pi := by
  let G : ℝ → Frame := fun x => bandFrame J τ Λ (x, 0)
  have hG : ContinuousOn G (uIcc 0 L) :=
    (continuousOn_bandFrame hτ hΛ (s := {q | q.1 ∈ uIcc 0 L ∧ q.2 = 0}) fun q hq => by
      have h1 := hinj q.1 hq.1
      rw [← hq.2] at h1
      exact h1).comp (by fun_prop) fun x hx => ⟨hx, rfl⟩
  have hm : MapsTo (fun x : ℝ => L - x) (uIcc 0 L) (uIcc 0 L) := by
    intro x hx
    rw [mem_uIcc] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · exact Or.inr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h1 : EqOn (fun x => bandFrame J τ (fun q : ℝ × ℝ => Λ (L - q.1, -q.2)) (x, 0))
      (fun x => rot (G (L - x)) 0 1 (by decide) Real.pi) (uIcc 0 L) := by
    intro x hx
    have h2 : ((L - x, -0) : ℝ × ℝ) = (L - x, 0) := by rw [neg_zero]
    have h3 := bandFrame_reverse (τ := τ) (Λ := Λ) (L := L) (q := (x, 0)) hτ
      (by rw [h2]; exact hΛ.mdifferentiableAt (by simp))
      (by rw [h2]; exact hinj _ (hm hx))
    rw [h2] at h3
    exact h3
  have h4 : seg (fun x => G (L - x)) 0 L = seg G 0 L := by
    have h5 := segValue_comp (φ := spin) (η := spider) (F := G) (θ := fun x : ℝ => L - x)
      (a := 0) (b := L) ordConnected_uIcc hG (by fun_prop) hm
    rw [sub_zero, sub_self] at h5
    exact h5.trans (seg_symm G 0 L)
  have h6 := seg_rot_right (F := fun x => G (L - x)) (a := 0) (b := L)
    (hG.comp (by fun_prop) hm) 0 1 (by decide) Real.pi
  rw [h4, sub_zero, sub_self] at h6
  rw [seg, segValue_congr h1, ← seg, h6, mul_right_comm]

end FrameSign

end Skein
