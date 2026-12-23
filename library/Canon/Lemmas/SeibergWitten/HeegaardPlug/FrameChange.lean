/-
Exact fields with the same one-form in different frames.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowingBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStripLengths

/-!
# Exact fields in other frames

The frame of an exact field can be changed along a path of frames. The one-form stays the same, and
so does the direction of the field.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.HasMildZeros.exists_isGrowing`: a growing path on which
  nothing grows.
* `SeibergWitten.HeegaardPlug.IsGrowing.exists_frame_eq_smul`: the frames of fields that are joined
  to the same field.
-/

open Filter Manifold Matrix Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Exact fields with the same one-form**: if the frame of the field `F` is joined to `e`, a path
on which nothing grows leads from `F` to a field with the frame `e`. -/
theorem ExactField.HasMildZeros.exists_isGrowing {F : ExactField o} (hF : F.HasMildZeros)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (he : JoinedFrames {x | F.field x = 0} F.frame e) :
    ∃ G : ℝ → ExactField o, IsGrowing G 0 ∧ G 0 = F ∧ (∀ s, (G s).form = F.form) ∧
      (G 1).frame = e := by
  obtain ⟨A, hA, hA1, hA0, hAe, hAZ⟩ := he
  have hAs (s : ℝ) (i j : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => A (s, x) i j :=
    (hA i j).comp (contMDiff_const.prodMk contMDiff_id)
  choose G hGe hGα using fun s : ℝ => exists_exactField
    (F.isPositiveFrame.sum_smul (hAs s) fun x => hA1 (s, x)) F.isSmoothForm
  have hG0 : G 0 = F := eq_of_form_eq (by rw [hGe]; simp [hA0, Matrix.one_apply]) (hGα 0)
  refine ⟨G, ⟨fun i j => ?_, fun i => ?_, hG0.symm ▸ hF, fun x hx => ?_, fun s x hx => ?_,
    continuous_const, fun s x => ?_⟩, hG0, hGα, ?_⟩
  · refine (hA i j).congr fun p => congrFun₂
      (frameMatrix_eq_of_forall_eq_sum_smul (G 0).isFrame fun i => ?_) i j
    rw [hGe, hG0]
  · simp only [hGα, hG0]
    refine ((F.isSmoothForm.contMDiff_apply_vectorField
      (contMDiffOn_univ.1 (F.isFrame.contMDiffOn i))).comp contMDiff_snd).congr fun p => ?_
    exact congrArg (F.form p.2) (funext fun k => by fin_cases k; rfl)
  · rw [hG0] at hx ⊢
    obtain ⟨c, -, h⟩ := hAZ x hx
    refine ⟨c, h.mono fun y hy s => ⟨by rw [hGα], fun i => ?_⟩⟩
    rw [hGe]
    simp [hy, Matrix.one_apply]
  · rw [hG0] at hx
    obtain ⟨k, hk, h⟩ := exists_vector_eq_smul_vector (F := F) (N := G s) (x := x) (by rw [hGα])
    rw [density, hGα, h]
    exact (mul_pos hk (hF.density_pos x hx)).trans_eq
      (form_smul (E := EuclideanSpace ℝ (Fin 3)) _ _ _).symm
  · simp [hGα]
  · rw [hGe]
    exact funext₂ fun i x => (hAe i x).symm

/-- Near their zeros the frames of two fields that are joined to the same field by growing paths are
multiples of each other. -/
theorem IsGrowing.exists_frame_eq_smul {F G : ℝ → ExactField o} {m m' : ℝ → ℝ}
    (hF : IsGrowing F m) (hG : IsGrowing G m') (h : F 1 = G 1) {x : M} (hx : (F 0).field x = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 x, ∀ k, (G 0).frame k y = r • (F 0).frame k y := by
  obtain ⟨μ, -, hμ, h1⟩ := hF.exists_eventually_eq hx
  have hx' : (G 0).field x = 0 := by
    by_contra hx'
    have h2 : (G 1).field x = 0 := by rw [← h, (h1.self_of_nhds 1).2.2, hx, smul_zero]
    refine (hG.density_pos 1 x hx').ne' ?_
    rw [ExactField.density, h2, ← (G 1).coord_symm_apply, map_zero]
    exact ((G 1).form x).map_zero
  obtain ⟨μ', -, hμ', h2⟩ := hG.exists_eventually_eq hx'
  refine ⟨(μ' 1)⁻¹ * μ 1, mul_pos (inv_pos.2 (hμ' 1)) (hμ 1), ?_⟩
  filter_upwards [h1, h2] with y h3 h4 k
  rw [mul_smul, ← (h3 1).2.1, h, (h4 1).2.1, inv_smul_smul₀ (hμ' 1).ne']

end SeibergWitten.HeegaardPlug
