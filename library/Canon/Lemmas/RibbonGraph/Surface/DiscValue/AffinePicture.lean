/-
Diagrams pictured in an affine box.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.BandFigure
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.CubeSqueeze
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.LinearCube

/-!
# Diagrams pictured in an affine box
-/

open CategoryTheory MonoidalCategory Set Filter TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB.Diagram

/-- Diagrams over the square pictured in a cube deform to diagrams with the same picture in an
affine box. -/
theorem exists_affineBox_picture {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {A B X Y : Boundary C} {n : ℕ} {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (T : Fin n → Diagram A B) (E : Fin n → Diagram X Y)
    (h : SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (T i).toSurface) :
    ∃ (c : (ℝ × ℝ) × ℝ) (s : ℝ) (T' : Fin n → Diagram A B), 0 < s ∧
      (∀ i, (T i).IsDeformableTo (T' i)) ∧
      SurfaceDiagram.IsCubePicture (affineBox c s) (fun i => (E i).figure)
        fun i => (T' i).toSurface := by
  obtain ⟨δ, hδ, hδ8, hm⟩ := exists_common_margin E
  have hcube : ∀ {p : ℝ × ℝ × ℝ}, p.1 ∈ Icc (0 : ℝ) 1 → p.2.1 ∈ Icc (0 : ℝ) 1 →
      p.2.2 ∈ Icc (0 : ℝ) 1 → p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun h1 h2 h3 =>
    ⟨⟨h1.1, h2.1, h3.1⟩, ⟨h1.2, h2.2, h3.2⟩⟩
  have hsub : Icc (2 * δ) (1 - 2 * δ) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hF1 : ∀ i, ∀ z ∈ (E i).figure.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ∧ 2 * δ ≤ z.1.1 := by
    intro i z hz
    obtain ⟨h1, h2, h3⟩ := (hm i).1 z hz
    exact ⟨hcube (hsub h1) (hsub h2) h3, h1.1⟩
  have hF2 : ∀ i, ∀ w ∈ (E i).figure.2, ∀ q,
      w.1 q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ∧ 2 * δ ≤ (w.1 q).1 := by
    rintro i w ⟨c, rfl⟩ q
    obtain ⟨h1, h2, h3⟩ := (hm i).2.2.2 c q q.2
    exact ⟨hcube (hsub (Ioo_subset_Icc_self h1)) (hsub (Ioo_subset_Icc_self h2))
      (hsub (Ioo_subset_Icc_self h3)), h1.1.le⟩
  obtain ⟨ε', c, h', hev⟩ := h.exists_eq_affineBox_near (η := 2 * δ) (by linarith) (by linarith)
    hF1 hF2
  set x₀ : ℝ × ℝ × ℝ := (2 * δ / 2, 1 / 2, 1 / 2) with hx₀
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev.eventuallyEq_nhds
  set t := min r δ / 2 with ht
  have ht0 : 0 < t := half_pos (lt_min hr hδ)
  have htr : t < r := (half_lt_self (lt_min hr hδ)).trans_le (min_le_left _ _)
  have htδ : t < δ := (half_lt_self (lt_min hr hδ)).trans_le (min_le_right _ _)
  have hnear : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      ε' =ᶠ[𝓝 (homothetyMap x₀ (1 - t) x)] affineBox c 1 := by
    intro x hx
    refine hball (lt_of_le_of_lt ?_ htr)
    rw [dist_eq_norm, homothetyMap, add_sub_cancel_left, sub_sub_cancel, norm_smul,
      Real.norm_of_nonneg ht0.le]
    refine mul_le_of_le_one_right ht0.le ?_
    obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := hx
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a1 a2 a3 b1 b2 b3
    simp only [Prod.norm_def, hx₀, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff,
      abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hsq : ∀ i d, ∀ q ∈ unitSquare,
      (E i).plaque d q ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ) := by
    intro i d q hq
    obtain ⟨h1, h2, h3⟩ := (hm i).2.2.2 d q hq
    exact ⟨⟨show _ ≤ _ by linarith [h1.1], show _ ≤ _ by linarith [h2.1],
      show _ ≤ _ by linarith [h3.1]⟩, ⟨show _ ≤ _ by linarith [h1.2],
        show _ ≤ _ by linarith [h2.2], show _ ≤ _ by linarith [h3.2]⟩⟩
  have hmem : ∀ {p : ℝ × ℝ × ℝ}, p ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ) →
      p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun {p} hp =>
    ⟨⟨le_trans hδ.le hp.1.1, le_trans hδ.le hp.1.2.1, le_trans hδ.le hp.1.2.2⟩,
      ⟨le_trans hp.2.1 (show 1 - δ ≤ (1 : ℝ) by linarith),
        le_trans hp.2.2.1 (show 1 - δ ≤ (1 : ℝ) by linarith),
        le_trans hp.2.2.2 (show 1 - δ ≤ (1 : ℝ) by linarith)⟩⟩
  have hx₀mem : x₀ ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only [hx₀] <;> linarith
  have hsf : δ < (1 - t) * x₀.2.2 ∧ δ < (1 - t) * (1 - x₀.2.2) := by
    refine ⟨?_, ?_⟩ <;> simp only [hx₀] <;> nlinarith
  have hL : MapsTo (homothetyMap x₀ (1 - t)) (Icc 0 1) openCube := by
    intro x hx
    obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := hx
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a1 a2 a3 b1 b2 b3
    simp only [homothetyMap, hx₀, sub_sub_cancel, openCube, openSquare, mem_prod, mem_Ioo,
      mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  have hend : ∀ i d, ∀ q ∈ unitSquare, 0 < pairing
      (heightCovector ε' (homothetyMap x₀ (1 - t) ((E i).plaque d q)))
      (fderiv ℝ ((E i).plaque d) q (0, 1)) := by
    intro i d q hq
    have e : (fun y => (ε' y).2) =ᶠ[𝓝 (homothetyMap x₀ (1 - t) ((E i).plaque d q))]
        fun y => (affineBox c 1 y).2 := (hnear _ (hmem (hsq i d q hq))).fun_comp Prod.snd
    rw [pairing_heightCovector, e.fderiv_eq]
    refine lt_of_lt_of_eq ?_ (pairing_heightCovector _ _ _)
    rw [heightCovector_affineBox]
    simpa [pairing] using (E i).plaque_upward d q hq
  obtain ⟨T', hdef, -, hT'⟩ := h'.exists_squeezed T E hδ hδ8 ⟨by linarith, by linarith⟩ hx₀mem
    (fun i => (hm i).1) (fun i => (hm i).2.1) (fun i => (hm i).2.2.1) hsq hsf hL hend
  set c' : (ℝ × ℝ) × ℝ := ((c.1.1 + 2 * 1 * ((1 - t) * (x₀.1 - 1 / 2)),
    c.1.2 + 1 * ((1 - t) * (x₀.2.1 - 1 / 2))), c.2 + 1 * ((1 - t) * (x₀.2.2 - 1 / 2))) with hc'
  have he : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      ε' ∘ homothetyMap x₀ (1 - t) =ᶠ[𝓝 x] affineBox c' t := by
    intro x hx
    have e := (hnear x hx).comp_tendsto
      ((contDiff_homothetyMap x₀ (1 - t)).continuous.tendsto x)
    rwa [affineBox_comp_homothetyMap, show (1 : ℝ) * (1 - (1 - t)) = t by ring] at e
  refine ⟨c', t, T', ht0, hdef, hT'.congr_of_eventuallyEq ?_ he (fun i z hz => (hF1 i z hz).1)
    fun i w hw q => (hF2 i w hw q).1⟩
  refine ⟨(contDiff_affineBox c' t).fst.contMDiff, (contDiff_affineBox c' t).snd,
    (affineBox_injective ht0).injOn, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hT'.cube.2.2.2 x hx
  rw [(he x hx).self_of_nhds] at h1 h2
  simp only [spaceDeriv_congr (he x hx)] at h3
  exact ⟨h1, h2, h3⟩

end RibbonGraphB.Diagram

end
