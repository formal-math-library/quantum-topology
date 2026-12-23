import Canon.Other.Proofs.Lemmas.Manifold.FlowSpeed
import Canon.Other.Proofs.Lemmas.Manifold.Regular.Pair
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic

/-!
# The band and the sutures of a piece

A flow along which the height stays and the suture function rises at unit speed makes the band the
product of the sutures and an interval; the sutures are finitely many circles.

## Main results

* `Canon.Sutured.Piece.exists_bandFlow`, `Canon.Sutured.Piece.exists_band`
* `Canon.Sutured.Piece.nonempty_homeomorph_circle_of_mem_sutures`
* `Canon.Sutured.Piece.finite_sutures_components`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] (P : Piece N)

/-- A smooth flow that keeps the height and raises the suture function at unit speed, as long as
it stays in an open set about the band. -/
theorem exists_bandFlow :
    ∃ (Φ : ℝ → N → N) (V : Set N), (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × N => Φ p.1 p.2) ∧ IsOpen V ∧
      {x | P.height x = 0 ∧ |P.sign x| ≤ 1} ⊆ V ∧
      ∀ x a b, (0 : ℝ) ∈ Icc a b →
        (∀ t ∈ Icc a b, P.height (Φ t x) = P.height x ∧ P.sign (Φ t x) = P.sign x + t → Φ t x ∈ V) →
        ∀ t ∈ Icc a b, P.height (Φ t x) = P.height x ∧ P.sign (Φ t x) = P.sign x + t := by
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => (P.height y, P.sign y) :=
    P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign
  have hB : IsCompact {x | P.height x = 0 ∧ |P.sign x| ≤ 1} :=
    P.isCompact_edge.inter_right (isClosed_le P.continuous_sign.abs continuous_const)
  obtain ⟨X, K, V, hX, hK, hX0, hV, hBV, -, hXG⟩ :=
    exists_field_mfderiv_eq isOpen_univ hG.contMDiffOn hB (subset_univ _)
      (fun x hx => P.transverse x hx.1 hx.2) ((0, 1) : ℝ × ℝ)
  obtain ⟨Φ, h0, hadd, hint, -⟩ := exists_flow_of_eq_zero hX hK hX0
  refine ⟨Φ, V, h0, hadd, contMDiff_flow_of_eq_zero hX h0 hint hK hX0, hV, hBV,
    fun x a b hab hmem t ht => ?_⟩
  have h := map_curve_eq_add_smul (hint x) hG.continuous hV
    (fun y hy => ⟨(hG y).mdifferentiableAt (by simp), hXG y hy⟩) (a := a) (b := b) (t₀ := 0) hab
    (fun s hs he => hmem s hs (by simpa [h0] using he)) t ht
  simpa [h0] using h

/-- The band is the product of the sutures and `[-1, 1]`, by the suture function. -/
theorem exists_band :
    ∃ e : ↥P.sutures × ↥(Icc (-1 : ℝ) 1) ≃ₜ ↥{x | P.height x = 0 ∧ |P.sign x| ≤ 1},
      (∀ p, P.sign (e p : N) = p.2) ∧
      ∀ x : ↥P.sutures, (e (x, ⟨0, by norm_num⟩) : N) = x := by
  set B := {x | P.height x = 0 ∧ |P.sign x| ≤ 1}
  obtain ⟨Φ, V, h0, hadd, hsm, -, hBV, hlin⟩ := P.exists_bandFlow
  have hΦ : Continuous fun p : ℝ × N => Φ p.1 p.2 := hsm.continuous
  have key : ∀ x ∈ B, ∀ t ∈ Icc (-1 - P.sign x) (1 - P.sign x),
      P.height (Φ t x) = 0 ∧ P.sign (Φ t x) = P.sign x + t := by
    intro x hx t ht
    obtain ⟨hs₁, hs₂⟩ := abs_le.1 hx.2
    obtain ⟨h1, h2⟩ := hlin x _ _ ⟨by linarith, by linarith⟩ (fun s hs ⟨he₁, he₂⟩ => hBV
      ⟨he₁.trans hx.1, abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩) t ht
    exact ⟨h1.trans hx.1, h2⟩
  have hsB : ∀ x : ↥P.sutures, (x : N) ∈ B := fun x =>
    ⟨x.2.1, by rw [show P.sign x = 0 from x.2.2, abs_zero]; exact zero_le_one⟩
  let f : ↥P.sutures × ↥(Icc (-1 : ℝ) 1) → B := fun p => ⟨Φ p.2 p.1, by
    obtain ⟨h₁, h₂⟩ := key _ (hsB p.1) p.2 (by simp [show P.sign p.1 = 0 from p.1.2.2])
    exact ⟨h₁, by rw [h₂, show P.sign p.1 = 0 from p.1.2.2, zero_add]; exact abs_le.2 p.2.2⟩⟩
  have hf : ∀ p, P.sign (f p : N) = p.2 := fun p => by
    have h := (key _ (hsB p.1) p.2 (by simp [show P.sign p.1 = 0 from p.1.2.2])).2
    simpa [show P.sign p.1 = 0 from p.1.2.2] using h
  let g : B → ↥P.sutures × ↥(Icc (-1 : ℝ) 1) := fun y =>
    (⟨Φ (-P.sign y) y, by
      obtain ⟨h₁, h₂⟩ := key _ y.2 (-P.sign y) ⟨by linarith, by linarith⟩
      exact ⟨h₁, by rw [h₂, add_neg_cancel]⟩⟩, ⟨P.sign y, abs_le.1 y.2.2⟩)
  refine ⟨{
    toFun := f
    invFun := g
    left_inv := fun p => ?_
    right_inv := fun y => ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }, hf, fun x => h0 x.1⟩
  · refine Prod.ext (Subtype.ext ?_) (Subtype.ext (hf p))
    show Φ (-P.sign (f p : N)) (Φ p.2 p.1) = p.1
    rw [hf, ← hadd, neg_add_cancel, h0]
  · refine Subtype.ext ?_
    show Φ (P.sign y) (Φ (-P.sign y) y) = y
    rw [← hadd, add_neg_cancel, h0]
  · exact (hΦ.comp (continuous_subtype_val.comp continuous_snd |>.prodMk
      (continuous_subtype_val.comp continuous_fst))).subtype_mk _
  · have hs : Continuous fun y : B => P.sign y := P.continuous_sign.comp continuous_subtype_val
    exact ((hΦ.comp (hs.neg.prodMk continuous_subtype_val)).subtype_mk _).prodMk (hs.subtype_mk _)

omit [T2Space N] in
/-- The sutures are a one-manifold. -/
theorem hasArcs_sutures : HasArcs ↥P.sutures :=
  hasArcs_pairZeros P.isCompactSide.contMDiff P.contMDiff_sign fun x h₁ h₂ =>
    P.transverse x h₁ (by rw [h₂, abs_zero]; exact zero_le_one)

/-- A component of the sutures is a circle. -/
theorem nonempty_homeomorph_circle_of_mem_sutures {x : N} (hx : x ∈ P.sutures) :
    Nonempty (connectedComponentIn P.sutures x ≃ₜ Circle) := by
  have := isCompact_iff_compactSpace.1 P.isCompact_sutures
  obtain ⟨e⟩ := (P.hasArcs_sutures.connectedComponent_circle ⟨x, hx⟩).2
  rw [connectedComponentIn_eq_image hx]
  exact ⟨(IsEmbedding.subtypeVal.homeomorphImage _).symm.trans e⟩

omit [T2Space N] in
/-- There are finitely many sutures. -/
theorem finite_sutures_components :
    {C : Set N | ∃ x ∈ P.sutures, C = connectedComponentIn P.sutures x}.Finite := by
  have := isCompact_iff_compactSpace.1 P.isCompact_sutures
  have := P.hasArcs_sutures.locallyConnectedSpace
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : ↥P.sutures => connectedComponent x)
    (fun x => isOpen_connectedComponent) fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
  refine (t.finite_toSet.image fun x => connectedComponentIn P.sutures x.1).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ ⟨x, hx⟩))
  have hxy' : x ∈ connectedComponentIn P.sutures y.1 := by
    rw [connectedComponentIn_eq_image y.2]
    exact ⟨⟨x, hx⟩, hxy, rfl⟩
  exact ⟨y, hy, connectedComponentIn_eq hxy'⟩

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
variable {P} in
/-- A component of the filled sutures is one of the sutures. -/
theorem connectedComponentIn_filled {x : N} (hx : x ∈ P.filled) :
    connectedComponentIn P.filled x = connectedComponentIn P.sutures x :=
  (connectedComponentIn_mono x P.filled_subset).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (P.filled_subset hx)) (P.filled_components x hx))

end Canon.Sutured.Piece

end
