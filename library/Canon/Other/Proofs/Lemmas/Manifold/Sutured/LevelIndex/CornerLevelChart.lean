import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerCut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerMove
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.WallChart

/-!
# The cornered cut at a level, in coordinates

About a point in which a level meets the sheets of a cornered cut there are coordinates in which
the level is `a = 0`, the two parts are the two sides of `u = 0` and, at the edge of the piece,
the piece is `0 ≤ v`. Below the small height they come from the walls, as the collar keeps the
level, and above it from the transversality of the level and the rounded cut.

Original definition: the cut with corners in the level argument for the genus bound in zero surgery.

## Main results

* `Canon.exists_pairCoordinates`
* `Canon.Sutured.CutCollar.Bounds.IsThin.exists_levelChart`
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace Canon

/-- The coordinates of space shrink into a neighbourhood of their centre and keep their signs. -/
theorem exists_shrink_coordinates {X : Type*} [TopologicalSpace X] {Ψ : ℝ × ℝ × ℝ → X}
    (hΨ : IsOpenEmbedding Ψ) {U : Set X} (hU : U ∈ 𝓝 (Ψ 0)) :
    ∃ q : ℝ → ℝ, IsOpenEmbedding (fun w : ℝ × ℝ × ℝ => Ψ (q w.1, q w.2.1, q w.2.2)) ∧
      (∀ w : ℝ × ℝ × ℝ, Ψ (q w.1, q w.2.1, q w.2.2) ∈ U) ∧
      ∀ t, (0 ≤ q t ↔ 0 ≤ t) ∧ (q t ≤ 0 ↔ t ≤ 0) ∧ (q t = 0 ↔ t = 0) := by
  obtain ⟨η, hη, hball⟩ :=
    Metric.mem_nhds_iff.1 (hΨ.continuous.continuousAt.preimage_mem_nhds hU)
  let q : ℝ → ℝ := fun t => η * (orderIsoIooNegOneOne ℝ t : ℝ)
  have hq : IsOpenEmbedding q := (Homeomorph.mulLeft₀ η hη.ne').isOpenEmbedding.comp
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
      (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding)
  have hmono : StrictMono q := fun a b hab =>
    mul_lt_mul_of_pos_left ((orderIsoIooNegOneOne ℝ).strictMono hab) hη
  have h0 : q 0 = 0 := by simp [q, orderIsoIooNegOneOne, Set.codRestrict]
  have hqb : ∀ t, ‖q t‖ < η := fun t => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hη]
    exact mul_lt_of_lt_one_right hη (abs_lt.2 (orderIsoIooNegOneOne ℝ t).2)
  refine ⟨q, hΨ.comp (hq.prodMap (hq.prodMap hq)), fun w => hball (mem_ball_zero_iff.2 ?_),
    fun t => ⟨by rw [← h0, hmono.le_iff_le, h0], by rw [← h0, hmono.le_iff_le, h0],
      by rw [← h0, hmono.injective.eq_iff, h0]⟩⟩
  rw [Prod.norm_def, Prod.norm_def]
  exact max_lt (hqb _) (max_lt (hqb _) (hqb _))

/-- Where two functions are independent and the first vanishes there are coordinates in which the
level of the second is `a = 0` and the first has the sign of `u`. -/
theorem exists_pairCoordinates {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {F G : N → ℝ}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G) {x : N}
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, G y)) x)) (hx : F x = 0) :
    ∃ Ψ : ℝ × ℝ × ℝ → N, IsOpenEmbedding Ψ ∧ Ψ 0 = x ∧ ∀ a u v : ℝ,
      (G (Ψ (a, u, v)) = G x ↔ a = 0) ∧ (0 ≤ F (Ψ (a, u, v)) ↔ 0 ≤ u) ∧
      (F (Ψ (a, u, v)) ≤ 0 ↔ u ≤ 0) := by
  obtain ⟨e, hxe, he⟩ := exists_submersionChart (hF.prodMk_space hG) hs (k := 1) (by simp)
  let ι : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
      ).toHomeomorph.symm
  let Φ : ℝ × ℝ × ℝ ≃ₜ (ℝ × ℝ) × EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun w => ((w.2.1, G x + w.1), ι (ι.symm (e x).2 + w.2.2))
      invFun := fun p => (p.1.2 - G x, p.1.1, ι.symm p.2 - ι.symm (e x).2)
      left_inv := fun w => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h0 : Φ 0 = e x := by
    refine Prod.ext ?_ (by simp [Φ])
    rw [he x hxe, hx]
    simp [Φ]
  obtain ⟨q, hq, hqm, hqs⟩ := exists_shrink_coordinates Φ.isOpenEmbedding
    (e.open_target.mem_nhds (h0.symm ▸ e.map_source hxe) : e.target ∈ 𝓝 (Φ 0))
  let T : ℝ × ℝ × ℝ → e.target := fun w => ⟨_, hqm w⟩
  have hT : IsOpenEmbedding T :=
    IsOpenEmbedding.of_comp (f := T) (g := Subtype.val) e.open_target.isOpenEmbedding_subtypeVal hq
  refine ⟨fun w => e.symm (T w).1, e.symm.isOpenEmbedding_restrict.comp hT, ?_, fun a u v => ?_⟩
  · show e.symm (Φ (q 0, q 0, q 0)) = x
    rw [(hqs 0).2.2.2 rfl, show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, h0, e.left_inv hxe]
  · have hm := e.map_target (hqm (a, u, v))
    have hval := he _ hm
    rw [e.right_inv (hqm (a, u, v))] at hval
    obtain ⟨hFu, hGa⟩ := Prod.mk.inj hval
    show (G (e.symm _) = G x ↔ _) ∧ (0 ≤ F (e.symm _) ↔ _) ∧ (F (e.symm _) ≤ 0 ↔ _)
    rw [← hFu, ← hGa]
    exact ⟨by simpa using (hqs a).2.2, (hqs u).1, (hqs u).2.1⟩

namespace Sutured.CutCollar.Bounds.IsThin

open Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {P : Piece N} {φ : N → ℂ} {z : N → ℝ} {r : ℝ} {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ}
  (hB : B.IsThin c ε) (hφ : P.IsSheet φ)
include hB hφ

omit [SigmaCompactSpace N] in
/-- **The cut on the level.** In coordinates in a given neighbourhood of a common point of the
sheets and the level the level is `a = 0`, the parts are the two sides of `u = 0` and at the edge
of the piece this is `v = 0` and the piece `0 ≤ v`. -/
theorem exists_levelChart (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) (hC : KeepsLevel C z r)
    (hpos : P.IsLevelPosition φ z r)
    (htr : ∀ y, 0 ≤ P.height y → P.cutHeight φ ε y = 0 → z y = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun p => (P.cutHeight φ ε p, z p)) y))
    {x : N} (hx : x ∈ Sutured.sheet (P.cornerCut φ c ε)) (hxL : z x = r)
    {U : Set N} (hU : U ∈ 𝓝 x) :
    ∃ Ψ : ℝ × ℝ × ℝ → N, IsOpenEmbedding Ψ ∧ Ψ 0 = x ∧ range Ψ ⊆ U ∧ ∀ a u v : ℝ,
      (z (Ψ (a, u, v)) = r ↔ a = 0) ∧ (Ψ (a, u, v) ∈ P.edge ↔ x ∈ P.edge ∧ v = 0) ∧
      ∀ b, Ψ (a, u, v) ∈ (P.cornerCut φ c ε b).side ↔
        (x ∈ P.edge → 0 ≤ v) ∧ bif b then u ≤ 0 else 0 ≤ u := by
  set q := P.cornerCut φ c ε
  suffices ∃ Ψ : ℝ × ℝ × ℝ → N, IsOpenEmbedding Ψ ∧ Ψ 0 = x ∧ ∀ a u v : ℝ,
      (z (Ψ (a, u, v)) = r ↔ a = 0) ∧ (Ψ (a, u, v) ∈ P.edge ↔ x ∈ P.edge ∧ v = 0) ∧
      ∀ b, Ψ (a, u, v) ∈ (q b).side ↔ (x ∈ P.edge → 0 ≤ v) ∧ bif b then u ≤ 0 else 0 ≤ u by
    obtain ⟨Ψ, hΨ, h0, hp⟩ := this
    obtain ⟨k, hk, hkU, hks⟩ := exists_shrink_coordinates hΨ (h0.symm ▸ hU : U ∈ 𝓝 (Ψ 0))
    refine ⟨_, hk, ?_, range_subset_iff.2 hkU, fun a u v => ?_⟩
    · show Ψ (k 0, k 0, k 0) = x
      rw [(hks 0).2.2.2 rfl]
      exact h0
    obtain ⟨h1, h2, h3⟩ := hp (k a) (k u) (k v)
    refine ⟨h1.trans (hks a).2.2, h2.trans (and_congr_right fun _ => (hks v).2.2), fun b => ?_⟩
    refine (h3 b).trans (and_congr (imp_congr_right fun _ => (hks v).1) ?_)
    cases b
    exacts [(hks u).1, (hks u).2.1]
  have hd := C.depth_pos
  rcases lt_or_ge (P.height x) (2 * c) with hlow | hhigh
  · -- in the collar over the window, which keeps the level
    obtain ⟨l, s, t, ht, hst, rfl⟩ := hB.exists_eq_wall hφ hx hlow
    have hne : s.1 ≠ 0 := fun h => by
      rw [h, abs_zero] at hst
      exact (hB.wallAt_pos_le t).1.ne hst
    obtain ⟨δ, hδ, hsd⟩ : ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ s.1 = δ * C.wallAt c ε t := by
      rcases hne.lt_or_gt with h | h
      · exact ⟨-1, Or.inr rfl, by rw [← hst, abs_of_neg h]; ring⟩
      · exact ⟨1, Or.inl rfl, by rw [← hst, abs_of_pos h]; ring⟩
    have hlevel : ∀ (l : P.rim φ) (s t : Ioo (-1 : ℝ) 1),
        z (C.collar (C.window (l, s), t)) = r ↔ z l.1 = r := fun l s t =>
      (hC.collar _ t).trans (hC.window l s)
    obtain ⟨ρ, hρ, hρ0, hρF⟩ := hφ.exists_rimArc l (finite_rim_level hφ hz hpos)
    rw [C.height_collar] at hlow
    obtain ⟨Ψ, hΨ, hΨ0, hΨp⟩ := hB.exists_wallChart hφ hρ hδ (s₀ := s) (t₀ := t) ht hlow hsd
    refine ⟨Ψ, hΨ, by rw [hΨ0, hρ0], fun a u v => ?_⟩
    obtain ⟨s', t', he, -, -, hpos', hz', hside⟩ := hΨp a u v
    have hedge : ∀ t : Ioo (-1 : ℝ) 1, ∀ p, C.collar (p, t) ∈ P.edge ↔ t.1 = 0 := fun t p => by
      show P.height _ = 0 ↔ _
      rw [C.height_collar, mul_eq_zero, or_iff_right hd.ne']
    rw [he, hedge, hedge, hlevel]
    refine ⟨⟨fun h => hρF a ⟨(ρ a).2, h⟩, fun h => ?_⟩, ?_, fun b => ?_⟩
    · rw [h, hρ0, ← hlevel l s t]
      exact hxL
    · rcases ht.eq_or_lt with h0 | h0
      · exact (hz' h0.symm).2.trans (and_iff_right h0.symm).symm
      · exact iff_of_false (hpos' h0).ne' fun h => h0.ne' h.1
    · have hnn : C.collar (C.window (ρ a, s'), t') ∈ (q b).side → 0 ≤ t'.1 := fun h => by
        have := h.1
        rw [show (C.collar (C.window (ρ a, s'), t') ∈ P.side) = (0 ≤ P.height _) from rfl,
          C.height_collar] at this
        exact nonneg_of_mul_nonneg_right this hd
      refine ⟨fun h => ⟨fun h0 => (hz' h0).1.1 (hnn h), (hside (hnn h) b).1 h⟩, fun h => ?_⟩
      refine (hside ?_ b).2 h.2
      rcases ht.eq_or_lt with h0 | h0
      exacts [(hz' h0.symm).1.2 (h.1 h0.symm), (hpos' h0).le]
  · -- above, where the rounded cut crosses the level
    have hc := hB.height_pos
    have hcut : P.cutHeight φ ε x = 0 := sub_eq_zero.2 (by
      have h := hx
      rw [show Sutured.sheet q = _ from cornerCut_inter_side] at h
      have h' : cutGauge φ x * max (P.height x) c = ε := h.2
      rwa [max_eq_left (by linarith)] at h')
    have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (P.cutHeight φ ε) :=
      P.contMDiff_cutHeight hφ.contMDiff ε
    obtain ⟨Ψ, hΨ, hΨ0, hΨp⟩ :=
      exists_pairCoordinates hF hz (htr x (by linarith) hcut hxL) hcut
    obtain ⟨k, hk, hkU, hks⟩ := exists_shrink_coordinates hΨ
      ((isOpen_lt continuous_const P.continuous_height).mem_nhds
        (show c < P.height (Ψ 0) by rw [hΨ0]; linarith))
    refine ⟨_, hk, ?_, fun a u v => ?_⟩
    · show Ψ (k 0, k 0, k 0) = x
      rw [(hks 0).2.2.2 rfl]
      exact hΨ0
    obtain ⟨h1, h2, h3⟩ := hΨp (k a) (k u) (k v)
    have hh : c < P.height (Ψ (k a, k u, k v)) := hkU (a, u, v)
    have hxe : x ∉ P.edge := fun h => by
      rw [show P.height x = 0 from h] at hhigh
      linarith
    rw [hxL] at h1
    refine ⟨h1.trans (hks a).2.2,
      iff_of_false (fun h => (hc.trans hh).ne' h) fun h => hxe h.1, fun b => ?_⟩
    rw [and_iff_right fun h => absurd h hxe]
    cases b
    · rw [mem_cornerCut_side_false, and_iff_right (hc.trans hh).le, max_eq_left hh.le,
        ← sub_nonneg]
      exact h2.trans (hks u).1
    · rw [mem_cornerCut_side_true, and_iff_right (hc.trans hh).le, max_eq_left hh.le,
        ← sub_nonpos]
      exact h3.trans (hks u).2.1

end Sutured.CutCollar.Bounds.IsThin

end Canon

end
