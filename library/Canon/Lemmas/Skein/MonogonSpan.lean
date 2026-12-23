/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonCounitExists
import Canon.Lemmas.Skein.BigonCoproductTheorem
import Canon.Lemmas.Skein.BigonGaugeShear
import Canon.Lemmas.Skein.BigonSpanTop
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.HalfPlaneSqueeze
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.Transfer
import Canon.Lemmas.Skein.MullerRestrict

/-!
# The stated skein algebra of the monogon

A stated tangle of the bigon all of whose ends lie on the left edge is a multiple of the empty
tangle, by the counit property.  As the half-plane passes through the bigon next to the left
edge, the stated skein algebra of the half-plane, a disc with one boundary puncture, is spanned
by `1`, and the counit shows that it is free on it.

## Main statements

* `Skein.Bigon.exists_smul_one_eq_mk_of_left`: tangles with ends on the left edge only.
* `Skein.StatedSkein.existsUnique_smul_one_eq_halfPlane`: the stated skein algebra of the
  half-plane is free on `1`.
-/

open scoped Manifold ContDiff Topology TensorProduct
open Set

noncomputable section

namespace Skein

/-- **Ends on the left edge only.**  The class of a stated tangle of the bigon without ends on
the right edge is a multiple of `1`. -/
theorem Bigon.exists_smul_one_eq_mk_of_left (R : Type*) [CommRing R] (r : Rˣ)
    (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
    (hleft : ∀ l, ∀ p ∈ T.1.2 l, (p.1.1 : ℝ) = 0) :
    ∃ c : R, c • (1 : StatedSkein orientation R r) = StatedSkein.mk orientation R r T := by
  classical
  obtain ⟨T₁, δ, nL, nR, n', m', c', a', σ', hiso, h', hT₁, hcol⟩ := exists_isCollaredParam T
  have hmkeq := StatedSkein.mk_eq_of_isotopic (o := orientation) (R := R) (r := r) hiso
  obtain ⟨n, m, c, a, σ, hsm, hpar, h0, h1⟩ := hiso
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmid : ∀ e : Fin m × Bool, ((a 1 e.1 (endParam e.2, 0)).1.1 : ℝ) = 0 := by
    intro e
    have hmem : a 0 e.1 (endParam e.2, 0) ∈ T.1.2 (σ e.1 e.2) := by
      rw [h0]
      exact mem_bandEnds_iff.2 ⟨e, rfl, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hc := IsTangleParam.connectedComponentIn_end_eq hsm hpar e ho
    rw [connectedComponentIn_boundary_strip ((hpar 0 hz).end_mem e),
      connectedComponentIn_boundary_strip ((hpar 1 ho).end_mem e), hleft _ _ hmem] at hc
    have hm : (a 1 e.1 (endParam e.2, 0)).1 ∈
        {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = ((a 1 e.1 (endParam e.2, 0)).1.1 : ℝ)} := rfl
    rw [← hc] at hm
    exact hm
  have hnR : nR = 0 := by
    by_contra hnR
    let x : Icc (0 : ℝ) 1 × ℝ := (⟨1, ho⟩, 0)
    have hx : (x, (0 : ℝ)) ∈ bandSystemSet c' a' :=
      (hcol.right (x, 0) (by show 1 - δ ≤ (1 : ℝ); linarith [hcol.pos])).2
        ⟨0, Nat.pos_of_ne_zero hnR, by simp [x], by simp⟩
    rw [show bandSystemSet c' a' = bandSystemSet (c 1) (a 1) from
      (congrArg Prod.fst hT₁).symm.trans (congrArg Prod.fst h1)] at hx
    obtain ⟨j, t, ht, s, hs, he⟩ := (hpar 1 ho).exists_end_of_mem_boundary hx
      (TangleStack.mem_boundary_prod_real_iff.2 ((mem_boundary_strip_iff x).2 (Or.inr rfl)))
    have hfst : (a 1 j (t, s)).1 = (a 1 j (t, 0)).1 := ((hpar 1 ho).2.1 j t ht s hs).2
    have h00 : ((a 1 j (t, 0)).1.1 : ℝ) = 0 := by
      rcases ht with rfl | rfl
      · exact hmid (j, false)
      · exact hmid (j, true)
    rw [← hfst, he] at h00
    exact one_ne_zero h00
  subst hnR
  obtain ⟨ε, hε⟩ := exists_counit R r
  obtain ⟨Δ, hΔ⟩ := exists_isCoproduct R r
  choose Tl hTl using hcol.exists_isStdRelabel_left h' hT₁
  choose Tr hTr using hcol.exists_isStdRelabel_right h' hT₁
  have hself : Tl (fun k : Fin nL => leftState T₁ k) = T₁ :=
    (hTl _).unique (hcol.isStdRelabel_left_self (congrArg Prod.fst hT₁))
  have key := (hcol.coproduct_eq_sum_left h' hT₁ R r Δ hΔ Tl hTl).symm.trans
    (hcol.coproduct_eq_sum_right h' hT₁ R r Δ hΔ Tr hTr)
  obtain ⟨Λ, hΛ⟩ := exists_contractLeft ε
  have hc := congrArg Λ key
  simp only [map_sum, hΛ, hε] at hc
  rw [Finset.sum_eq_single (fun k : Fin nL => leftState T₁ k)
    (fun ν _ hν => by rw [if_neg (Ne.symm hν), zero_smul])
    (fun hn => absurd (Finset.mem_univ _) hn), if_pos rfl, one_smul, hself,
    Fintype.sum_unique] at hc
  unfold arcs at hc
  rw [arcs_zero] at hc
  exact ⟨_, by rw [StatedSkein.one_def, hmkeq, hc]⟩

namespace StatedSkein

open HalfPlaneSqueeze CornerStrip

/-- **The stated skein algebra of the half-plane is free on `1`.** -/
theorem existsUnique_smul_one_eq_halfPlane (R : Type*) [CommRing R] (r : Rˣ)
    (x : StatedSkein halfPlaneOrientation R r) :
    ∃! c : R, c • (1 : StatedSkein halfPlaneOrientation R r) = x := by
  classical
  obtain ⟨F, hF⟩ := exists_linearMap_mapEmbedding R r isMarkedEmbedding_toBigon
  obtain ⟨ε, hε⟩ := Bigon.exists_counit R r
  obtain ⟨G, hG⟩ := Bigon.exists_linearMap_shear R r isMarkedEmbedding_bigonCorner
  have hε1 : ε (1 : StatedSkein Bigon.orientation R r) = 1 := by
    have h1 := hε 0 Fin.elim0 Fin.elim0
    rwa [Bigon.arcs, Bigon.arcs_zero, if_pos rfl] at h1
  have hF1 : F 1 = 1 := by
    rw [one_def, hF, StatedTangle.mapEmbedding_empty]
    rfl
  have hg : Bigon.IsLeftGauge (fun _ => (0 : ℝ)) 0 :=
    ⟨contMDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩
  have e0 : shearMap bigonCorner (fun _ : Icc (0 : ℝ) 1 × ℝ => (0 : ℝ)) =
      Prod.map bigonCorner id := funext fun p => Prod.ext rfl (add_zero _)
  have hmk : ∀ T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ℤˣ,
      ∃ c : R, c • (1 : StatedSkein halfPlaneOrientation R r) =
        mk halfPlaneOrientation R r T := by
    intro T
    set A := T.mapEmbedding isMarkedEmbedding_toBigon
    have hA : ∀ l, ∀ p ∈ A.1.2 l, (p.1.1 : ℝ) = 0 := by
      intro l p hp
      obtain ⟨n, m, c, a, σ, hc, hB, he⟩ := A.2
      have hpb : p.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
        rw [he] at hp
        obtain ⟨e, -, s, hs, rfl⟩ := mem_bandEnds_iff.1 hp
        exact (hc.2.1 e.1 (endParam e.2) (by cases e.2 <;> simp [endParam]) s hs).1
      rw [StatedTangle.mapEmbedding_snd] at hp
      obtain ⟨q, -, rfl⟩ := hp
      exact ((mem_boundary_strip_iff _).1 hpb).resolve_right (toBigon_fst_lt_one q.1).ne
    obtain ⟨c, hc⟩ := Bigon.exists_smul_one_eq_mk_of_left R r A hA
    have habove : Bigon.IsLeftAbove A.1.1 0 := by
      intro p _ q hq _ hq1
      rw [StatedTangle.mapEmbedding_fst] at hq
      obtain ⟨z, -, rfl⟩ := hq
      exact absurd hq1 (toBigon_fst_lt_one z.1).ne
    have hGA : G (mk Bigon.orientation R r A) = mk halfPlaneOrientation R r T := by
      rw [hG A _ _ hg habove]
      refine (mk_eq_of_isotopic (isotopicB_image ?_ fun l => ?_)).symm
      · rw [StatedTangle.shear_fst, e0, StatedTangle.mapEmbedding_fst, image_image]
        rfl
      · rw [StatedTangle.shear_snd, e0, StatedTangle.mapEmbedding_snd, image_image]
        rfl
    have hempty : Bigon.IsLeftAbove
        (StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ).1.1 0 :=
      fun p hp => absurd hp (notMem_empty p)
    have hG1 : G 1 = 1 := by
      rw [one_def, hG _ _ _ hg hempty, one_def]
      refine congrArg _ (Subtype.ext (Prod.ext ?_ (funext fun l => ?_)))
      · exact image_empty _
      · exact image_empty _
    exact ⟨c, by rw [← hGA, ← hc, map_smul, hG1]⟩
  have hex : ∃ c : R, c • (1 : StatedSkein halfPlaneOrientation R r) = x := by
    have hspan : Submodule.span R {(1 : StatedSkein halfPlaneOrientation R r)} = ⊤ := by
      rw [eq_top_iff, ← span_range_mk, Submodule.span_le]
      rintro _ ⟨T, rfl⟩
      exact Submodule.mem_span_singleton.2 (hmk T)
    exact Submodule.mem_span_singleton.1 (hspan.ge trivial)
  obtain ⟨c, hc⟩ := hex
  refine ⟨c, hc, fun d hd => ?_⟩
  simpa [map_smul, hF1, hε1] using congrArg (fun y => ε (F y)) (hd.trans hc.symm)

end StatedSkein

end Skein
