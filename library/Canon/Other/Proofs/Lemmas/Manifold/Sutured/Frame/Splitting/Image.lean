import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting.PushedEdge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Comap
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.LocalSide

/-!
# Splittings moved by diffeomorphisms

A diffeomorphism that keeps the side of the piece, is homotopic to the identity there and fixes the
cores carries a splitting to a splitting.

## Main results

* `Canon.Sutured.Piece.CutsOffPart.image`
* `Canon.Sutured.Frame.Splits.image`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {O : Set SphereThree} {P : Piece SphereThree} {ψ ψ' : SphereThree → ℂ}
  (G : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)

private theorem sign_symm
    (hsign : ∀ x, (0 < P.height (G x) ↔ 0 < P.height x) ∧ (P.height (G x) = 0 ↔ P.height x = 0))
    (y : SphereThree) :
    (0 < P.height (G.symm y) ↔ 0 < P.height y) ∧ (P.height (G.symm y) = 0 ↔ P.height y = 0) := by
  have h := hsign (G.symm y)
  rw [G.apply_symm_apply] at h
  exact ⟨h.1.symm, h.2.symm⟩

private theorem side_symm
    (hsign : ∀ x, (0 < P.height (G x) ↔ 0 < P.height x) ∧ (P.height (G x) = 0 ↔ P.height x = 0))
    (y : SphereThree) : G.symm y ∈ P.side ↔ y ∈ P.side := by
  obtain ⟨h1, h2⟩ := sign_symm G hsign y
  show 0 ≤ P.height (G.symm y) ↔ 0 ≤ P.height y
  simp only [le_iff_lt_or_eq, eq_comm (a := (0 : ℝ)), h1, h2]

/-- What a function cuts off goes with the discs under a diffeomorphism that keeps the side. -/
theorem Piece.CutsOffPart.image {g : SphereThree → ℝ} (hg : P.CutsOffPart ψ g)
    (hsign : ∀ x, (0 < P.height (G x) ↔ 0 < P.height x) ∧ (P.height (G x) = 0 ↔ P.height x = 0))
    (hsheet : G '' P.sheet ψ = P.sheet ψ') : P.CutsOffPart ψ' (g ∘ G.symm) := by
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.height := P.isCompactSide.contMDiff
  have hmem : ∀ y, y ∈ P.sheet ψ' ↔ G.symm y ∈ P.sheet ψ := fun y => by
    rw [← hsheet]
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (G.symm_apply_apply x).symm ▸ hx,
      fun h => ⟨_, h, G.apply_symm_apply y⟩⟩
  have hedge : G.symm.toHomeomorph ⁻¹' {x | min (P.height x) (g x) = 0} =
      {x | min (P.height x) ((g ∘ G.symm) x) = 0} :=
    preimage_zeros_min (fun y => G.symm y) (sign_symm G hsign)
  obtain ⟨hconn, hret⟩ := isConnected_discsRetreat_preimage G.symm.toHomeomorph
    (fun y hy => (side_symm G hsign y).2 hy) ⟨hg.isConnected_edge, hg.discsRetreat⟩
  rw [hedge] at hconn hret
  refine ⟨hg.contMDiff.comp G.symm.contMDiff,
    fun y hy => mfderiv_comp_diffeo_ne_zero hg.contMDiff G.symm (hg.regular _ hy),
    fun y h0 hy => ?_, fun y hy h0 => ?_, fun y h1 h2 h => ?_, fun y hy h0 z hz => ?_, hconn, hret⟩
  · have h0' : P.height (G.symm y) = 0 := (sign_symm G hsign y).2.2 h0
    refine Chartwise.surjective_mfderiv_prod_of_side
      (f := P.height ∘ G.symm) (g := P.height) (s := g ∘ G.symm)
      ((hh.comp G.symm.contMDiff).mdifferentiableAt (by simp)) (hh.mdifferentiableAt (by simp))
      ((hg.contMDiff.comp G.symm.contMDiff).mdifferentiableAt (by simp)) h0' h0
      (mfderiv_comp_diffeo_ne_zero hh G.symm (P.isCompactSide.regular _ h0'))
      (P.isCompactSide.regular _ h0)
      (Eventually.of_forall fun z hz => (side_symm G hsign z).1 hz)
      (surjective_mfderiv_comp_diffeo (hh.prodMk_space hg.contMDiff) G.symm
        (hg.transverse_edge _ h0' hy))
  · exact ((hmem y).2 ⟨(side_symm G hsign y).2 hy,
      hg.eq_one _ ((side_symm G hsign y).2 hy) h0⟩).2
  · exact hg.ne_one _ ((sign_symm G hsign y).1.2 h1) h2 ((hmem y).1 ⟨le_of_lt h1, h⟩).2
  · have hys : G.symm y ∈ P.sheet ψ :=
      ⟨(side_symm G hsign y).2 hy, hg.eq_one _ ((side_symm G hsign y).2 hy) h0⟩
    refine hg.eq_zero_component _ hys.1 h0 _ ?_
    have himage := G.symm.toHomeomorph.image_connectedComponentIn ((hmem y).2 hys)
    rw [show G.symm.toHomeomorph '' P.sheet ψ' = P.sheet ψ from Set.ext fun x =>
      ⟨by rintro ⟨w, hw, rfl⟩; exact (hmem w).1 hw,
        fun hx => ⟨G x, (hmem _).2 (by rwa [G.symm_apply_apply]), G.symm_apply_apply x⟩⟩] at himage
    exact himage.subset (mem_image_of_mem _ hz)

/-- A splitting moved by a diffeomorphism that is homotopic to the identity in the side and fixed
on the cores is a splitting. -/
theorem Frame.Splits.image {F : Frame O P} (hψ : F.Splits ψ)
    (hsign : ∀ x, (0 < P.height (G x) ↔ 0 < P.height x) ∧ (P.height (G x) = 0 ↔ P.height x = 0))
    (hfix : ∀ i x, 0 ≤ P.height x → 0 ≤ F.core i x → G x = x)
    (hsheet : G '' P.sheet ψ = P.sheet ψ') {H : ℝ × SphereThree → SphereThree}
    (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ P.side))
    (hHm : MapsTo H (Icc (0 : ℝ) 1 ×ˢ P.side) P.side)
    (hH01 : ∀ x ∈ P.side, H (0, x) = x ∧ H (1, x) = G x) : F.Splits ψ' := by
  have hmem : ∀ y, y ∈ P.sheet ψ' ↔ G.symm y ∈ P.sheet ψ := fun y => by
    rw [← hsheet]
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (G.symm_apply_apply x).symm ▸ hx,
      fun h => ⟨_, h, G.apply_symm_apply y⟩⟩
  have hfix' : ∀ i x, 0 ≤ P.height x → 0 ≤ F.core i x → G.symm x = x := fun i x hx hi => by
    conv_lhs => rw [← hfix i x hx hi]
    exact G.symm_apply_apply x
  refine ⟨fun i x hx hi h => ?_, fun x hx hne => ?_⟩
  · have h' := (hmem x).1 ⟨hx, h⟩
    rw [hfix' i x hx hi] at h'
    exact hψ.1 i x hx hi h'.2
  intro V
  set T : Set SphereThree := {y | 0 < P.height y ∧ ψ y ≠ 1}
  have hT : G.symm ⁻¹' T = {y | 0 < P.height y ∧ ψ' y ≠ 1} := by
    ext y
    refine ⟨fun hy => ⟨(sign_symm G hsign y).1.1 hy.1, fun h => hy.2 ((hmem y).1
      ⟨le_of_lt ((sign_symm G hsign y).1.1 hy.1), h⟩).2⟩, fun hy => ?_⟩
    exact ⟨(sign_symm G hsign y).1.2 hy.1, fun h => hy.2 ((hmem y).2
      ⟨(side_symm G hsign y).2 (le_of_lt hy.1), h⟩).2⟩
  have hxT : G.symm x ∈ T := (show x ∈ G.symm ⁻¹' T from hT.symm ▸ ⟨hx, hne⟩)
  set V₀ := connectedComponentIn T (G.symm x)
  have hV : V = G.symm ⁻¹' V₀ := by
    show connectedComponentIn _ x = _
    rw [← hT, connectedComponentIn_preimage G.symm]
  have hV₀ : V₀ ⊆ T := connectedComponentIn_subset _ _
  rcases hψ.2 (G.symm x) hxT.1 hxT.2 with ⟨hfree, hoff⟩ | ⟨i, hmove, hcore, hother, g, hg, hgV⟩
  · refine .inl ⟨fun k hk hkV hret => ?_, fun i => disjoint_left.2 fun y hy hyi => ?_⟩
    · have hk' := (hk.image G.symm).self
      refine hfree _ hk' (fun y hy => ?_) ?_
      · have h := (hV.le (hkV hy))
        simpa using h
      · intro f hf hfP hfk
        exact (hret.preimage G.toHomeomorph) f hf
          (fun z hz => show G (f z) ∈ P.side from (side_symm G hsign _).1 (by simpa using hfP hz))
          (fun z hz => hfk hz)
    · have h : G.symm y ∈ V₀ := hV.le hy
      rw [hfix' i y (le_of_lt ((sign_symm G hsign y).1.1 (hV₀ h).1)) hyi] at h
      exact (disjoint_left.1 (hoff i)) h hyi
  · refine .inr ⟨i, fun K hKV hK => ?_, fun y hy => hV.ge ?_,
      fun j hji => disjoint_left.2 fun y hy hyj => ?_, g ∘ G.symm, hg.image G hsign hsheet, ?_⟩
    · have hKT : ∀ y ∈ K, G.symm y ∈ V₀ := fun y hy => hV.le (hKV hy)
      obtain ⟨G', H', hG', hH', hH'm, hH'01⟩ := hmove (G.symm '' K)
        (image_subset_iff.2 hKT) (hK.image G.symm.continuous)
      have hback : MapsTo (fun p : ℝ × SphereThree => (1 - p.1, G.symm p.2))
          (Icc (0 : ℝ) 1 ×ˢ P.side) (Icc (0 : ℝ) 1 ×ˢ P.side) := fun p hp =>
        ⟨⟨sub_nonneg.2 hp.1.2, sub_le_self _ hp.1.1⟩, (side_symm G hsign _).2 hp.2⟩
      have hHb : ContinuousOn (fun p : ℝ × SphereThree => (p.1, H (1 - p.1, G.symm p.2)))
          (Icc (0 : ℝ) 1 ×ˢ P.side) :=
        continuousOn_fst.prodMk (hH.comp (((continuous_const.sub continuous_fst).prodMk
          (G.symm.continuous.comp continuous_snd)).continuousOn) hback)
      have hHbm : MapsTo (fun p : ℝ × SphereThree => (p.1, H (1 - p.1, G.symm p.2)))
          (Icc (0 : ℝ) 1 ×ˢ P.side) (Icc (0 : ℝ) 1 ×ˢ P.side) := fun p hp =>
        ⟨hp.1, hHm (hback hp)⟩
      refine ⟨G.symm.trans G', fun p => H' (p.1, H (1 - p.1, G.symm p.2)), ?_,
        hH'.comp hHb hHbm, hH'm.comp hHbm, fun y hy => ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact hG' ⟨G.symm y, mem_image_of_mem _ hy, rfl⟩
      · have hy' := (side_symm G hsign y).2 hy
        simp only [sub_zero, sub_self, (hH01 _ hy').1, (hH01 _ hy').2, G.apply_symm_apply]
        exact ⟨(hH'01 y hy).1, (hH'01 _ hy').2⟩
    · show G.symm y ∈ V₀
      rw [hfix' i y hy.1.le hy.2]
      exact hcore hy
    · have h : G.symm y ∈ V₀ := hV.le hy
      rw [hfix' j y (le_of_lt ((sign_symm G hsign y).1.1 (hV₀ h).1)) hyj] at h
      exact (disjoint_left.1 (hother j hji)) h hyj
    · rw [hV, show V₀ = _ from hgV]
      ext y
      exact and_congr_left fun _ => (sign_symm G hsign y).1

end Canon.Sutured

end
