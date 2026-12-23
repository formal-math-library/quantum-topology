import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.BigonMotion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.FreeBigon

/-!
# Removal of all bigons

A motion that keeps the height carries curve systems to curve systems. Pushing off one free bigon
after another removes all bigons of a system with a second one, fixing a closed set and keeping a
third system.

## Main results

* `Canon.Sutured.Piece.IsCurve.image_motion`, `Canon.Sutured.Piece.Crosses.image_motion`
* `Canon.Sutured.Piece.exists_motion_not_hasBigon`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {P : Piece N} {A B C W F : Set N} {T : LinkMotion (𝓡 3) N} {s : ℝ}

/-- Functions read after the inverse of a motion that keeps the height are as independent of it as
they were. -/
private theorem surjective_mfderiv_invFun (hT : ∀ x, P.height (T.toFun s x) = P.height x)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q : N → V}
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ q) {x : N}
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (P.height y, q y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (P.height y, q (T.invFun s y)))
      (T.toFun s x)) := by
  have hinv : Surjective (mfderiv (𝓡 3) (𝓡 3) (T.invFun s) (T.toFun s x)) :=
    LinearMap.surjective_of_injective
      (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓡 3) (𝓡 3) (T.invFun s) (T.toFun s x)).toLinearMap)
      (T.symm.injective_mfderiv s (T.toFun s x))
  have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (P.height y, q y))
      (T.invFun s (T.toFun s x)) :=
    ((P.isCompactSide.contMDiff.prodMk_space hq) _).mdifferentiableAt (by simp)
  rw [show (fun y => (P.height y, q (T.invFun s y))) =
      (fun y => (P.height y, q y)) ∘ T.invFun s from funext fun y => by
        simp only [comp_apply, ← hT (T.invFun s y), T.right_inv],
    mfderiv_comp (T.toFun s x) hg (((T.contMDiff_invFun_apply s) _).mdifferentiableAt (by simp)),
    T.left_inv]
  exact hs.comp hinv

/-- A local equation of a set is one of its image after the inverse motion. -/
private theorem image_inter_motion (hT : ∀ x, P.height (T.toFun s x) = P.height x) {D U : Set N}
    {q : N → ℝ} (hD : D ∩ U = P.edge ∩ U ∩ q ⁻¹' {0}) :
    T.toFun s '' D ∩ T.invFun s ⁻¹' U =
      P.edge ∩ T.invFun s ⁻¹' U ∩ (q ∘ T.invFun s) ⁻¹' {0} := by
  ext y
  have h := Set.ext_iff.1 hD (T.invFun s y)
  have hE : T.invFun s y ∈ P.edge ↔ y ∈ P.edge := by
    simp only [Piece.edge, mem_ofPred_eq]
    rw [← hT (T.invFun s y), T.right_inv]
  simp only [mem_inter_iff, mem_preimage, comp_apply, hE] at h ⊢
  rwa [image_eq_preimage_of_inverse (T.left_inv s) (T.right_inv s), mem_preimage]

/-- A motion that keeps the height carries a curve system to a curve system. -/
theorem IsCurve.image_motion (hA : P.IsCurve A)
    (hT : ∀ x, P.height (T.toFun s x) = P.height x) : P.IsCurve (T.toFun s '' A) where
  subset_edge := image_subset_iff.2 fun y hy => (hT y).trans (hA.subset_edge hy)
  isClosed := by
    rw [image_eq_preimage_of_inverse (T.left_inv s) (T.right_inv s)]
    exact hA.isClosed.preimage (T.contMDiff_invFun_apply s).continuous
  regular := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨q, U, hU, hxU, hq, hAU, hs⟩ := hA.regular x hx
    exact ⟨q ∘ T.invFun s, T.invFun s ⁻¹' U,
      hU.preimage (T.contMDiff_invFun_apply s).continuous, by rwa [mem_preimage, T.left_inv],
      hq.comp (T.contMDiff_invFun_apply s), image_inter_motion hT hAU,
      surjective_mfderiv_invFun hT hq hs⟩

/-- A motion that keeps the height carries crossing systems to crossing systems. -/
theorem Crosses.image_motion (hAB : P.Crosses A B)
    (hT : ∀ x, P.height (T.toFun s x) = P.height x) :
    P.Crosses (T.toFun s '' A) (T.toFun s '' B) := by
  rintro _ ⟨⟨x, hx, rfl⟩, y, hy, hyx⟩
  obtain rfl : y = x := (LeftInverse.injective (T.left_inv s)) hyx
  obtain ⟨q, p, U, hU, hxU, hq, hp, hAU, hBU, hs⟩ := hAB y ⟨hx, hy⟩
  exact ⟨q ∘ T.invFun s, p ∘ T.invFun s, T.invFun s ⁻¹' U,
    hU.preimage (T.contMDiff_invFun_apply s).continuous, by rwa [mem_preimage, T.left_inv],
    hq.comp (T.contMDiff_invFun_apply s), hp.comp (T.contMDiff_invFun_apply s),
    image_inter_motion hT hAU, image_inter_motion hT hBU,
    surjective_mfderiv_invFun hT (hq.prodMk_space hp) hs⟩

/-- A system that agrees near the crossings with one that crosses `B` crosses it. -/
theorem Crosses.congr_left (hAB : P.Crosses A B) {A' : Set N} (hsub : A' ∩ B ⊆ A ∩ B)
    (heq : ∀ x ∈ A' ∩ B, ∃ O, IsOpen O ∧ x ∈ O ∧ A' ∩ O = A ∩ O) : P.Crosses A' B := fun x hx => by
  obtain ⟨q, p, U, hU, hxU, hq, hp, hAU, hBU, hs⟩ := hAB x (hsub hx)
  obtain ⟨O, hO, hxO, he⟩ := heq x hx
  refine ⟨q, p, U ∩ O, hU.inter hO, ⟨hxU, hxO⟩, hq, hp, ?_, ?_, hs⟩ <;>
  · ext y
    have h1 := Set.ext_iff.1 hAU y
    have h2 := Set.ext_iff.1 hBU y
    have h3 := Set.ext_iff.1 he y
    simp only [mem_inter_iff, mem_preimage] at h1 h2 h3 ⊢
    tauto

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- All bigons of `A` with `B` off the filled sutures are removed by a motion that keeps the height,
fixes a neighbourhood of `F` and every point outside `W`, and keeps `C`. The set `F` is straight
against `B`: connected pieces of it, each inside `B` or off it, join it to the filled sutures. -/
theorem exists_motion_not_hasBigon (hA : P.IsCurve A) (hB : P.IsCurve B) (hC : P.IsCurve C)
    (hFc : IsClosed F) (hFE : F ⊆ P.edge) (hAF : Disjoint A F)
    (hF : ∀ x ∈ F, ∃ K ⊆ F, IsPreconnected K ∧ x ∈ K ∧ (K ∩ P.filled).Nonempty ∧
      (K ⊆ B ∨ Disjoint K B))
    (hAB : P.Crosses A B) (hAC : P.Crosses A C) (hCB : P.Crosses C B)
    (htriple : A ∩ B ∩ C = ∅) (hC₀ : NoTrivialCircle (P.edge \ F) C)
    (hCBb : ¬ HasBigon (P.edge \ F) C B) (hACb : ¬ HasBigon (P.edge \ F) A C)
    (hW : IsOpen W) (hWU : P.edge \ F ⊆ W) :
    ∃ T : LinkMotion (𝓡 3) N,
      (∀ s x, P.height (T.toFun s x) = P.height x) ∧
      (∀ s, ∀ x ∈ F, T.toFun s =ᶠ[𝓝 x] id) ∧
      (∀ s, ∀ x ∉ W, T.toFun s x = x) ∧
      T.toFun 1 '' C = C ∧
      T.toFun 1 '' A ∩ B ⊆ A ∩ B ∧
      P.IsCurve (T.toFun 1 '' A) ∧ P.Crosses (T.toFun 1 '' A) B ∧
      P.Crosses (T.toFun 1 '' A) C ∧ T.toFun 1 '' A ∩ B ∩ C = ∅ ∧
      ¬ HasBigon (P.edge \ F) (T.toFun 1 '' A) C ∧
      ¬ HasBigon (P.edge \ P.filled) (T.toFun 1 '' A) B := by
  induction hk : (A ∩ B).ncard using Nat.strong_induction_on generalizing A with
  | _ k ih =>
    by_cases hno : ¬ HasBigon (P.edge \ P.filled) A B
    · refine ⟨LinkMotion.refl N (𝓡 3), fun _ _ => rfl, fun _ _ _ => EventuallyEq.rfl,
        fun _ _ _ => rfl, image_id _, ?_⟩
      rw [show (LinkMotion.refl N (𝓡 3)).toFun 1 '' A = A from image_id A]
      exact ⟨subset_rfl, hA, hAB, hAC, htriple, hACb, hno⟩
    obtain ⟨g₀, hg₀, hg₀U⟩ := not_not.1 hno
    obtain ⟨g, hg, hgsub, hlow, hcor⟩ :=
      hg₀.exists_free hA hB hAB fun z hz => (hg₀U hz).1
    have hgF : g '' closedBall 0 1 ⊆ P.edge \ F := hgsub.trans
      (image_subset_iff.2 (hg₀.mapsTo_diff_straight hB hg₀U hFE hAF hF))
    obtain ⟨T₁, L, hLc, hLW, hh₁, hL₁, hC₁, hAB₁, hO₁⟩ := exists_motion_bigon
      (hA.isCurveIn (W \ F)) (hB.isCurveIn _) (hC.isCurveIn _) (hAB.inter_isOpen (hW.sdiff hFc))
      (hAC.inter_isOpen (hW.sdiff hFc)) (hCB.inter_isOpen (hW.sdiff hFc)) htriple hg (fun z hz =>
        (hgF (mem_image_of_mem g hz)).1) hlow hcor
      (hC₀.mono hgF subset_rfl) (fun h => hCBb (h.mono hgF subset_rfl subset_rfl))
      (fun h => hACb (h.mono hgF subset_rfl subset_rfl)) (hW.sdiff hFc)
      fun x hx => ⟨hWU (hgF hx), (hgF hx).2⟩
    have hT₁F : ∀ s, ∀ x ∈ F, T₁.toFun s =ᶠ[𝓝 x] id := fun s x hx => by
      filter_upwards [hLc.isClosed.isOpen_compl.mem_nhds fun h => (hLW h).2 hx] with y hy
      exact hL₁ s y hy
    have hT₁fix : ∀ x ∈ F, T₁.toFun 1 x = x := fun x hx => (hT₁F 1 x hx).self_of_nhds
    have hinj : Injective (T₁.toFun 1) := LeftInverse.injective (T₁.left_inv 1)
    have hlt : (T₁.toFun 1 '' A ∩ B).ncard < k := hk ▸ ncard_lt_ncard
      ⟨hAB₁.trans sdiff_subset, fun h =>
        (hAB₁ (h ⟨hg.upper (by simp), hg.lower (by simp)⟩ :
          g 1 ∈ T₁.toFun 1 '' A ∩ B)).2 (mem_insert _ _)⟩
      (finite_inter hA hB hAB)
    have hAC₁ : P.Crosses (T₁.toFun 1 '' A) C := by
      have := hAC.image_motion (T := T₁) (hh₁ 1)
      rwa [hC₁] at this
    have hACb₁ : ¬ HasBigon (P.edge \ F) (T₁.toFun 1 '' A) C := fun ⟨f, hf, hfU⟩ => by
      refine hACb ⟨T₁.invFun 1 ∘ f, ⟨⟨(T₁.contMDiff_invFun_apply 1).continuous.comp_continuousOn
        hf.isDiscMap.continuousOn, fun v hv w hw h => hf.isDiscMap.injOn hv hw
          ((LeftInverse.injective (T₁.right_inv 1)) h)⟩, fun v hv => ?_, fun v hv => ?_⟩,
        fun v hv => ⟨?_, fun h => ?_⟩⟩
      · obtain ⟨x, hx, e⟩ := hf.upper hv
        rw [comp_apply, ← e, T₁.left_inv]
        exact hx
      · obtain ⟨x, hx, e⟩ : f v ∈ T₁.toFun 1 '' C := hC₁.symm ▸ hf.lower hv
        rw [comp_apply, ← e, T₁.left_inv]
        exact hx
      · show P.height (T₁.invFun 1 (f v)) = 0
        rw [← hh₁ 1, T₁.right_inv]
        exact (hfU hv).1
      · have := hT₁fix _ h
        rw [comp_apply, T₁.right_inv] at this
        exact (hfU hv).2 (this ▸ h)
    obtain ⟨T₂, hh₂, hF₂, hW₂, hC₂, hAB₂, hA₂, hcB₂, hcC₂, htr₂, hb₂, hno₂⟩ :=
      ih _ hlt (hA.image_motion (hh₁ 1))
        (disjoint_left.2 fun _ ⟨x, hx, e⟩ hF' =>
          disjoint_left.1 hAF hx (hinj (e.trans (hT₁fix _ hF').symm) ▸ hF'))
        (hAB.congr_left (hAB₁.trans sdiff_subset) hO₁) hAC₁
        (subset_empty_iff.1 fun x hx =>
          htriple.subset ⟨(hAB₁ hx.1).1, hx.2⟩) hACb₁ rfl
    have himage : (T₁.trans T₂).toFun 1 '' A = T₂.toFun 1 '' (T₁.toFun 1 '' A) :=
      (image_image (T₂.toFun 1) (T₁.toFun 1) A).symm
    refine ⟨T₁.trans T₂, fun s x => (hh₂ s _).trans (hh₁ s x), fun s x hx => ?_, fun s x hx => ?_,
      ?_, ?_⟩
    · have h₁ := hT₁F s x hx
      filter_upwards [h₁, hF₂ s x hx] with y hy hy'
      show T₂.toFun s (T₁.toFun s y) = y
      rw [hy]
      exact hy'
    · show T₂.toFun s (T₁.toFun s x) = x
      rw [hL₁ s x fun h => hx (hLW h).1, hW₂ s x hx]
    · show (fun y => T₂.toFun 1 (T₁.toFun 1 y)) '' C = C
      rw [← image_image, hC₁, hC₂]
    · rw [himage]
      exact ⟨hAB₂.trans (hAB₁.trans sdiff_subset), hA₂, hcB₂, hcC₂, htr₂, hb₂, hno₂⟩

end Piece

end Canon.Sutured
