/-
Smooth isotopies read on an open piece which every stage keeps.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Surface.MappingClassGroup

/-!
# Smooth isotopies on an open piece

An injective orientation-preserving local diffeomorphism `j : S → X` reads a smooth isotopy of `X`
whose stages keep its range as a smooth isotopy of `S`.

## Main results

* `Surface.smoothIsotopicThrough_comap`: the restricted isotopy.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S X : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {oS : Manifold.Orientation I S} {o : Manifold.Orientation I X} {j : S → X} {P : Set S}

/-- **Restriction of a smooth isotopy.** A smooth isotopy of `X` through orientation-preserving
diffeomorphisms keeping the range of `j` gives a smooth isotopy of `S`, relative to the boundary and
the marked points. -/
theorem smoothIsotopicThrough_comap (hj : Injective j) (hjd : IsLocalDiffeomorph I I ∞ j)
    (hjo : oS.Preserves o j) {F : ℝ → X ≃ₜ X} (hF : ∀ t, F t ∈ diffeoGroup o (j '' P))
    (hFs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × X => F q.1 q.2)
    (hmap : ∀ t y, F t y ∈ range j ↔ y ∈ range j) {f g : S ≃ₜ S}
    (hf : ∀ x, F 0 (j x) = j (f x)) (hg : ∀ x, F 1 (j x) = j (g x)) :
    SmoothIsotopicThrough I (diffeoGroup oS P) f g := by
  cases isEmpty_or_nonempty S
  · refine ⟨fun _ => 1, fun _ => one_mem _, contMDiff_snd, ?_, ?_⟩ <;>
      exact Homeomorph.ext fun x => isEmptyElim x
  have hje : IsOpenEmbedding j := IsOpenEmbedding.of_continuous_injective_isOpenMap
    hjd.contMDiff.continuous hj hjd.isLocalHomeomorph.isOpenMap
  have hjk : ∀ y ∈ range j, j (invFun j y) = y := fun y hy => invFun_eq hy
  have hk : ∀ y ∈ range j, ContMDiffAt I I ∞ (invFun j) y ∧
      o.PreservesAt oS (invFun j) y := fun y hy => by
    obtain ⟨x, rfl⟩ := hy
    have hid : invFun j ∘ j = id := funext (leftInverse_invFun hj)
    have hsm : ContMDiffAt I I ∞ (invFun j) (j x) := by
      rw [← (hjd x).contMDiffAt_comp_iff, hid]
      exact contMDiffAt_id
    exact ⟨hsm, (hjo x).of_comp_right (hid.symm ▸ oS.preservesAt_id x)
      (hsm.mdifferentiableAt (by simp)) ((hjd x).contMDiffAt.mdifferentiableAt (by simp))⟩
  have hin : ∀ t x, F t (j x) ∈ range j := fun t x => (hmap t _).2 (mem_range_self x)
  have hin' : ∀ t x, (F t).symm (j x) ∈ range j := fun t x =>
    (hmap t _).1 (by rw [(F t).apply_symm_apply]; exact mem_range_self x)
  have hkc : ∀ G : X → X, Continuous G → (∀ x, G (j x) ∈ range j) →
      Continuous fun x => invFun j (G (j x)) := fun G hG hne => by
    refine hje.toIsInducing.continuous_iff.2 ?_
    rw [show (j ∘ fun x => invFun j (G (j x))) = G ∘ j from funext fun x => hjk _ (hne x)]
    exact hG.comp hjd.contMDiff.continuous
  let R : ℝ → S ≃ₜ S := fun t =>
    { toFun := fun x => invFun j (F t (j x))
      invFun := fun x => invFun j ((F t).symm (j x))
      left_inv := fun x => by
        show invFun j ((F t).symm (j (invFun j (F t (j x))))) = x
        rw [hjk _ (hin t x), (F t).symm_apply_apply]
        exact leftInverse_invFun hj x
      right_inv := fun x => by
        show invFun j (F t (j (invFun j ((F t).symm (j x))))) = x
        rw [hjk _ (hin' t x), (F t).apply_symm_apply]
        exact leftInverse_invFun hj x
      continuous_toFun := hkc _ (F t).continuous (hin t)
      continuous_invFun := hkc _ (F t).symm.continuous (hin' t) }
  have hsm : ∀ G : X → X, ContMDiff I I ∞ G → (∀ x, G (j x) ∈ range j) →
      ContMDiff I I ∞ fun x => invFun j (G (j x)) := fun G hG hne x =>
    ContMDiffAt.comp (g := invFun j) (f := fun x => G (j x)) x (hk _ (hne x)).1
      ((hG _).comp x (hjd.contMDiff x))
  have hR : ∀ t, R t ∈ diffeoGroup oS P := fun t => by
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := (hF t).1
    refine ⟨⟨⟨hsm _ h1 (hin t), hsm _ h2 (hin' t), fun x => ?_⟩, fun x hx => ?_⟩, ?_⟩
    · have hjx : MDifferentiableAt I I j x := (hjd x).contMDiffAt.mdifferentiableAt (by simp)
      have hFx : MDifferentiableAt I I (F t) (j x) := (h1 _).mdifferentiableAt (by simp)
      exact Manifold.Orientation.PreservesAt.comp (f := fun w => F t (j w)) (g := invFun j)
        (hk _ (hin t x)).2
        (Manifold.Orientation.PreservesAt.comp (f := j) (g := F t) (h3 _) (hjo x) hFx hjx)
        ((hk _ (hin t x)).1.mdifferentiableAt (by simp)) (hFx.comp x hjx)
    · show invFun j (F t (j x)) = x
      rw [h4 (j x) ((Set.ext_iff.1 (hjd.preimage_boundary (by simp)) x).2 hx),
        leftInverse_invFun hj]
    · refine hj.image_injective ?_
      rw [← (show F t '' (j '' P) = j '' P from (hF t).2), image_image, image_image]
      exact image_congr fun x _ => hjk _ (hin t x)
  refine ⟨R, hR, fun q => ?_, ?_, ?_⟩
  · exact ContMDiffAt.comp (g := invFun j) (f := fun w : ℝ × S => F w.1 (j w.2)) q
      (hk _ (hin q.1 q.2)).1 (ContMDiffAt.comp (g := fun w : ℝ × X => F w.1 w.2)
        (f := fun w : ℝ × S => (w.1, j w.2)) q (hFs _)
        (contMDiffAt_fst.prodMk ((hjd.contMDiff _).comp q contMDiffAt_snd)))
  · ext x
    show invFun j (F 0 (j x)) = f x
    rw [hf, leftInverse_invFun hj]
  · ext x
    show invFun j (F 1 (j x)) = g x
    rw [hg, leftInverse_invFun hj]

end Surface
