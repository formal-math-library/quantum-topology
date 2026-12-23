/-
A bubble commutes with a flip beside it up to an isotopy inside the patch.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.BubbleWeights
import Canon.Lemmas.SpineCalculus.Moves.Flip.PatchChart

/-!
# A bubble and a flip beside it

A bubble at a face away from the near tetrahedron of a 2–3 move and that move can be made in
either order. The tetrahedra of the two results differ only inside the patch, by an isotopy that
moves nothing outside it: none is needed when the face is away from the patch, and when the far
tetrahedron is at the face it is the change of weights next to the tent.

## Main results

* `SpineCalculus.LinkedTriangulation.FlipSite.exists_isotopy_bubble_flip`: the isotopy.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic SpineCalculus.Flip
open scoped unitInterval

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The tetrahedron at a side of the face of a bubble is pushed. -/
theorem bubbleCoord_of_side (hT : T.IsQuasiRegular) {f : T.Face} {b : Bool} {t : T.Tet} {o : Fin 4}
    (h : T.side (f, b) = (t, o)) : bubbleCoord f (.inl t) = Bubble.lift o := by
  obtain ⟨rfl, rfl⟩ : (T.side (f, b)).1 = t ∧ (T.side (f, b)).2 = o := by simp [h]
  exact bubbleCoord_base hT f b

/-- The new tetrahedron on a side of the face of a bubble lies in the tent over it. -/
theorem tetMap_bubble_inr [T2Space M] (hT : T.IsQuasiRegular) {f : T.Face} {b : Bool} {t : T.Tet}
    {o : Fin 4} (h : T.side (f, b) = (t, o)) (x : stdSimplex ℝ (Fin 4)) :
    tetMap (isQuasiRegular_bubbleTri hT f) (.inr b) x =
      tetMap hT t ⟨Bubble.tent o x.1, Bubble.tent_mem x.2 o⟩ := by
  obtain ⟨rfl, rfl⟩ : (T.side (f, b)).1 = t ∧ (T.side (f, b)).2 = o := by simp [h]
  rfl

namespace LinkedTriangulation.FlipSite

variable [T2Space M] {X : LinkedTriangulation M} (S : X.FlipSite poles)
  (ord : ↥polesᶜ → Perm (Fin 4)) {f : X.tri.Face} (h : ∀ b, bubbleBase f b ≠ S.tet nearPole)

omit [T2Space M] in
/-- A tetrahedron of the patch at the face is the far one. -/
theorem eq_far_of_ne_near (b : Bool) {p : ↥poles} (hp : bubbleBase f b = S.tet p)
    (h : ∀ b, bubbleBase f b ≠ S.tet nearPole) : p = farPole :=
  (eq_nearPole_or_farPole p).resolve_left fun e => h b (e ▸ hp)

/-- A new tetrahedron of the flip after the bubble, in the weights before both. -/
theorem flipMap_bubbled_inr (q : ↥polesᶜ) (x : stdSimplex ℝ (Fin 4)) (z : FlipPoint poles)
    (hz : ∀ (p : ↥poles) (hp : (Patch.backWeights ord S.nonempty q x).1 p = 0),
      z.1 = weight p (S.order p) ⟨_, bubbleCoord_mem f
        (piece p (S.order p) (Patch.backWeights ord S.nonempty q x) hp).2 (.inl (S.tet p))⟩) :
    (S.toPatch.bubbled f X.quasiRegular h).flipMap ord
        (isQuasiRegular_bubbleTri X.quasiRegular f).1 S.nonempty (.inr q) x = S.patchPoint z := by
  obtain ⟨p, hp, hp0⟩ := (Patch.backWeights ord S.nonempty q x).2.2
  exact (landing_eq ((S.toPatch.bubbled f X.quasiRegular h).agree_point
    (isQuasiRegular_bubbleTri X.quasiRegular f).1) _ ⟨p, hp⟩ hp0).trans
    (S.patchPoint_weight (hz ⟨p, hp⟩ hp0)).symm

variable {g : (S.flipTri ord).Face} {e : Bool ≃ Bool} {φ : Bool → Perm (Fin 4)}
  (hg : ∀ b, S.Corresp ord (X.tri.side (f, b)) ((S.flipTri ord).side (g, e b)) (φ b))

include hg in
/-- A side of the face outside the patch keeps its tetrahedron. -/
theorem side_faceImage_keep {b : Bool} (hb : bubbleBase f b ∉ Set.range S.tet) :
    (S.flipTri ord).side (g, e b) = (.inl ⟨_, hb⟩, bubbleApex f b) ∧ φ b = 1 :=
  (hg b).right_unique (.keep ⟨_, hb⟩ _)

include hg in
/-- **A bubble commutes with a flip beside it up to an isotopy that moves no point outside the
patch.** It carries the new tetrahedra of the flip after the bubble to those of the flip before
it, and a new tetrahedron of the bubble in the patch to the one that takes its place. -/
theorem exists_isotopy_bubble_flip :
    ∃ H : I → M ≃ₜ M, Continuous (fun p : I × M => H p.1 p.2) ∧ H 0 = Homeomorph.refl M ∧
      (∀ r m, (∀ z : FlipPoint poles, (∀ q ∉ poles, z.1 q ≠ 0) → S.patchPoint z ≠ m) →
        H r m = m) ∧
      (∀ q x, H 1 ((S.toPatch.bubbled f X.quasiRegular h).flipMap ord
          (isQuasiRegular_bubbleTri X.quasiRegular f).1 S.nonempty (.inr q) x) =
        tetMap (isQuasiRegular_bubbleTri (S.isQuasiRegular_flipTri ord) g) (.inl (.inr q)) x) ∧
      ∀ b, bubbleBase f b ∈ Set.range S.tet → ∀ x,
        H 1 (tetMap (isQuasiRegular_bubbleTri X.quasiRegular f) (.inr b) x) =
          tetMap (isQuasiRegular_bubbleTri (S.isQuasiRegular_flipTri ord) g) (.inr (e b))
            (renamePoint (φ b) x) := by
  by_cases hb : ∃ b, bubbleBase f b = S.tet farPole
  swap
  · push Not at hb
    have hout : ∀ b, bubbleBase f b ∉ Set.range S.tet := fun b ⟨p, hp⟩ => by
      obtain rfl := S.eq_far_of_ne_near b hp.symm h
      exact hb b hp.symm
    refine ⟨fun _ => Homeomorph.refl M, by simpa using continuous_snd, rfl, fun _ _ _ => rfl,
      fun q x => ?_, fun b hm => absurd hm (hout b)⟩
    rw [S.flipMap_bubbled_inr ord h q x (Patch.backWeights ord S.nonempty q x)]
    · refine congrArg (S.patchPoint) (Subtype.ext (congrArg (shift (P := polesᶜ) _)
        (congrArg _ (Subtype.ext ?_))))
      show x.1 = bubbleCoord g (.inl (.inr q)) x.1
      rw [bubbleCoord_other g fun c hc => ?_]
      · rfl
      obtain ⟨b, rfl⟩ := e.surjective c
      have := congrArg Prod.fst (S.side_faceImage_keep ord hg (hout b)).1
      exact Sum.inr_ne_inl (hc.symm.trans this)
    · intro p hp
      have hne : ∀ b, bubbleBase f b ≠ S.tet p := fun b e => hout b ⟨p, e.symm⟩
      simp only [bubbleCoord_other f hne]
      exact (weight_piece p (S.order p) _ hp).symm
  obtain ⟨b, hb⟩ := hb
  let n : ↥polesᶜ := ⟨name 0 (S.order farPole) (bubbleApex f b),
    mem_compl.2 (S.toPatch.name_apex_notMem h hb)⟩
  have hn : (n : Fin 5) ∉ poles := mem_compl.1 n.2
  have hside : X.tri.side (f, b) = (S.tet farPole, place 0 (S.order farPole) n) :=
    Prod.ext hb (place_name 0 (S.order farPole) _).symm
  obtain ⟨hy, hφ⟩ := (hg b).right_unique (hside ▸ Patch.Corresp.flip (ord := ord) farPole n)
  have hother : ∀ b', bubbleBase f b' = S.tet farPole → b' = b := fun b' hb' =>
    bubbleBase_injective X.quasiRegular f (hb'.trans hb.symm)
  have ha : (0 : Fin 5) ∈ poles := farPole.2
  obtain ⟨k, hk, hkq, hkt⟩ := exists_pillowChange (P := poles) (a := 0) (n := n)
    S.nonempty_compl (by rw [compl_compl]; exact S.nonempty) ha hn
  obtain ⟨H, hH, hH0, hH1, hfix⟩ := S.exists_isotopy_patchPoint k hk
  refine ⟨H, hH, hH0, hfix, fun q x => ?_, fun b' hm x => ?_⟩
  · have hw : IsFlipPoint polesᶜ (weight q (ord q) x) := isFlipPoint_weight q.2 _ x
    have hz := isFlipPoint_pushWeights ha hn (Patch.backWeights ord S.nonempty q x).2
    rw [S.flipMap_bubbled_inr ord h q x ⟨_, hz⟩, hH1]
    · refine congrArg S.patchPoint (Subtype.ext ((hkq _ _ hw rfl).trans
        (congrArg (shift (P := polesᶜ) _) ?_)))
      by_cases hq : q = n
      · subst hq
        simp only [bubbleCoord_of_side (S.isQuasiRegular_flipTri ord) hy]
        refine Eq.trans ?_ (weight_lift _ _ _ _).symm
        rw [name_place _ (Patch.coe_ne farPole n : (0 : Fin 5) ≠ n)]
      · have hne : ∀ c, bubbleBase g c ≠ .inr q := fun c hc => by
          obtain ⟨b', rfl⟩ := e.surjective c
          by_cases hb' : b' = b
          · subst hb'
            exact hq (Sum.inr_injective ((congrArg Prod.fst hy).symm.trans hc)).symm
          · have hout : bubbleBase f b' ∉ Set.range S.tet := fun ⟨p, hp⟩ => by
              obtain rfl := S.eq_far_of_ne_near b' hp.symm h
              exact hb' (hother b' hp.symm)
            exact Sum.inr_ne_inl
              (hc.symm.trans (congrArg Prod.fst (S.side_faceImage_keep ord hg hout).1))
        simp only [bubbleCoord_other g hne]
        exact pushWeights_eq_self hw.1.1 (Subtype.coe_injective.ne hq)
          (Patch.coe_ne farPole q).symm (weight_self _ _ _)
    · intro p hp
      obtain rfl | rfl := eq_nearPole_or_farPole p
      · simp only [bubbleCoord_other f h]
        rw [pushWeights_eq_self (Patch.backWeights ord S.nonempty q x).2.1.1 (by decide)
          (Patch.coe_ne nearPole n) hp]
        exact (weight_piece _ _ _ hp).symm
      · simp only [bubbleCoord_of_side X.quasiRegular hside]
        rw [weight_lift, name_place _ (Patch.coe_ne farPole n).symm, weight_piece]
  · obtain ⟨p, hp⟩ := hm
    obtain rfl := S.eq_far_of_ne_near b' hp.symm h
    obtain rfl := hother b' hp.symm
    set w := weight 0 (S.order farPole) x with hw
    have hwa : w 0 = 0 := weight_self _ _ _
    have hws : w ∈ stdSimplex ℝ (Fin 5) := (isFlipPoint_weight ha (S.order farPole) x).1
    rw [tetMap_bubble_inr X.quasiRegular hside,
      tetMap_bubble_inr (S.isQuasiRegular_flipTri ord) hy,
      ← S.patchPoint_weight (z := ⟨_, isFlipPoint_tentWeights ha hn hws hwa⟩) ?_, hH1]
    · refine congrArg S.patchPoint (Subtype.ext ((hkt _ _ hws hwa rfl).trans
        (congrArg (shift (P := polesᶜ) _) ?_)))
      refine Eq.trans ?_ (weight_tent _ _ _ _).symm
      rw [name_place _ (Patch.coe_ne farPole n)]
      refine congrArg (tentWeights (n : Fin 5) 0) ?_
      rw [hφ]
      exact (weight_permute_corr _ _ _ _ x).symm
    · rw [weight_tent, name_place _ (Patch.coe_ne farPole n).symm]

end LinkedTriangulation.FlipSite

end SpineCalculus

end
