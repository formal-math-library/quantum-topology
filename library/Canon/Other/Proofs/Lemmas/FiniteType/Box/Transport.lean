import Canon.Other.Proofs.Lemmas.FiniteType.Strand.Move
import Canon.Other.Proofs.Lemmas.Manifold.Link.EndNormalForm
import Canon.Other.Proofs.Lemmas.Manifold.Link.IsotopyExtension
import Canon.Other.Proofs.Lemmas.Manifold.Link.IsotopyStep

/-!
# Carrying boxes to one link

If two isotopic links meet two boxes in straight strands, one link isotopic to both meets both
boxes, one of them moved, in straight strands, and putting strands into either box gives the
same links up to isotopy as before.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.BraidWord

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The strands stay strictly inside the box, between the top and the bottom. -/
def IsInner {m : ℕ} (P : Fin m → ℝ → V) : Prop :=
  ∀ p, ∀ z ∈ Icc (0 : ℝ) 1, P p z 0 ∈ Ioo (0 : ℝ) (m + 1) ∧ P p z 1 ∈ Ioo (-1 : ℝ) 1

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a m : ℕ}

namespace SeesBraidIn

variable {e : V → M} {L L' : ProperLink J M c a} {P : Fin m → ℝ → V}

/-- A motion carries a box and the link in it. -/
theorem map_motion (h : SeesBraidIn e ([] : BraidWord m) L) (T : LinkMotion J M) :
    SeesBraidIn (T.toFun 1 ∘ e) ([] : BraidWord m)
      (L.map (T.isMoveOn 1) (subset_univ _)) := by
  have hinj : Injective (T.toFun 1) := LeftInverse.injective (T.left_inv 1)
  set φ : M ≃ₜ M := ⟨⟨T.toFun 1, T.invFun 1, T.left_inv 1, T.right_inv 1⟩,
    (T.contMDiff_toFun_apply 1).continuous, (T.contMDiff_invFun_apply 1).continuous⟩
  refine ⟨φ.isOpenEmbedding.comp h.isOpenEmbedding,
    (T.contMDiff_toFun_apply 1).comp h.contMDiff, fun x => ?_, h.isPure, ?_⟩
  · rw [mfderiv_comp x ((T.contMDiff_toFun_apply 1).mdifferentiableAt (by simp))
      (h.contMDiff.mdifferentiableAt (by simp))]
    have hi := T.injective_mfderiv 1 (e x)
    exact Function.Bijective.comp (g := mfderiv J J (T.toFun 1) (e x))
      ⟨hi, LinearMap.surjective_of_injective
        (f := (show V →L[ℝ] V from mfderiv J J (T.toFun 1) (e x)).toLinearMap) hi⟩ (h.bijective x)
  · rw [ProperLink.image_map, image_comp, image_comp, ← image_inter hinj, h.inter_box]

/-- Putting strands in after a motion is moving the link with the strands. -/
theorem isIsotopic_relinkLink_map_motion (h : SeesBraidIn e ([] : BraidWord m) L)
    (T : LinkMotion J M) (hP : IsStrands P) :
    ((h.map_motion T).relinkLink hP).IsIsotopic (h.relinkLink hP) := by
  have key : ∀ x ∈ L.image, relink (T.toFun 1 ∘ e) (strand ([] : BraidWord m)) P (T.toFun 1 x) =
      T.toFun 1 (relink e (strand ([] : BraidWord m)) P x) := fun x hx => by
    rcases h.inside_or_outside hx with ⟨p, z, hz, rfl⟩ | hx
    · rw [h.relink_strand P p hz, show T.toFun 1 (e (strand ([] : BraidWord m) p z)) =
        (T.toFun 1 ∘ e) (strand ([] : BraidWord m) p z) from rfl,
        (h.map_motion T).relink_strand P p hz]
      rfl
    · rw [relink_of_notMem _ hx, relink_of_notMem]
      rintro ⟨y, hy, he⟩
      exact hx ⟨y, hy, LeftInverse.injective (T.left_inv 1) he⟩
  exact .trans _ _ _ (ProperLink.isIsotopic_of_eqOn
    (L' := (h.relinkLink hP).map (T.isMoveOn 1) (subset_univ _))
    (fun i t => key _ (circle_mem_image L i t)) fun i t ht => key _ (arc_mem_image L i ht))
    (.symm _ _ (T.isIsotopic_map _))

/-- An isotopy that moves the link only outside the box commutes with putting strands into the
box. -/
theorem isIsotopic_relinkLink_of_family (h : SeesBraidIn e ([] : BraidWord m) L)
    (h' : SeesBraidIn e ([] : BraidWord m) L') (hP : IsStrands P) (hin : IsInner P)
    {Φ : Fin c → ℝ × ℝ → M} {Ψ : Fin a → ℝ × ℝ → M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ (Φ i))
    (hΨ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (Ψ i) (univ ×ˢ Icc 0 1))
    (hfam : ∀ u, IsProperLinkFamily J (fun i t => Φ i (u, t)) fun i t => Ψ i (u, t))
    (hend : ∀ i u, Ψ i (u, 0) = L.arc i 0 ∧ Ψ i (u, 1) = L.arc i 1)
    (hΦ01 : ∀ i t, Φ i (0, t) = L.circle i t ∧ Φ i (1, t) = L'.circle i t)
    (hΨ01 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (0, t) = L.arc i t ∧ Ψ i (1, t) = L'.arc i t)
    (hOΦ : ∀ i q, Φ i q ∈ L.image ∨ Φ i q ∉ e '' box m)
    (hOΨ : ∀ i, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, Ψ i q ∈ L.image ∨ Ψ i q ∉ e '' box m) :
    (h.relinkLink hP).IsIsotopic (h'.relinkLink hP) := by
  obtain ⟨O, R, hR, hLO, hbO, hrel, hid⟩ := h.exists_isMoveOn hP hin
  have hO : ∀ {x}, x ∈ L.image ∨ x ∉ e '' box m → x ∈ O := fun hx => hx.elim (@hLO _) (@hbO _)
  have hL'b : ∀ x ∈ L'.image, x ∈ L.image ∨ x ∉ e '' box m := fun x hx => by
    by_cases hb : x ∈ e '' box m
    · exact Or.inl (h.inter_box.symm.subset (h'.inter_box.subset ⟨hx, hb⟩)).1
    · exact Or.inr hb
  have hrel' : ∀ x ∈ L'.image, R x = relink e (strand ([] : BraidWord m)) P x := fun x hx => by
    rcases hL'b x hx with hx | hx
    · exact hrel x hx
    · rw [hid x hx, relink_of_notMem _ hx]
  have hL'O : L'.image ⊆ O := fun x hx => hO (hL'b x hx)
  exact .trans _ _ _ (.trans _ _ _ (ProperLink.isIsotopic_of_eqOn
    (L' := L.map hR hLO) (fun i t => (hrel _ (circle_mem_image L i t)).symm)
    fun i t ht => (hrel _ (arc_mem_image L i ht)).symm)
    (ProperLink.isIsotopic_map_of_family hR hLO hL'O hΦ hΨ hfam hend hΦ01 hΨ01
      (fun i q => hO (hOΦ i q)) fun i q hq => hO (hOΨ i q hq)))
    (ProperLink.isIsotopic_of_eqOn (fun i t => hrel' _ (circle_mem_image L' i t))
      fun i t ht => hrel' _ (arc_mem_image L' i ht))

end SeesBraidIn

variable {m₁ m₂ : ℕ} {e₁ e₂ : V → M} {n₁ n₂ : ProperLink J M c a}
  {P₁ : Fin m₁ → ℝ → V} {P₂ : Fin m₂ → ℝ → V}

/-- Two boxes on isotopic links are carried to two boxes on one link. -/
theorem exists_common_link {o : ManifoldOrientation J M} (he₁ : Skein.IsPositiveEmbedding o e₁)
    (h₁ : SeesBraidIn e₁ ([] : BraidWord m₁) n₁) (h₂ : SeesBraidIn e₂ ([] : BraidWord m₂) n₂)
    (hiso : n₁.IsIsotopic n₂) (hP₁ : IsStrands P₁) (hin₁ : IsInner P₁) (hP₂ : IsStrands P₂)
    (hin₂ : IsInner P₂) :
    ∃ (n : ProperLink J M c a) (e : V → M), Skein.IsPositiveEmbedding o e ∧
      ∃ (h : SeesBraidIn e ([] : BraidWord m₁) n) (h' : SeesBraidIn e₂ ([] : BraidWord m₂) n),
        (h.relinkLink hP₁).IsIsotopic (h₁.relinkLink hP₁) ∧
          (h'.relinkLink hP₂).IsIsotopic (h₂.relinkLink hP₂) := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hfam, hend, h01, k01⟩ := ProperLink.isIsotopic_iff_isotopyStep.1 hiso
  set B : Set M := e₁ '' box m₁ ∪ e₂ '' box m₂
  have hW : IsOpen Bᶜ := (h₁.isClosed_image_box.union h₂.isClosed_image_box).isOpen_compl
  have hW0 : ∀ i, Ψ i (0, 0) ∈ Bᶜ ∧ Ψ i (0, 1) ∈ Bᶜ := fun i => by
    have hb : ∀ t ∈ ({0, 1} : Set ℝ), Ψ i (0, t) ∈ Bᶜ := fun t ht hB => by
      have hb : J.IsBoundaryPoint (Ψ i (0, t)) :=
        ((hfam 0).toIsProperImmersionFamily.2.2.2.2.2.2.1 i t
          (by rcases ht with rfl | rfl <;> simp)).2 (by rcases ht with rfl | rfl <;> simp)
      rcases hB with ⟨y, -, hy⟩ | ⟨y, -, hy⟩ <;>
        refine (J.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb (hy ▸ ?_)
      exacts [h₁.isInteriorPoint y, h₂.isInteriorPoint y]
    exact ⟨hb 0 (by simp), hb 1 (by simp)⟩
  have hend' : ∀ i u, Ψ i (u, 0) = Ψ i (0, 0) ∧ Ψ i (u, 1) = Ψ i (0, 1) := fun i u =>
    ⟨(hend i u).1.trans (hend i 0).1.symm, (hend i u).2.trans (hend i 0).2.symm⟩
  obtain ⟨δ, hδ, G, hGs, hGfam, hG0, hGend, hGW, hGstat⟩ :=
    exists_stationary_family hΦ hΨ hfam hend' hW hW0
  set σ := Real.smoothTransition
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one
  have hΨG : ∀ i v, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (fun q => G i (q.1, v, q.2))
      (univ ×ˢ Icc 0 1) := fun i v => (hGs i).comp (f := fun q : ℝ × ℝ => (q.1, v, q.2))
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contMDiff.contMDiffOn
    fun q hq => ⟨mem_univ _, mem_univ _, hq.2⟩
  have hΦc : ∀ i v, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ fun q : ℝ × ℝ => Φ i (σ v, q.2) := fun i v =>
    (hΦ i).comp (contDiff_const.prodMk contDiff_snd).contMDiff
  -- straightened links at both times
  set N₁ : ProperLink J M c a :=
    ⟨fun i t => Φ i (σ 0, t), fun i t => G i (1, 0, t), hGfam 1 0⟩
  set N₂ : ProperLink J M c a :=
    ⟨fun i t => Φ i (σ 1, t), fun i t => G i (1, 1, t), hGfam 1 1⟩
  have side : ∀ {k : ℕ} {e : V → M} {L N : ProperLink J M c a} (v : ℝ),
      SeesBraidIn e ([] : BraidWord k) L → e '' box k ⊆ B →
      (∀ i t, Φ i (σ v, t) = L.circle i t) →
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (σ v, t) = L.arc i t) →
      (∀ i t, N.circle i t = Φ i (σ v, t)) → (∀ i t, N.arc i t = G i (1, v, t)) →
      ∃ hN : SeesBraidIn e ([] : BraidWord k) N, ∀ (Q : Fin k → ℝ → V) (hQ : IsStrands Q),
        IsInner Q → ∀ hL : SeesBraidIn e ([] : BraidWord k) L,
          (hL.relinkLink hQ).IsIsotopic (hN.relinkLink hQ) := by
    intro k e L N v hL heB hcL haL hcN haN
    have hval : ∀ i s t, t ∈ Icc (0 : ℝ) 1 →
        G i (s, v, t) ∈ L.image ∨ G i (s, v, t) ∉ e '' box k := fun i s t ht => by
      rcases hGW i s v t ht with hg | hg
      · exact Or.inl (hg ▸ haL i t ht ▸ arc_mem_image L i ht)
      · exact Or.inr fun hb => hg.1 (heB hb)
    have hN : SeesBraidIn e ([] : BraidWord k) N := by
      refine ⟨hL.isOpenEmbedding, hL.contMDiff, hL.bijective, hL.isPure, Subset.antisymm ?_ ?_⟩
      · rintro x ⟨hx, hb⟩
        refine hL.inter_box.subset ⟨?_, hb⟩
        rcases hx with hx | hx <;> obtain ⟨i, hx⟩ := mem_iUnion.1 hx
        · obtain ⟨t, rfl⟩ := hx
          rw [hcN, hcL]
          exact circle_mem_image L i t
        · obtain ⟨t, ht, rfl⟩ := hx
          rw [haN] at hb ⊢
          exact (hval i 1 t ht).resolve_right fun h => h hb
      · intro x hx
        obtain ⟨hxL, hb⟩ := hL.inter_box.symm.subset hx
        refine ⟨?_, hb⟩
        rcases hxL with hxL | hxL <;> obtain ⟨i, hxL⟩ := mem_iUnion.1 hxL
        · obtain ⟨t, rfl⟩ := hxL
          rw [← hcL, ← hcN]
          exact circle_mem_image N i t
        · obtain ⟨t, ht, rfl⟩ := hxL
          have : G i (1, v, t) = L.arc i t := by
            rcases hGW i 1 v t ht with hg | hg
            · exact hg.trans (haL i t ht)
            · exact absurd (heB hb) (haL i t ht ▸ hg.2)
          rw [← this, ← haN]
          exact arc_mem_image N i ht
    refine ⟨hN, fun Q hQ hQin hL' => hL'.isIsotopic_relinkLink_of_family hN hQ hQin
      (Φ := fun i q => Φ i (σ v, q.2)) (Ψ := fun i q => G i (q.1, v, q.2)) (hΦc · v) (hΨG · v)
      (fun u => hGfam u v) (fun i u => ?_) (fun i t => ⟨hcL i t, (hcN i t).symm⟩)
      (fun i t ht => ⟨(hG0 i v t ht).trans (haL i t ht), (haN i t).symm⟩)
      (fun i q => Or.inl (hcL i q.2 ▸ circle_mem_image L i q.2)) fun i q hq => hval i _ _ hq.2⟩
    exact ⟨((hGend i u v).1.trans (hend' i (σ v)).1.symm).trans (haL i 0 (by simp)),
      ((hGend i u v).2.trans (hend' i (σ v)).2.symm).trans (haL i 1 (by simp))⟩
  obtain ⟨hN₁, hiso₁⟩ := side (N := N₁) 0 h₁ subset_union_left (fun i t => by rw [hσ0, (h01 i t).1])
    (fun i t ht => by rw [hσ0, (k01 i t ht).1]) (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨hN₂, hiso₂⟩ := side (N := N₂) 1 h₂ subset_union_right
      (fun i t => by rw [hσ1, (h01 i t).2])
    (fun i t ht => by rw [hσ1, (k01 i t ht).2]) (fun _ _ => rfl) fun _ _ => rfl
  -- the motion between them
  obtain ⟨T, hTc, hTa⟩ := ProperLink.exists_motion_of_family
    (Φ := fun i q => Φ i (σ q.1, q.2)) (Ψ := fun i q => G i (1, q.1, q.2))
    (fun i => (hΦ i).comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff)
    (fun i => (hGs i).comp (f := fun q : ℝ × ℝ => ((1 : ℝ), q.1, q.2))
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      fun q hq => ⟨mem_univ _, mem_univ _, hq.2⟩)
    (fun u => hGfam 1 u) hδ (fun i u v t ht hout => hGstat i u v t ht hout) 0 1
  have hT : ∀ x, x ∈ (N₁.map (T.isMoveOn 1) (subset_univ _)).image ↔ x ∈ N₂.image := fun x => by
    simp only [ProperLink.image, ProperLink.map, mem_union, mem_iUnion, mem_range, mem_image]
    refine or_congr (exists_congr fun i => exists_congr fun t => by rw [hTc])
      (exists_congr fun i => exists_congr fun t => and_congr_right fun ht => by rw [hTa i t ht])
  have hm := hN₁.map_motion T
  have he : SeesBraidIn (T.toFun 1 ∘ e₁) ([] : BraidWord m₁) N₂ :=
    ⟨hm.isOpenEmbedding, hm.contMDiff, hm.bijective, hm.isPure,
      (congrArg (· ∩ _) (Set.ext hT).symm).trans hm.inter_box⟩
  refine ⟨N₂, _, he₁.comp_motion T 1, he, hN₂, .trans _ _ _ ?_
    (.trans _ _ _ (hN₁.isIsotopic_relinkLink_map_motion T hP₁)
      (.symm _ _ (hiso₁ P₁ hP₁ hin₁ h₁))), .symm _ _ (hiso₂ P₂ hP₂ hin₂ h₂)⟩
  exact ProperLink.isIsotopic_of_eqOn
    (fun i t => congrArg (relink _ _ P₁) (hTc i t).symm)
    fun i t ht => congrArg (relink _ _ P₁) (hTa i t ht).symm

end Canon.BraidWord
