/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.DoubleBase
import Canon.Lemmas.Skein.SLnCut.LiftsUnique

/-!
# Lifts as webs with two tangles plugged in

Let a cut drawing of a web be the image of the drawings with tangles plugged in at two half-boxes
of the cut surface, the states of the tangles on the wall being those of chosen crossings.  Then
the lifts of the web are the webs with the two tangles plugged in, so a sum over the lifts is a
double sum: over the states of the other crossings and of the chosen ones.

## Main results

* `Skein.WallTangle.IsDoubleBase.finsum_lifts_eq_sum_plugTwo`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

universe u

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE k k' m m' l : ℕ}

omit [IsManifold (𝓡∂ 2) ∞ S₀] in
/-- States which agree at the ends over the boundary record the same end points. -/
theorem webStates_congr {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)}
    {s s' : Fin nE → Bool → Fin n}
    (h : ∀ x, (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S₀ → s x.1 x.2 = s' x.1 x.2) :
    webStates e s = webStates e s' := by
  funext i
  ext p
  exact ⟨fun ⟨hb, x, hx, hi⟩ => ⟨hb, x, hx, (h x (hx ▸ hb)).symm.trans hi⟩,
    fun ⟨hb, x, hx, hi⟩ => ⟨hb, x, hx, (h x (hx ▸ hb)).trans hi⟩⟩

open scoped Classical in
/-- The states outside the windows given by `s` and by states of the crossings in `R`. -/
def outerLiftStates (pr : S₀ → S) (R : Set (S × ℝ))
    (e₀ : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ))
    (s : Fin nE → Bool → Fin n) (σ : R → Fin n) (j : Fin nE) (b : Bool) : Fin n :=
  if h : Prod.map pr id (endFrame e₀ (j, b)).proj ∈ R then σ ⟨_, h⟩ else s j b

variable {pr : S₀ → S} {A : Set S} {o : Manifold.Orientation (𝓡∂ 2) S₀}
  {ψ ψ' : EuclideanHalfSpace 2 → S₀} {f f' : ℝ → ℝ}
  {c₀ : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)}
  {e₀ : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)}
  {loc : Fin k → Fin nE × Bool} {loc' : Fin k' → Fin nE × Bool} {δ : Fin k → ℝ} {δ' : Fin k' → ℝ}
  {line : Fin k → ℝ} {line' : Fin k' → ℝ}

/-- **Lifts as plugged webs.**  Let a web have the cut drawing which is the image of the drawings
with the tangles `T st`, `T' st` plugged in; let its crossings be those in `R` and the points
`P i`, and let the ends of the tangles on the wall be over the `P i`, with the states `st i`.
Then a sum over the lifts of the web is the sum over the states on `R` and on the `P i` of the
plugged webs. -/
theorem IsDoubleBase.finsum_lifts_eq_sum_plugTwo [T2Space S₀] (hj : IsCutMap pr A) (hn : 0 < n)
    (hD : IsDoubleBase o ψ ψ' f f' n c₀ e₀ loc loc' δ δ' line line')
    {T : (Fin l → Fin n) → Data n k m} {T' : (Fin l → Fin n) → Data n k' m'}
    (hT : ∀ st, IsTangle (fun i => (loc i).2) line (T st))
    (hT' : ∀ st, IsTangle (fun i => (loc' i).2) line' (T' st))
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin (nE + m + m') → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hcut : IsCutDrawing A n c e)
    (hc : ∀ i t, tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) (c₀ i t) = c i t)
    (he : ∀ st J, ∀ t ∈ Icc (0 : ℝ) 1, tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ))
      (plugEdge ψ' f' (plugEdge ψ f e₀ loc δ (T st)) (IsDoubleBase.plugLoc m loc') δ' (T' st) J t) =
        e J t)
    {W : FramedWeb (𝓡∂ 2) S n} (hf : W.frames = webFrames c e)
    (hv : W.vertices = {p ∈ webVertices e | p.1 ∉ A})
    (s : Fin nE → Bool → Fin n)
    (hs : ∀ y, (∀ i, loc i ≠ y) → (∀ i, loc' i ≠ y) →
      pr (endFrame e₀ y).proj.1 ∈ (𝓡∂ 2).boundary S →
      Prod.map pr id (endFrame e₀ y).proj ∈ W.states (s y.1 y.2))
    {R : Set (S × ℝ)} {P : Fin l → S × ℝ} (hR : W.crossings A = R ∪ range P)
    (hPR : ∀ i, P i ∉ R) (hP : Function.Injective P)
    (hout : ∀ y, (∀ i, loc i ≠ y) → (∀ i, loc' i ≠ y) →
      Prod.map pr id (endFrame e₀ y).proj ∉ range P)
    (hw : ∀ st z, InnerEnd (fun i => (loc i).2) z → ((T st).endPos z).1 0 = 0 →
      ∃ i, Prod.map pr id (Prod.map ψ f (modelPoint ((T st).endPos z))) = P i ∧
        (T st).state z.1 z.2 = st i)
    (hw' : ∀ st z, InnerEnd (fun i => (loc' i).2) z → ((T' st).endPos z).1 0 = 0 →
      ∃ i, Prod.map pr id (Prod.map ψ' f' (modelPoint ((T' st).endPos z))) = P i ∧
        (T' st).state z.1 z.2 = st i)
    {M : Type*} [AddCommMonoid M] [Finite R] (g : FramedWeb (𝓡∂ 2) S₀ n → M) :
    ∑ᶠ V ∈ W.lifts pr, g V =
      ∑ᶠ σ : R → Fin n, ∑ st : Fin l → Fin n,
        g (hD.plugTwo (outerLiftStates pr R e₀ s σ) (hT st) (hT' st)) := by
  classical
  have hne : (W.lifts pr).Nonempty := hj.lifts_nonempty_of_isCutDrawing hn
    (fun i => ⟨contMDiffOn_univ.1 (hcut.circle i).1.1, continuousOn_univ.1 (hcut.circle i).1.2.1⟩)
    hcut hf hv
  obtain ⟨L, hL⟩ := hj.exists_liftsEquiv hne
  have := (hj.finite_crossings hne).to_subtype
  have := Fintype.ofFinite (W.crossings A)
  -- a choice on all crossings is one on `R` and one on the points `P i`
  have hbij : Function.Bijective (fun x : R ⊕ Fin l => (show W.crossings A from
      x.elim (fun q => ⟨q.1, hR.symm ▸ .inl q.2⟩) fun i => ⟨P i, hR.symm ▸ .inr (mem_range_self i)⟩)) := by
    constructor
    · rintro (q | i) (q' | i') h <;> simp only [Sum.elim_inl, Sum.elim_inr, Subtype.ext_iff] at h
      · rw [Subtype.ext h]
      · exact absurd (h ▸ q.2) (hPR i')
      · exact absurd (h ▸ q'.2) (hPR i)
      · rw [hP h]
    · rintro ⟨p, hp⟩
      rcases hR ▸ hp with h | ⟨i, rfl⟩
      exacts [⟨.inl ⟨p, h⟩, rfl⟩, ⟨.inr i, rfl⟩]
  let Q : (R → Fin n) × (Fin l → Fin n) ≃ (W.crossings A → Fin n) :=
    (Equiv.sumArrowEquivProdArrow R (Fin l) (Fin n)).symm.trans
      (Equiv.arrowCongr (Equiv.ofBijective _ hbij) (Equiv.refl _))
  have hQR : ∀ σ st q (h : q ∈ W.crossings A) (hq : q ∈ R), Q (σ, st) ⟨q, h⟩ = σ ⟨q, hq⟩ := by
    intro σ st q h hq
    have hx : (Equiv.ofBijective _ hbij).symm ⟨q, h⟩ = .inl ⟨q, hq⟩ := by
      rw [Equiv.symm_apply_eq]
      rfl
    simp [Q, Equiv.arrowCongr, hx, Equiv.sumArrowEquivProdArrow]
  have hQP : ∀ σ st i (h : P i ∈ W.crossings A), Q (σ, st) ⟨P i, h⟩ = st i := by
    intro σ st i h
    have hx : (Equiv.ofBijective _ hbij).symm ⟨P i, h⟩ = .inr i := by
      rw [Equiv.symm_apply_eq]
      rfl
    simp [Q, Equiv.arrowCongr, hx, Equiv.sumArrowEquivProdArrow]
  have hdis := Set.disjoint_left.1 hj.disjoint_wall_boundary
  -- each lift is a plugged web
  have key : ∀ σ st,
      (L (Q (σ, st))).1 = hD.plugTwo (outerLiftStates pr R e₀ s σ) (hT st) (hT' st) := by
    intro σ st
    have hB := hD.isBase_plug (hT st)
    have hp := hB.isWebParam_plug (hT' st)
    set E := plugEdge ψ' f' (plugEdge ψ f e₀ loc δ (T st)) (IsDoubleBase.plugLoc m loc') δ' (T' st)
      with hE
    -- the states of the web downstairs, at its ends over the boundary
    obtain ⟨sW, hsW⟩ : ∃ sW : Fin (nE + m + m') → Bool → Fin n, ∀ x i,
        (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S →
        ((endFrame e x).proj ∈ W.states i ↔ sW x.1 x.2 = i) := by
      have hex : ∀ j b, ∃ i, (endFrame e (j, b)).proj.1 ∈ (𝓡∂ 2).boundary S →
          ∀ i', ((endFrame e (j, b)).proj ∈ W.states i' ↔ i = i') := fun j b => by
        by_cases hb : (endFrame e (j, b)).proj.1 ∈ (𝓡∂ 2).boundary S
        · obtain ⟨i, hi, hu⟩ :=
            W.existsUnique_states (FramedWeb.endFrame_mem_carrier hf (j, b)) hb
          exact ⟨i, fun _ i' => ⟨fun h => (hu i' h).symm, fun h => h ▸ hi⟩⟩
        · exact ⟨⟨0, hn⟩, fun h => absurd h hb⟩
      choose sW hsW using hex
      exact ⟨sW, fun x i hb => hsW x.1 x.2 hb i⟩
    obtain ⟨h1, h2, h3⟩ := hj.liftsEquiv_apply_eq_of_drawing hcut hf hv hsW
      (fun j => (hp.2.1 j).1.2.1) hc (fun j t ht => he st j t ht) L hL (Q (σ, st))
    refine FramedWeb.ext h1 h2 (h3.trans (webStates_congr fun x hb => ?_))
    have hπ : Prod.map pr id (endFrame E x).proj = (endFrame e x).proj :=
      congrArg Bundle.TotalSpace.proj (he st x.1 _ (endTime_mem x.2))
    -- the end of a tangle on a wall
    have hinner : ∀ i (v : Fin n), Prod.map pr id (endFrame E x).proj = P i → v = st i →
        liftStates A W e sW (Q (σ, st)) x.1 x.2 = v := by
      intro i v hi hv'
      have hc' : P i ∈ W.crossings A := hR.symm ▸ .inr (mem_range_self i)
      have hc'' : (endFrame e (x.1, x.2)).proj = P i := hπ.symm.trans hi
      rw [liftStates, dif_pos (hc''.symm ▸ hc'), hv']
      simp only [hc'']
      exact hQP σ st i _
    rcases IsBase.plug_end_cases (IsDoubleBase.plugLoc m loc') x with ⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩
    · rw [IsBase.plugState_outer hy]
      rcases IsBase.plug_end_cases loc y with ⟨y', hy', rfl⟩ | ⟨z, hz, rfl⟩
      · have hy2 : ∀ i, loc' i ≠ y' := fun i hi => hy i (by simp [IsDoubleBase.plugLoc, hi])
        have heq : endFrame E (Fin.castAdd m' (Fin.castAdd m y'.1), y'.2) = endFrame e₀ y' :=
          (hB.endFrame_plug_outer (hT' st) hy).trans (hD.fst.endFrame_plug_outer (hT st) hy')
        rw [IsBase.plugState_outer hy']
        rw [heq] at hb hπ
        unfold liftStates outerLiftStates
        by_cases hA : pr (endFrame e₀ y').proj.1 ∈ A
        · have hc' : (endFrame e (Fin.castAdd m' (Fin.castAdd m y'.1), y'.2)).proj ∈
              W.crossings A := ⟨FramedWeb.endFrame_mem_carrier hf _, by rw [← hπ]; exact hA⟩
          have hq : Prod.map pr id (endFrame e₀ y').proj ∈ R := by
            have h4 := hc'
            rw [← hπ, hR] at h4
            exact h4.resolve_right (hout y' hy' hy2)
          rw [dif_pos hc', dif_pos hq]
          simp only [← hπ]
          exact hQR σ st _ _ hq
        · have hc' : (endFrame e (Fin.castAdd m' (Fin.castAdd m y'.1), y'.2)).proj ∉
              W.crossings A := fun h => hA (by have := h.2; rwa [← hπ] at this)
          have hq : Prod.map pr id (endFrame e₀ y').proj ∉ R := fun h => hA
            (show Prod.map pr id (endFrame e₀ y').proj ∈ W.crossings A from hR.symm ▸ .inl h).2
          rw [dif_neg hc', dif_neg hq]
          have hbS : pr (endFrame e₀ y').proj.1 ∈ (𝓡∂ 2).boundary S :=
            ((hj.mem_boundary_iff _).1 hb).resolve_right hA
          exact (hsW _ _ (by rw [← hπ]; exact hbS)).1 (hπ ▸ hs y' hy' hy2 hbS)
      · have heq : endFrame E (Fin.castAdd m' (pieceEdge loc z.1), z.2) =
            endFrame (plugEdge ψ f e₀ loc δ (T st)) (pieceEdge loc z.1, z.2) :=
          hB.endFrame_plug_outer (hT' st) hy
        rw [hD.fst.plugState_inner hz]
        rw [heq, hD.fst.endFrame_plug_inner hz] at hb
        have h0 := (wallChart_mem_boundary_iff hD.fst.halfDisc
          ((hT st).zero_le _ (endTime_mem z.2))).1 hb
        obtain ⟨i, hi, hi'⟩ := hw st z hz h0
        refine hinner i _ ?_ hi'
        rw [heq, hD.fst.endFrame_plug_inner hz]
        exact hi
    · rw [hB.plugState_inner hz]
      rw [hB.endFrame_plug_inner hz] at hb
      have h0 := (wallChart_mem_boundary_iff hD.snd.halfDisc
        ((hT' st).zero_le _ (endTime_mem z.2))).1 hb
      obtain ⟨i, hi, hi'⟩ := hw' st z hz h0
      refine hinner i _ ?_ hi'
      rw [hB.endFrame_plug_inner hz]
      exact hi
  have := Fintype.ofFinite R
  rw [← finsum_set_coe_eq_finsum_mem, ← finsum_comp_equiv L, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, ← Q.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun st _ => congrArg g (key σ st)

end WallTangle

end Skein
