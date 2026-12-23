/-
Moves at a wall between plugged webs.
-/
import Canon.Lemmas.Skein.SLnCut.PlugWeb
import Canon.Lemmas.Skein.SLnCut.SubBox

/-!
# Moves at a wall between plugged webs

Tangles that are the pictures of a move in a sub-box and agree outside it give a move between
the plugged webs.

## Main results

* `Skein.WallTangle.IsBase.isWallMove_plug`: the move.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n k m nC nE : ℕ}

/-- The points of a web outside its windows. -/
def outerPoints (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (loc : Fin k → Fin nE × Bool) (δ : Fin k → ℝ) : Set (S × ℝ) :=
  {p | (∃ i t, (c i t).proj = p) ∨
    ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, IsOuterTime loc δ j t ∧ (e j t).proj = p}

namespace IsBase

variable {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc : Fin k → Fin nE × Bool} {δ : Fin k → ℝ} {line : Fin k → ℝ} {T : Data n k m}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- An outer framed point sits at an outer point. -/
theorem fst_mem_outerPoints {x : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hx : x ∈ outerFrames c e loc δ) : x.1 ∈ outerPoints c e loc δ := by
  rcases hx with hx | hx
  · obtain ⟨i, t, -, a, b, d, -, -, rfl⟩ := mem_iUnion.1 hx
    exact .inl ⟨i, t, rfl⟩
  · obtain ⟨j, hx⟩ := mem_iUnion.1 hx
    obtain ⟨t, ⟨ht, ho⟩, a, b, d, -, -, rfl⟩ := mem_iUnion₂.1 hx
    exact .inr ⟨j, t, ht, ho, rfl⟩

/-- The old web outside the windows meets the box only on its far side. -/
theorem eq_three_of_mem_outerPoints (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) {x : ModelVec} (hx : x ∈ box)
    (h : Prod.map ψ f (modelPoint x) ∈ outerPoints c e loc δ) : x.1 0 = 3 := by
  rcases h with ⟨i, t, h⟩ | ⟨j, t, ht, ho, h⟩
  · exact absurd h (hB.circle_notMem_box i t x hx)
  obtain ⟨i, b, hl, hd⟩ := hB.edge_mem_box j t ht x hx h
  obtain ⟨rfl, rfl⟩ : j = (loc i).1 ∧ b = (loc i).2 := by simp [hl]
  have hd' : depth (loc i).2 t = 3 * δ i / 4 := le_antisymm hd (ho i _ rfl)
  have hle : depth (loc i).2 t ≤ δ i := by linarith [hB.pos i]
  have hw : windowTime (loc i).2 (δ i) t ∈ Icc (0 : ℝ) 1 :=
    windowTime_mem (hB.pos i) ((mem_windowSet (by linarith [hB.lt_half i])).2 ⟨ht, hle⟩)
  have h34 : depth (loc i).2 (windowTime (loc i).2 (δ i) t) = 3 / 4 := by
    rw [depth_windowTime (hB.pos i), hd']
    field_simp [(hB.pos i).ne']
  rw [← hB.windowEdge_of_outer hT ht ho, hB.windowEdge_of_le hle] at h
  rw [← wallChart_injOn hB.halfDisc hB.height (hT.mem_box_inl i _ hw h34.le) hx h,
    (hT.germ i _ hw h34.ge).1]
  show 4 * depth (loc i).2 (windowTime (loc i).2 (δ i) t) = 3
  rw [h34]
  norm_num

/-- A point of a tangle is in the box or goes to a point of the old web outside the windows. -/
theorem pos_mem_box_or (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) (a : Fin k ⊕ Fin m) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    T.pos a τ ∈ box ∨ Prod.map ψ f (modelPoint (T.pos a τ)) ∈ outerPoints c e loc δ := by
  rcases a with i | a
  · rcases le_total (depth (loc i).2 τ) (3 / 4) with h | h
    · exact .inl (hT.mem_box_inl i τ hτ h)
    · obtain ⟨ht, hd⟩ := (mem_windowSet (b := (loc i).2) (δ := δ i) (by linarith [hB.lt_half i])).1
        (edgeTime_mem (hB.pos i) hτ)
      have hd3 : 3 * δ i / 4 ≤ depth (loc i).2 (edgeTime (loc i).2 (δ i) τ) := by
        have := depth_windowTime (b := (loc i).2) (t := edgeTime (loc i).2 (δ i) τ) (hB.pos i)
        rw [windowTime_edgeTime (hB.pos i)] at this
        rw [this, le_div_iff₀ (hB.pos i)] at h
        linarith
      have ho : IsOuterTime loc δ (loc i).1 (edgeTime (loc i).2 (δ i) τ) := by
        intro i' b hl
        by_cases hb : b = (loc i).2
        · subst hb
          obtain rfl := hB.loc_injective (hl.trans (Prod.mk.eta (p := loc i)))
          exact hd3
        · revert hd hd3 hb
          cases b <;> cases (loc i).2 <;> simp [depth] <;> intros <;>
            linarith [hB.lt_half i, hB.pos i, hB.lt_half i', hB.pos i']
      refine .inr (.inr ⟨(loc i).1, _, ht, ho, ?_⟩)
      rw [← hB.windowEdge_of_outer hT ht ho, hB.windowEdge_of_le hd,
        windowTime_edgeTime (hB.pos i)]
      rfl
  · exact .inl (hT.mem_box_inr a τ hτ)

omit [FiniteDimensional ℝ E] in
/-- An end outside the base sits at an outer point. -/
theorem endFrame_mem_outerPoints (hB : IsBase o ψ f n c e loc δ line) {y : Fin nE × Bool}
    (hy : ∀ i, loc i ≠ y) : (endFrame e y).proj ∈ outerPoints c e loc δ :=
  .inr ⟨y.1, _, endTime_mem y.2, hB.isOuterTime_endTime hy, rfl⟩

/-- The image of a sub-box meets the plugged web in the image of the part of the tangle there. -/
theorem inter_subBox (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) (B : SubBox) {X : Type*}
    {g : X → EuclideanHalfSpace 2 × ℝ} {A : Set X}
    {O : Set (S × ℝ)} (hO : O ⊆ outerPoints c e loc δ)
    (hA : ∀ x ∈ A, g x ∈ modelPoint '' box ∨ Prod.map ψ f (g x) ∈ outerPoints c e loc δ)
    {p : S × ℝ} (hp : p ∈ Prod.map ψ f ∘ B.map '' standardHalfBall) :
    p ∉ O ∧ ∀ x ∈ A, Prod.map ψ f (g x) = p → g x ∈ B.map '' standardHalfBall := by
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨v, ⟨hl, hh, h0, h3⟩, hv⟩ := B.image_standardHalfBall_subset ⟨q, hq, rfl⟩
  have hvb : v ∈ box := ⟨h0, hl, hh⟩
  have hne : Prod.map ψ f (B.map q) ∉ outerPoints c e loc δ := fun h => by
    rw [← hv] at h
    exact h3.ne (hB.eq_three_of_mem_outerPoints hT hvb h)
  refine ⟨fun h => hne (hO h), fun x hx he => ?_⟩
  rcases hA x hx with ⟨w, hw, hgw⟩ | h
  · refine ⟨q, hq, ?_⟩
    rw [Function.comp_apply, ← hgw, ← hv] at he
    rw [← hgw, ← hv, wallChart_injOn hB.halfDisc hB.height hw hvb he]
  · rw [he] at h
    exact absurd h hne

/-- Tangles which are the pictures of a move in a sub-box and agree outside it, with no other
ends at heights between, give a move between the plugged webs. -/
theorem isWallMove_plug (hB : IsBase o ψ f n c e loc δ line) (s : Fin nE → Bool → Fin n)
    {ι : Type*} {m : ι → ℕ} {T : ∀ i, Data n k (m i)}
    (hT : ∀ i, IsTangle (fun j => (loc j).2) line (T i)) (B : SubBox)
    {A : ι → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    {V : ι → Set (EuclideanHalfSpace 2 × ℝ)} {P : ι → Fin n → Set (EuclideanHalfSpace 2 × ℝ)}
    (hA : ∀ i, frames (T i) ∩ pairsOver (B.map '' standardHalfBall) =
      tangentPairMap B.map '' (A i ∩ pairsOver standardHalfBall))
    (hV : ∀ i, vertices (fun j => (loc j).2) (T i) ∩ B.map '' standardHalfBall =
      B.map '' (V i ∩ standardHalfBall))
    (hP : ∀ i l, states (fun j => (loc j).2) (T i) l ∩ B.map '' standardHalfBall =
      B.map '' (P i l ∩ standardHalfBall))
    (hA' : ∀ i j, frames (T i) \ pairsOver (B.map '' standardHalfBall) =
      frames (T j) \ pairsOver (B.map '' standardHalfBall))
    (hV' : ∀ i j, vertices (fun j => (loc j).2) (T i) \ B.map '' standardHalfBall =
      vertices (fun j => (loc j).2) (T j) \ B.map '' standardHalfBall)
    (hP' : ∀ i j l, states (fun j => (loc j).2) (T i) l \ B.map '' standardHalfBall =
      states (fun j => (loc j).2) (T j) l \ B.map '' standardHalfBall)
    (hend : ∀ i z, InnerEnd (fun j => (loc j).2) z → ((T i).endPos z).1 0 = 0 →
      modelPoint ((T i).endPos z) ∈ B.map '' standardHalfBall ∨
        ((T i).endPos z).2 ∉ Icc (B.toHeight (-1)) (B.toHeight 1)) :
    FramedWeb.IsWallMove o (fun i => hB.plug s (hT i)) A V P := by
  set Φ := Prod.map ψ f
  set K := B.map '' standardHalfBall
  have hcomp : Prod.map (ψ ∘ B.toHalf) (f ∘ B.toHeight) = Φ ∘ B.map :=
    (Prod.map_comp_map _ _ _ _).symm
  have hchain : ∀ Q : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)),
      tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) (Φ ∘ B.map) '' Q =
        tangentPairMap Φ '' (tangentPairMap B.map '' Q) := fun Q => by
    rw [image_image]
    refine image_congr fun x _ => tangentPair_ext rfl ?_ ?_ <;>
    · rw [mfderiv_comp _ ((contMDiff_wallChart hB.halfDisc hB.height).mdifferentiableAt (by simp))
        (B.contMDiff_map.mdifferentiableAt (by simp))]
      rfl
  have hfr : ∀ i, ∀ x ∈ frames (T i),
      x.1 ∈ modelPoint '' box ∨ Φ x.1 ∈ outerPoints c e loc δ := by
    intro i x hx
    obtain ⟨a, τ, hτ, u, v, w, -, -, rfl⟩ := mem_iUnion.1 hx
    exact (hB.pos_mem_box_or (hT i) a hτ).imp (fun h => ⟨_, h, rfl⟩) id
  have hendb : ∀ i z, InnerEnd (fun j => (loc j).2) z → modelPoint ((T i).endPos z) ∈
      modelPoint '' box := fun i z hz => ⟨_, pos_mem_box (hT i) (isCore_endTime hz), rfl⟩
  have houtV : outerVertices e loc ⊆ outerPoints c e loc δ := by
    rintro _ ⟨-, y, hy, rfl⟩
    exact hB.endFrame_mem_outerPoints hy
  have houtS : ∀ l, outerStates e s loc l ⊆ outerPoints c e loc δ := by
    rintro l _ ⟨-, y, hy, rfl, -⟩
    exact hB.endFrame_mem_outerPoints hy
  have hinter : ∀ (i : ι) (O : Set (S × ℝ)) (Q : Set (EuclideanHalfSpace 2 × ℝ)),
      O ⊆ outerPoints c e loc δ → Q ⊆ modelPoint '' box →
      (O ∪ Φ '' Q) ∩ Φ ∘ B.map '' standardHalfBall = Φ '' (Q ∩ K) := by
    intro i O Q hO hQ
    refine subset_antisymm ?_ ?_
    · rintro p ⟨hp | ⟨q, hq, rfl⟩, hK⟩
      · exact absurd hp ((hB.inter_subBox (hT i) B (A := (∅ : Set Unit))
          (g := fun _ => (halfPoint 0 0, 0)) hO (fun _ h => h.elim) hK).1)
      · exact ⟨q, ⟨hq, (hB.inter_subBox (hT i) B (g := id) hO (fun x hx => .inl (hQ hx)) hK).2 q hq
          rfl⟩, rfl⟩
    · rintro _ ⟨q, ⟨hq, r, hr, rfl⟩, rfl⟩
      exact ⟨.inr ⟨_, hq, rfl⟩, r, hr, rfl⟩
  have hdiff : ∀ (O : Set (S × ℝ)) (Q Q' : Set (EuclideanHalfSpace 2 × ℝ)), Q \ K ⊆ Q' →
      (O ∪ Φ '' Q) \ (Φ ∘ B.map '' standardHalfBall) ⊆
        (O ∪ Φ '' Q') \ (Φ ∘ B.map '' standardHalfBall) := by
    rintro O Q Q' h p ⟨hp | ⟨q, hq, rfl⟩, hK⟩
    · exact ⟨.inl hp, hK⟩
    · exact ⟨.inr ⟨q, h ⟨hq, fun ⟨r, hr, hrq⟩ => hK ⟨r, hr, congrArg Φ hrq⟩⟩, rfl⟩, hK⟩
  refine ⟨ψ ∘ B.toHalf, f ∘ B.toHeight, B.isOrientedHalfDisc hB.halfDisc,
    B.isHeightChange hB.height, fun i => ?_, fun i j => ?_, fun i => ?_⟩
  · simp only [FramedWeb.HasPicture, plug, hcomp, hB.webFrames_plug (hT i),
      hB.webVertices_plug (hT i), hB.webStates_plug (hT i)]
    refine ⟨?_, ?_, fun l => ?_⟩
    · rw [hchain, ← hA i]
      refine subset_antisymm ?_ ?_
      · rintro x ⟨hx | ⟨y, hy, rfl⟩, hK⟩
        · exact absurd (fst_mem_outerPoints hx) ((hB.inter_subBox (hT i) B (A := (∅ : Set Unit))
            (g := fun _ => (halfPoint 0 0, 0)) subset_rfl (fun _ h => h.elim) hK).1)
        · exact ⟨y, ⟨hy, (hB.inter_subBox (hT i) B (g := Sigma.fst) subset_rfl (hfr i) hK).2 y
            hy rfl⟩,
            rfl⟩
      · rintro _ ⟨y, ⟨hy, r, hr, hry⟩, rfl⟩
        exact ⟨.inr ⟨y, hy, rfl⟩, r, hr, congrArg Φ hry⟩
    · rw [hinter i _ _ houtV (by rintro _ ⟨z, hz, -, rfl⟩; exact hendb i z hz),
        hV i, image_image]
      rfl
    · rw [hinter i _ _ (houtS l) (by rintro _ ⟨z, hz, -, rfl, -⟩; exact hendb i z hz),
        hP i l, image_image]
      rfl
  · simp only [FramedWeb.AgreeOutside, plug, hcomp, hB.webFrames_plug (hT _),
      hB.webVertices_plug (hT _), hB.webStates_plug (hT _)]
    refine ⟨?_, ?_, fun l => ?_⟩
    · have key : ∀ i j, (outerFrames c e loc δ ∪ tangentPairMap Φ '' frames (T i)) \
          pairsOver (Φ ∘ B.map '' standardHalfBall) ⊆
          outerFrames c e loc δ ∪ tangentPairMap Φ '' frames (T j) := by
        rintro i j x ⟨hx | ⟨y, hy, rfl⟩, hK⟩
        · exact .inl hx
        · refine .inr ⟨y, ?_, rfl⟩
          exact ((hA' i j).subset ⟨hy, fun ⟨r, hr, hry⟩ => hK ⟨r, hr, congrArg Φ hry⟩⟩).1
      exact subset_antisymm (fun x hx => ⟨key i j hx, hx.2⟩) fun x hx => ⟨key j i hx, hx.2⟩
    · exact subset_antisymm (hdiff _ _ _ ((hV' i j).subset.trans sdiff_subset))
        (hdiff _ _ _ ((hV' j i).subset.trans sdiff_subset))
    · exact subset_antisymm (hdiff _ _ _ ((hP' i j l).subset.trans sdiff_subset))
        (hdiff _ _ _ ((hP' j i l).subset.trans sdiff_subset))
  · simp only [plug, FramedWeb.carrier, hcomp]
    rintro p ⟨⟨x, hx, rfl⟩, hK⟩ hbd hc q rfl q' rfl
    rcases mem_iUnion.1 (hx.resolve_left fun hx => by
      obtain ⟨i, t, -, u, v, w, -, -, rfl⟩ := mem_iUnion.1 hx
      exact Set.disjoint_left.1 I.disjoint_interior_boundary ((hB.param.1 i).2.2 t) hbd)
      with ⟨J, t, ht, u, v, w, -, -, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ b, t = endTime b := by
      by_contra hne
      simp only [not_exists] at hne
      exact Set.disjoint_left.1 I.disjoint_interior_boundary
        ((hB.isWebParam_plug (hT i)).2.1 J |>.2 t
          ⟨lt_of_le_of_ne ht.1 (Ne.symm (hne false)), lt_of_le_of_ne ht.2 (hne true)⟩) hbd
    have hc0 : connectedComponentIn (I.boundary S) ((ψ ∘ B.toHalf) 0) =
        connectedComponentIn (I.boundary S) (ψ 0) := by
      have h00 : (B.toHalf 0).1 0 = 0 := by
        show B.lam * (0 : ℝ) = 0
        exact mul_zero _
      have h := connectedComponentIn_wallChart hB.halfDisc (x := ((B.toHalf 0).1, 0)) h00
      rwa [show (modelPoint ((B.toHalf 0).1, (0 : ℝ))).1 = B.toHalf 0 from
        congrArg Prod.fst (modelPoint_coe (B.toHalf 0, (0 : ℝ)))] at h
    have hIcc : ∀ h : ℝ, h ∈ Icc (f (B.toHeight (-1))) (f (B.toHeight 1)) →
        ∃ r ∈ Icc (B.toHeight (-1)) (B.toHeight 1), f r = h := fun h hh =>
      intermediate_value_Icc (by
        have := B.nu_pos
        simp only [SubBox.toHeight]
        linarith) hB.height.1.continuous.continuousOn hh
    intro hmem
    obtain ⟨r, hr, hfr'⟩ := hIcc _ hmem
    rcases plug_end_cases loc (J, b) with ⟨y, hy, heq⟩ | ⟨z, hz, heq⟩
    · have hp : endFrame (plugEdge ψ f e loc δ (T i)) (J, b) = endFrame e y := by
        rw [heq]
        exact hB.endFrame_plug_outer (hT i) hy
      change f r = (endFrame (plugEdge ψ f e loc δ (T i)) (J, b)).proj.2 at hfr'
      change (endFrame (plugEdge ψ f e loc δ (T i)) (J, b)).proj.1 ∈ _ at hbd
      change connectedComponentIn _ (endFrame (plugEdge ψ f e loc δ (T i)) (J, b)).proj.1 = _
        at hc
      rw [hp] at hfr' hbd hc
      refine hB.height_notMem y hy hbd (hc.trans hc0) ⟨r, ?_, hfr'⟩
      have h1 := B.nu_le
      have h2 := B.nu_pos
      simp only [SubBox.toHeight, mem_Icc] at hr ⊢
      constructor <;> linarith [le_abs_self B.h₀, neg_abs_le B.h₀, hr.1, hr.2]
    · have hp : endFrame (plugEdge ψ f e loc δ (T i)) (J, b) =
          pieceCurve ψ f (T i) z.1 (endTime z.2) := by
        rw [heq]
        exact hB.endFrame_plug_inner hz
      change f r = (endFrame (plugEdge ψ f e loc δ (T i)) (J, b)).proj.2 at hfr'
      change (endFrame (plugEdge ψ f e loc δ (T i)) (J, b)).proj.1 ∈ _ at hbd
      change (endFrame (plugEdge ψ f e loc δ (T i)) (J, b)).proj ∉ _ at hK
      rw [hp] at hfr' hbd hK
      have h0 := (wallChart_mem_boundary_iff hB.halfDisc
        ((hT i).zero_le _ (endTime_mem z.2))).1 hbd
      rcases hend i z hz h0 with ⟨w', hw', hw''⟩ | hnot
      · exact hK ⟨w', hw', congrArg Φ hw''⟩
      · exact hnot ((strictMono_of_deriv_pos hB.height.2).injective hfr' ▸ hr)

end IsBase

end WallTangle

end Skein
