/-
Windows of a plugged drawing in a smaller half-box at the same wall.
-/
import Canon.Lemmas.Skein.SLnCut.PlugMove
import Canon.Lemmas.Skein.SLnCut.Staged

/-!
# Windows in a smaller half-box

If near the wall a tangle consists of level legs of a smaller half-box, the plugged drawing has
windows at this half-box, and plugging other level legs there gives the web with the tangle
changed near the wall.  So the statements about level legs apply to tangles that turn back.

## Main definitions

* `Skein.WallTangle.IsNestable`: a tangle that is level in a sub-box.

## Main results

* `Skein.WallTangle.IsNestable.isBase`: the windows in the sub-box.
* `Skein.WallTangle.IsNestable.plug_nest`: plugging level legs there.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

variable {n k k' m nC nE : ℕ}

/-- Inside the sub-box `Λ`, with the windows of lengths `η i` at the ends `wend i` of its pieces,
the tangle `T` consists of level legs on the lines `line i` at the heights `h i`, and these are
all its ends on the wall. -/
structure IsNestable (side : Fin k → Bool) (T : Data n k m) (Λ : SubBox)
    (wend : Fin k' → (Fin k ⊕ Fin m) × Bool) (η line h : Fin k' → ℝ) : Prop where
  inner : ∀ i, InnerEnd side (wend i)
  injective : Function.Injective wend
  eta_pos : ∀ i, 0 < η i
  eta_lt : ∀ i, η i < 1 / 2
  line_le : ∀ i, |line i| ≤ 3
  height_le : ∀ i, |h i| ≤ 3
  /-- In the windows the pieces are level legs of the sub-box. -/
  near : ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, depth (wend i).2 τ ≤ η i →
    T.pos (wend i).1 τ = Λ.toModel
        (stagePoint (fun _ => line i) (fun _ => h i) (line i) (4 * (depth (wend i).2 τ / η i))) ∧
      T.framing (wend i).1 τ = (0, 1)
  /-- The pieces meet the sub-box in the windows only. -/
  far : ∀ a, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ box, T.pos a τ = Λ.toModel x →
    ∃ i b, wend i = (a, b) ∧ depth b τ ≤ 3 * η i / 4
  /-- The windows are at all ends on the wall. -/
  wall : ∀ x, InnerEnd side x → (T.endPos x).1 0 = 0 → ∃ i, wend i = x

/-- The windows in a sub-box of the plugged drawing. -/
def nestLoc (loc : Fin k → Fin nE × Bool) (wend : Fin k' → (Fin k ⊕ Fin m) × Bool) (i : Fin k') :
    Fin (nE + m) × Bool :=
  (pieceEdge loc (wend i).1, (wend i).2)

/-- The lengths of these windows. -/
def nestLen (δ : Fin k → ℝ) (wend : Fin k' → (Fin k ⊕ Fin m) × Bool) (η : Fin k' → ℝ)
    (i : Fin k') : ℝ :=
  η i / pieceRate δ (wend i).1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc : Fin k → Fin nE × Bool} {δ : Fin k → ℝ} {line : Fin k → ℝ}
  {T T' : Data n k m} {Λ : SubBox} {wend : Fin k' → (Fin k ⊕ Fin m) × Bool}
  {η line' h h' : Fin k' → ℝ}

omit [FiniteDimensional ℝ E] in
/-- The points of a window of the plugged drawing in the sub-box come from the tangle. -/
theorem IsNestable.window_pieceTime (hN : IsNestable (fun i => (loc i).2) T Λ wend η line' h)
    (hB : IsBase o ψ f n c e loc δ line) (i : Fin k') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hd : depth (wend i).2 t ≤ nestLen δ wend η i) :
    ∃ τ ∈ Icc (0 : ℝ) 1, depth (wend i).2 τ ≤ η i ∧ t = pieceTime loc δ (wend i).1 τ ∧
      depth (wend i).2 t / nestLen δ wend η i = depth (wend i).2 τ / η i := by
  have hη := hN.eta_lt i
  have hη0 := hN.eta_pos i
  have hin := hN.inner i
  obtain ⟨a, b, hw⟩ : ∃ a b, wend i = (a, b) := ⟨_, _, rfl⟩
  rw [hw] at hin hd ⊢
  simp only [nestLen, hw] at hd ⊢
  rcases a with l | a
  · obtain rfl : b = (loc l).2 := hin
    have hδ := hB.pos l
    simp only [pieceRate, Sum.elim_inl, div_inv_eq_mul] at hd ⊢
    have hle : depth (loc l).2 t ≤ δ l := hd.trans (by nlinarith)
    refine ⟨windowTime (loc l).2 (δ l) t,
      windowTime_mem hδ ((mem_windowSet (by linarith [hB.lt_half l])).2 ⟨ht, hle⟩), ?_,
      (edgeTime_windowTime hδ).symm, ?_⟩
    · rw [depth_windowTime hδ, div_le_iff₀ hδ]
      exact hd
    · rw [depth_windowTime hδ, div_div, mul_comm]
  · simp only [pieceRate, Sum.elim_inr, div_one] at hd ⊢
    exact ⟨t, ht, hd, rfl, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- For a sub-box of speed one, level pieces there are level pieces of the composed half-disc and
heights. -/
theorem pieceCurve_eq_of_level (hΛ : Λ.nu = 1) (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {x : ModelVec} (hx : 0 ≤ x.1 0) :
    tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map ψ f)
        ⟨modelPoint (Λ.toModel x), ((0, 1) : ModelVec)⟩ =
      tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
        (Prod.map (ψ ∘ Λ.toHalf) (f ∘ Λ.toHeight)) ⟨modelPoint x, ((0, 1) : ModelVec)⟩ := by
  rw [show Prod.map (ψ ∘ Λ.toHalf) (f ∘ Λ.toHeight) = Prod.map ψ f ∘ Λ.map from rfl,
    tangentMap_comp_at _ ((contMDiff_wallChart hψ hf).mdifferentiableAt (by simp))
      (Λ.contMDiff_map.mdifferentiableAt (by simp))]
  refine congrArg _ ?_
  have hd := Λ.mfderiv_map hx ((0, 1) : ModelVec)
  rw [show Λ.linear (0, 1) = ((0, 1) : ModelVec) by
    refine Prod.ext ?_ (by simp [SubBox.linear, hΛ])
    ext l; fin_cases l <;> simp [SubBox.linear]] at hd
  refine Eq.symm ?_
  refine Bundle.TotalSpace.ext (Λ.map_modelPoint hx) ?_
  exact heq_of_eq hd

/-- In the windows of the sub-box the plugged drawing consists of the level legs. -/
theorem IsNestable.plugEdge_window (hN : IsNestable (fun i => (loc i).2) T Λ wend η line' h)
    (hΛ : Λ.nu = 1) (hB : IsBase o ψ f n c e loc δ line) (i : Fin k') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hd : depth (wend i).2 t ≤ nestLen δ wend η i) :
    plugEdge ψ f e loc δ T (nestLoc loc wend i).1 t =
      tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
        (Prod.map (ψ ∘ Λ.toHalf) (f ∘ Λ.toHeight))
        ⟨modelPoint (stagePoint (fun _ => line' i) (fun _ => h i) (line' i)
          (4 * (depth (wend i).2 t / nestLen δ wend η i))), ((0, 1) : ModelVec)⟩ := by
  obtain ⟨τ, hτ, hτd, rfl, hq⟩ := hN.window_pieceTime hB i ht hd
  obtain ⟨h1, h2⟩ := hN.near i τ hτ hτd
  show plugEdge ψ f e loc δ T (pieceEdge loc (wend i).1) _ = _
  rw [hB.plugEdge_pieceEdge _ hτ, hq, ← pieceCurve_eq_of_level hΛ hB.halfDisc hB.height]
  · unfold pieceCurve Data.curve modelCurve
    rw [h1, h2]
  · exact mul_nonneg (by norm_num) (div_nonneg (depth_mem hτ).1 (hN.eta_pos i).le)

/-- A tangle which is level in a sub-box gives windows in this sub-box. -/
theorem IsNestable.isBase (hN : IsNestable (fun i => (loc i).2) T Λ wend η line' h)
    (hΛ : Λ.nu = 1) (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) :
    IsBase o (ψ ∘ Λ.toHalf) (f ∘ Λ.toHeight) n c (plugEdge ψ f e loc δ T) (nestLoc loc wend)
      (nestLen δ wend η) line' where
  param := hB.isWebParam_plug hT
  halfDisc := Λ.isOrientedHalfDisc hB.halfDisc
  height := Λ.isHeightChange hB.height
  loc_injective i i' hii := hN.injective (hB.pieceEdge_injOn (hN.inner i) (hN.inner i') hii)
  pos i := div_pos (hN.eta_pos i) (hB.pieceRate_pos _)
  lt_half i := by
    have h1 := hN.eta_lt i
    have h2 := hN.eta_pos i
    rw [nestLen]
    rcases (wend i).1 with l | a
    · simp only [pieceRate, Sum.elim_inl, div_inv_eq_mul]
      nlinarith [hB.lt_half l, hB.pos l]
    · simp only [pieceRate, Sum.elim_inr, div_one]
      exact h1
  germ i t ht h3 h1 := by
    have hp : 0 < nestLen δ wend η i := div_pos (hN.eta_pos i) (hB.pieceRate_pos _)
    have h34 : 3 ≤ 4 * (depth (wend i).2 t / nestLen δ wend η i) := by
      have : (3 : ℝ) / 4 ≤ depth (wend i).2 t / nestLen δ wend η i := by
        rw [le_div_iff₀ hp]
        linarith [show 3 * nestLen δ wend η i / 4 ≤ depth (wend i).2 t from h3]
      linarith
    rw [hN.plugEdge_window hΛ hB i ht h1]
    refine congrArg _ ?_
    rw [stagePoint, stageY_of_ge (by linarith), stageH_of_ge (by linarith)]
    rfl
  edge_mem_box J t ht x hx he := by
    obtain ⟨hxb, hx3⟩ := Λ.toModel_mem_box hx
    have hp : Prod.map (ψ ∘ Λ.toHalf) (f ∘ Λ.toHeight) (modelPoint x) =
        Prod.map ψ f (modelPoint (Λ.toModel x)) :=
      congrArg (Prod.map ψ f) (Λ.map_modelPoint hx.1)
    rw [hp] at he
    rcases hB.plug_time_cases J ht with ⟨j, rfl, ho⟩ | ⟨a, τ, hc, rfl, rfl⟩
    · rw [IsBase.plugEdge_castAdd, hB.windowEdge_of_outer hT ht ho] at he
      exact absurd (hB.eq_three_of_mem_outerPoints hT hxb (.inr ⟨j, t, ht, ho, he⟩)) hx3.ne
    · rw [hB.plugEdge_pieceEdge a (IsBase.isCore_mem hc)] at he
      obtain ⟨i, b, hw, hd⟩ := hN.far a τ (IsBase.isCore_mem hc) x hx
        (wallChart_injOn hB.halfDisc hB.height (IsBase.pos_mem_box hT hc) hxb he)
      refine ⟨i, b, by simp [nestLoc, hw], ?_⟩
      have hin := hN.inner i
      rw [hw] at hin
      simp only [nestLen, hw]
      rcases a with l | a
      · obtain rfl : b = (loc l).2 := hin
        have h1 := depth_windowTime (b := (loc l).2) (t := edgeTime (loc l).2 (δ l) τ) (hB.pos l)
        rw [windowTime_edgeTime (hB.pos l), eq_div_iff (hB.pos l).ne'] at h1
        simp only [pieceTime, pieceRate, Sum.elim_inl, div_inv_eq_mul]
        rw [← h1]
        nlinarith [hB.pos l]
      · simp only [pieceTime, pieceRate, Sum.elim_inr, div_one]
        exact hd
  window_mem_box i := by
    refine ⟨stagePoint (fun _ => line' i) (fun _ => h i) (line' i) 0,
      ⟨le_rfl, fun l => ?_, ?_⟩, ?_⟩
    · fin_cases l
      · show |(0 : ℝ)| ≤ 3
        norm_num
      · show |stageY (fun _ => line' i) (line' i) 0| ≤ 3
        rw [stageY_of_le zero_le_one]
        exact hN.line_le i
    · show |stageH (fun _ => h i) 0| ≤ 3
      rw [stageH_of_le (by norm_num)]
      exact hN.height_le i
    · show (plugEdge ψ f e loc δ T (nestLoc loc wend i).1 (endTime (wend i).2)).proj = _
      rw [hN.plugEdge_window hΛ hB i (endTime_mem _)
        (by rw [depth_endTime]; exact (div_pos (hN.eta_pos i) (hB.pieceRate_pos _)).le),
        depth_endTime, zero_div, mul_zero]
      rfl
  circle_notMem_box j t x hx := by
    rw [show Prod.map (ψ ∘ Λ.toHalf) (f ∘ Λ.toHeight) (modelPoint x) =
        Prod.map ψ f (modelPoint (Λ.toModel x)) from
          congrArg (Prod.map ψ f) (Λ.map_modelPoint hx.1)]
    exact hB.circle_notMem_box j t _ (Λ.toModel_mem_box hx).1
  height_notMem x hx hbd hc := by
    rcases IsBase.plug_end_cases loc x with ⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩
    · rw [hB.endFrame_plug_outer hT hy] at hbd hc ⊢
      rintro ⟨u, hu, hfu⟩
      refine hB.height_notMem y hy hbd (hc.trans ?_)
        ⟨Λ.toHeight u, abs_le.1 ((abs_add_le _ _).trans ?_), hfu⟩
      · rw [Function.comp_apply, show Λ.toHalf 0 = (modelPoint (!₂[0, Λ.y₀], (0 : ℝ))).1 from ?_]
        · exact connectedComponentIn_wallChart hB.halfDisc rfl
        · refine Subtype.ext ?_
          rw [show (modelPoint (!₂[0, Λ.y₀], (0 : ℝ))).1.1 = !₂[0, Λ.y₀] from
            congrArg Prod.fst (coe_modelPoint (x := (!₂[0, Λ.y₀], (0 : ℝ))) le_rfl)]
          show Λ.toPlane 0 = _
          simp [SubBox.toPlane]
      · rw [abs_mul, abs_of_pos Λ.nu_pos]
        have := mul_le_mul_of_nonneg_left (abs_le.2 hu : |u| ≤ 3) Λ.nu_pos.le
        linarith [Λ.nu_le]
    · rw [hB.endFrame_plug_inner hz] at hbd
      obtain ⟨i, rfl⟩ := hN.wall z hz
        ((wallChart_mem_boundary_iff hB.halfDisc (hT.zero_le _ (endTime_mem z.2))).1 hbd)
      exact absurd rfl (hx i)

/-- Plugging level legs into the windows of the sub-box gives the web with a tangle that is equal
to the first one outside the windows and has these legs in them. -/
theorem IsNestable.plug_nest (hN : IsNestable (fun i => (loc i).2) T Λ wend η line' h)
    (hN' : IsNestable (fun i => (loc i).2) T' Λ wend η line' h')
    (hΛ : Λ.nu = 1) (hB : IsBase o ψ f n c e loc δ line) (s : Fin nE → Bool → Fin n)
    (hT : IsTangle (fun i => (loc i).2) line T) (hT' : IsTangle (fun i => (loc i).2) line T')
    (heq : ∀ a, ∀ τ ∈ Icc (0 : ℝ) 1, (∀ i b, wend i = (a, b) → η i ≤ depth b τ) →
      T.pos a τ = T'.pos a τ ∧ T.framing a τ = T'.framing a τ)
    {st : Fin k' → Fin n} (hst : ∀ i, T'.state (wend i).1 (wend i).2 = st i)
    (hL : IsTangle (fun i => (nestLoc loc wend i).2) line'
      (levelTangle (fun i => (nestLoc loc wend i).2) line' line' h' st)) :
    (hN.isBase hΛ hB hT).plug (plugState s loc T) hL = hB.plug s hT' := by
  have hB' := hN.isBase hΛ hB hT
  set e' := plugEdge (ψ ∘ Λ.toHalf) (f ∘ Λ.toHeight) (plugEdge ψ f e loc δ T) (nestLoc loc wend)
    (nestLen δ wend η) (levelTangle (fun i => (nestLoc loc wend i).2) line' line' h' st) with he'
  have hedge : ∀ J : Fin (nE + m), EqOn (e' (Fin.castAdd 0 J))
      (plugEdge ψ f e loc δ T' J) (Icc 0 1) := by
    intro J t ht
    rw [he', IsBase.plugEdge_castAdd]
    by_cases hw : ∃ i b, nestLoc loc wend i = (J, b) ∧ depth b t ≤ nestLen δ wend η i
    · obtain ⟨i, b, hl, hd⟩ := hw
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hl
      rw [hB'.windowEdge_of_le (i := i) hd, hN'.plugEdge_window hΛ hB i ht hd]
      have hp : 0 < nestLen δ wend η i := div_pos (hN.eta_pos i) (hB.pieceRate_pos _)
      show tangentMap _ _ _ ⟨modelPoint (stagePoint _ _ _ (4 * depth (wend i).2
        (windowTime (wend i).2 (nestLen δ wend η i) t))), ((0, 1) : ModelVec)⟩ = _
      rw [depth_windowTime hp]
    · rw [windowEdge, dif_neg hw]
      rcases hB.plug_time_cases J ht with ⟨j, rfl, ho⟩ | ⟨a, τ, hc, rfl, rfl⟩
      · rw [IsBase.plugEdge_castAdd, IsBase.plugEdge_castAdd, hB.windowEdge_of_outer hT ht ho,
          hB.windowEdge_of_outer hT' ht ho]
      · have hτ := IsBase.isCore_mem hc
        rw [hB.plugEdge_pieceEdge a hτ, hB.plugEdge_pieceEdge a hτ]
        obtain ⟨h1, h2⟩ := heq a τ hτ fun i b hwi => by
          by_contra hcon
          refine hw ⟨i, b, by simp [nestLoc, hwi], ?_⟩
          have hin := hN.inner i
          rw [hwi] at hin
          simp only [nestLen, hwi]
          rcases a with l | a
          · obtain rfl : b = (loc l).2 := hin
            have h1 := depth_windowTime (b := (loc l).2) (t := edgeTime (loc l).2 (δ l) τ)
              (hB.pos l)
            rw [windowTime_edgeTime (hB.pos l), eq_div_iff (hB.pos l).ne'] at h1
            simp only [pieceTime, pieceRate, Sum.elim_inl, div_inv_eq_mul]
            rw [← h1]
            nlinarith [hB.pos l, not_le.1 hcon]
          · simp only [pieceTime, pieceRate, Sum.elim_inr, div_one]
            exact (not_le.1 hcon).le
        unfold pieceCurve Data.curve modelCurve
        rw [h1, h2]
  have hend : ∀ x : Fin (nE + m) × Bool,
      endFrame e' (Fin.castAdd 0 x.1, x.2) = endFrame (plugEdge ψ f e loc δ T') x :=
    fun x => hedge x.1 (endTime_mem x.2)
  have hsurj : ∀ y : Fin (nE + m + 0) × Bool,
      ∃ x : Fin (nE + m) × Bool, y = (Fin.castAdd 0 x.1, x.2) := fun y => ⟨y, rfl⟩
  refine FramedWeb.ext ?_ ?_ (funext fun l => ?_)
  · show webFrames c e' = webFrames c (plugEdge ψ f e loc δ T')
    unfold webFrames
    refine congrArg _ (iUnion_congr fun J => ?_)
    simp only [framedPoints_eq_iUnion]
    refine iUnion₂_congr fun t ht => framedPointsAt_congr (hedge J ht) one_pos ?_
    rw [one_smul]
    exact curveVelocity_congr ht fun r hr => congrArg Bundle.TotalSpace.proj (hedge J hr)
  · show webVertices e' = webVertices (plugEdge ψ f e loc δ T')
    ext p
    exact ⟨fun ⟨hp, x, hx⟩ => ⟨hp, x, (congrArg Bundle.TotalSpace.proj (hend x)).symm.trans hx⟩,
      fun ⟨hp, x, hx⟩ => ⟨hp, x, (congrArg Bundle.TotalSpace.proj (hend x)).trans hx⟩⟩
  · show webStates e' _ l = webStates (plugEdge ψ f e loc δ T') (plugState s loc T') l
    have hs : ∀ x : Fin (nE + m) × Bool,
        (endFrame (plugEdge ψ f e loc δ T') x).proj.1 ∈ I.boundary S →
        plugState (plugState s loc T) (nestLoc loc wend)
          (levelTangle (fun i => (nestLoc loc wend i).2) line' line' h' st)
          (Fin.castAdd 0 x.1) x.2 = plugState s loc T' x.1 x.2 := by
      intro x hx
      rcases IsBase.plug_end_cases loc x with ⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩
      · rw [IsBase.plugState_outer (y := (Fin.castAdd m y.1, y.2)) fun i hi => ?_,
          IsBase.plugState_outer hy, IsBase.plugState_outer hy]
        obtain ⟨x, hx, hp⟩ := hB'.window_mem_box i
        rw [hi, hB.endFrame_plug_outer hT hy] at hp
        exact hB.outer_end_notMem_box hy (Λ.toModel_mem_box hx).1
          (hp.trans (congrArg (Prod.map ψ f) (Λ.map_modelPoint hx.1)))
      · rw [hB.endFrame_plug_inner hz] at hx
        obtain ⟨i, rfl⟩ := hN'.wall z hz
          ((wallChart_mem_boundary_iff hB.halfDisc (hT'.zero_le _ (endTime_mem z.2))).1 hx)
        rw [hB.plugState_inner hz, hst]
        exact hB'.plugState_inner (z := (.inl i, (nestLoc loc wend i).2)) rfl
    ext p
    constructor
    · rintro ⟨hp, x, hxp, hxs⟩
      have hq := (congrArg Bundle.TotalSpace.proj (hend x)).symm.trans hxp
      exact ⟨hp, x, hq, (hs x (hq ▸ hp)).symm.trans hxs⟩
    · rintro ⟨hp, x, hxp, hxs⟩
      exact ⟨hp, x, (congrArg Bundle.TotalSpace.proj (hend x)).trans hxp,
        (hs x (hxp ▸ hp)).trans hxs⟩

end WallTangle

end Skein
