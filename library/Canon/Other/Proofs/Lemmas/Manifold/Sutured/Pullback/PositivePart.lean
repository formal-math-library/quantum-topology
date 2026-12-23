import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.DiscChild

/-!
# A part of a fine cut on which the cut suture function is positive

Let a connected part of the edge of a fine cut have a positive cut suture function. Above the small
height its components are copies of parts of the sheet that reach the height, so none is a disc
unless a circle of the rim off the sutures bounds a disc in the piece. Below, each component
reaches the height on one side and gives a coherent leaf. So if there is no such circle and
coherent leaves have negative Euler characteristic, so has the part.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsFine.exists_eulerChar_neg_of_cutSign_pos`
-/

noncomputable section

open Set Metric Function Topology Filter Canon.Sutured.Piece
open scoped Manifold ContDiff unitInterval

namespace Canon.Sutured.CutCollar.Bounds.IsFine

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {P : Piece N} {φ : N → ℂ} {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ} (hB : B.IsFine c ε)
include hB

omit [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A connected part with positive cut suture function goes down to the small height. -/
private theorem exists_height_le (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) {K U : Set N}
    (hK : IsConnected K) (hKc : IsCompact K) (hU : IsOpen U)
    (hKU : K = {z | P.cutHeight φ ε z = 0} ∩ U) (hpos : ∀ z ∈ K, 0 < P.cutSign φ z) :
    ∃ z ∈ K, P.height z ≤ c := by
  by_contra! hhigh
  obtain ⟨E, -, hEh⟩ := hB.exists_copy_pos hφ
  set A := {z // z ∈ P.cutAbove φ c ε ∧ 0 < P.cutSign φ z}
  have hA : ∀ {z}, z ∈ K → z ∈ P.cutAbove φ c ε ∧ 0 < P.cutSign φ z := fun {z} hz =>
    ⟨⟨(hKU.subset hz).1, (hhigh _ hz).le⟩, hpos _ hz⟩
  set K' : Set N := Subtype.val '' (E '' (Subtype.val ⁻¹' K))
  have hcpt : IsCompact K' := by
    refine (IsCompact.image ?_ E.continuous).image continuous_subtype_val
    exact Subtype.isCompact_iff.2 (by
      rwa [image_preimage_eq_of_subset (fun z hz => ⟨⟨z, hA hz⟩, rfl⟩)])
  obtain ⟨V, hV, hVK⟩ := isOpen_induced_iff.1 (E.isOpenMap (Subtype.val ⁻¹' K) (by
    rw [show (Subtype.val ⁻¹' K : Set A) = Subtype.val ⁻¹' U from Set.ext fun w =>
      ⟨fun h => (hKU.subset h).2, fun h => hKU.symm.subset ⟨w.2.1.1, h⟩⟩]
    exact hU.preimage continuous_subtype_val))
  have hK' : ∀ y, y ∈ K' ↔ y ∈ P.sheet φ ∧ c < P.height y ∧ y ∈ V := by
    refine fun y => ⟨?_, fun ⟨hy, hyc, hyV⟩ => ⟨⟨y, hy, hyc.le⟩, hVK.le hyV, rfl⟩⟩
    rintro ⟨w, hw, rfl⟩
    refine ⟨w.2.1, w.2.2.lt_of_ne fun h => ?_, hVK.ge hw⟩
    obtain ⟨v, hv, rfl⟩ := hw
    exact (hhigh _ hv).ne ((hEh v).1 h.symm).symm
  obtain ⟨z, hz⟩ := hK.nonempty
  have hy₀ : (E ⟨z, hA hz⟩).1 ∈ K' := ⟨_, ⟨_, hz, rfl⟩, rfl⟩
  obtain ⟨u, hu, hu0⟩ := hm _ ((hK' _).1 hy₀).1
  obtain ⟨w, hw, hwV, hwK⟩ := isPreconnected_connectedComponentIn ({y | c < P.height y} ∩ V)
    K'ᶜ ((isOpen_lt continuous_const P.continuous_height).inter hV)
    hcpt.isClosed.isOpen_compl (fun y _ => (em (y ∈ K')).imp (fun h => ((hK' y).1 h).2) id)
    ⟨_, mem_connectedComponentIn ((hK' _).1 hy₀).1, ((hK' _).1 hy₀).2⟩ ⟨u, hu, fun h => by
      linarith [((hK' u).1 h).2.1, show P.height u = 0 from hu0, hB.height_pos]⟩
  exact hwK ((hK' w).2 ⟨connectedComponentIn_subset _ _ hw, hwV⟩)

omit [SigmaCompactSpace N] in
/-- A disc component above the height gives a circle of the rim off the sutures that bounds a disc
in the piece, when the feet beside it have positive suture function. -/
private theorem exists_disc_of_component (hφ : P.IsSheet φ) {v w : N}
    (hw : w ∈ P.cutAbove φ c ε) (hvw : C.IsOver v w) (hpos : 0 < P.cutSign φ w)
    (hd : Nonempty (connectedComponentIn (P.cutAbove φ c ε) w ≃ₜ closedBall (0 : ℂ) 1))
    (hfeet : ∀ u ∈ connectedComponentIn (P.cutAbove φ c ε) w, ∀ x, C.IsFootOf c ε x u →
      0 < P.sign x.1)
    (htop : ∃ u ∈ connectedComponentIn (P.cutAbove φ c ε) w, P.height u = c) :
    ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) P.side ∧
      InjOn f (sphere 0 1) ∧ MapsTo f (sphere 0 1) (P.rim φ \ P.sutures) := by
  have hc := hB.height_pos
  obtain ⟨⟨d⟩, hrim⟩ := hB.isPlusDisc_of_component hφ hw hvw hpos hd hfeet
  obtain ⟨u, hu, huc⟩ := htop
  set D := connectedComponentIn (P.sheetAbove φ c) v
  obtain ⟨e, he⟩ := hB.exists_homeomorph_component hφ hw hvw
  have hmD : (e ⟨u, hu⟩).1 ∈ D := (e ⟨u, hu⟩).2
  have hmc : P.height (e ⟨u, hu⟩).1 = c := (he ⟨u, hu⟩).2.1.2 huc
  obtain ⟨x, hx, t, ht0, hxt⟩ := C.exists_collar_eq_of_mem_sheet
    (connectedComponentIn_subset _ _ hmD).1
    (hmc.trans_lt (by linarith [hB.four_mul_height_le]))
  have htc : C.depth * t.1 = c := by rw [← C.height_collar x t, hxt, hmc]
  let l₀ : P.rim φ := ⟨x.1, x.2, hx⟩
  let G : P.rim φ → N := fun l => C.collar ((⟨l.1, l.2.1⟩ : P.edge), t)
  have hG : Continuous G := C.isOpenEmbedding_collar.continuous.comp
    ((continuous_subtype_val.subtype_mk _).prodMk continuous_const)
  have hGD : ∀ l ∈ connectedComponent l₀, G l ∈ D := fun l hl => by
    rw [show D = connectedComponentIn (P.sheetAbove φ c) (G l₀) from
      connectedComponentIn_eq (show G l₀ ∈ D by
        rw [show G l₀ = (e ⟨u, hu⟩).1 from hxt]; exact hmD)]
    refine (isPreconnected_connectedComponent.image G hG.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem G mem_connectedComponent) ?_ (mem_image_of_mem G hl)
    rintro _ ⟨l', -, rfl⟩
    exact ⟨C.collar_mem_sheet l'.2.2 ht0, ((C.height_collar _ t).trans htc).ge⟩
  have hDside : D ⊆ P.side := fun y hy => (connectedComponentIn_subset _ _ hy).1.1
  -- the rim circle moves into the disc
  have hmem : ∀ r : I, r.1 * t.1 ∈ Ioo (-1 : ℝ) 1 := fun r =>
    ⟨by nlinarith [r.2.1], by nlinarith [r.2.2, t.2.2]⟩
  let H : I × connectedComponent l₀ → N := fun q =>
    C.collar ((⟨q.2.1.1, q.2.1.2.1⟩ : P.edge), ⟨_, hmem q.1⟩)
  have hH : Continuous H := C.isOpenEmbedding_collar.continuous.comp (.prodMk
    (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd).subtype_mk _)
    (((continuous_subtype_val.comp continuous_fst).mul continuous_const).subtype_mk _))
  have hHs : ∀ q, H q ∈ P.side := fun q => C.height_nonneg _ (mul_nonneg q.1.2.1 ht0)
  have : CompactSpace (P.rim φ) := compactSpace_rim hφ
  obtain ⟨h⟩ := (hφ.hasArcs_rim.connectedComponent_circle l₀).2
  let ι : C(Circle, P.side) := ⟨fun p => ⟨(h.symm p).1.1, ((h.symm p).1.2.1).ge⟩, by fun_prop⟩
  let γ : C(Circle, D) := ⟨fun p => ⟨G (h.symm p).1, hGD _ (h.symm p).2⟩,
    (hG.comp (continuous_subtype_val.comp h.symm.continuous)).subtype_mk _⟩
  let inc : C(D, P.side) := ⟨inclusion hDside, continuous_inclusion hDside⟩
  let F : C(I × Circle, P.side) := ⟨fun q => ⟨H (q.1, h.symm q.2), hHs _⟩,
    (hH.comp (continuous_fst.prodMk (h.symm.continuous.comp continuous_snd))).subtype_mk _⟩
  have hι : ι.Homotopic (inc.comp γ) := by
    refine ⟨⟨F, fun p => Subtype.ext ?_, fun p => Subtype.ext ?_⟩⟩
    · show C.collar _ = _
      rw [show (⟨_, hmem 0⟩ : Ioo (-1 : ℝ) 1) = ⟨0, by norm_num⟩ from Subtype.ext (zero_mul _),
        C.collar_zero]
      rfl
    · show C.collar _ = _
      rw [show (⟨_, hmem 1⟩ : Ioo (-1 : ℝ) 1) = t from Subtype.ext (one_mul _)]
      rfl
  have hnull : ι.Nullhomotopic := by
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
    have : SimplyConnectedSpace D := d.toHomotopyEquiv.simplyConnectedSpace
    obtain ⟨p, hp⟩ := (nullhomotopic_of_simplyConnectedSpace γ).comp_right inc
    exact ⟨p, hι.trans hp⟩
  obtain ⟨f, hf, hfS, hfe⟩ := Chartwise.exists_disc_of_nullhomotopic ι hnull
  refine ⟨f, hf, hfS, fun z hz z' hz' hzz => ?_, fun z hz => ?_⟩
  · exact congrArg Subtype.val (h.symm.injective (Subtype.ext (Subtype.ext
      ((hfe ⟨z, mem_sphere_zero_iff_norm.2 (by simpa using hz)⟩).symm.trans
        (hzz.trans (hfe ⟨z', mem_sphere_zero_iff_norm.2 (by simpa using hz')⟩))))))
  · set p : Circle := ⟨z, mem_sphere_zero_iff_norm.2 (by simpa using hz)⟩
    rw [show f z = (h.symm p).1.1 from hfe p]
    exact ⟨(h.symm p).1.2, fun hs => (hrim _ t htc (hGD _ (h.symm p).2)).ne' hs.2⟩

/-- A connected part of the edge of a fine cut with positive cut suture function has negative Euler
characteristic, if no circle of the rim off the sutures bounds a disc in the piece and the leaves
in the plus part that touch the rim only from below have. -/
theorem exists_eulerChar_neg_of_cutSign_pos (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hm : P.MeetsEdge φ) (hE : IsPreconnected P.edge) (hne : P.sutures.Nonempty)
    (hdisc : ∀ f : ℂ → N, ContinuousOn f (closedBall 0 1) → MapsTo f (closedBall 0 1) P.side →
      InjOn f (sphere 0 1) → ¬ MapsTo f (sphere 0 1) (P.rim φ \ P.sutures))
    (hleaf : ∀ L, P.IsLeaf φ L → L ⊆ P.rPlus →
      (∀ p ∈ P.rim φ ∩ closure L, ∀ᶠ y in 𝓝[L] p, (φ y).im < 0) →
      eulerCharacteristic (closure L) < 0)
    {K U : Set N} (hK : IsConnected K) (hKc : IsCompact K) (hU : IsOpen U)
    (hKU : K = {z | P.cutHeight φ ε z = 0} ∩ U) (hpos : ∀ z ∈ K, 0 < P.cutSign φ z) :
    ∃ χ, χ < 0 ∧ HasEulerChar K χ := by
  have hBt := hB.toIsThin
  have hc := hB.height_pos
  have hLa := hB.isLevelPart_above hφ
  have hLb := hB.isLevelPart_below hφ
  have hZ : ∀ {z}, z ∈ K → P.cutHeight φ ε z = 0 := fun hz => (hKU.subset hz).1
  have hstay : ∀ {S : Set N}, IsPreconnected S → S ⊆ {z | P.cutHeight φ ε z = 0} →
      ∀ {w}, w ∈ S → w ∈ K → S ⊆ K := by
    intro S hS hS0 w hwS hwK v hv
    by_contra hvK
    obtain ⟨u, huS, huU, huK⟩ := hS U Kᶜ hU hKc.isClosed.isOpen_compl
      (fun u _ => (em (u ∈ K)).elim (fun h => .inl (hKU.subset h).2) .inr)
      ⟨w, hwS, (hKU.subset hwK).2⟩ ⟨v, hv, hvK⟩
    exact huK (hKU.symm.subset ⟨hS0 huS, huU⟩)
  have hbelowK : ∀ {w}, w ∈ K → connectedComponentIn (P.cutBelow φ c ε) w ⊆ K := fun {w} hw v hv =>
    hstay isPreconnected_connectedComponentIn
      (fun u hu => (connectedComponentIn_subset _ _ hu).1)
      (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨v, hv⟩)) hw hv
  have haboveK : ∀ {w}, w ∈ K → connectedComponentIn (P.cutAbove φ c ε) w ⊆ K := fun {w} hw v hv =>
    hstay isPreconnected_connectedComponentIn
      (fun u hu => (connectedComponentIn_subset _ _ hu).1)
      (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨v, hv⟩)) hw hv
  -- the feet have positive suture function
  have hσ : ∀ w ∈ K, ∀ x ∈ C.feet c ε (connectedComponentIn (P.cutBelow φ c ε) w),
      0 < P.sign x.1 := fun w hw x hx =>
    hB.sign_pos_of_component hφ (fun z hz h => absurd (hpos z (hbelowK hw hz)) h.not_gt) hx
  -- each part below and above reaches the height
  obtain ⟨z₀, hz₀, hz₀c⟩ := hB.exists_height_le hφ hm hK hKc hU hKU hpos
  have hlotop : ∀ w ∈ K, P.height w ≤ c →
      ∃ v ∈ connectedComponentIn (P.cutBelow φ c ε) w, P.height v = c := by
    intro w hw hh
    by_contra! hno
    have hwG : w ∈ P.cutBelow φ c ε := ⟨hZ hw, hh⟩
    obtain ⟨O, hO, hFO⟩ := hB.exists_isOpen_feet_component hφ hwG
    obtain ⟨f, hf⟩ := hBt.exists_homeomorph_feet hφ
      (connectedComponentIn_subset (P.cutBelow φ c ε) w)
    set F' := C.feet c ε (connectedComponentIn (P.cutBelow φ c ε) w)
    have hopen : IsOpen F' := by
      have hF' : F' = {x | ε / c < cutGauge φ x.1} ∩ O := Set.ext fun x =>
        ⟨fun hx => ⟨(hFO.subset hx).1.lt_of_ne fun h => by
          obtain ⟨z, hz, hxz⟩ := hx
          obtain ⟨x', hx', -, hge⟩ := hBt.exists_foot (connectedComponentIn_subset _ _ hz)
          rw [hx'.foot_unique hxz] at hge
          exact hno z hz (hge.2 h.symm), (hFO.subset hx).2⟩,
        fun hx => hFO.symm.subset ⟨le_of_lt (show ε / c < cutGauge φ x.1 from hx.1), hx.2⟩⟩
      rw [hF']
      exact (isOpen_lt continuous_const ((contMDiff_cutGauge hφ.contMDiff).continuous.comp
        continuous_subtype_val)).inter hO
    have hcpt : IsCompact F' := by
      obtain ⟨hcl, -⟩ := hLb.exists_isOpen_component (x := w) hwG
      have : CompactSpace (connectedComponentIn (P.cutBelow φ c ε) w) :=
        isCompact_iff_compactSpace.1
          (hLb.isCompact.of_isClosed_subset hcl (connectedComponentIn_subset _ _))
      exact isCompact_iff_compactSpace.2 f.compactSpace
    have : PreconnectedSpace P.edge := isPreconnected_iff_preconnectedSpace.1 hE
    have huniv : F' = univ := IsClopen.eq_univ ⟨hcpt.isClosed, hopen⟩
      ⟨_, (f ⟨w, mem_connectedComponentIn hwG⟩).2⟩
    obtain ⟨a, ha⟩ := hne
    exact (hσ w hw ⟨a, ha.1⟩ (huniv.ge (mem_univ _))).ne' ha.2
  have hhitop : ∀ w ∈ K, c ≤ P.height w →
      ∃ v ∈ connectedComponentIn (P.cutAbove φ c ε) w, P.height v = c := by
    intro w hw hh
    by_contra! hno
    have hwA : w ∈ P.cutAbove φ c ε := ⟨hZ hw, hh⟩
    obtain ⟨hcl, V, hV, hFV⟩ := hLa.exists_isOpen_component (x := w) hwA
    obtain ⟨u, huK, hu, hu'⟩ := hK.isPreconnected (V ∩ {y | c < P.height y})
      (connectedComponentIn (P.cutAbove φ c ε) w)ᶜ
      (hV.inter (isOpen_lt continuous_const P.continuous_height)) hcl.isOpen_compl
      (fun u _ => (em (u ∈ connectedComponentIn (P.cutAbove φ c ε) w)).imp
        (fun hu => ⟨(hFV.subset hu).2, (connectedComponentIn_subset _ _ hu).2.lt_of_ne
          (hno u hu).symm⟩) id)
      ⟨w, hw, (hFV.subset (mem_connectedComponentIn hwA)).2,
        hh.lt_of_ne (hno w (mem_connectedComponentIn hwA)).symm⟩
      ⟨z₀, hz₀, fun h => hno z₀ h (le_antisymm hz₀c (connectedComponentIn_subset _ _ h).2)⟩
    exact hu' (hFV.symm.subset ⟨⟨hZ huK, le_of_lt (show c < P.height u from hu.2)⟩, hu.1⟩)
  -- the components
  have hbelow : ∀ w ∈ K, P.height w ≤ c →
      ∃ χ, HasEulerChar (connectedComponentIn (P.cutBelow φ c ε) w) χ ∧ χ < 0 := by
    intro w hw hh
    have hside : ∀ z ∈ connectedComponentIn (P.cutBelow φ c ε) w, P.height z = c →
        0 < -1 * (φ z).im := fun z hz hzc => by
      rw [neg_one_mul, neg_pos]
      exact neg_of_mul_neg_right (hB.cutSign_mul_im_neg hφ (hZ (hbelowK hw hz)) (by linarith))
        (hpos z (hbelowK hw hz)).le
    obtain ⟨L, χ, hL, ⟨hLR, hco⟩, -, hχ, hcl⟩ :=
      hB.exists_leaf_component hN hφ (hσ w hw) (Or.inr rfl) hside (hlotop w hw hh)
    refine ⟨χ, hχ, ?_⟩
    rw [← hcl.eulerCharacteristic_eq]
    exact hleaf L hL hLR fun p hp => (hco p hp).mono fun y hy => by linarith
  have habove : ∀ w ∈ K, c ≤ P.height w →
      ∃ χ, HasEulerChar (connectedComponentIn (P.cutAbove φ c ε) w) χ ∧ χ ≤ 0 := by
    intro w hw hh
    have hwA : w ∈ P.cutAbove φ c ε := ⟨hZ hw, hh⟩
    obtain ⟨χ, hχ, hon, -⟩ := hLa.exists_hasEulerChar_component hN (x := w) hwA
    obtain ⟨u, hu, huc⟩ := hhitop w hw hh
    obtain ⟨-, hd⟩ := hon ⟨u, hu, sub_eq_zero.2 huc⟩
    refine ⟨χ, hχ, not_lt.1 fun hp => ?_⟩
    obtain ⟨v, -, hv⟩ := hB.exists_over hφ hwA
    obtain ⟨f, hf, hfS, hfi, hfm⟩ := hB.exists_disc_of_component hφ hwA hv (hpos w hw) (hd hp)
      (fun q hq x hx => hσ q (haboveK hw hq) x ⟨q, mem_connectedComponentIn hx.mem_cutBelow, hx⟩)
      ⟨u, hu, huc⟩
    exact hdisc f hf hfS hfi hfm
  -- the count
  set S₁ := K ∩ {z | P.height z ≤ c}
  set S₂ := K ∩ {z | c ≤ P.height z}
  have hS₁ : S₁ = P.cutBelow φ c ε ∩ U := Set.ext fun w =>
    ⟨fun h => ⟨⟨hZ h.1, h.2⟩, (hKU.subset h.1).2⟩,
      fun h => ⟨hKU.symm.subset ⟨h.1.1, h.2⟩, h.1.2⟩⟩
  have hS₂ : S₂ = P.cutAbove φ c ε ∩ U := Set.ext fun w =>
    ⟨fun h => ⟨⟨hZ h.1, h.2⟩, (hKU.subset h.1).2⟩,
      fun h => ⟨hKU.symm.subset ⟨h.1.1, h.2⟩, h.1.2⟩⟩
  obtain ⟨a, a₀, ha, ha₀, haa⟩ := hLb.exists_hasEulerChar_le_component hN
    (hKc.isClosed.inter (isClosed_le P.continuous_height continuous_const)) hU hS₁
    (show z₀ ∈ S₁ from ⟨hz₀, hz₀c⟩)
    fun w hw _ => (hbelow w hw.1 hw.2).imp fun χ h => ⟨h.1, h.2.le⟩
  obtain ⟨b, hb, hb0⟩ := hLa.exists_hasEulerChar_nonpos hN
    (hKc.isClosed.inter (isClosed_le continuous_const P.continuous_height)) hU hS₂
    fun w hw => habove w hw.1 hw.2
  obtain ⟨χ₀, hχ₀, hneg⟩ := hbelow z₀ hz₀ hz₀c
  have := ha₀.unique hχ₀
  exact ⟨a + b, by omega, (hB.isLevelSplit hφ hKc.isClosed hU hKU).hasEulerChar ha hb⟩

end Canon.Sutured.CutCollar.Bounds.IsFine

end
