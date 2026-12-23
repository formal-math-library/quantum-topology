import Canon.Other.Proofs.Lemmas.Manifold.LevelSurfaceEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.DiscBand
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Pieces
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Mathlib.Analysis.Convex.Contractible

/-!
# Bands about pieces of the discs in a cut

At small widths a piece of the discs in the cut that reaches no core is a disc in a band: an open
set in the open cut off the cores which is a product of the open disc and an interval, meets the
discs in it alone and is divided by it into two path connected sides.

## Main results

* `Canon.Sutured.Frame.IsTransversal.eventually_exists_sideBand`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {O : Set N} {P : Piece N}
  {F : Frame O P} {φ : N → ℂ}

omit [T2Space N] [SigmaCompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] in
/-- A copy of a convex set by maps continuous both ways is simply connected. -/
private theorem isSimplyConnected_of_copy {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {B : Set N} (hX : Convex ℝ X) (hne : X.Nonempty) {Φ : E → N}
    (hΦ : ContinuousOn Φ X) {Ψ : N → E} (hΨ : ContinuousOn Ψ B) (hm : MapsTo Φ X B)
    (hl : ∀ q ∈ X, Ψ (Φ q) = q) (hr : ∀ y ∈ B, Ψ y ∈ X ∧ Φ (Ψ y) = y) : IsSimplyConnected B := by
  have : ContractibleSpace X := hX.contractibleSpace hne
  let e : X ≃ₜ B :=
    { toFun := fun q => ⟨Φ q, hm q.2⟩
      invFun := fun y => ⟨Ψ y, (hr y y.2).1⟩
      left_inv := fun q => Subtype.ext (hl q q.2)
      right_inv := fun y => Subtype.ext (hr y y.2).2
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 hΦ).subtype_mk _
      continuous_invFun := (continuousOn_iff_continuous_domRestrict.1 hΨ).subtype_mk _ }
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

omit [SigmaCompactSpace N] in
/-- Over a disc whose rim is where `H` vanishes, a band holds a product of the open disc and an
interval, which is an open set with two path connected sides. -/
private theorem exists_product_band {U D : Set N} {G H : N → ℝ} (β : DiscBand U G H D)
    (hG : Continuous G) (hH : Continuous H) (hDU : D = {x | x ∈ U ∧ G x = 0 ∧ 0 ≤ H x})
    {f : ℂ → N} (hf : IsDiscMap f) (hfD : f '' closedBall 0 1 = D)
    (hfE : f '' sphere 0 1 = {x | x ∈ D ∧ H x = 0}) :
    ∃ B, IsOpen B ∧ IsSimplyConnected B ∧ B ⊆ U ∧ D ∩ {x | 0 < H x} ⊆ B ∧
      (∀ y ∈ B, 0 < H y ∧ (G y = 0 → y ∈ D)) ∧
      ∀ s : ℝ, s ≠ 0 → IsPathConnected (B ∩ {y | 0 < s * G y}) := by
  set r := β.radius
  set foot := levelFoot β.flow G
  have hflow : ∀ a b y, β.flow a (β.flow b y) = β.flow (a + b) y := fun a b y =>
    (β.isFlowOf.map_add a b y).symm
  have hfoot : Continuous foot :=
    β.isFlowOf.contMDiff.continuous.comp (hG.neg.prodMk continuous_id)
  have hD : ∀ {x}, x ∈ D ↔ x ∈ U ∧ G x = 0 ∧ 0 ≤ H x := fun {x} => hDU ▸ Iff.rfl
  set B : Set N := β.band ∩ foot ⁻¹' {y | 0 < H y}
  have hBfoot : ∀ y ∈ B, foot y ∈ D ∧ 0 < H y := fun y hy => by
    obtain ⟨hm, hm0⟩ := β.foot_mem y hy.1
    have hpos : 0 < H (foot y) := hy.2
    refine ⟨hD.2 ⟨hm, hm0, hpos.le⟩, ?_⟩
    by_cases hs : |H (foot y)| < β.margin
    · rw [β.eq_of_small y hy.1 hs]; exact hpos
    · exact (pos_iff_pos_of_mul_pos (β.same_sign y hy.1 (not_lt.1 hs))).2 hpos
  let Φ : ℂ × ℝ → N := fun q => β.flow q.2 (f q.1)
  have hm : ∀ q ∈ ball (0 : ℂ) 1 ×ˢ Ioo (-r) r,
      Φ q ∈ B ∧ G (Φ q) = q.2 ∧ foot (Φ q) = f q.1 := by
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    have hpD : f p ∈ D := hfD ▸ mem_image_of_mem f (ball_subset_closedBall hp)
    obtain ⟨hb, hbG⟩ := β.mem_band (f p) (interior_subset (β.subset_interior_core hpD))
      (hD.1 hpD).2.1 t (abs_lt.2 ht)
    have hft : foot (Φ (p, t)) = f p := by
      show β.flow (-G (β.flow t (f p))) (β.flow t (f p)) = f p
      rw [hbG, hflow, neg_add_cancel, β.isFlowOf.map_zero]
    refine ⟨⟨hb, ?_⟩, hbG, hft⟩
    show 0 < H (foot (Φ (p, t)))
    rw [hft]
    refine (hD.1 hpD).2.2.lt_of_ne fun h0 => ?_
    obtain ⟨q, hq, hqp⟩ := hfE.ge ⟨hpD, h0.symm⟩
    rw [hf.injOn (sphere_subset_closedBall hq) (ball_subset_closedBall hp) hqp] at hq
    exact (mem_ball_zero_iff.1 hp).ne (mem_sphere_zero_iff_norm.1 hq)
  have hs : ∀ y ∈ B, G y ∈ Ioo (-r) r ∧
      ∃ p ∈ ball (0 : ℂ) 1, f p = foot y ∧ Φ (p, G y) = y := fun y hy => by
    obtain ⟨p, hp, hpy⟩ := hfD.ge (hBfoot y hy).1
    have hpb : p ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hp) fun h1 => ?_
      have := hfE.le (mem_image_of_mem f (mem_sphere_zero_iff_norm.2 h1))
      exact (show 0 < H (f p) from hpy ▸ hy.2).ne' this.2
    refine ⟨abs_lt.1 (β.abs_lt y hy.1), p, hpb, hpy, ?_⟩
    show β.flow (G y) (f p) = y
    rw [hpy]
    show β.flow (G y) (β.flow (-G y) y) = y
    rw [hflow, add_neg_cancel, β.isFlowOf.map_zero]
  have hΦ : ContinuousOn Φ (ball 0 1 ×ˢ Ioo (-r) r) :=
    β.isFlowOf.contMDiff.continuous.comp_continuousOn (continuous_snd.continuousOn.prodMk
      ((hf.continuousOn.mono ball_subset_closedBall).comp continuous_fst.continuousOn
        fun q hq => hq.1))
  have hball : (ball (0 : ℂ) 1).Nonempty := ⟨0, mem_ball_self one_pos⟩
  have hX : Convex ℝ (ball (0 : ℂ) 1 ×ˢ Ioo (-r) r) := (convex_ball 0 1).prod (convex_Ioo _ _)
  have hXne : (ball (0 : ℂ) 1 ×ˢ Ioo (-r) r).Nonempty :=
    hball.prod ⟨0, neg_lt_zero.2 β.radius_pos, β.radius_pos⟩
  refine ⟨B, β.isOpen_band.inter ((isOpen_lt continuous_const hH).preimage hfoot), ?_,
    fun y hy => β.band_subset hy.1, ?_, fun y hy => ⟨(hBfoot y hy).2, fun h0 =>
      hD.2 ⟨β.band_subset hy.1, h0, (hBfoot y hy).2.le⟩⟩, fun s hs0 => ?_⟩
  · refine isSimplyConnected_of_copy hX hXne hΦ
      (Ψ := fun y => (invFunOn f (closedBall 0 1) (foot y), G y)) ?_ (fun q hq => (hm q hq).1)
      ?_ ?_
    · refine ((continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hf.continuousOn
        hf.injOn).comp hfoot.continuousOn fun y hy => ?_).prodMk hG.continuousOn
      obtain ⟨-, p, hp, hpy, -⟩ := hs y hy
      exact ⟨p, ball_subset_closedBall hp, hpy⟩
    · intro q hq
      obtain ⟨-, h2, h3⟩ := hm q hq
      refine Prod.ext ?_ h2
      show invFunOn f (closedBall 0 1) (foot (Φ q)) = q.1
      rw [h3]
      exact hf.injOn.leftInvOn_invFunOn (ball_subset_closedBall hq.1)
    · intro y hy
      obtain ⟨hgy, p, hp, hpy, he⟩ := hs y hy
      have hpe : invFunOn f (closedBall 0 1) (foot y) = p := by
        rw [← hpy]
        exact hf.injOn.leftInvOn_invFunOn (ball_subset_closedBall hp)
      simp only [hpe]
      exact ⟨⟨hp, hgy⟩, he⟩
  · rintro y ⟨hyD, (hy0 : 0 < H y)⟩
    have hb := (β.mem_band y (interior_subset (β.subset_interior_core hyD)) (hD.1 hyD).2.1 0
      (abs_zero.trans_lt β.radius_pos)).1
    rw [β.isFlowOf.map_zero] at hb
    refine ⟨hb, ?_⟩
    show 0 < H (β.flow (-G y) y)
    rw [(hD.1 hyD).2.1, neg_zero, β.isFlowOf.map_zero]
    exact hy0
  · set S : Set ℝ := Ioo (-r) r ∩ (fun t => s * t) ⁻¹' Ioi 0
    have hS : Convex ℝ S :=
      (convex_Ioo _ _).inter ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ s))
    have hne : S.Nonempty := by
      have hr := β.radius_pos
      rcases hs0.lt_or_gt with h | h
      · exact ⟨-(r / 2), ⟨by linarith, by linarith⟩, mul_pos_of_neg_of_neg h (by linarith)⟩
      · exact ⟨r / 2, ⟨by linarith, by linarith⟩, mul_pos h (by linarith)⟩
    rw [show B ∩ {y | 0 < s * G y} = Φ '' (ball 0 1 ×ˢ S) from Subset.antisymm
      (fun y hy => by
        obtain ⟨hgy, p, hp, -, he⟩ := hs y hy.1
        exact ⟨(p, G y), ⟨hp, hgy, hy.2⟩, he⟩)
      (by
        rintro _ ⟨q, hq, rfl⟩
        obtain ⟨h1, h2, -⟩ := hm q ⟨hq.1, hq.2.1⟩
        exact ⟨h1, show 0 < s * G (Φ q) from h2.symm ▸ hq.2.2⟩)]
    exact (((convex_ball _ _).prod hS).isPathConnected (hball.prod hne)).image'
      (hΦ.mono (prod_mono_right inter_subset_left))

namespace Frame.IsTransversal

/-- At small widths a piece of the discs in the cut that reaches no core has a band in the cut off
the cores, which meets the discs in the piece alone and whose sides are path connected. -/
theorem eventually_exists_sideBand (hpos : F.IsTransversal φ) (hφ : P.IsSheet φ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y},
      let E := connectedComponentIn (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) x
      (∀ i, Disjoint E {y | F.core i y = 0}) →
      ∃ B, IsOpen B ∧ IsSimplyConnected B ∧ E ∩ {y | 0 < P.cutHeight φ δ y} ⊆ B ∧
        (∀ y ∈ B, 0 < P.cutHeight φ δ y ∧ (∀ i, F.core i y < 0) ∧
          ((F.disc y).im = 0 → y ∈ E)) ∧
        ∀ s : ℝ, s ≠ 0 → IsPathConnected (B ∩ {y | 0 < s * (F.disc y).im}) := by
  obtain ⟨η, hη, hreg⟩ := hpos.exists_regular hφ
  filter_upwards [Ioc_mem_nhdsGT hη, hpos.eventually_piece_eq hφ,
    hpos.eventually_exists_rim hφ, hpos.eventually_disjoint_openPiece hφ]
    with δ hδ heq hrim hfree x hx E hd
  set K := F.openPiece φ x
  have hxK : x ∈ discSet P F.core F.disc ∩ P.openCut φ :=
    ⟨hx.1, Piece.mem_openCut_of_cutHeight hδ.1 hx.2⟩
  have hKfree := hfree x hx hd
  have hE : E = K ∩ {y | 0 ≤ P.cutHeight φ δ y} := heq x hx
  obtain ⟨f, hf, hfD, hfE⟩ := hrim x hxK hKfree ⟨x, mem_openPiece hxK, hx.2⟩
  -- near the piece the level `Im disc = 0` is the piece
  set W := interior {y | (∀ i, F.core i y < 0) ∧ ((F.disc y).im = 0 → y ∈ K)}
  have hEW : ∀ y ∈ E, y ∈ W := fun y hy => by
    have hyK : y ∈ K := (hE.le hy).1
    refine mem_interior_iff_mem_nhds.2 (inter_mem (eventually_all.2 fun i => ?_)
      ((eventually_mem_openPiece hφ.contMDiff.continuous hyK hKfree).mono fun z hz => hz.2))
    exact (F.continuous_core i).continuousAt.eventually_lt_const
      (((F.openPiece_subset φ x hyK).1.1.2 i).lt_of_ne fun h => disjoint_left.1 (hKfree i) hyK h)
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (P.cutHeight φ δ) :=
    Piece.contMDiff_cutHeight hφ.contMDiff δ
  have hEdisc : E ⊆ discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y} :=
    connectedComponentIn_subset _ _
  have hDU : E = {y | y ∈ W ∧ (F.disc y).im = 0 ∧ 0 ≤ P.cutHeight φ δ y} :=
    Subset.antisymm (fun y hy => ⟨hEW y hy,
      by simp [show F.disc y = 1 from (hEdisc hy).1.2], (hEdisc hy).2⟩)
      fun y hy => hE.ge ⟨(interior_subset hy.1).2 hy.2.1, hy.2.2⟩
  have hu : ∀ w, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => Piece.cutGauge φ y * P.height y) w :=
    fun w => (((Piece.contMDiff_cutGauge hφ.contMDiff).mul P.isCompactSide.contMDiff)
      w).mdifferentiableAt (by simp)
  obtain ⟨β⟩ := nonempty_discBand (G := fun y => (F.disc y).im) (H := P.cutHeight φ δ)
    isOpen_interior hG hH (hE ▸ hfD ▸ hf.isCompact_image) hDU
    (fun y hy => F.regular y (hEdisc hy).1) fun y hy h0 => by
      have hy0 : Piece.cutGauge φ y * P.height y = δ := sub_eq_zero.1 h0
      refine surjective_mfderiv_swap_pair ((hG y).mdifferentiableAt (by simp))
        ((hH y).mdifferentiableAt (by simp)) (surjective_mfderiv_shift (c := δ) .rfl (hu y)
          ((hG y).mdifferentiableAt (by simp)) ?_)
      exact (hreg y (hEdisc hy).1.1.1 (hy0 ▸ hδ.1) (hy0.le.trans hδ.2)).2.2.1 (hEdisc hy).1
  obtain ⟨B, hB, hBs, hBW, hEB, hBH, hB'⟩ := exists_product_band β hG.continuous hH.continuous hDU
    hf (hfD.trans hE.symm) (hfE.trans (Set.ext fun y =>
      ⟨fun h => ⟨hE.ge ⟨h.1, h.2.ge⟩, h.2⟩, fun h => ⟨(hE.le h.1).1, h.2⟩⟩))
  exact ⟨B, hB, hBs, hEB,
    fun y hy => ⟨(hBH y hy).1, (interior_subset (hBW hy)).1, (hBH y hy).2⟩, hB'⟩

end Frame.IsTransversal

end Canon.Sutured

end
