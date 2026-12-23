import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Finitary.CappedSide
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OpenPlane
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlaneDiffeomorph

/-!
# A side of a curve that carries no loop is an end

In an oriented surface a capped piece which is simply connected and not compact is the smooth
plane: it is a plane by the classification of open simply connected surfaces, hence diffeomorphic
to it. Inverting the plane gives a coordinate of the piece at an
end. If the capped piece is compact, so is the side of the curve.

## Main results

* `Canon.exists_smoothPlane_of_homeomorph`: surfaces homeomorphic to the plane;
* `Canon.SideBand.isCompact_or_exists_end`: the side is compact or an end.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff

namespace Canon

/-- The inversion of the punctured plane is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_inv {z : ℂ} (hz : z ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : ℂ => w⁻¹) z := by
  have hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : ℂ => w⁻¹) {w | w ≠ 0} :=
    contMDiffOn_iff_contDiffOn.2 fun w hw =>
      ((contDiffAt_inv ℂ hw).restrict_scalars ℝ).contDiffWithinAt
  exact ⟨{ toPartialEquiv :=
            { toFun := fun w => w⁻¹
              invFun := fun w => w⁻¹
              source := {w | w ≠ 0}
              target := {w | w ≠ 0}
              map_source' := fun w hw => inv_ne_zero hw
              map_target' := fun w hw => inv_ne_zero hw
              left_inv' := fun w _ => inv_inv w
              right_inv' := fun w _ => inv_inv w }
           open_source := isOpen_ne
           open_target := isOpen_ne
           contMDiffOn_toFun := hs
           contMDiffOn_invFun := hs }, hz, fun _ _ => rfl⟩

/-- A surface homeomorphic to the plane is the smooth plane. -/
theorem exists_smoothPlane_of_homeomorph {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] (ψ : ℂ ≃ₜ X) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → X,
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ ∧ Injective φ ∧ range φ = univ := by
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  obtain ⟨Φ⟩ := nonempty_diffeomorph_plane (I := 𝓡 2) (D := (⊤ : Opens X))
    ⟨((Homeomorph.Set.univ X).trans ψ.symm).trans L.symm.toHomeomorph⟩
  refine ⟨fun v => (Φ v).1, fun v => (Φ.isLocalDiffeomorph v).comp (K := 𝓡 2) (P := X)
    (Opens.isLocalDiffeomorph_val _ (Φ v)), Subtype.val_injective.comp Φ.injective, ?_⟩
  exact eq_univ_of_forall fun x => ⟨Φ.symm ⟨x, trivial⟩,
    congrArg Subtype.val (Φ.apply_symm_apply _)⟩

namespace SideBand

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] (c : SideBand M)

instance secondCountableTopology_capped [SecondCountableTopology M] :
    SecondCountableTopology c.Capped :=
  have hR : IsOpenEmbedding (OpenGluing.right c.gluingMap) := OpenGluing.isOpenEmbedding_right
  have hU : ∀ b : Bool, IsOpen (cond b (range c.outer) (range (OpenGluing.right c.gluingMap))) :=
    fun b => by cases b <;> [exact hR.isOpen_range; exact c.isOpenEmbedding_outer.isOpen_range]
  have : ∀ b : Bool, SecondCountableTopology
      ↥(cond b (range c.outer) (range (OpenGluing.right c.gluingMap))) := fun b => by
    cases b
    · exact hR.isEmbedding.toHomeomorph.symm.isInducing.secondCountableTopology
    · exact c.isOpenEmbedding_outer.isEmbedding.toHomeomorph.symm.isInducing.secondCountableTopology
  secondCountableTopology_of_countable_cover hU (eq_univ_of_forall fun x => by
    rcases c.exists_outer_or_centre x with ⟨a, rfl⟩ | rfl
    exacts [mem_iUnion.2 ⟨true, mem_range_self a⟩, mem_iUnion.2 ⟨false, mem_range_self _⟩])

/-- The capped piece of an oriented surface is orientable. -/
theorem nonempty_orientation (o : ManifoldOrientation (𝓡 2) M) :
    Nonempty (ManifoldOrientation (𝓡 2) c.Capped) := by
  classical
  set std := (standardOrientation 2).restrict disc
  have hd : ∀ b ∈ {b : disc | discPoint b ≠ 0},
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ c.gluingMap b := c.isLocalDiffeomorphAt_attach
  have hs : IsPreconnected {b : disc | discPoint b ≠ 0} := by
    have h : {b : disc | discPoint b ≠ 0} = (fun z : {z : ℂ // z ∈ ball (0 : ℂ) 1 \ {0}} =>
        toDisc z (mem_ball_zero_iff.1 z.2.1)) '' univ := by
      ext b
      refine ⟨fun hb => ⟨⟨discPoint b, mem_ball_zero_iff.2 (norm_discPoint_lt b), hb⟩, trivial,
        injective_discPoint (discPoint_toDisc _ _)⟩, ?_⟩
      rintro ⟨z, -, rfl⟩
      show discPoint _ ≠ 0
      rw [discPoint_toDisc]
      exact z.2.2
    rw [h]
    have : PreconnectedSpace {z : ℂ // z ∈ ball (0 : ℂ) 1 \ {0}} := by
      refine Subtype.preconnectedSpace ?_
      rw [show ball (0 : ℂ) 1 \ {0} = planeBandPoint '' ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) from ?_]
      · exact (isConnected_univ.prod isConnected_Ioi).isPreconnected.image planeBandPoint
          (by unfold planeBandPoint; fun_prop)
      · refine Eq.symm ?_
        ext z
        constructor
        · rintro ⟨q, ⟨-, hq⟩, rfl⟩
          exact ⟨mem_ball_zero_iff.2 (EndSystem.norm_planeBandPoint_lt_one hq),
            planeBandPoint_ne_zero q⟩
        · rintro ⟨hz, hz0⟩
          exact ⟨planeBandCoord z, ⟨trivial,
            EndSystem.planeBandCoord_pos hz0 (mem_ball_zero_iff.1 hz)⟩,
            planeBandPoint_bandCoord hz0⟩
    exact isPreconnected_univ.image _ ((EndSystem.planeCoord.symm.continuous.comp
      continuous_subtype_val).subtype_mk _).continuousOn
  set h₀ := toDisc (1 / 2) (by norm_num)
  have hmem : h₀ ∈ {b : disc | discPoint b ≠ 0} := by
    show discPoint h₀ ≠ 0
    simp [h₀, discPoint_toDisc]
  let oD : ManifoldOrientation (𝓡 2) disc :=
    if PreservesOrientationAt std (o.restrict c.piece) c.gluingMap h₀ then std else -std
  refine ⟨OpenGluing.orientation (oA := o.restrict c.piece) (oB := oD) fun b hb => ?_⟩
  refine PreservesOrientationAt.of_isPreconnected hs
    (fun y hy => (hd y hy).contMDiffAt.of_le (by simp))
    (fun y hy => bijective_differential (hd y hy) (by simp)) hmem ?_ (y := b) hb
  simp only [oD]
  split_ifs with hp
  · exact hp
  · exact preservesOrientationAt_neg_left_iff.2 ((preservesOrientationAt_or_neg
      (bijective_differential (hd _ hmem) (by simp))).resolve_left hp)

variable [T2Space M] [SecondCountableTopology M] [PreconnectedSpace M]

/-- When maps constant on the rest kill all loops, the side of the curve is compact or the piece
has a coordinate at an end, outside the neighbourhoods of which the side is compact. -/
theorem isCompact_or_exists_end (o : ManifoldOrientation (𝓡 2) M)
    (hkill : ∀ f : C(M, c.Capped), (∃ y, ∀ x ∉ c.piece, f x = y) → ∀ (x : M) (q : Path x x),
      (q.map f.continuous).Homotopic (Path.refl (f x))) :
    IsCompact {x | c.level x ≤ 0} ∨ ∃ q : ℂ → M,
      (∀ z ≠ 0, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ q z) ∧ InjOn q {0}ᶜ ∧
      q '' {0}ᶜ = c.piece ∧ (∀ R : ℝ, IsClosed (q '' {z | z ≠ 0 ∧ ‖z‖ ≤ R})) ∧
      ∀ r > 0, IsCompact (q '' {z | r ≤ ‖z‖} ∩ {x | c.level x ≤ 0}) := by
  set side : Set c.piece := {a | c.level a ≤ 0}
  have hside : c.outer '' side = (range (OpenGluing.right c.gluingMap))ᶜ := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩ ⟨b, hb⟩
      have hbs := (OpenGluing.left_eq_right_iff.1 hb.symm)
      exact (not_lt.2 ha) (c.mem_gluingMap_target.1 ⟨b, hbs.1, hbs.2⟩)
    · intro hx
      rcases c.exists_outer_or_centre x with ⟨a, rfl⟩ | rfl
      · refine ⟨a, show c.level a ≤ 0 from not_lt.1 fun ha => hx ?_, rfl⟩
        obtain ⟨b, hb, hba⟩ : a ∈ c.attach '' {b | discPoint b ≠ 0} := c.mem_gluingMap_target.2 ha
        exact ⟨b, ((OpenGluing.left_eq_right_iff (Φ := c.gluingMap)).2 ⟨hb, hba⟩).symm⟩
      · exact absurd (mem_range_self _) hx
  have hsideC : IsClosed (c.outer '' side) := by
    rw [hside]
    exact (OpenGluing.isOpenEmbedding_right (Φ := c.gluingMap)).isOpen_range.isClosed_compl
  have hsideM : {x | c.level x ≤ 0} = Subtype.val '' side := by
    ext x
    exact ⟨fun hx => ⟨⟨x, show c.level x < 1 by linarith [show c.level x ≤ 0 from hx]⟩, hx, rfl⟩,
      fun ⟨a, ha, hax⟩ => hax ▸ ha⟩
  -- a compact part of the capped piece meets the side in a compact set
  have hpart : ∀ K : Set c.Capped, IsCompact K →
      IsCompact (Subtype.val '' (c.outer ⁻¹' K ∩ side)) := fun K hK => by
    refine IsCompact.image ?_ continuous_subtype_val
    rw [c.isOpenEmbedding_outer.isInducing.isCompact_iff, image_preimage_inter]
    exact hK.inter_right hsideC
  by_cases hc : CompactSpace c.Capped
  · refine .inl ?_
    simpa [hsideM] using hpart univ isCompact_univ
  refine .inr ?_
  have := c.t2Space_capped
  have := c.simplyConnectedSpace_capped hkill
  obtain ⟨oC⟩ := c.nonempty_orientation o
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) c.Capped
  obtain ⟨ψ⟩ := (hasPlaneCharts_of_manifoldInterior_eq_univ
    (manifoldInterior_eq_univ_of_chartedSpace (M := c.Capped))).nonempty_homeomorph_complex hc
  obtain ⟨φ₀, hφd, hφi, hφr⟩ := exists_smoothPlane_of_homeomorph ψ
  obtain ⟨v, hv⟩ := hφr.ge (mem_univ c.centre)
  -- the plane with the centre at the origin, seen from infinity
  let ζ : ℂ → EuclideanSpace ℝ (Fin 2) := fun z => v + EndSystem.planeCoord.symm z⁻¹
  have hζ : ∀ z ≠ 0, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ ζ z := fun z hz => by
    let T : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
      { toEquiv := Equiv.addLeft v
        contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
        contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
    exact ((isLocalDiffeomorphAt_inv hz).comp (K := 𝓡 2) (P := EuclideanSpace ℝ (Fin 2))
      (EndSystem.planeCoord.symm.toDiffeomorph.isLocalDiffeomorph _)).comp (K := 𝓡 2)
      (P := EuclideanSpace ℝ (Fin 2)) (T.isLocalDiffeomorph _)
  have hζi : Injective ζ := fun a b h =>
    inv_injective (EndSystem.planeCoord.symm.injective (add_left_cancel h))
  have hout : ∀ z ≠ 0, φ₀ (ζ z) ∈ range c.outer := fun z hz => by
    rw [c.range_outer]
    intro h
    exact inv_ne_zero hz (EndSystem.planeCoord.symm.injective
      (by simpa [ζ] using hφi ((mem_singleton_iff.1 h).trans hv.symm)))
  let g : ℂ → c.piece := fun z => Function.invFun c.outer (φ₀ (ζ z))
  have hg : ∀ z ≠ 0, c.outer (g z) = φ₀ (ζ z) := fun z hz => Function.invFun_eq (hout z hz)
  have hgd : ∀ z ≠ 0, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ g z := fun z hz => by
    have hev : c.outer ∘ g =ᶠ[𝓝 z] φ₀ ∘ ζ := (isOpen_ne.eventually_mem hz).mono fun w hw => hg w hw
    have hall := ((hζ z hz).comp (K := 𝓡 2) (P := c.Capped) (hφd (ζ z))).congr_of_eventuallyEq hev
    refine (OpenGluing.isLocalDiffeomorph_left (g z)).of_comp ?_ hall
    exact c.isOpenEmbedding_outer.isInducing.continuousAt_iff.2 hall.contMDiffAt.continuousAt
  have hpre : ∀ S : Set ℂ, (0 : ℂ) ∉ S → g '' S = c.outer ⁻¹' (φ₀ '' (ζ '' S)) := fun S hS => by
    ext a
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨ζ z, mem_image_of_mem _ hz, (hg z fun h => hS (h ▸ hz)).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, he⟩
      exact ⟨z, hz, c.isOpenEmbedding_outer.injective ((hg z fun h => hS (h ▸ hz)).trans he)⟩
  refine ⟨fun z => g z, fun z hz => (hgd z hz).comp (K := 𝓡 2) (P := M)
    (c.piece.isLocalDiffeomorph_val _), fun a ha b hb h => hζi (hφi ?_), ?_, fun R => ?_,
    fun r hr => ?_⟩
  · rw [← hg a ha, ← hg b hb, Subtype.ext (show (g a : M) = g b from h)]
  · rw [← image_image Subtype.val g]
    rw [hpre _ (by simp)]
    have : c.outer ⁻¹' (φ₀ '' (ζ '' {0}ᶜ)) = univ := eq_univ_of_forall fun a => by
      obtain ⟨u, hu⟩ := hφr.ge (mem_univ (c.outer a))
      refine ⟨u, ⟨(EndSystem.planeCoord (u - v))⁻¹, ?_, ?_⟩, hu⟩
      · simp only [mem_compl_iff, mem_singleton_iff, inv_eq_zero,
          map_eq_zero_iff EndSystem.planeCoord EndSystem.planeCoord.injective, sub_eq_zero]
        rintro rfl
        exact c.outer_ne_centre a (hu.symm.trans hv)
      · simp [ζ]
    rw [this, image_univ, Subtype.range_coe]
  · -- the punctured discs are closed
    set S := {z : ℂ | z ≠ 0 ∧ ‖z‖ ≤ R}
    rcases le_or_gt R 0 with hR | hR
    · convert isClosed_empty
      exact image_eq_empty.2 (eq_empty_of_forall_notMem fun z hz =>
        hz.1 (norm_le_zero_iff.1 (hz.2.trans hR)))
    have hS : φ₀ '' (ζ '' S) = φ₀ '' {u | R⁻¹ ≤ ‖EndSystem.planeCoord (u - v)‖} := by
      congr 1
      ext u
      constructor
      · rintro ⟨z, hz, rfl⟩
        simp only [ζ, mem_ofPred_eq, add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply,
          norm_inv]
        exact inv_anti₀ (norm_pos_iff.2 hz.1) hz.2
      · intro hu
        have h0 : 0 < ‖EndSystem.planeCoord (u - v)‖ := (inv_pos.2 hR).trans_le hu
        exact ⟨(EndSystem.planeCoord (u - v))⁻¹, ⟨inv_ne_zero (norm_pos_iff.1 h0),
          by rw [norm_inv]; exact inv_le_of_inv_le₀ hR hu⟩, by simp [ζ]⟩
    have hcl : IsClosed (φ₀ '' (ζ '' S)) := by
      rw [hS]
      let H : EuclideanSpace ℝ (Fin 2) ≃ₜ c.Capped :=
        (Equiv.ofBijective φ₀ ⟨hφi, range_eq_univ.1 hφr⟩).toHomeomorphOfContinuousOpen
          hφd.contMDiff.continuous hφd.isOpenMap
      exact H.isClosed_image.2 (isClosed_le continuous_const
        (EndSystem.planeCoord.continuous.comp (continuous_sub_right v)).norm)
    show IsClosed ((fun z => (g z : M)) '' S)
    rw [← image_image Subtype.val g]
    rw [hpre _ (fun h => h.1 rfl), ← c.preimage_collapse]
    · exact hcl.preimage c.collapse.continuous
    · rintro ⟨_, ⟨z, hz, rfl⟩, he⟩
      exact absurd (he ▸ hout z hz.1) (by rw [c.range_outer]; exact fun h => h rfl)
  · have hS : (0 : ℂ) ∉ {z : ℂ | r ≤ ‖z‖} := fun h =>
      (not_le.2 hr) (show r ≤ 0 by simpa using h)
    have hKc : IsCompact (φ₀ '' (ζ '' {z | r ≤ ‖z‖}) ∪ {c.centre}) := by
      have : φ₀ '' (ζ '' {z | r ≤ ‖z‖}) ∪ {c.centre} =
          φ₀ '' ((fun w => v + EndSystem.planeCoord.symm w) '' closedBall 0 r⁻¹) := by
        rw [← hv, ← image_singleton, ← image_union]
        congr 1
        ext u
        constructor
        · rintro (⟨z, hz, rfl⟩ | rfl)
          · exact ⟨z⁻¹, by simpa using inv_anti₀ hr hz, rfl⟩
          · exact ⟨0, by simp [inv_nonneg.2 hr.le], by simp⟩
        · rintro ⟨w, hw, rfl⟩
          rcases eq_or_ne w 0 with rfl | h0
          · exact .inr (by simp)
          · refine .inl ⟨w⁻¹, ?_, by simp [ζ]⟩
            rw [mem_ofPred_eq, norm_inv]
            exact le_inv_of_le_inv₀ (norm_pos_iff.2 h0) (mem_closedBall_zero_iff.1 hw)
      rw [this]
      exact ((isCompact_closedBall _ _).image (by fun_prop)).image hφd.contMDiff.continuous
    convert hpart _ hKc using 1
    rw [hsideM, ← image_image Subtype.val g, hpre _ hS,
      ← image_inter Subtype.val_injective]
    congr 1
    ext a
    simp only [mem_inter_iff, mem_preimage, mem_union, mem_singleton_iff]
    exact and_congr_left fun _ => (or_iff_left (c.outer_ne_centre a)).symm

end SideBand

end Canon
