/-
Models whose pushed circle bounds a disc.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.TurnCircle
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.TurnPushed
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.TurnedTubes
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.SpinNear

/-!
# Models whose pushed circle bounds

Let a simply connected open set meet a Whitney model in the complement of the two sheets, and let
it stay spin near the middle of the upper arc when it is spin.  A turn over that arc changes by one
the value on the pushed circle of the class odd on turns, so after one turn or none the circle
takes the value of a circle in a ball and bounds a disc in the set with the framing of the model.

## Main results

* `SimplyConnectedFour.exists_boundingModel`: the turned model and the disc.
-/

open Set Function Filter Topology Metric Module Canon HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- A wider box about the middle of the lower arc. -/
private def wideBox (η : ℝ) : Set (ℂ × ℂ) :=
  {z | |z.1.re| < 2 / 5 ∧ ‖normalPart z‖ < η ∧ |z.2.re| < 2 * η}

/-- Thin wider boxes lie in a neighbourhood of the arc, read through the exchange. -/
private theorem exists_wideBox_subset {N : Set (ℂ × ℂ)} (hN : IsOpen N)
    (he : whitneyEdge ×ˢ {0} ⊆ N) :
    ∃ η, 0 < η ∧ η ≤ 1 / 4 ∧ turnBox η ⊆ N ∧ sheetSwap '' turnBox η ⊆ N ∧
      sheetSwap '' wideBox η ⊆ N := by
  obtain ⟨η₀, hη₀, hη₀4, hb, hb'⟩ := exists_turnBox_subset hN he
  let K : Set (ℂ × ℂ) := (fun t : ℝ => ((t : ℂ), (0 : ℂ))) '' Icc (-(2 / 5)) (2 / 5)
  have hK : IsCompact K :=
    isCompact_Icc.image (Complex.continuous_ofReal.prodMk continuous_const)
  obtain ⟨δ, hδ, hδN⟩ := hK.exists_thickening_subset_open
    (hN.preimage contDiff_sheetSwap.continuous) (by
      rintro _ ⟨t, ht, rfl⟩
      have hsq : (0 : ℝ) ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      refine he ⟨⟨⟨?_, ?_⟩, Or.inr ?_⟩, ?_⟩ <;> simp [sheetSwap, Complex.ext_iff, hsq])
  let η := min η₀ (δ / 4)
  have hη : η ≤ η₀ := min_le_left _ _
  refine ⟨η, lt_min hη₀ (by linarith), hη.trans hη₀4, (turnBox_mono hη).trans hb,
    (image_mono (turnBox_mono hη)).trans hb', ?_⟩
  rintro _ ⟨z, ⟨hre, hn, hy⟩, rfl⟩
  refine hδN (mem_thickening_iff.2 ⟨_, ⟨z.1.re, ⟨(abs_le.1 hre.le).1, (abs_le.1 hre.le).2⟩, rfl⟩,
    ?_⟩)
  have h1 := (Complex.abs_re_le_norm (normalPart z)).trans_lt hn
  have h2 := (Complex.abs_im_le_norm (normalPart z)).trans_lt hn
  rw [normalPart_apply] at h1 h2
  have hη' : η ≤ δ / 4 := min_le_right _ _
  rw [Prod.dist_eq, dist_zero_right, dist_eq_norm]
  refine max_lt ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_)
    (z.2.norm_le_abs_re_add_abs_im.trans_lt (by linarith))
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_self,
    abs_zero, sub_zero, zero_add]
  linarith

/-- Coordinates of the wider box: they fill the middle of the sheet and read it as the plane
`z = 0`. -/
private theorem exists_boxChart {η : ℝ} (hη : 0 < η) :
    ∃ g : ℂ × ℂ → ℂ × ℂ, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ g ∧ Injective g ∧
      (∀ z, g z ∈ wideBox η) ∧ turnBox η ∩ sheet ⊆ range g ∧ (∀ z, g z ∈ sheet ↔ z.1 = 0) ∧
      g 0 = 0 := by
  let ℓ : (ℂ × ℂ) ≃ₗ[ℝ] ℂ × ℂ :=
    { toFun := fun w => (⟨2 / 5 * w.2.re, w.1.re⟩, ⟨2 * η * w.2.im, w.1.im⟩)
      invFun := fun z => (⟨z.1.im, z.2.im⟩, ⟨5 / 2 * z.1.re, z.2.re / (2 * η)⟩)
      map_add' := fun u v => by
        refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp <;> ring
      map_smul' := fun c v => by
        refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp <;> ring
      left_inv := fun w => by
        refine Prod.ext (Complex.ext rfl rfl) (Complex.ext ?_ ?_)
        · show 5 / 2 * (2 / 5 * w.2.re) = w.2.re
          ring
        · show 2 * η * w.2.im / (2 * η) = w.2.im
          field_simp
      right_inv := fun z => by
        refine Prod.ext (Complex.ext ?_ rfl) (Complex.ext ?_ rfl)
        · show 2 / 5 * (5 / 2 * z.1.re) = z.1.re
          ring
        · show 2 * η * (z.2.re / (2 * η)) = z.2.re
          field_simp }
  let L := ℓ.toContinuousLinearEquiv
  let φ := OpenPartialHomeomorph.univBall (0 : ℂ) η
  let ψ := OpenPartialHomeomorph.univBall (0 : ℂ) 1
  have hb : ∀ {r : ℝ}, 0 < r → ∀ x : ℂ, ‖OpenPartialHomeomorph.univBall (0 : ℂ) r x‖ < r :=
    fun {r} hr x => mem_ball_zero_iff.1 (OpenPartialHomeomorph.univBall_target (0 : ℂ) hr ▸
      (OpenPartialHomeomorph.univBall (0 : ℂ) r).map_source (x := x) (by simp))
  have hl : ∀ {r : ℝ}, 0 < r →
      IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (OpenPartialHomeomorph.univBall (0 : ℂ) r) :=
    fun {r} hr x => (Manifold.partialDiffeomorphUnivBall (0 : ℂ) hr).isLocalDiffeomorphAt
      𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (by simp [Manifold.partialDiffeomorphUnivBall])
  have hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (Prod.map φ ψ) := fun w => by
    have h := (hl hη w.1).prodMap (hl one_pos w.2)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  refine ⟨fun w => L (Prod.map φ ψ w), fun w => IsLocalDiffeomorphAt.comp _ _ (hp w)
    (L.toDiffeomorph.isLocalDiffeomorph _), fun u v h => ?_, fun w => ?_, ?_, fun w => ?_, ?_⟩
  · have h' := Prod.ext_iff.1 (L.injective h)
    exact Prod.ext (φ.injOn (by simp [φ]) (by simp [φ]) h'.1)
      (ψ.injOn (by simp [ψ]) (by simp [ψ]) h'.2)
  · refine ⟨?_, ?_, ?_⟩
    · show |2 / 5 * (ψ w.2).re| < 2 / 5
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
      nlinarith [(Complex.abs_re_le_norm (ψ w.2)).trans_lt (hb one_pos w.2)]
    · rw [normalPart_apply]
      exact hb hη w.1
    · show |2 * η * (ψ w.2).im| < 2 * η
      rw [abs_mul, abs_of_pos (show 0 < 2 * η by linarith)]
      nlinarith [(Complex.abs_im_le_norm (ψ w.2)).trans_lt (hb one_pos w.2)]
  · rintro z ⟨⟨hre, hg⟩, hz⟩
    have h2 : |z.2.re| < η := (le_max_right _ _).trans_lt hg
    have hw : (ℓ.symm z).2 ∈ ψ.target := by
      rw [OpenPartialHomeomorph.univBall_target (0 : ℂ) one_pos, mem_ball_zero_iff,
        ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
      show 5 / 2 * z.1.re * (5 / 2 * z.1.re) + z.2.re / (2 * η) * (z.2.re / (2 * η)) < 1
      have h3 : (z.2.re / (2 * η)) ^ 2 < 1 / 4 := by
        rw [div_pow, div_lt_iff₀ (by positivity)]
        nlinarith [abs_lt.1 h2]
      nlinarith [abs_le.1 hre]
    refine ⟨(0, ψ.symm (ℓ.symm z).2), ?_⟩
    show ℓ (φ 0, ψ (ψ.symm (ℓ.symm z).2)) = z
    rw [ψ.right_inv hw, OpenPartialHomeomorph.univBall_apply_zero,
      show ((0 : ℂ), (ℓ.symm z).2) = ℓ.symm z from Prod.ext
        ((normalPart_apply z).symm.trans (mem_sheet_iff.1 hz)).symm rfl, ℓ.apply_symm_apply]
  · rw [mem_sheet_iff, normalPart_apply]
    exact ⟨fun h => φ.injOn (by simp [φ]) (by simp [φ])
        (h.trans (OpenPartialHomeomorph.univBall_apply_zero 0 η).symm),
      fun h => (congrArg φ h).trans (OpenPartialHomeomorph.univBall_apply_zero 0 η)⟩
  · show L (φ 0, ψ 0) = 0
    rw [OpenPartialHomeomorph.univBall_apply_zero, OpenPartialHomeomorph.univBall_apply_zero]
    exact map_zero L

variable {X : ClosedFour} {S : Set X.carrier}

/-- Equal tubes have equal frames. -/
private theorem frameLoop_congr_eq {U U' : CircleModel → X.carrier} (h : U = U')
    (hU : IsCircleTube X U) (hU' : IsCircleTube X U') (hB : ∀ θ, U (0, θ) ∈ S)
    (hB' : ∀ θ, U' (0, θ) ∈ S) : hU.frameLoop hB = hU'.frameLoop hB' := by
  subst h
  rfl

/-- **A model whose circle bounds.** -/
theorem exists_boundingModel (hS : IsOpen S) [SimplyConnectedSpace ↥S]
    {F F' : SphereModel → X.carrier} {p q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {Θ : ℂ × ℂ → X.carrier} {N : Set (ℂ × ℂ)} (hm : IsWhitneyModel F F' p q Θ N)
    (hoff : ∀ z ∈ N, Θ z ∈ S ↔ z ∉ sheet ∪ sheet')
    (hgood : IsSpinOn X.orientation S → IsSpinNear X S (Θ (Complex.I, 0))) :
    ∃ (Θ₁ : ℂ × ℂ → X.carrier) (N₁ : Set (ℂ × ℂ)) (ρ : Circle → ℝ) (r : ℝ) (τ : ℂ ≃ₗᵢ[ℝ] ℂ)
      (E : ℂ × ℂ → X.carrier) (W : Set (ℂ × ℂ)),
      IsWhitneyModel F F' p q Θ₁ N₁ ∧ IsPushed ρ r τ N₁ ∧
      (∀ z ∈ N₁, Θ₁ z ∈ S ↔ z ∉ sheet ∪ sheet') ∧ Θ₁ '' N₁ ⊆ Θ '' N ∧
      (∀ z ∈ whitneyEdge ×ˢ ({0} : Set ℂ), Θ₁ z = Θ z) ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ E ∧ Injective E ∧ range E ⊆ S ∧
      IsOpen W ∧ (∀ θ, (radialPoint θ (ρ θ), (0 : ℂ)) ∈ W) ∧ EqOn E Θ₁ W := by
  classical
  -- the boxes and the circle
  obtain ⟨η, hη0, hη, hb, hb', hw⟩ := exists_wideBox_subset hm.isOpen hm.edge_subset
  let N₁ := turnNhd N η
  have hN₁o : IsOpen N₁ := (hm.isOpen.inter (isOpen_turnDomain η)).connectedComponentIn
  have he₁ : whitneyEdge ×ˢ {0} ⊆ N₁ := edge_subset_turnNhd hη0 hm.edge_subset
  have hm₁ : IsWhitneyModel F F' p q Θ N₁ :=
    hm.mono hN₁o he₁ fun z hz => (turnNhd_subset hz).1
  obtain ⟨ρ, r, hP₂⟩ := exists_isPushed (hN₁o.inter (isOpen_turnRoom η))
    (subset_inter he₁ (edge_subset_turnRoom hη0))
  have hP : ∀ τ, IsPushed ρ r τ N₁ := fun τ =>
    ⟨(hP₂ τ).contMDiff, (hP₂ τ).pos, (hP₂ τ).radius_lt, (hP₂ τ).mem_interior,
      fun _ hx => ⟨((hP₂ τ).range_subset hx).1.1, ((hP₂ τ).range_subset hx).2⟩,
      fun θ t ht hd => ((hP₂ τ).between_subset θ t ht hd).1⟩
  obtain ⟨o, ho⟩ := hm₁.exists_orientation isPreconnected_connectedComponentIn
  obtain ⟨τ, hU₀⟩ := hm₁.exists_isCircleTube_pushed hP
  obtain ⟨z, hz0, hz, -, -, hdeg'⟩ := (hP₂ τ).exists_turnCircle hη inter_subset_right
  set Q := pushedTube ρ r τ with hQdef
  let m' : C(Circle, Circle) := ⟨middleTurn (swapCircle z), hz.swap.continuous_middleTurn⟩
  have hQ : ∀ x, Q x ∈ N₁ \ (sheet ∪ sheet') := fun x => (hP τ).range_subset (mem_range_self x)
  have hQd : ∀ x, Q x ∈ turnDomain η := fun x => (turnNhd_subset (hQ x).1).2
  have hQl : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ Q :=
    (hP τ).isLocalDiffeomorph_pushedTube
  have hQ0 : ∀ θ, Q (0, θ) = (radialPoint θ (ρ θ), 0) := fun θ => by
    simp [hQdef, pushedTube, squash, Complex.ext_iff]
  have hQo : ∀ x, modelOrientation.PreservesAt (planesOrientation o) Q x := fun x =>
    Manifold.Orientation.PreservesAt.of_comp_left (ho _ (hQ x).1) (hU₀.preserves x)
      ((hm₁.isLocalDiffeomorphAt _ (hQ x).1).contMDiffAt.mdifferentiableAt (by simp))
      ((hQl x).contMDiffAt.mdifferentiableAt (by simp))
  -- the turned models
  have hmaps := fun j => mapsTo_doubleTurn hη0 hη hm.edge_subset hb hb' 0 j
  have hmodel : ∀ j, IsWhitneyModel F F' p q (Θ ∘ doubleTurn η 0 j) N₁ := fun j =>
    hm.comp_doubleTurn hη0 hη hb hb' 0 j
  have hoff₁ : ∀ j, ∀ w ∈ N₁, (Θ ∘ doubleTurn η 0 j) w ∈ S ↔ w ∉ sheet ∪ sheet' := fun j w hw => by
    rw [comp_apply, hoff _ (turnNhd_subset (hmaps j hw)).1]
    exact not_congr (or_congr (doubleTurn_mem_iff hη 0 j w).1 (doubleTurn_mem_iff hη 0 j w).2)
  have hU : ∀ j, IsCircleTube X ((Θ ∘ doubleTurn η 0 j) ∘ Q) := fun j => by
    have hl : ∀ x, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (doubleTurn η 0 j) (Q x) :=
      fun x => isLocalDiffeomorphAt_doubleTurn hη 0 j (hQd x)
    have hout := fun x => hm₁.isLocalDiffeomorphAt _ (hmaps j (hQ x).1)
    refine ⟨fun x => IsLocalDiffeomorphAt.comp _ _ (hQl x)
      ((hmodel j).isLocalDiffeomorphAt _ (hQ x).1), fun x y hxy =>
      (hP τ).injective_pushedTube ((hmodel j).injOn (hQ x).1 (hQ y).1 hxy), fun x => ?_⟩
    exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.PreservesAt.comp (ho _ (hmaps j (hQ x).1))
        (preservesAt_doubleTurn hη 0 j (hQd x))
        ((hout x).contMDiffAt.mdifferentiableAt (by simp))
        ((hl x).contMDiffAt.mdifferentiableAt (by simp))) (hQo x)
      (((hmodel j).isLocalDiffeomorphAt _ (hQ x).1).contMDiffAt.mdifferentiableAt (by simp))
      ((hQl x).contMDiffAt.mdifferentiableAt (by simp))
  have hUS : ∀ j θ, ((Θ ∘ doubleTurn η 0 j) ∘ Q) (0, θ) ∈ S := fun j θ =>
    (hoff₁ j _ (hQ _).1).2 (hQ _).2
  -- a small model
  have hDo : IsOpen (N₁ ∩ Θ ⁻¹' S) := ContinuousOn.isOpen_inter_preimage
    (fun w hw => (hm₁.isLocalDiffeomorphAt w hw).contMDiffAt.continuousAt.continuousWithinAt)
    hN₁o hS
  obtain ⟨jb, hjb, hjbi, hjbo, hjbr⟩ := exists_model_ball (X := X) (o := o) hDo
    (z₀ := Q (0, 1)) ⟨(hQ _).1, (hoff _ (turnNhd_subset (hQ _).1).1).2 (hQ _).2⟩
    (fun w hw => hm₁.isLocalDiffeomorphAt w hw.1) (hm₁.injOn.mono inter_subset_left)
    fun w hw => ho w hw.1
  have hjbS : range jb ⊆ S := hjbr.trans (image_subset_iff.2 fun _ hw => hw.2)
  have hT : IsCircleTube X (jb ∘ Q) :=
    ⟨fun x => IsLocalDiffeomorphAt.comp _ _ (hQl x) (hjb _),
      hjbi.comp (hP τ).injective_pushedTube, fun x =>
      Manifold.Orientation.PreservesAt.comp (hjbo _) (hQo x)
        (hjb.contMDiff.mdifferentiableAt (by simp))
        ((hQl x).contMDiffAt.mdifferentiableAt (by simp))⟩
  have hTS : ∀ θ, (jb ∘ Q) (0, θ) ∈ S := fun θ => hjbS (mem_range_self _)
  -- the turn
  have hchoice : ∃ j : ℤ, ∀ u : singularHomology 1 ↥(framesOn X.orientation S) →+ ZMod 2,
      IsTurnOdd u → u (closedCurveClass ((hU j).frameLoop (hUS j))) =
        u (closedCurveClass (hT.frameLoop hTS)) := by
    by_cases hsp : IsSpinOn X.orientation S
    swap
    · exact ⟨0, fun u hu => absurd ⟨u, hu⟩ hsp⟩
    obtain ⟨g, hg, hgi, hgw, hgc, hgs, hg0⟩ := exists_boxChart hη0
    let e : ℂ × ℂ → X.carrier := fun w => Θ (sheetSwap (g w))
    have hgN : ∀ w, sheetSwap (g w) ∈ N := fun w => hw ⟨g w, hgw w, rfl⟩
    have he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e := fun w =>
      IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ (hg w)
        (sheetSwapDiffeo.isLocalDiffeomorph _)) (hm.isLocalDiffeomorphAt _ (hgN w))
    have hei : Injective e := fun v w h =>
      hgi (sheetSwapDiffeo.injective (hm.injOn (hgN v) (hgN w) h))
    have hemem : ∀ w, e w ∈ S ↔ w.1 ≠ 0 := fun w => by
      rw [hoff _ (hgN w), mem_union, (sheetSwap_mem_iff _).1, (sheetSwap_mem_iff _).2, hgs w]
      refine ⟨fun h hw => h (Or.inr hw), fun h hw => ?_⟩
      rcases hw with ⟨h1, -⟩ | hw
      · have h2 := (Complex.abs_re_le_norm (normalPart (g w))).trans_lt (hgw w).2.1
        rw [normalPart_apply] at h2
        nlinarith [abs_lt.1 (hgw w).1, (abs_lt.1 h2).2]
      · exact h hw
    have hmid : e (0, 0) = Θ (Complex.I, 0) := by
      show Θ (sheetSwap (g 0)) = _
      rw [hg0]
      simp [sheetSwap]
      exact congrArg Θ (Prod.ext (Complex.ext rfl rfl) rfl)
    obtain ⟨v, hv⟩ := isSpinOn_union_range hS he hei hemem (w := 0) (hmid ▸ hgood hsp)
    have hu₀ := hv.restrictHom (subset_union_left (s := S) (t := range e))
    let a : ℤ → ZMod 2 := fun j =>
      restrictHom (preimage_mono (subset_union_left (s := S) (t := range e))) v
        (closedCurveClass ((hU j).frameLoop (hUS j)))
    have hshift : ∀ j, a j = a 0 + j := fun j => by
      obtain ⟨o', ho'⟩ := exists_orientation_sheetSwap o
      let D := sheetSwap ⁻¹' N₁
      have hbox : ∀ y ∈ turnBox η, y ∈ D ∧ Θ (sheetSwap y) ∈ S ∪ range e := fun y hy => by
        refine ⟨image_turnBox_subset_turnNhd hη0 hm.edge_subset hb' ⟨y, hy, rfl⟩, ?_⟩
        by_cases hys : y ∈ sheet
        · obtain ⟨w, hw⟩ := hgc ⟨hy, hys⟩
          exact Or.inr ⟨w, congrArg (Θ ∘ sheetSwap) hw⟩
        · refine Or.inl ((hoff _ (hb' ⟨y, hy, rfl⟩)).2 ?_)
          rw [mem_union, (sheetSwap_mem_iff _).1, (sheetSwap_mem_iff _).2]
          exact not_or.2 ⟨notMem_sheet'_of_mem_turnBox hη hy, hys⟩
      have hdi : ∀ y ∈ D, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (Θ ∘ sheetSwap) y :=
        fun y hy => IsLocalDiffeomorphAt.comp _ _ (sheetSwapDiffeo.isLocalDiffeomorph y)
          (hm₁.isLocalDiffeomorphAt _ hy)
      have hoi : ∀ y ∈ D, (planesOrientation o').PreservesAt X.orientation (Θ ∘ sheetSwap) y :=
        fun y hy => Manifold.Orientation.PreservesAt.comp (ho _ hy) (ho' y).2
          ((hm₁.isLocalDiffeomorphAt _ hy).contMDiffAt.mdifferentiableAt (by simp))
          (contDiff_sheetSwap.contMDiff.mdifferentiableAt (by simp))
      have heq : (Θ ∘ sheetSwap) ∘ sheetTurn η j ∘ sheetSwap ∘ Q = (Θ ∘ doubleTurn η 0 j) ∘ Q :=
        funext fun x => by simp only [comp_apply, doubleTurn, sheetTurn', sheetTurn_zero]
      have heq0 : (Θ ∘ sheetSwap) ∘ sheetSwap ∘ Q = (Θ ∘ doubleTurn η 0 0) ∘ Q :=
        funext fun x => by
          simp only [comp_apply, doubleTurn, sheetTurn', sheetTurn_zero, sheetSwap_sheetSwap]
      have key := hv.apply_turned (hS.union he.isOpen_range)
        (hN₁o.preimage contDiff_sheetSwap.continuous) hdi hoi hη hbox (P := sheetSwap ∘ Q)
        (fun x => IsLocalDiffeomorphAt.comp _ _ (hQl x) (sheetSwapDiffeo.isLocalDiffeomorph _))
        (fun x => show sheetSwap (sheetSwap (Q x)) ∈ N₁ by rw [sheetSwap_sheetSwap]; exact (hQ x).1)
        (fun θ => sheetSwap_mem_turnDomain (hQd _)) j (heq0 ▸ hU 0) (heq ▸ hU j)
        (fun θ => Or.inl (by
          have := congrFun heq0 (0, θ)
          simp only [comp_apply] at this ⊢
          rw [this]
          exact hUS 0 θ))
        (fun θ => Or.inl (by
          have := congrFun heq (0, θ)
          simp only [comp_apply] at this ⊢
          rw [this]
          exact hUS j θ)) m' fun θ => (hz.swap.turnMultiplier_eq θ).symm.trans (by
            rw [comp_apply, hz0, sheetSwap_mk_zero]
            rfl)
      rw [hdeg' hz.swap.continuous_middleTurn] at key
      have hneg : ((-1 : ℤ) : ZMod 2) = 1 := by decide
      rw [hneg, mul_one] at key
      have hval : ∀ k, a k = v (closedCurveClass ((hU k).frameLoop fun θ =>
          (subset_union_left (t := range e)) (hUS k θ))) := fun k =>
        restrictHom_closedCurveClass _ _ _
      rw [hval, hval, frameLoop_congr_eq heq.symm _ _ _ _]
      exact key.trans (congrArg (· + (j : ZMod 2))
        (congrArg (fun c => v (closedCurveClass c)) (frameLoop_congr_eq heq0 _ _ _ _)))
    obtain ⟨j, hj⟩ := ZMod.intCast_surjective
      (restrictHom (preimage_mono (subset_union_left (s := S) (t := range e))) v
        (closedCurveClass (hT.frameLoop hTS)) + a 0)
    refine ⟨j, fun u hu => ?_⟩
    rw [eq_of_simplyConnected hu hu₀]
    refine (hshift j).trans ?_
    rw [hj]
    generalize a 0 = x
    generalize restrictHom _ v _ = y
    revert x y
    decide
  obtain ⟨j, hj⟩ := hchoice
  obtain ⟨E, W, hE, hEi, -, hES, hW, hQW, hEW⟩ :=
    exists_bounding_extension hS hQl hjb hjbi hjbo hjbS (hU j) (hUS j) hT hj
  refine ⟨Θ ∘ doubleTurn η 0 j, N₁, ρ, r, τ, E, W, hmodel j, hP τ, hoff₁ j, ?_, ?_, hE, hEi, hES,
    hW, fun θ => hQ0 θ ▸ hQW θ, hEW⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, (turnNhd_subset (hmaps j hw)).1, rfl⟩
  · intro w hw
    refine congrArg Θ (doubleTurn_of_mem_sheets hη 0 j ?_)
    obtain ⟨⟨-, h⟩, h0⟩ := hw
    rcases h with h | h
    · exact Or.inl ⟨h, by simp [show w.2 = 0 from h0]⟩
    · exact Or.inr ⟨h, by simp [show w.2 = 0 from h0]⟩

end SimplyConnectedFour
