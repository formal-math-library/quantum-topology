import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.ChordBundle.Placement
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.EdgeSlamDunk
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SlamFinger
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TameTree
import Canon.Other.Proofs.Lemmas.FiniteType.ClasperClasp.BasicClasper
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.LayerTracks

/-!
# Surgery on the placed basic clasper

The placed clasper is for every knot that runs straight through its discs and beside its left
leaf. A slam-dunk at its edge tames it: the map fixes the lines through the left disc and beside
it, and carries the line through the right disc, once pushed next to the left oval, to a finger
which passes that oval on the other side.

## Main results

* `Canon.Clasper.ChordBundle.isFor_tree`
* `Canon.Clasper.ChordBundle.exists_fingerMap`
-/

noncomputable section

open Set Real Topology Filter Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Clasper.ChordBundle

open UnknotTube (V)
open ClasperModels (basicClasper)
open ClasperCharts (endChart endChart_zero endChart_one)
open PlaneMotion (shadow slotPoint MeetsInLines)

variable {s : ℝ}

/-- The slot at `3`. -/
theorem slotPoint_two : slotPoint 2 = ⟨3, 0⟩ := by
  apply Complex.ext <;> simp [slotPoint]; norm_num

theorem placeX_nine : placeX 9 = 3 := by rw [placeX_eq.2 9 (by norm_num)]; norm_num

/-- At the right leaf the turn is by a quarter. -/
theorem cos_turn_of_ge (hs : s = 1 ∨ s = -1) {x : ℝ} (h : 6 ≤ x) :
    cos (s * turnAngle x) = 0 ∧ sin (s * turnAngle x) = s := by
  rcases hs with rfl | rfl <;> simp [turnAngle_of_ge h]

/-- The points over the second slot, over the axis of the left disc and beside it. -/
theorem lines_cases (hs : s = 1 ∨ s = -1) {p : V}
    (h : shadow (place s p) ∈ {slotPoint 2} ∪ leafAxis leafMaps ∪ leafSide leafMaps) :
    (p 0 = 9 ∧ p 2 = 0) ∨ (p 0 ∈ Ioo (-21 / 2 : ℝ) (-6) ∧ p 1 = 0 ∧
        shadow (place s p) = ⟨leafMaps 0 (p 0 + 10), leafMaps 1 0⟩) ∨
      (p 0 = -10 ∧ p 1 ∈ Ioo (-3 : ℝ) (-5 / 2)) := by
  have key : ∀ x y, shadow (place s p) = ⟨placeX x, placeY y⟩ → p 0 = x ∧
      axisTurn s p 1 = y := fun x y e => by
    simp only [shadow, place_apply, Complex.mk.injEq, axisTurn_zero] at e
    exact ⟨(strictMono_placeMaps 0).injective e.1, (strictMono_placeMaps 1).injective e.2⟩
  have left : p 0 ≤ 0 → axisTurn s p 1 = p 1 := fun h => by
    simp [axisTurn, turnAngle_of_nonpos h]
  rcases h with (h | ⟨a, ⟨ha, ha'⟩, h⟩) | ⟨b, hb, h⟩
  · have e : shadow (place s p) = ⟨placeX 9, placeY 0⟩ := by
      rw [h, slotPoint_two, placeX_nine, placeY_eq.1 0 (by norm_num), zero_div]
    obtain ⟨e0, e1⟩ := key _ _ e
    refine .inl ⟨e0, ?_⟩
    obtain ⟨hc, hsn⟩ := cos_turn_of_ge hs (show (6 : ℝ) ≤ p 0 by linarith)
    simp [axisTurn, hc, hsn] at e1
    exact e1.resolve_left (by rcases hs with rfl | rfl <;> norm_num)
  · obtain ⟨e0, e1⟩ := key (a - 10) 0 h.symm
    rw [left (by linarith)] at e1
    refine .inr (.inl ⟨⟨by linarith, by linarith⟩, e1, ?_⟩)
    rw [← h, e0, sub_add_cancel]
  · obtain ⟨e0, e1⟩ := key (0 - 10) b h.symm
    rw [left (by linarith)] at e1
    exact .inr (.inr ⟨by linarith, e1 ▸ hb⟩)

theorem place_mem_region {p : V} (h0 : |p 0| ≤ 13) (h1 : |p 1| ≤ 2) (h2 : |p 2| ≤ 2) :
    place s p ∈ (tree s).region := by
  rw [tree, GraphClasper.region_map]
  exact mem_image_of_mem _ (ClasperModels.box_subset_region h0 h1 h2)

/-- The placed clasper is for a knot through its discs and beside it, and crosses it once at the
right leaf. -/
theorem isFor_tree (hs : s = 1 ∨ s = -1) {R Q : Set ℂ} (hR : R ⊆ leafAxis leafMaps)
    (hQ : Q ⊆ leafSide leafMaps) {K : Knot}
    (hK : MeetsInLines K plan ({slotPoint 2} ∪ R ∪ Q)) :
    (tree s).IsFor (range K.curve) ∧ ∀ w ≠ leaf s, (tree s).kind w = .diskLeaf →
      ∃ P, (tree s).DiskLeafMeets (range K.curve) w P ∧ P.card = 1 := by
  classical
  have hmem : ∀ p : V, |p 0| ≤ 13 → |p 1| ≤ 2 → |p 2| ≤ 2 → (place s p ∈ range K.curve ↔
      shadow (place s p) ∈ {slotPoint 2} ∪ R ∪ Q) := fun p h0 h1 h2 => by
    have hs' := interior_subset ((isUpright_tree s).region_subset (place_mem_region h0 h1 h2))
    exact ⟨fun h => (hK.inter_slab.subset ⟨h, hs'⟩).1,
      fun h => (hK.inter_slab.symm.subset ⟨h, hs'.2⟩).1⟩
  have hcases : ∀ p : V, shadow (place s p) ∈ {slotPoint 2} ∪ R ∪ Q → _ := fun p h =>
    lines_cases hs (union_subset_union (union_subset_union le_rfl hR) hQ h)
  have hbox : ∀ v : Fin 2, ∀ q ∈ slab,
      |endChart v q 0| ≤ 13 ∧ |endChart v q 1| ≤ 2 ∧ |endChart v q 2| ≤ 2 := by
    rintro v q ⟨⟨a, a'⟩, b, c⟩
    fin_cases v <;>
      simp [endChart_zero, endChart_one, abs_le, b.1, b.2, c.1, c.2] <;>
      constructor <;> linarith
  have right : (tree s).DiskLeafMeets (range K.curve) (1 : Fin 2) {((1 : ℝ), 0)} := by
    refine ⟨by simp; norm_num, fun q hq => ?_⟩
    obtain ⟨b0, b1, b2⟩ := hbox 1 q hq
    refine (hmem (endChart 1 q) b0 b1 b2).trans ⟨fun h => ?_, fun h => ?_⟩
    · rcases hcases _ h with ⟨e0, e2⟩ | ⟨e0, -⟩ | ⟨e0, -⟩
      · simp [endChart_one] at e0 e2
        simp [e2]; linarith
      all_goals simp [endChart_one] at e0; linarith [hq.1.2]
    · simp [Prod.ext_iff] at h
      obtain ⟨hc, -⟩ := cos_turn_of_ge hs (show (6 : ℝ) ≤ 9 by norm_num)
      refine .inl (.inl ?_)
      rw [mem_singleton_iff, slotPoint_two]
      apply Complex.ext <;>
        simp [shadow, place_apply, placeMaps, axisTurn, endChart_one, h.1, h.2,
          show (10 : ℝ) - 1 = 9 by norm_num, hc, placeX_nine, placeY_eq.1 0 (by norm_num)]
  refine ⟨⟨fun e => disjoint_left.2 ?_, fun v => ⟨fun _ => ?_, fun hk => (hk rfl).elim⟩⟩,
    fun w hw _ => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩ hm
    obtain ⟨⟨a, a'⟩, b, c⟩ := ClasperModels.mem_edgeRegion.1 hq
    change place s q ∈ _ at hm
    rcases hcases _ ((hmem q (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 b) (abs_le.2 c)).1 hm)
      with ⟨e0, -⟩ | ⟨e0, -⟩ | ⟨e0, -⟩
    · linarith
    · linarith [e0.2]
    · linarith
  · obtain rfl | rfl : v = (0 : Fin 2) ∨ v = (1 : Fin 2) := Fin.exists_fin_two.1 ⟨v, rfl⟩
    · set g : ℝ → ℂ := fun a => ⟨leafMaps 0 a, leafMaps 1 0⟩ with hg
      have hgi : Injective g := fun a a' e =>
        (strictMono_leafMaps 0).injective (congrArg Complex.re e)
      have hfin : (Ioo (-1 / 2 : ℝ) 4 ∩ g ⁻¹' R).Finite :=
        ((hK.finite.subset (subset_union_right.trans subset_union_left)).preimage
          hgi.injOn).subset inter_subset_right
      refine ⟨hfin.toFinset.image fun a => (a, 0), ?_, fun q hq => ?_⟩
      · intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        exact ⟨(hfin.mem_toFinset.1 ha).1, by norm_num, by norm_num⟩
      obtain ⟨b0, b1, b2⟩ := hbox 0 q hq
      refine (hmem (endChart 0 q) b0 b1 b2).trans ⟨fun h => ?_, fun h => ?_⟩
      · rcases hcases _ h with ⟨e0, -⟩ | ⟨e0, e1, e⟩ | ⟨-, e1⟩
        · simp [endChart_zero] at e0; linarith [hq.1.2]
        · simp [endChart_zero] at e0 e1 e
          refine Finset.mem_image.2 ⟨q 0, hfin.mem_toFinset.2
            ⟨⟨by linarith, by linarith⟩, ?_⟩, by rw [e1]⟩
          simp only [endChart_zero] at h
          rw [e] at h
          rcases h with (h | h) | h
          · rw [mem_singleton_iff, slotPoint_two, Complex.mk.injEq] at h
            have := (strictMono_placeMaps 0).injective (h.1.trans placeX_nine.symm)
            linarith [hq.1.2]
          · exact h
          · obtain ⟨b, hb, hb'⟩ := hQ h
            linarith [(strictMono_leafMaps 1).injective (congrArg Complex.im hb'), hb.2]
        · simp [endChart_zero] at e1; linarith [hq.2.1.1]
      · obtain ⟨a, ha, e⟩ := Finset.mem_image.1 h
        obtain ⟨e0, e1⟩ := Prod.mk.injEq .. ▸ e
        refine .inl (.inr ?_)
        have hga := (hfin.mem_toFinset.1 ha).2
        rw [mem_preimage, e0] at hga
        convert hga using 1
        rw [place_of_nonpos s (by simp [endChart_zero]; linarith [hq.1.2])]
        apply Complex.ext <;>
          simp [shadow, productMap, endChart_zero, hg, leafMaps, placeMaps, ← e1]
    · exact ⟨_, right⟩
  · obtain rfl | rfl : w = (0 : Fin 2) ∨ w = (1 : Fin 2) := Fin.exists_fin_two.1 ⟨w, rfl⟩
    · exact absurd rfl hw
    · exact ⟨_, right, rfl⟩

/-- The chart along the edge of the placed clasper is the placement. -/
theorem armChart_tree (x : V) : (tree s).armChart (0 : Fin 1) x = place s x := by
  have hrev : ∀ b, (tree s).reversal ((0 : Fin 1), b) = true := by
    intro b
    by_contra hne
    rw [Bool.not_eq_true] at hne
    have h := (tree s).nearChart_eq_farChart ((0 : Fin 1), b) (p := !₂[5, 1, 1])
      ⟨⟨by simp; norm_num, by simp; norm_num⟩, ⟨by simp; norm_num, by simp⟩,
        by simp; norm_num, by simp⟩
    rw [GraphClasper.farChart, hne] at h
    cases b
    · have h' := place_injective s
        (show place s (endChart 0 (!₂[5, 1, 1] : V)) =
          place s (edgeTurn false (joinMap false !₂[5, 1, 1])) by
          refine Eq.trans ?_ h
          exact congrArg (fun y => place s (endChart 0 y))
            (ClasperModels.turn_eq_self (k := Constituent.diskLeaf) (by simp) _ _).symm)
      have := congrArg (fun y : V => y 1) h'
      simp [endChart_zero, edgeTurn, joinMap] at this
      norm_num at this
    · have h' := place_injective s
        (show place s (endChart 1 (!₂[5, 1, 1] : V)) =
          place s (edgeTurn true (joinMap false !₂[5, 1, 1])) by
          refine Eq.trans ?_ h
          exact congrArg (fun y => place s (endChart 1 y))
            (ClasperModels.turn_eq_self (k := Constituent.diskLeaf) (by simp) _ _).symm)
      have := congrArg (fun y : V => y 2) h'
      simp [endChart_one, edgeTurn, joinMap] at this
      norm_num at this
  unfold GraphClasper.armChart
  rw [hrev false, hrev true]
  split_ifs
  · refine (congrArg (fun y => place s (endChart 0 y))
      (ClasperModels.turn_eq_self (k := Constituent.diskLeaf) (by simp) _ _)).trans
        (congrArg (place s) ?_)
    ext i; fin_cases i <;> simp [endChart_zero, endCoord]
  · refine (congrArg (fun y => place s (endChart 1 y))
      (ClasperModels.turn_eq_self (k := Constituent.diskLeaf) (by simp) _ _)).trans
        (congrArg (place s) ?_)
    ext i; fin_cases i <;> simp [endChart_one, endCoord]
  · rfl

/-- The associated link of the placed clasper consists of the two placed ovals. -/
theorem halfEdgeImage_tree (b : Bool) :
    (tree s).halfEdgeImage ((0 : Fin 1), b) hairpin = place s '' oval b := by
  exact (GraphClasper.armChart_image_oval (G := tree s) (e := (0 : Fin 1)) b).symm.trans
    (image_congr fun x _ => armChart_tree x)

/-- Where the ovals cross the axis. -/
theorem oval_on_axis {b : Bool} {p : V} (h : p ∈ oval b) (h1 : p 1 = 0) (h2 : p 2 = 0) :
    p 0 = (bif b then (-3 / 2 : ℝ) else -23 / 2) ∨
      p 0 = (bif b then (23 / 2 : ℝ) else 3 / 2) := by
  rcases le_or_gt (endCoord true b p 0) 6 with h6 | h6
  · have := eq_of_mem_of_height_eq_zero (((mem_oval true).1 h6).1 h)
      (by cases b <;> simp [endCoord, h1, h2])
    cases b <;> simp [endCoord] at this ⊢
    · left; linarith
    · right; linarith
  · have := eq_of_mem_of_height_eq_zero (((mem_oval true).2 (by linarith)).1 h)
      (by cases b <;> simp [endCoord, joinMap, h1, h2])
    cases b <;> simp [endCoord, joinMap] at this ⊢
    · right; linarith
    · left; linarith

/-- The taming map of the placed clasper, and the finger that it makes of the line through the
right disc: it fixes what is far from the left oval and the lines through its disc, and it
carries the line pushed to `G₀` onto the finger `G₁`. The pushed lines miss the associated
link. -/
theorem exists_fingerMap (s : ℝ) : ∃ (ψ : V → V) (G₀ G₁ : ℝ → ℝ), (tree s).IsTamingMap ψ ∧
    ContDiff ℝ ∞ G₀ ∧ ContDiff ℝ ∞ G₁ ∧ (∀ u, 2 ≤ |u| → G₀ u = 9 ∧ G₁ u = 9) ∧
    (∀ u, -5 ≤ G₀ u ∧ G₀ u ≤ 9) ∧ (∀ u, |G₁ u| ≤ 13) ∧ G₁ 0 < -23 / 2 ∧
    (∀ u x, x ∈ Icc (G₀ u) 9 → ∀ b,
      place s (planePoint x u) ∉ (tree s).halfEdgeImage ((0 : Fin 1), b) hairpin) ∧
    (∀ p : V, (p 1 = 0 ∧ p 0 ∈ Icc (-21 / 2 : ℝ) (-6)) ∨ 2 ≤ |p 1| →
      ψ (place s p) = place s p) ∧
    (∀ x ∉ (tree s).region, ψ x = x) ∧
    (fun p => ψ (place s p)) '' planeGraph G₀ 2 = place s '' planeGraph G₁ 2 := by
  set T := tree s
  set e : Fin T.numEdges := (0 : Fin 1)
  have hl := oval_eq.1
  set L : Set V := {p | p 1 = 0 ∧ p 0 ∈ Icc (-21 / 2 : ℝ) (-6)} with hL
  have hLc : IsClosed L := (isClosed_eq (UnknotTube.contDiff_coord 1).continuous
    continuous_const).inter (isClosed_Icc.preimage (UnknotTube.contDiff_coord 0).continuous)
  have hO : IsOpen (T.armDomain e ∩ Lᶜ) := (T.isOpen_armDomain e).inter hLc.isOpen_compl
  have hB : ClaspModel.leftOval ⊆ T.armDomain e ∩ Lᶜ := fun x hx => by
    rw [← hl] at hx
    refine ⟨GraphClasper.oval_subset_armDomain false hx, fun ⟨h1, h0⟩ => ?_⟩
    have h2 := (oval_subset false hx).1.1
    simp [endCoord] at h2
    rcases oval_on_axis hx h1 h2 with h | h <;> simp [h] at h0 <;> norm_num at h0
  have hA : ovalDisc true ⊆ T.armDomain e ∩ Lᶜ := fun x hx => by
    refine ⟨GraphClasper.mem_armDomain hx fun h => absurd h (Constituent.noConfusion),
      fun ⟨_, _, h0⟩ => ?_⟩
    have := hx.2.1.2
    simp [endCoord] at this
    linarith
  obtain ⟨Φ, d, R, G₀, G₁, ⟨hΦ, hΦO, hre, hone, hcirc⟩, ⟨hR, hd', hfar⟩, hG, -, hG₀, hG₁, himg⟩ :=
    exists_slamFinger hO hB hA (m := 1) (x₀ := fun _ => 9) (Subsingleton.strictMono _)
      (fun _ => by norm_num) (Y := 2) one_lt_two
  have hv : (T.attach (e, false)).1 ≠ (T.attach (e, true)).1 := (isTree_tree s).attach_ne e
  obtain ⟨τ, σ, ψ, K, h, -, hKΦ, hKreg, -, hfix, hψΦ, hτ⟩ :=
    T.exists_edgeSlamDunk_of_tube e false hv (A := ∅) (hl.symm ▸ hΦ : IsOrientedTube _ _ Φ)
      (by simpa using hΦO.trans inter_subset_left)
      (fun z t => by simpa [endCoord] using hre z t)
      (fun w => by simpa [endCoord] using hone w) hcirc hR hd' hfar
  simp only [T, e, armChart_tree] at hKΦ hψΦ
  have hstay : ∀ p, p ∉ range Φ → ψ (place s p) = place s p := fun p hp =>
    hfix _ fun hm => hp (by
      obtain ⟨q, hq, e'⟩ := hKΦ hm
      rwa [← place_injective s e'])
  have hψ : T.IsTamingMap ψ := by
    let q : Fin T.numEdges × Bool ≃ Bool := (Equiv.uniqueProd Bool (Fin 1) :)
    refine ⟨τ ∘ q, σ ∘ q, ⟨(h.reindex q).link, ?_⟩, h.reindex q,
      fun x hx => hfix x fun hm => hx (interior_subset (hKreg hm))⟩
    rintro ⟨e', c⟩
    obtain rfl : e' = e := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨(hτ c).1.trans hKreg, (hτ c).2.1, fun z t _ => (hτ c).2.2 z t⟩
  obtain ⟨hs₀, hs₁, hout⟩ := hG 0
  have hb₀ : ∀ u, -5 ≤ G₀ 0 u ∧ G₀ 0 u ≤ 9 := fun u => ⟨(hG₀ 0 u).1, (hG₀ 0 u).2.1⟩
  refine ⟨ψ, G₀ 0, G₁ 0, hψ, hs₀, hs₁, hout, hb₀, fun u => ?_, (hG₁ 0).1, fun u x hx b => ?_,
    fun p hp => hstay p fun hm => ?_, fun x hx => hfix x fun hm => hx (interior_subset (hKreg hm)),
    ?_⟩
  · rcases ((hG₁ 0).2 u).2 with h' | ⟨-, h'⟩
    · simpa [planePoint] using h'.1.1.le
    · obtain ⟨a, b⟩ := hb₀ u
      rw [h', abs_le]; constructor <;> linarith
  · rw [halfEdgeImage_tree, (place_injective s).mem_set_image]
    intro hm
    have hlt : ∀ y ∈ ClaspModel.leftOval, y 1 = u → y 0 < x := fun y hy e' =>
      ((hG₀ 0 u).2.2 y hy e').trans_le hx.1
    cases b
    · exact (hlt _ (hl ▸ hm) (by simp [planePoint])).ne (by simp [planePoint])
    · have h2 := (oval_subset true hm).1.1
      simp [endCoord, planePoint] at h2
      subst h2
      have h32 : (!₂[3 / 2, 0, 0] : V) ∈ ClaspModel.leftOval := by
        rw [← hl, (mem_oval true).2 (by simp [endCoord]; norm_num)]
        refine ⟨by simp [endCoord, joinMap]; norm_num, ?_, by simp [endCoord, joinMap]⟩
        simp [endCoord, joinMap]
        rw [profile_eq_of_le (by norm_num)]
        norm_num
      have := hlt _ h32 (by simp)
      simp at this
      rcases oval_on_axis hm (by simp [planePoint]) (by simp [planePoint]) with h' | h' <;>
        simp [planePoint] at h' <;> linarith [hx.2]
  · obtain ⟨hd, hL'⟩ := hΦO hm
    rcases hp with hp | hp
    · exact hL' hp
    · linarith [hd.2.1]
  · rw [← himg 0, image_image]
    refine image_congr fun p _ => ?_
    by_cases hp : p ∈ range Φ
    · obtain ⟨q, rfl⟩ := hp
      rw [hΦ.isOpenEmbedding.injective.extend_apply, comp_apply]
      simpa [armChart_tree] using hψΦ q
    · rw [hstay p hp, extend_apply' _ _ _ (by rwa [mem_range] at hp)]
      rfl

end Canon.Clasper.ChordBundle
