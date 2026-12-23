/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.Homogeneous
import Canon.Lemmas.Surface.PunctureGroup
import Canon.Lemmas.Surface.PuncturedBasis.Model
import Canon.Lemmas.Surface.PuncturedBasis.Words
import Canon.Lemmas.Topology.FinitePieces
import Canon.Surface.Punctured

/-!
# A free basis of a punctured surface adapted to the punctures

The fundamental group of a closed surface of genus `g` minus `m + 1` points is free on `aᵢ`, `bᵢ`
and `pⱼ`, `j < m`, so that the circles round the first `m` points represent the `pⱼ` and the one
round the last represents the inverse of `∏ᵢ [aᵢ, bᵢ] ∏ⱼ pⱼ`, up to inversion.  The surface is
pushed off discs round the points onto the disc with bands closed by a disc.

## Main statements

* `Surface.exists_homotopyEquiv_compl_balls`: removing centres or open discs is the same.
* `Surface.exists_mulEquiv_freeGroup_punctured`: the basis.
* `Surface.IsPuncturedSurface.exists_centred_discs`: the discs exist.
-/

open Set Metric Topology unitInterval Function

noncomputable section

namespace Surface

/-- The radial push keeps the closed disc of radius `2`. -/
theorem norm_radialPush_le_two {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ ≤ 2) : ‖radialPush s v‖ ≤ 2 := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [radialPush]
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  rw [radialPush, max_eq_left hv, norm_smul, Real.norm_of_nonneg (by positivity), add_mul,
    mul_assoc, div_mul_cancel₀ _ hpos.ne']
  nlinarith

variable {Sbar S : Type*} [TopologicalSpace Sbar] [T2Space Sbar] [TopologicalSpace S]
  {n : ℕ} {D : Fin n → EuclideanSpace ℝ (Fin 2) → Sbar}

omit [TopologicalSpace Sbar] [T2Space Sbar] in
open Classical in
/-- The push off all the discs at once: the radial push in the disc containing the point. -/
def familyPush (D : Fin n → EuclideanSpace ℝ (Fin 2) → Sbar) (s : ℝ) (x : Sbar) : Sbar :=
  if h : ∃ k, x ∈ D k '' closedBall 0 1 then discPush (PunctureGroup.halfDisc (D h.choose)) s x
  else x

/-- **Centres or open discs.**  For disjoint closed discs the inclusion of the complement of the
open discs into the complement of the centres is a homotopy equivalence. -/
theorem exists_homotopyEquiv_compl_balls (hD : ∀ k, IsOpenEmbedding (D k))
    (hdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    {ι : S → Sbar} (hι : IsEmbedding ι) (hιr : range ι = (range fun k => D k 0)ᶜ)
    {K : Type*} [TopologicalSpace K] (κ : C(K, S)) (hκ : IsEmbedding fun z => ι (κ z))
    (hκr : range (fun z => ι (κ z)) = (⋃ k, D k '' ball 0 1)ᶜ) :
    ∃ he : ContinuousMap.HomotopyEquiv K S, he.toFun = κ := by
  classical
  have hD' := fun k => PunctureGroup.isOpenEmbedding_halfDisc (hD k)
  have hinj := fun k => (hD' k).injective
  have hne : ∀ (s : S) k, ι s ≠ D k 0 := fun s k h => by
    have hs : ι s ∈ range ι := ⟨s, rfl⟩
    rw [hιr] at hs
    exact hs ⟨k, h.symm⟩
  have hne' : ∀ k, PunctureGroup.halfDisc (D k) 0 = D k 0 := fun k => by
    simp [PunctureGroup.halfDisc]
  have hon : ∀ {k x}, x ∈ D k '' closedBall 0 1 → ∀ s,
      familyPush D s x = discPush (PunctureGroup.halfDisc (D k)) s x := fun {k x} hx s => by
    have h : ∃ k, x ∈ D k '' closedBall 0 1 := ⟨k, hx⟩
    rw [familyPush, dif_pos h]
    obtain rfl : h.choose = k := by_contra fun hk =>
      disjoint_left.1 (hdisj hk) h.choose_spec hx
    rfl
  have hoff : ∀ {x}, x ∉ ⋃ k, D k '' ball 0 1 → ∀ s, familyPush D s x = x := fun {x} hx s => by
    rw [familyPush]
    split_ifs with h
    · refine discPush_of_notMem_image_ball (hinj _) ?_ s
      rw [PunctureGroup.halfDisc_image_ball]
      exact fun h' => hx (mem_iUnion.2 ⟨_, h'⟩)
    · rfl
  let A : Option (Fin n) → Set (ℝ × S) := fun o =>
    o.elim {q | ι q.2 ∉ ⋃ k, D k '' ball 0 1} fun k => {q | ι q.2 ∈ D k '' closedBall 0 1}
  have hι2 : Continuous fun q : ℝ × S => ι q.2 := hι.continuous.comp continuous_snd
  have hcl : ∀ k, IsClosed (D k '' closedBall 0 1) := fun k =>
    ((isCompact_closedBall 0 1).image (hD k).continuous).isClosed
  have hAcl : ∀ o, IsClosed (A o) := fun o => by
    rcases o with - | k
    · exact ((isOpen_iUnion fun k => (hD k).isOpenMap _ isOpen_ball).preimage hι2).isClosed_compl
    · exact (hcl k).preimage hι2
  have hpush : Continuous fun q : ℝ × S => familyPush D q.1 (ι q.2) := by
    refine (locallyFinite_of_finite A).continuous (eq_univ_of_forall fun q => ?_) hAcl fun o => ?_
    · by_cases h : ι q.2 ∈ ⋃ k, D k '' ball 0 1
      · obtain ⟨k, hk⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨some k, image_mono ball_subset_closedBall hk⟩
      · exact mem_iUnion.2 ⟨none, h⟩
    · rcases o with - | k
      · exact hι2.continuousOn.congr fun q hq => hoff hq q.1
      · refine ((PunctureGroup.continuousOn_discPush_compl_centre (hD' k)).comp
          (continuous_fst.prodMk hι2).continuousOn fun q _ => ?_).congr fun q hq => hon hq q.1
        exact fun h => hne q.2 k (h.trans (hne' k))
  have hin : ∀ (t : I) (s : S), familyPush D t (ι s) ∈ range ι := fun t s => by
    rw [hιr]
    rintro ⟨k, hk⟩
    by_cases h : ι s ∈ ⋃ l, D l '' closedBall 0 1
    · obtain ⟨l, hl⟩ := mem_iUnion.1 h
      rw [hon hl] at hk
      rcases eq_or_ne k l with rfl | hkl
      · exact PunctureGroup.discPush_ne_centre (hinj k) t.2.1
          (fun e => hne s k (e.trans (hne' k))) (hk.symm.trans (hne' k).symm)
      · obtain ⟨v, hv, hvx⟩ := hl
        have hv' : ι s = PunctureGroup.halfDisc (D l) ((2 : ℝ) • v) := by
          simp [PunctureGroup.halfDisc, hvx]
        rw [hv', discPush_apply (hinj l)] at hk
        have hv2 : ‖(2 : ℝ) • v‖ ≤ 2 := by
          rw [norm_smul]
          simpa using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hv) zero_le_two
        refine disjoint_left.1 (hdisj hkl) ⟨0, by simp, rfl⟩ ⟨_, ?_, hk.symm⟩
        rw [mem_closedBall_zero_iff, norm_smul]
        have := norm_radialPush_le_two t.2.1 t.2.2 hv2
        norm_num
        linarith
    · rw [hoff fun h' => h (iUnion_mono (fun l => image_mono ball_subset_closedBall) h')] at hk
      exact hne s k hk.symm
  have hone : ∀ s : S, familyPush D 1 (ι s) ∈ range fun z => ι (κ z) := fun s => by
    rw [hκr]
    intro h
    by_cases h' : ι s ∈ ⋃ l, D l '' closedBall 0 1
    · obtain ⟨l, hl⟩ := mem_iUnion.1 h'
      rw [hon hl] at h
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      have hne2 : ι s ≠ PunctureGroup.halfDisc (D l) 0 := fun e => hne s l (e.trans (hne' l))
      rcases eq_or_ne k l with rfl | hkl
      · exact PunctureGroup.discPush_one_mem (hinj k) hne2
          (by rw [PunctureGroup.halfDisc_image_ball]; exact hk)
      · obtain ⟨v, hv, hvx⟩ := hl
        have hv' : ι s = PunctureGroup.halfDisc (D l) ((2 : ℝ) • v) := by
          simp [PunctureGroup.halfDisc, hvx]
        rw [hv', discPush_apply (hinj l)] at hk
        have hv2 : ‖(2 : ℝ) • v‖ ≤ 2 := by
          rw [norm_smul]
          simpa using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hv) zero_le_two
        refine disjoint_left.1 (hdisj hkl) (image_mono ball_subset_closedBall hk) ⟨_, ?_, rfl⟩
        rw [mem_closedBall_zero_iff, norm_smul]
        have := norm_radialPush_le_two zero_le_one le_rfl hv2
        norm_num
        linarith
    · rw [hoff fun e => h' (iUnion_mono (fun l => image_mono ball_subset_closedBall) e)] at h
      exact h' (iUnion_mono (fun l => image_mono ball_subset_closedBall) h)
  let e := hκ.toHomeomorph
  let r : C(S, K) := ⟨fun s => e.symm ⟨familyPush D 1 (ι s), hone s⟩,
    e.symm.continuous.comp ((hpush.comp (by fun_prop :
      Continuous fun s : S => ((1 : ℝ), s))).subtype_mk hone)⟩
  have hκr' : ∀ s, ι (κ (r s)) = familyPush D 1 (ι s) := fun s =>
    congrArg Subtype.val (e.apply_symm_apply _)
  have hrκ : r.comp κ = ContinuousMap.id K := ContinuousMap.ext fun z => hκ.injective <| by
    refine (hκr' (κ z)).trans (hoff ?_ 1)
    rw [← mem_compl_iff, ← hκr]
    exact ⟨z, rfl⟩
  let eι := hι.toHomeomorph
  let H : ContinuousMap.Homotopy (ContinuousMap.id S) (κ.comp r) :=
    { toFun := fun q => eι.symm ⟨familyPush D (q.1 : ℝ) (ι q.2), hin q.1 q.2⟩
      continuous_toFun := eι.symm.continuous.comp ((hpush.comp (by fun_prop :
        Continuous fun q : I × S => ((q.1 : ℝ), q.2))).subtype_mk _)
      map_zero_left := fun s => hι.injective <| by
        refine (congrArg Subtype.val (eι.apply_symm_apply _)).trans ?_
        show familyPush D 0 (ι s) = ι s
        rw [familyPush]
        split_ifs with h
        · exact discPush_zero (hinj _) _
        · rfl
      map_one_left := fun s => hι.injective <|
        (congrArg Subtype.val (eι.apply_symm_apply _)).trans (hκr' s).symm }
  exact ⟨{ toFun := κ
           invFun := r
           left_inv := by rw [hrκ]
           right_inv := ContinuousMap.Homotopic.symm ⟨H⟩ }, rfl⟩

/-- **A free basis adapted to the punctures.**  For a closed surface of genus `g`, discs round
`m + 1` points, the surface `S` without the points and a base point there is a free basis in
which the circles round the points represent the words of `Surface.peripheralWord` or their
inverses. -/
theorem exists_mulEquiv_freeGroup_punctured {g m : ℕ} (hT : IsOfType Sbar g 0 0)
    {ι : S → Sbar} (hι : IsEmbedding ι) {D : Fin (m + 1) → EuclideanSpace ℝ (Fin 2) → Sbar}
    (hD : ∀ k, IsOpenEmbedding (D k))
    (hdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    (hιr : range ι = (range fun k => D k 0)ᶜ) (x : S) :
    ∃ ψ : FundamentalGroup S x ≃* FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m),
      ∀ k, ∃ ε : ℤˣ, ∀ c : C(Circle, S), (∀ z, ι (c z) = D k (circlePlane z)) →
        FundamentalGroup.RepresentsLoop (ψ.symm (peripheralWord g m k ^ (ε : ℤ))) c := by
  -- the surface without the open discs
  let O : Set Sbar := (⋃ k, D k '' ball 0 1)ᶜ
  have hOcl : IsClosed O := (isOpen_iUnion fun k => (hD k).isOpenMap _ isOpen_ball).isClosed_compl
  obtain ⟨D₀, P₀, -, -, -, hP₀, ⟨e₀⟩⟩ := id hT
  obtain rfl : P₀ = ∅ := Finset.card_eq_zero.1 hP₀
  let e : Sbar ≃ₜ standard g := e₀.trans ((Homeomorph.setCongr
    (show ((⋃ j, D₀ j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g)))ᶜ = univ by
      simp)).trans (Homeomorph.Set.univ _))
  have hO : IsOfType ↥O g (m + 1) 0 := by
    refine ⟨fun k => e ∘ D k, ∅, fun k => e.isOpenEmbedding.comp (hD k), fun i j hij => ?_,
      fun k => by simp, rfl, ⟨e.subtype fun y => ?_⟩⟩
    · simp only [image_comp]
      exact disjoint_image_of_injective e.injective (hdisj hij)
    · simp [O]
  have hplane : ∀ y : Sbar, IsPlanarAt y := fun y => hT.isPlanarAt_of_closed y
  have hmem : ∀ k z, D k (circlePlane z) ∈ O := fun k z h => by
    obtain ⟨l, v, hv, hvz⟩ := mem_iUnion.1 h
    rcases eq_or_ne l k with rfl | hlk
    · rw [(hD l).injective hvz, mem_ball_zero_iff, norm_circlePlane] at hv
      exact lt_irrefl _ hv
    · exact disjoint_left.1 (hdisj hlk) ⟨v, ball_subset_closedBall hv, rfl⟩
        ⟨circlePlane z, by simp [norm_circlePlane], hvz.symm⟩
  let γ : Fin (m + 1) → Circle → ↥O := fun k z => ⟨D k.rev (circlePlane z), hmem _ z⟩
  have hγb : ∀ k z, ¬ IsPlanarAt (γ k z) := fun k z => by
    have hset : O = ((⋃ j, D j '' ball 0 1) ∪ ∅)ᶜ := by simp [O]
    rw [← isPlanarAt_homeomorph_iff (Homeomorph.setCongr hset),
      not_isPlanarAt_compl_discs_iff D ∅ hplane (fun j => (hD j).continuous) finite_empty]
    exact mem_iUnion.2 ⟨k.rev, circlePlane z, by simp [norm_circlePlane], rfl⟩
  obtain ⟨Q, _, _, _, inc, cap, Φ, ε, δ, hinc, hcap, hrange, hchain, hδ, hΦ⟩ :=
    BandModel.exists_loneModel (g := g) (n := m + 1) (by omega) hO (γ := γ)
      (fun k => ((hD _).continuous.comp continuous_circlePlane).subtype_mk _)
      (fun k z z' h => by
        have e : circlePlane z = circlePlane z' := (hD _).injective (congrArg Subtype.val h)
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e
        simp only [circlePlane, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        exact Circle.ext (Complex.ext h0 h1)) hγb
      (fun i j hij => disjoint_left.2 fun y ⟨z, hz⟩ ⟨z', hz'⟩ =>
        disjoint_left.1 (hdisj (Fin.rev_injective.ne hij))
          ⟨circlePlane z, by simp [norm_circlePlane], congrArg Subtype.val hz⟩
          ⟨circlePlane z', by simp [norm_circlePlane], congrArg Subtype.val hz'⟩)
  -- the large circle and the group of the model
  have hincE : IsEmbedding inc := by
    have : CompactSpace ↥(BandModel.loneCarrier g (m + 1)) := isCompact_iff_compactSpace.1
      ((isCompact_range BandModel.disc.continuous).union
        (isCompact_iUnion fun y => isCompact_range (BandModel.loneBand g (m + 1) y).continuous))
    exact (inc.continuous.isClosedEmbedding hinc).isEmbedding
  have hcmem : ∀ z, cap (circlePlane z) ∈ range inc := fun z => by
    rw [hrange]
    rintro ⟨v, hv, hvz⟩
    rw [hcap.injective hvz, mem_ball_zero_iff, norm_circlePlane] at hv
    exact lt_irrefl _ hv
  let c : C(Circle, ↥(BandModel.loneCarrier g (m + 1))) :=
    ⟨fun z => hincE.toHomeomorph.symm ⟨cap (circlePlane z), hcmem z⟩,
      hincE.toHomeomorph.symm.continuous.comp
        ((hcap.continuous.comp continuous_circlePlane).subtype_mk _)⟩
  have hc : ∀ z, inc (c z) = cap (circlePlane z) := fun z =>
    congrArg Subtype.val (hincE.toHomeomorph.apply_symm_apply _)
  obtain ⟨ψ, hψc, hψh⟩ := BandModel.exists_mulEquiv_loneCarrier (by omega) c fun i hi s => by
    have hM := BandModel.isMarked_loneCarrier_outerChain (g := g) (n := m + 1) (by omega)
    have hs := hM.subset _ (List.getElem_mem hi) ⟨s, rfl⟩
    have h : c (Circle.exp (2 * Real.pi * ((i + s) / (BandModel.outerChain g (m + 1)).length))) =
        ⟨_, hs⟩ := hinc (by rw [hc, hchain i hi s hs, mul_div_assoc])
    rw [h]
  have : PathConnectedSpace ↥(BandModel.loneCarrier g (m + 1)) :=
    isPathConnected_iff_pathConnectedSpace.1 (BandModel.isPathConnected_loneCarrier g (m + 1))
  obtain ⟨hkill, hfill⟩ := existsUnique_monoidHom_of_compl_disc cap hcap inc hincE hrange c hc
    (FundamentalGroup.circleLoop c) fun _ => rfl
  obtain ⟨eQ, heQ⟩ := exists_mulEquiv_presentedGroup_of_existsUnique ψ
    (FundamentalGroup.map inc (c 1)) (FundamentalGroup.circleClass c) hkill
    (fun f hf => (hfill f hf).exists) (fun Ψ₁ Ψ₂ h =>
      (hfill (Ψ₂.comp (FundamentalGroup.map inc (c 1)))
        (by rw [MonoidHom.comp_apply, hkill]; exact map_one Ψ₂)).unique h rfl)
  have hdata : ∃ eW : FundamentalGroup Q (inc (c 1)) ≃* PresentedGroup {((List.finRange (m + 1)).map
      fun j => (FreeGroup.of (Sum.inr j) :
        FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin (m + 1)))).reverse.prod *
      FreeGroup.map Sum.inl ((List.finRange g).map (twistedCommutator g)).reverse.prod},
      ∀ a, eW (FundamentalGroup.map inc (c 1) a) = PresentedGroup.mk _ (ψ a) := by
    rw [← hψc]
    exact ⟨eQ, heQ⟩
  obtain ⟨eW, heW⟩ := hdata
  obtain ⟨hW, hhW⟩ := exists_mulEquiv_free_of_relator g m
  -- back in the punctured surface
  have hOsub : O ⊆ range ι := fun y hy => by
    rw [hιr]
    rintro ⟨k, rfl⟩
    exact hy (mem_iUnion.2 ⟨k, 0, by simp, rfl⟩)
  let κ : C(↥O, S) := ⟨fun y => hι.toHomeomorph.symm ⟨y, hOsub y.2⟩, by fun_prop⟩
  have hικ : ∀ y : ↥O, ι (κ y) = y := fun y =>
    congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply _)
  obtain ⟨he, hhe⟩ := exists_homotopyEquiv_compl_balls hD hdisj hι hιr κ
    (by rw [funext hικ]; exact IsEmbedding.subtypeVal) (by rw [funext hικ]; exact Subtype.range_coe)
  let f : ContinuousMap.HomotopyEquiv Q S := Φ.symm.toHomotopyEquiv.trans he
  have hf : f.toFun = κ.comp (Φ.symm : C(Q, ↥O)) := by
    show he.toFun.comp _ = _
    rw [hhe]
    rfl
  have hQpc : PathConnectedSpace Q := by
    have h1 : IsPathConnected (range inc) := isPathConnected_range inc.continuous
    have h2 : IsPathConnected (range cap) := isPathConnected_range hcap.continuous
    have h3 : range inc ∪ range cap = univ := eq_univ_of_forall fun y => by
      by_cases hy : y ∈ cap '' ball 0 1
      · exact Or.inr (image_subset_range _ _ hy)
      · exact Or.inl (hrange ▸ hy)
    rw [pathConnectedSpace_iff_univ, ← h3]
    exact h1.union h2 ⟨inc (c 1), ⟨_, rfl⟩, ⟨_, (hc 1).symm⟩⟩
  have hSpc : PathConnectedSpace S := by
    obtain ⟨H⟩ := f.right_inv
    have hj : ∀ s : S, Joined (f.toFun (f.invFun s)) s := fun s => ⟨H.evalAt s⟩
    exact ⟨⟨x⟩, fun a b => (hj a).symm.trans
      (((PathConnectedSpace.joined (f.invFun a) (f.invFun b)).map f.toFun.continuous).trans
        (hj b))⟩
  obtain ⟨q⟩ := PathConnectedSpace.joined (f.toFun (inc (c 1))) x
  let ψS := ((MulEquiv.ofBijective (FundamentalGroup.map f.toFun (inc (c 1)))
    (FundamentalGroup.mulEquivOfHomotopyEquiv f (inc (c 1))).bijective).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPath q)).symm.trans (eW.trans hW)
  refine ⟨ψS, fun k => ?_⟩
  let z' : Circle → Circle := fun z => z ^ ((ε k.rev : ℤˣ) : ℤ)
  have hδc : Continuous (δ k.rev) := by
    have : inc ∘ δ k.rev = fun z => Φ (γ k.rev (z' z)) := funext fun z => by
      simp only [Function.comp_apply, z', hΦ, ← zpow_mul, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, zpow_one]
    rw [hincE.continuous_iff, this]
    exact Φ.continuous.comp ((((hD _).continuous.comp
      continuous_circlePlane).subtype_mk _).comp (continuous_zpow _))
  have hloop := hψh k.rev ⟨δ k.rev, hδc⟩ fun j hj s => by
    rw [← mul_div_assoc]
    exact hδ k.rev j hj s
  have hQ := (hloop.map inc).map f.toFun
  have hval : ψS.symm (peripheralWord g m k)⁻¹ =
      FundamentalGroup.fundamentalGroupMulEquivOfPath q (FundamentalGroup.map f.toFun (inc (c 1))
        (FundamentalGroup.map inc (c 1) (ψ.symm (FreeGroup.of (Sum.inr k.rev))⁻¹))) := by
    rw [MulEquiv.symm_apply_eq]
    simp only [ψS, MulEquiv.trans_apply, MulEquiv.symm_trans_apply, MulEquiv.symm_apply_apply]
    rw [show FundamentalGroup.map f.toFun (inc (c 1)) _ = MulEquiv.ofBijective
      (FundamentalGroup.map f.toFun (inc (c 1)))
      (FundamentalGroup.mulEquivOfHomotopyEquiv f (inc (c 1))).bijective _ from rfl,
      MulEquiv.symm_apply_apply, heW, MulEquiv.apply_symm_apply, map_inv, map_inv,
      show PresentedGroup.mk _ (FreeGroup.of (Sum.inr k.rev)) =
        PresentedGroup.of (Sum.inr k.rev) from rfl, hhW]
  rw [← FundamentalGroup.representsLoop_mulEquivOfPath_iff q, ← hval] at hQ
  -- the circle, forwards or backwards
  refine ⟨-ε k.rev, fun c' hc' => ?_⟩
  have hcomp : ∀ z, c' z = f.toFun (inc (δ k.rev (z ^ ((ε k.rev : ℤˣ) : ℤ)))) := fun z =>
    hι.injective <| by
      rw [← hΦ, hf, hc']
      simp [hικ, γ]
  rcases Int.units_eq_one_or (ε k.rev) with h | h
  · rw [h] at hcomp ⊢
    have e : c' = f.toFun.comp (inc.comp ⟨δ k.rev, hδc⟩) := ContinuousMap.ext fun z => by
      simpa using hcomp z
    simpa [e] using hQ
  · rw [h] at hcomp ⊢
    simpa using hQ.inv (γ' := c') fun z => by simpa using hcomp z

/-- **Disjoint discs centred at the punctures.** -/
theorem IsPuncturedSurface.exists_centred_discs {g p : ℕ} {ι : S → Sbar}
    (hS : IsPuncturedSurface ι g p) :
    ∃ D : Fin p → EuclideanSpace ℝ (Fin 2) → Sbar, (∀ k, IsOpenEmbedding (D k)) ∧
      Pairwise (fun i j => Disjoint (range (D i)) (range (D j))) ∧
      range ι = (range fun k => D k 0)ᶜ := by
  classical
  obtain ⟨hT, -, hfin, hcard⟩ := hS
  let pt : Fin p ≃ ↥((range ι)ᶜ) := (Finset.equivFinOfCardEq
    (show hfin.toFinset.card = p by rw [← hcard, ncard_eq_toFinset_card _ hfin])).symm.trans
      (Equiv.subtypeEquivRight fun y => by simp)
  obtain ⟨O, hO, hOd⟩ := hfin.t2_separation
  choose d hd hd0 hdr using fun k : Fin p => (hT.isPlanarAt_of_closed
    (pt k : Sbar)).exists_isOpenEmbedding_subset ((hO (pt k)).2.mem_nhds (hO (pt k)).1)
  refine ⟨d, hd, fun i j hij => ?_, ?_⟩
  · exact (hOd (pt i).2 (pt j).2 (fun h => hij (pt.injective (Subtype.ext h)))).mono
      (hdr i) (hdr j)
  · simp only [hd0]
    rw [show range (fun k => (pt k : Sbar)) = (range ι)ᶜ by
      rw [← Function.comp_def, range_comp, pt.surjective.range_eq, image_univ,
        Subtype.range_coe], compl_compl]

end Surface
