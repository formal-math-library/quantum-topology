import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.CarriedSurgery
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.CkMoveVassiliev
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.RealisesTransport
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.SnakeKnot
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.RealisationSimple
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.IsotopicNear
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Rescale
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Squeeze
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Conjugation
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.LevelDiffeomorph
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.StageMotion

/-!
# A realised motion gives a realised word

A tree that realises a motion, carried level by level into the box of the slots, turns the slots
into the tracks of the motion. So it realises every word whose strands are homotopic to these
tracks: surgery and the homotopy are seen on a knot that crosses the box only in the slots, and
both move nothing outside the box.

## Main results

* `Canon.Clasper.Realises.isRealised`
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function

namespace Canon

open PlaneMotion (shadow point MeetsInLines IsTracks Homotopic rect slots slotPoint layerTracks
  heightIsotopy heightIsotopy_toFun_one)
open UnknotTube (V)

namespace PlaneMotion

theorem isCompact_rect (m : ℕ) : IsCompact (rect m) := by
  have : rect m = Icc (0 : ℝ) (m + 1) ×ℂ Icc (-1 : ℝ) 1 := by
    ext w
    simp [rect, Complex.mem_reProdIm]
  exact this ▸ isCompact_Icc.reProdIm isCompact_Icc

/-- For every number of slots some knot crosses the rectangle of the slots in their lines. -/
theorem exists_meetsInLines_slots (m : ℕ) : ∃ K : Knot, MeetsInLines K (rect m) (slots m) := by
  have hw : BraidGroup.toPerm (BraidGroup.ofWord ([] : BraidWord (2 * m + 1))) = 1 := by
    simp [BraidGroup.ofWord]
  have h := meetsInLines_of_box (K := BraidWord.Snake.knot [] hw)
    (BraidWord.Snake.range_inter_box [] hw)
  obtain ⟨K₀, hK₀, -⟩ := h.exists_firstSlots (show m ≤ 2 * m + 1 by omega) (isCompact_rect m)
    slots_subset_interior
  exact ⟨K₀, hK₀⟩

/-- Lines over the interior of a rectangle lie in the interior of the box of the slots. -/
theorem slab_subset_interior_slotBox {N : ℕ} {C : Set ℂ} (hC : C ⊆ interior (rect N)) :
    slab C ⊆ interior (SlabTangle.slotBox N) := by
  intro y hy
  refine interior_maximal (t := shadow ⁻¹' interior (rect N) ∩ (fun y : V => y 2) ⁻¹' Ioo (-1) 2)
    (fun y hy => ?_) ((isOpen_interior.preimage contDiff_shadow.continuous).inter
      (isOpen_Ioo.preimage (by fun_prop))) ⟨hC hy.1, by linarith [hy.2.1], by linarith [hy.2.2]⟩
  obtain ⟨h₀, h₁⟩ := interior_subset hy.1
  exact ⟨by simpa [shadow] using h₀, by simpa [shadow] using h₁, Ioo_subset_Icc_self hy.2⟩

theorem slot_eq {N : ℕ} (p : Fin N) :
    SlabTangle.slot p = point (slotPoint p) '' Icc (-1) 2 :=
  image_congr fun z _ => (point_slotPoint p z).symm

/-- A knot that meets the box of the slots, stretched to the heights from `-1` to `2`, exactly in
the slots. -/
theorem exists_knot_slotBox (N : ℕ) : ∃ L : Knot, MeetsInLines L (rect N) (slots N) ∧
    range L.curve ∩ SlabTangle.slotBox N = ⋃ p : Fin N, SlabTangle.slot p := by
  obtain ⟨K, hK⟩ := exists_meetsInLines_slots N
  set κ := heightIsotopy (Real.log 3) (-1)
  have hκ : ∀ y, κ.toFun 1 y = point (shadow y) (3 * y 2 - 1) := fun y => by
    rw [heightIsotopy_toFun_one, Real.exp_log (by norm_num)]; rfl
  have hr : range (K.move κ).curve = κ.toFun 1 '' range K.curve := range_comp (κ.toFun 1) K.curve
  have hbox : range (K.move κ).curve ∩ SlabTangle.slotBox N =
      ⋃ p : Fin N, SlabTangle.slot p := by
    rw [hr]
    ext y
    simp only [mem_inter_iff, mem_iUnion, slot_eq]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h₀, h₁, h₂⟩
      simp only [hκ, point_two, mem_Icc] at h₂
      obtain ⟨⟨p, hp⟩, -⟩ := hK.inter_slab.subset ⟨hx, show x ∈ slab (rect N) from
        ⟨⟨by simpa [hκ, point, shadow] using h₀, by simpa [hκ, point, shadow] using h₁⟩,
          by linarith [h₂.1], by linarith [h₂.2]⟩⟩
      exact ⟨p, 3 * x 2 - 1, h₂, by rw [hκ]; exact congrArg (point · _) hp⟩
    · rintro ⟨p, z, hz, rfl⟩
      obtain ⟨hx, hxs⟩ := hK.inter_slab.symm.subset (show point (slotPoint p) ((z + 1) / 3) ∈
        slab (slots N) from ⟨⟨p, by simp⟩, by
          simp only [point_two, mem_Icc]; constructor <;> linarith [hz.1, hz.2]⟩)
      refine ⟨⟨_, hx, by rw [hκ]; simp; ring_nf⟩, ?_, ?_, by simpa using hz⟩
      · simpa [point, shadow, slotPoint] using hxs.1.1
      · simp [point, slotPoint]
  refine ⟨K.move κ, ⟨isClosed_rect, hK.finite, hK.subset, ?_⟩, hbox⟩
  ext y
  constructor
  · rintro ⟨hy, hys⟩
    have hyb : y ∈ SlabTangle.slotBox N :=
      ⟨hys.1.1, hys.1.2, by linarith [hys.2.1], by linarith [hys.2.2]⟩
    obtain ⟨p, hp⟩ := mem_iUnion.1 (hbox.subset ⟨hy, hyb⟩)
    rw [slot_eq] at hp
    obtain ⟨z, -, rfl⟩ := hp
    exact ⟨⟨p, by simp⟩, hys.2⟩
  · rintro ⟨⟨p, hp⟩, hz⟩
    refine ⟨(hbox.symm.subset (mem_iUnion.2 ⟨p, ?_⟩)).1, slots_subset ⟨p, hp⟩, hz⟩
    rw [slot_eq]
    exact ⟨y 2, ⟨by linarith [hz.1], by linarith [hz.2]⟩, by
      show point (slotPoint p) (y 2) = y
      rw [show slotPoint p = shadow y from hp, point_shadow]⟩

end PlaneMotion

namespace GraphClasper

variable {T : GraphClasper (standardOrientation 3)}

/-- Being simple for a set depends only on the part in the neighbourhood of the clasper. -/
theorem IsSimpleFor.congr_region {γ γ' : Set V} (h : T.IsSimpleFor γ)
    (e : ∀ x ∈ T.region, x ∈ γ ↔ x ∈ γ') : T.IsSimpleFor γ' := by
  have hmeet : ∀ v P, T.kind v = .diskLeaf → T.DiskLeafMeets γ v P → T.DiskLeafMeets γ' v P :=
    fun v P hk hP => ⟨hP.1, fun p hp =>
      (e _ (.inl (mem_iUnion.2 ⟨v, p, by rw [hk]; exact hp, rfl⟩))).symm.trans (hP.2 p hp)⟩
  refine ⟨⟨fun i => disjoint_left.2 fun x hx hm =>
    disjoint_left.1 (h.1.1 i) hx ((e x (.inr (mem_iUnion.2 ⟨i, hx⟩))).2 hm), fun v =>
      ⟨fun hk => ?_, fun hk => disjoint_left.2 fun x hx hm =>
        disjoint_left.1 ((h.1.2 v).2 hk) hx ((e x (.inl (mem_iUnion.2 ⟨v, hx⟩))).2 hm)⟩⟩,
    fun v hk => ?_⟩
  · obtain ⟨P, hP⟩ := (h.1.2 v).1 hk
    exact ⟨P, hmeet v P hk hP⟩
  · obtain ⟨P, hP, hc⟩ := h.2 v hk
    exact ⟨P, hmeet v P hk hP, hc⟩

end GraphClasper

namespace Clasper

variable {T : GraphClasper (standardOrientation 3)} {v : Fin T.numConstituents}
  {f : Fin 3 → ℝ → ℝ} {C S : Set ℂ} {F : PlaneMotion} {N : ℕ}

open BraidWord in
/-- A tree that realises a motion, with a leaf at each line, realises each word on as many slots
whose strands are homotopic to the tracks of the motion seen in coordinates that take the lines
onto the slots. -/
theorem Realises.isRealised (h : Realises T v f C S F) {w : ℂ} (hw : w ∈ leafAxis f)
    (G : PlaneMotion) (hN : T.numNodes + 2 = N)
    (hC : G.toFun 1 '' C ⊆ rect N) (hin : S ∪ {w} ⊆ interior C)
    (hset : G.toFun 1 '' (S ∪ {w}) = slots N) {word : BraidWord N}
    (hom : Homotopic (rect N) (slots N) (G.mapTracks F.tracks)
      (layerTracks (Layer.ofWord word))) :
    SlabTangle.IsRealised T.numNodes word := by
  classical
  obtain ⟨ψ, hψ, hsurg⟩ := h.surgery
  -- squeezed into the open rectangle
  obtain ⟨Z, hZ, hZfix⟩ := PlaneMotion.exists_squeeze (PlaneMotion.isCompact_rect N) N
  set H := G.trans Z with hH
  set C₁ := Z.toFun 1 '' rect N with hC₁
  have hZwin : ∀ u : ℂ, u.re ∈ Icc (1 : ℝ) N → |u.im| ≤ 1 / 2 → Z.toFun 1 u = u :=
    fun u hu hv => hZfix 1 u ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨by linarith [(abs_le.1 hv).1], by linarith [(abs_le.1 hv).2]⟩
  have hZslot : ∀ q ∈ slots N, Z.toFun 1 q = q := by
    rintro _ ⟨p, rfl⟩
    have hp : (p : ℝ) + 1 ≤ N := by exact_mod_cast p.isLt
    exact hZwin _ ⟨by simp [slotPoint], by simpa [slotPoint] using hp⟩ (by simp [slotPoint])
  have hZset : Z.toFun 1 '' slots N = slots N :=
    (image_congr hZslot).trans (image_id' _)
  have hH1 : ∀ u, H.toFun 1 u = Z.toFun 1 (G.toFun 1 u) := G.trans_toFun_one Z
  have hHinv : ∀ u, H.invFun 1 u = G.invFun 1 (Z.invFun 1 u) := fun u =>
    H.injective 1 (by rw [H.right_inv, hH1, G.right_inv, Z.right_inv])
  have hHC : H.toFun 1 '' C ⊆ C₁ := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨_, hC (mem_image_of_mem _ hu), (hH1 u).symm⟩
  have hHset : H.toFun 1 '' (S ∪ {w}) = slots N := by
    rw [show H.toFun 1 = Z.toFun 1 ∘ G.toFun 1 from funext hH1, image_comp, hset, hZset]
  have hslC : slots N ⊆ interior C₁ := hHset ▸ (image_mono hin).trans
    ((H.endHomeomorph.image_interior C).subset.trans (interior_mono hHC))
  -- the homotopy there
  have hom₁ : Homotopic C₁ (slots N) (H.mapTracks F.tracks)
      (layerTracks (Layer.ofWord word)) := by
    have h' := hom.mapTracks Z
    rw [hZset] at h'
    refine ((Homotopic.of_eq h'.left fun q _ => funext fun z => ?_).symm.trans h').trans
      (Homotopic.of_eq h'.right fun q hq => funext fun z => ?_)
    · simp [PlaneMotion.mapTracks, PlaneMotion.tracks, hH1, hHinv]
    · show Z.toFun 1 (layerTracks _ (Z.invFun 1 q) z) = _
      rw [PlaneMotion.invFun_one_eq_self (hZslot q hq)]
      obtain ⟨p, rfl⟩ := hq
      obtain ⟨hx, hy⟩ := Layer.bounds (Layer.ofWord word)
        (fun a ha => (Layer.isSigned_ofWord word a ha).le) p
        ((Layer.ofWord word).length * (1 - z))
      rw [PlaneMotion.layerTracks_slot]
      exact hZwin _ hx hy
  -- a knot through the slots, and in the coordinates of the tree
  obtain ⟨L, hL, hLbox⟩ := PlaneMotion.exists_knot_slotBox N
  have hC₁rect : C₁ ⊆ interior (rect N) := hZ
  have hL₁ : MeetsInLines L C₁ (slots N) := hL.anti (hC₁rect.trans interior_subset)
    ((PlaneMotion.isCompact_rect N).image Z.endHomeomorph.continuous).isClosed hslC
  obtain ⟨K₃, h₃, -, hcur, -⟩ := hL₁.exists_changeCoordinates H.symm
  have hset₃ : H.symm.toFun 1 '' slots N = S ∪ {w} := by
    rw [← hHset, image_image]
    simp [H.left_inv]
  have hCsub : C ⊆ H.symm.toFun 1 '' C₁ := fun u hu =>
    ⟨H.toFun 1 u, hHC (mem_image_of_mem _ hu), by simp [H.left_inv]⟩
  have hK : MeetsInLines K₃ C (S ∪ {w}) :=
    (hset₃ ▸ h₃).anti hCsub h.upright.isCompact.isClosed hin
  have hR : ({w} : Set ℂ) ⊆ leafAxis f := singleton_subset_iff.2 hw
  have he : S ∪ {w} = S ∪ {w} ∪ ∅ := (union_empty _).symm
  have hF : IsTracks C (S ∪ {w}) F.tracks :=
    he ▸ h.isTracks hR (empty_subset _) (he ▸ hK)
  obtain ⟨K', hK', hiso⟩ := hsurg _ hR ∅ (empty_subset _) K₃ (he ▸ hK) (he ▸ hF)
  -- back by the change of coordinates
  set κ := H.isotopy (φ := fun _ => 1) contDiff_const with hκdef
  have hκ : ∀ y, κ.toFun 1 y = point (H.toFun 1 (shadow y)) (y 2) := fun y =>
    H.isotopy_toFun_one (φ := fun _ => 1) contDiff_const y
  have hκK : ∀ t, κ.toFun 1 (K₃.curve t) = L.curve t := fun t => by
    rw [hκ, hcur]
    simp [H.right_inv]
  have hslab : κ.toFun 1 '' PlaneMotion.slab C ⊆ PlaneMotion.slab C₁ := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hκ]
    exact ⟨by simpa using hHC (mem_image_of_mem _ hy.1), by simpa using hy.2⟩
  have hins : ∀ t, (hL₁.insert hom₁.left).curve t =
      κ.toFun 1 ((hK.insert hF).curve t) := fun t => by
    rw [PlaneMotion.MeetsInLines.insert_curve, PlaneMotion.MeetsInLines.insert_curve]
    by_cases ht : K₃.curve t ∈ PlaneMotion.slab C
    · have ht' : L.curve t ∈ PlaneMotion.slab C₁ := hκK t ▸ hslab (mem_image_of_mem _ ht)
      rw [PlaneMotion.insertCurve_of_mem ht, PlaneMotion.insertCurve_of_mem ht', hκ, ← hκK, hκ]
      simp [PlaneMotion.mapTracks, H.left_inv]
    · have ht' : L.curve t ∉ PlaneMotion.slab C₁ := fun hm => ht
        ⟨interior_subset (hin (hset₃.subset ⟨_, hL₁.shadow_mem hm, by
          rw [← hκK, hκ]; simp [H.left_inv]⟩)),
          by simpa [← hκK, hκ] using hm.2⟩
      rw [PlaneMotion.insertCurve_of_notMem ht, PlaneMotion.insertCurve_of_notMem ht', hκK]
  obtain ⟨Ψ, g, hΨ, hΨe⟩ := ((hiso.move κ (K' := K'.move κ) (L' := hL₁.insert hom₁.left)
      (fun _ => rfl) hins hslab)) _ isOpen_interior
    (PlaneMotion.slab_subset_interior_slotBox hC₁rect)
  -- the carried tree
  set T' := T.transport κ.isOpenPush_end (subset_univ _) with hT'
  set ψ' := κ.endDiffeomorph ∘ ψ ∘ κ.endDiffeomorph.symm with hψ'def
  have hψ' : T'.IsTamingMap ψ' := hψ.transport_end κ
  have hregion : T'.region ⊆ PlaneMotion.slab C₁ := by
    rw [T.transport_region]
    exact (image_mono (h.upright.region_subset.trans interior_subset)).trans hslab
  have hreg : T'.region ⊆ interior (SlabTangle.slotBox N) :=
    hregion.trans (PlaneMotion.slab_subset_interior_slotBox hC₁rect)
  -- the slots go to the tracks, and these to the strands
  obtain ⟨Λ, -, hΛ, hΛe⟩ := PlaneMotion.exists_diffeomorph_of_homotopic (finite_range _)
    ((PlaneMotion.isCompact_rect N).image Z.endHomeomorph.continuous) isOpen_interior hC₁rect hom₁
  set Φ := Λ.symm.trans Ψ.endDiffeomorph.symm
  have hΛid : ∀ x ∉ SlabTangle.slotBox N, Λ x = x := fun x hx => hΛ x <| by
    refine (em (shadow x ∈ interior (rect N))).symm.imp_right fun hm hz => hx ?_
    exact interior_subset (PlaneMotion.slab_subset_interior_slotBox subset_rfl
      ⟨hm, Ioo_subset_Icc_self hz⟩)
  have hΦ : ∀ x ∉ SlabTangle.slotBox N, Φ x = x := fun x hx => by
    show Ψ.invFun 1 (Λ.symm x) = x
    rw [show Λ.symm x = x by conv_lhs => rw [← hΛid x hx, Λ.symm_apply_apply]]
    conv_lhs => rw [← hΨ x fun hm => hx (interior_subset hm)]
    exact Ψ.left_inv 1 x
  set E : V → V := Ψ.toFun 1 ∘ ψ' with hE
  have hEL : ∀ t, E (L.curve t) = (hL₁.insert hom₁.left).curve (g.toFun t) := fun t => by
    rw [← hΨe]
    show Ψ.toFun 1 (κ.toFun 1 (ψ (κ.endDiffeomorph.symm (L.curve t)))) = _
    rw [← hκK, show κ.endDiffeomorph.symm (κ.toFun 1 (K₃.curve t)) = K₃.curve t from
      κ.left_inv 1 _]
    exact congrArg (Ψ.toFun 1 <| κ.toFun 1 ·) (congrFun hK' t).symm
  have hEfix : ∀ x ∈ range L.curve \ SlabTangle.slotBox N, E x = x := fun x hx => by
    obtain ⟨-, -, -, -, hout⟩ := hψ'
    show Ψ.toFun 1 (ψ' x) = x
    rw [hout x fun hm => hx.2 (interior_subset (hreg hm)),
      hΨ x fun hm => hx.2 (interior_subset hm)]
  have hEinj : InjOn E (range L.curve) := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ e
    rw [hEL, hEL] at e
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
      (QuotientAddGroup.eq.1 ((hL₁.insert hom₁.left).coe_eq_of_curve_eq e))
    obtain rfl : t = s + k := g.strictMono.injective (by
      rw [g.map_add_int]
      simp only [zsmul_eq_mul, mul_one] at hk
      linarith)
    simpa using ((L.periodic_curve.int_mul k) s).symm
  set lay := Layer.ofWord word
  set τ := H.mapTracks F.tracks
  have hst : ∀ p : Fin N, ∀ z : ℝ,
      BraidWord.strand word p z = point (layerTracks lay (slotPoint p) z) z := fun p z => by
    rw [PlaneMotion.point_layerTracks]
    ext j
    fin_cases j <;> simp [lay, BraidWord.strand, Layer.strands, Layer.graph, Layer.x_ofWord,
      Layer.y_ofWord, show (Layer.ofWord word).length = word.length by simp [Layer.ofWord]]
  have hsU : (⋃ p : Fin N, SlabTangle.slot p) = range L.curve ∩ SlabTangle.slotBox N := hLbox.symm
  set arcs := ⋃ p : Fin N, (fun z => point (τ (slotPoint p) z) z) '' Icc (-1 : ℝ) 2 with harcs
  have hM : range (hL₁.insert hom₁.left).curve = (range L.curve \ SlabTangle.slotBox N) ∪
      arcs := by
    have hslab' : PlaneMotion.slab C₁ ⊆ SlabTangle.slotBox N :=
      (PlaneMotion.slab_subset_interior_slotBox hC₁rect).trans interior_subset
    rw [hL₁.range_insert]
    ext y
    simp only [harcs, mem_union, mem_sdiff, mem_iUnion, mem_image]
    constructor
    · rintro (⟨hy, hys⟩ | ⟨q, ⟨p, rfl⟩, z, hz, rfl⟩)
      · by_cases hb' : y ∈ SlabTangle.slotBox N
        · obtain ⟨p, hp⟩ := mem_iUnion.1 (hLbox.subset ⟨hy, hb'⟩)
          rw [PlaneMotion.slot_eq] at hp
          obtain ⟨z, hz, rfl⟩ := hp
          refine .inr ⟨p, z, hz, ?_⟩
          rw [hom₁.left.ends _ ⟨p, rfl⟩ z fun hm => hys
            ⟨by simpa using interior_subset (hslC ⟨p, rfl⟩),
              by simpa using Ioo_subset_Icc_self hm⟩]
        · exact .inl ⟨hy, hb'⟩
      · exact .inr ⟨p, z, ⟨by linarith [hz.1], by linarith [hz.2]⟩, rfl⟩
    · rintro (⟨hy, hyb⟩ | ⟨p, z, hz, rfl⟩)
      · exact .inl ⟨hy, fun hm => hyb (hslab' hm)⟩
      by_cases hz' : z ∈ Icc (0 : ℝ) 1
      · exact .inr ⟨_, ⟨p, rfl⟩, z, hz', rfl⟩
      · rw [hom₁.left.ends _ ⟨p, rfl⟩ z fun hm => hz' (Ioo_subset_Icc_self hm)]
        refine .inl ⟨(hLbox.symm.subset (mem_iUnion.2 ⟨p, ?_⟩)).1,
          fun hm => hz' (by simpa using hm.2)⟩
        rw [PlaneMotion.slot_eq]
        exact mem_image_of_mem _ hz
  have hdisj : Disjoint (range L.curve \ SlabTangle.slotBox N) arcs := by
    refine disjoint_left.2 fun y hy hm => hy.2 ?_
    obtain ⟨p, z, hz, rfl⟩ := by simpa only [harcs, mem_iUnion, mem_image] using hm
    obtain ⟨h₀, h₁⟩ := interior_subset (hC₁rect (hom₁.left.mem _ ⟨p, rfl⟩ z))
    exact ⟨by simpa [point] using h₀, by simpa [point] using h₁, by simpa using hz⟩
  have hstrands : ψ' '' (⋃ p : Fin N, SlabTangle.slot p) =
      Φ '' ⋃ p : Fin N, BraidWord.strand word p '' Icc (-1) 2 := by
    have hEr : E '' range L.curve = range (hL₁.insert hom₁.left).curve := by
      rw [← range_comp, show E ∘ L.curve = (hL₁.insert hom₁.left).curve ∘ g.toFun from
        funext hEL, g.surjective.range_comp]
    have key : E '' (⋃ p : Fin N, SlabTangle.slot p) = arcs := by
      rw [hsU, ← Set.sdiff_sdiff_right_self, hEinj.image_sdiff_subset sdiff_subset, hEr,
        (image_congr hEfix).trans (image_id' _), hM, union_sdiff_left, hdisj.sdiff_eq_right]
    have hΛarcs : Λ '' arcs = ⋃ p : Fin N, BraidWord.strand word p '' Icc (-1) 2 := by
      rw [harcs, image_iUnion]
      refine iUnion_congr fun p => ?_
      rw [image_image]
      exact image_congr fun z _ => (hΛe _ (mem_range_self p) z).trans (hst p z).symm
    rw [← hΛarcs, ← key, ← image_comp, ← image_comp]
    refine image_congr fun y _ => ?_
    show ψ' y = Ψ.invFun 1 (Λ.symm (Λ (E y)))
    rw [Λ.symm_apply_apply]
    exact (Ψ.left_inv 1 (ψ' y)).symm
  -- one leaf at each slot
  have hsimple : T'.IsSimpleFor (⋃ p : Fin N, SlabTangle.slot p) := by
    refine ((T.isFor_transport κ.isOpenPush_end (subset_univ _) (subset_univ _)).2
      (h.isSimpleFor hw hK)).congr_region fun x hx => ?_
    rw [show κ.endDiffeomorph '' range K₃.curve = range L.curve by
      rw [← range_comp]; exact congrArg range (funext hκK), hsU]
    exact ⟨fun hm => ⟨hm, interior_subset (hreg hx)⟩, fun hm => hm.1⟩
  have hchart : ∀ u, T.kind u = .diskLeaf → ∀ x ∈ Clasper.slab,
      T'.constituentChart u x ∈ T'.region ∧
        shadow (T'.constituentChart u x) = H.toFun 1 (shadow (T.constituentChart u x)) :=
    fun u hu x hx => by
      refine ⟨.inl (mem_iUnion.2 ⟨u, x, by rw [show T'.kind u = .diskLeaf from hu]; exact hx, rfl⟩),
        ?_⟩
      rw [show T'.constituentChart u = κ.endDiffeomorph ∘ T.constituentChart u from
        T.pushedConstituent_of_eq_univ κ.isOpenPush_end (subset_univ _) rfl u]
      exact (congrArg shadow (hκ _)).trans (PlaneMotion.shadow_point _ _)
  have hmeet : ∀ p : Fin N, ∃ u, T.kind u = .diskLeaf ∧
      ∃ x ∈ Clasper.slab, T'.constituentChart u x ∈ SlabTangle.slot p := fun p => by
    obtain ⟨q, hq, hqp⟩ := hHset.symm.subset (mem_range_self p)
    obtain ⟨u, hu, x, hx, hxq⟩ : ∃ u, T.kind u = .diskLeaf ∧
        ∃ x ∈ Clasper.slab, shadow (T.constituentChart u x) = q := by
      rcases hq with hq | rfl
      · obtain ⟨u, -, hu⟩ := h.others_cover q hq
        exact ⟨u, hu⟩
      · obtain ⟨a, ha, rfl⟩ := hw
        refine ⟨v, h.upright.kind_eq, !₂[a, 0, 0], ⟨⟨by simp; linarith [ha.1], by
          simp; linarith [ha.2]⟩, by simp, by simp⟩, ?_⟩
        rw [h.upright.shadow_chart ⟨⟨by simp; linarith [ha.1], by simp; linarith [ha.2]⟩,
          by simp, by simp⟩]
        simp
    obtain ⟨hxr, hxs⟩ := hchart u hu x hx
    rw [hxq, hqp] at hxs
    refine ⟨u, hu, x, hx, ?_⟩
    rw [PlaneMotion.slot_eq]
    refine ⟨T'.constituentChart u x 2, ?_, by rw [← hxs, PlaneMotion.point_shadow]⟩
    have := (hregion hxr).2
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  choose leaf hleaf hleafmeet using hmeet
  have hinj : Injective leaf := fun p q e => by
    obtain ⟨x, hx, hxp⟩ := hleafmeet p
    obtain ⟨y, hy, hyq⟩ := hleafmeet q
    rw [← e] at hyq
    obtain ⟨P, hP, hcard⟩ := hsimple.2 (leaf p) (hleaf p)
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hcard
    have hxa := (hP.2 x hx).1 (mem_iUnion.2 ⟨p, hxp⟩)
    have hya := (hP.2 y hy).1 (mem_iUnion.2 ⟨q, hyq⟩)
    simp only [Finset.mem_singleton] at hxa hya
    let l : ℝ → V := fun z => !₂[x 0, x 1, z]
    have hl : ∀ r : V, (r 0, r 1) = a → l (r 2) = r := fun r hr => by
      obtain ⟨e0, e1⟩ := Prod.mk.injEq .. ▸ hr.trans hxa.symm
      ext i
      fin_cases i <;> simp [l, e0, e1]
    have hcont : Continuous fun z : ℝ => shadow (T'.constituentChart (leaf p) (l z)) := by
      have hemb := T'.constituentChart_isPositiveEmbeddingOn (leaf p)
      rw [show T'.kind (leaf p) = .diskLeaf from hleaf p] at hemb
      exact PlaneMotion.contDiff_shadow.continuous.comp
        ((continuousOn_univ.1 hemb.2.1.continuousOn).comp (by fun_prop))
    have hsub : (fun z : ℝ => shadow (T'.constituentChart (leaf p) (l z))) '' Icc (-2) 2 ⊆
        slots N := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨r, hr⟩ := mem_iUnion.1 ((hP.2 (l z) ⟨by simpa [l] using hx.1, by
        simpa [l] using hx.2.1, by simpa [l] using hz⟩).2 (by simp [l, hxa]))
      rw [PlaneMotion.slot_eq] at hr
      obtain ⟨t, -, et⟩ := hr
      exact ⟨r, by simp [← et]⟩
    have key := (finite_range fun r : Fin N => slotPoint r).countable.isTotallyDisconnected _ hsub
      (isPreconnected_Icc.image _ hcont.continuousOn) ⟨x 2, hx.2.2, rfl⟩ ⟨y 2, hy.2.2, rfl⟩
    simp only [hl x hxa, hl y hya] at key
    rw [PlaneMotion.slot_eq] at hxp hyq
    obtain ⟨_, -, ep⟩ := hxp
    obtain ⟨_, -, eq'⟩ := hyq
    rw [← ep, ← eq', PlaneMotion.shadow_point, PlaneMotion.shadow_point] at key
    exact Fin.ext (PlaneMotion.slotPoint_injective key)
  have himg : Finset.univ.image leaf = Finset.univ.filter fun u => T.kind u = .diskLeaf :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun p _ => by simp [hleaf p]) (by
      rw [h.isTree.card_diskLeaves h.isStrict, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, Fintype.card_fin, hN])
  exact .of_image_iUnion T' leaf (GraphClasper.isTree_transport_end κ h.isTree)
    (GraphClasper.isStrict_transport_end κ h.isStrict) (T.numNodes_transport _ _).ge hreg hsimple
    hleaf (fun u hu => by
      obtain ⟨p, -, hp⟩ := Finset.mem_image.1 (himg.symm.subset
        (Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩))
      exact ⟨p, hp⟩) hleafmeet hψ' hΦ hstrands

open BraidWord in
/-- A tree that realises a motion whose class, seen on the slots, is that of a word conjugated by
the class of a motion realises the word. -/
theorem Realises.isRealised_of_conj (h : Realises T v f C S F) {w : ℂ} (hw : w ∈ leafAxis f)
    (G : PlaneMotion) (hN : T.numNodes + 2 = N)
    (hC : G.toFun 1 '' C ⊆ rect N) (hin : S ∪ {w} ⊆ interior C)
    (hset : G.toFun 1 '' (S ∪ {w}) = slots N) {word : BraidWord N}
    (hy : IsTracks (rect N) (slots N) (G.mapTracks F.tracks)) {Gc : PlaneMotion}
    (hGc : IsTracks (rect N) (slots N) Gc.tracks) (hGs : Gc.SupportedIn (rect N))
    (hl : IsTracks (rect N) (slots N) (layerTracks (Layer.ofWord word)))
    (hclass : (PlaneMotion.TrackGroup.mk hy :
        PlaneMotion.TrackGroup (PlaneMotion.slots_subset (m := N))) =
      PlaneMotion.TrackGroup.mk hGc * PlaneMotion.TrackGroup.mk hl *
        (PlaneMotion.TrackGroup.mk hGc)⁻¹) :
    SlabTangle.IsRealised T.numNodes word := by
  have hfix : ∀ q ∈ slots N, Gc.toFun 1 q = q := fun q hq =>
    PlaneMotion.TrackGroup.toFun_one hGc hq
  have hF : (F.changeCoordinates G).SupportedIn (rect N) :=
    ((h.supportedIn.mono sdiff_subset).changeCoordinates G).mono hC
  have hFt : IsTracks (rect N) (slots N) (F.changeCoordinates G).tracks := hy
  have hy' := hFt.changeCoordinates hGs hfix
  have e : ((F.changeCoordinates G).changeCoordinates Gc).tracks =
      (G.trans Gc).mapTracks F.tracks :=
    funext fun q => funext fun z => congrFun (congrFun
      PlaneMotion.changeCoordinates_changeCoordinates z) q
  refine h.isRealised hw (G.trans Gc) hN ?_ hin ?_
    (word := word)
    (e ▸ (PlaneMotion.TrackGroup.mk_eq_mk (hS := PlaneMotion.slots_subset) hy' hl).1 ?_)
  · rintro _ ⟨u, hu, rfl⟩
    rw [PlaneMotion.trans_toFun_one]
    exact hGs.mem 1 (hC (mem_image_of_mem _ hu))
  · rw [show (G.trans Gc).toFun 1 = Gc.toFun 1 ∘ G.toFun 1 from
      funext (G.trans_toFun_one Gc), image_comp, hset, (image_congr hfix).trans (image_id' _)]
  · rw [PlaneMotion.TrackGroup.mk_changeCoordinates (hS := PlaneMotion.slots_subset) hFt hGc hF
      hGs hy', show PlaneMotion.TrackGroup.mk hFt = _ from hclass]
    group

end Clasper

namespace SlabTangle

open BraidWord (brunnianWord invWord Layer)
open PlaneMotion (TrackGroup)

/-- The strands of the word of `Bₙ`, and of its inverse, have the class of its motion, and the
inverse one. -/
theorem exists_mk_layerTracks (n : ℕ) (b : Bool) :
    ∃ hl : IsTracks (rect (n + 2)) (slots (n + 2)) (layerTracks (Layer.ofWord
        (if b then brunnianWord n else invWord (brunnianWord n)))),
      (TrackGroup.mk hl : TrackGroup (PlaneMotion.slots_subset (m := n + 2))) =
        if b then TrackGroup.mk (PlaneMotion.isTracks_brunnian le_rfl)
        else (TrackGroup.mk (PlaneMotion.isTracks_brunnian le_rfl))⁻¹ := by
  have hwd : Layer.widen le_rfl (brunnianWord n) = Layer.ofWord (brunnianWord n) := by
    simp [Layer.widen]
  have hom := hwd ▸ PlaneMotion.homotopic_brunnian n (le_refl (n + 2))
  cases b
  · have hb : Layer.bottom (Layer.ofWord (brunnianWord n)) = 1 :=
      hwd ▸ Layer.bottom_widen_brunnianWord n le_rfl
    have e : ∀ q ∈ slots (n + 2), PlaneMotion.reverse (layerTracks (Layer.ofWord (brunnianWord n)))
        q = layerTracks (Layer.ofWord (invWord (brunnianWord n))) q := by
      rintro _ ⟨p, rfl⟩
      rw [Layer.ofWord_invWord, PlaneMotion.layerTracks_inv hb]
    refine ⟨hom.left.reverse.congr e, ?_⟩
    refine Eq.trans ?_ (if_neg Bool.false_ne_true).symm
    rw [TrackGroup.mk_inv]
    exact (TrackGroup.mk_eq_mk _ _).2
      ((Homotopic.of_eq hom.left.reverse e).symm.trans hom.reverse)
  · exact ⟨hom.left, (TrackGroup.mk_eq_mk _ _).2 hom⟩

end SlabTangle

end Canon
