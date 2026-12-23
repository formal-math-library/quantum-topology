import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.EdgeAdapted
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PushRegion

/-!
# The crossing after a flip at the edge

A homeomorphism that at some circles on the edge carries the second set, in the tube, to the
reflected line and elsewhere moves only a closed set gives a crossing of the first set and the
image: near these circles the two bands are sheared along their sets.

## Main results

* `Canon.Crossing.Rim.isOpenEmbedding_shear`
* `Canon.Crossing.Rim.exists_flipped`
-/

noncomputable section

open Set Function Topology Filter

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X] {S T O : Set X} {C : Crossing S T O}

/-- A band reparametrised by a shift along the rim with height is still an open piece. -/
theorem Crossing.Rim.isOpenEmbedding_shear (R : C.Rim) (hY : HasPlaneCharts (S ∩ O : Set X))
    {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (k : ℝ) :
    IsOpenEmbedding fun q : (S ∩ O : Set X) × Ioo (-1 : ℝ) 1 =>
      (R.shift (q.1, k * (q.2 : ℝ)), shrinkIoo he he1 q.2) := by
  let F : (S ∩ O : Set X) × ℝ → (S ∩ O : Set X) × ℝ := fun q => (R.shift (q.1, k * q.2), e * q.2)
  have hc : Continuous F := (R.continuous_shift.comp (continuous_fst.prodMk
    (continuous_const.mul continuous_snd))).prodMk (continuous_const.mul continuous_snd)
  have hi : Injective F := fun q q' h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h2' : q.2 = q'.2 := mul_left_cancel₀ he.ne' h2
    refine Prod.ext (R.shift_injective (k * q.2) ?_) h2'
    simp only [F] at h1
    rw [← h2'] at h1
    exact h1
  have hF : IsOpenEmbedding F := .of_continuous_injective_isOpenMap hc hi fun V hV =>
    isOpen_image_of_spaceCharts (fun q _ => hasSpaceChartsOn_prod_real hY q (mem_univ q))
      (hasSpaceChartsOn_prod_real hY) hV hc.continuousOn hi.injOn (mapsTo_univ _ _)
  exact .of_comp (g := Prod.map id Subtype.val) _
    (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
    (hF.comp (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal) :)

namespace Crossing

/-- A crossing adapted to the edge gives one of `S` and the moved set when at the circles of the
rim, which are on the edge with both half bands inside, the move is the reflection of the second
line read in the tube, and the other circles that are kept are off the moved set. -/
theorem Rim.exists_flipped (RE : C.Rim) (hY : HasPlaneCharts (S ∩ O : Set X))
    (hYT : HasPlaneCharts (T ∩ O : Set X)) {h : X → ℝ} (hC : C.IsEdgeAdapted h)
    (hsign : ∀ p ∈ RE.rim, ∀ a b, (0 ≤ h (C.tube (p, a, b)) ↔ 0 ≤ (a : ℝ) + b) ∧
      (h (C.tube (p, a, b)) = 0 ↔ (a : ℝ) + b = 0))
    {ψ : X ≃ₜ X} {K cut : Set X} (hK : IsClosed K) (hψfix : ∀ x ∉ K, ψ x = x)
    (hψO : ∀ x, ψ x ∈ O ↔ x ∈ O) (hcut : IsClosed cut) {ε : ℝ} (hε : 0 < ε)
    (hcut' : ∀ p a, |a| ≤ ε → C.tube (p, halfClamp a, ⟨0, by simp⟩) ∉ cut)
    (hmove : ∀ p ∈ RE.rim, ∀ u v : ℝ, |u| ≤ ε → |v| ≤ ε →
      ψ (C.tube (p, halfClamp u, halfClamp v)) =
        C.tube (p, halfClamp (-u - 2 * v), halfClamp (2 * u + 3 * v)))
    (hopen : IsOpen {p : (S ∩ T ∩ O : Set X) | (p : X) ∈ K ∧ p ∉ RE.rim})
    (hmeet : S ∩ ψ '' (T \ cut) ∩ O = {x ∈ S ∩ T ∩ O | x ∈ K → ∃ p ∈ RE.rim, (p : X) = x}) :
    ∃ C' : Crossing S (ψ '' (T \ cut)) O, C'.IsEdgeAdapted h := by
  classical
  -- the thinner tubes
  set M' : Set (S ∩ T ∩ O : Set X) := (Subtype.val ⁻¹' K)ᶜ \ RE.rim
  have hkeep : IsOpen M' ∧ IsCompact M' := by
    have : CompactSpace (S ∩ T ∩ O : Set X) := isCompact_iff_compactSpace.1 C.isCompact_inter
    have e : M' = ({p : (S ∩ T ∩ O : Set X) | (p : X) ∈ K ∧ p ∉ RE.rim})ᶜ \ RE.rim := by
      ext p
      simp only [M', Set.mem_sdiff, mem_compl_iff, mem_preimage, mem_ofPred_eq]
      tauto
    refine ⟨(hK.preimage continuous_subtype_val).isOpen_compl.sdiff RE.isClopen_rim.isClosed, ?_⟩
    rw [e]
    exact (hopen.isClosed_compl.sdiff RE.isClopen_rim.isOpen).isCompact
  obtain ⟨ε₁, hε₁, hεK⟩ := C.exists_shrink_notMem hK hkeep.2 fun p hp => hp.1
  have hRw := RE.width_pos
  have hRw' := RE.width_le
  set e := min (min 1 ε₁) (min (ε / 4) (RE.width / 128))
  have he : 0 < e := lt_min (lt_min one_pos hε₁) (lt_min (by linarith) (by linarith))
  have he1 : e ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have heε : e ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hew : e ≤ RE.width / 128 := (min_le_right _ _).trans (min_le_right _ _)
  have hhc : ∀ x : ℝ, |x| ≤ 1 / 2 → (halfClamp x : ℝ) = x := fun x => halfClamp_of_abs_le
  have hsK := hεK e he he1 ((min_le_left _ _).trans (min_le_right _ _))
  set s := shrinkIoo he he1
  have hs0 : s ⟨0, by simp⟩ = ⟨0, by simp⟩ := shrinkIoo_zero he he1
  have hsval : ∀ a : Ioo (-1 : ℝ) 1, (s a : ℝ) = e * a ∧ |e * (a : ℝ)| ≤ e := fun a =>
    ⟨rfl, by
      rw [abs_mul, abs_of_pos he]
      exact mul_le_of_le_one_right he.le (abs_le.2 ⟨a.2.1.le, a.2.2.le⟩)⟩
  let RT : C.swap.Rim :=
    { rim := {p | (⟨p, p.2.1.symm, p.2.2⟩ : (S ∩ T ∩ O : Set X)) ∈ RE.rim}
      isClopen_rim := RE.isClopen_rim.preimage (continuous_subtype_val.subtype_mk _)
      width := RE.width
      width_pos := RE.width_pos
      width_le := RE.width_le }
  -- the bands
  have hrT : ∀ x, ψ.symm x ∈ (T \ cut) ∩ O ↔ x ∈ ψ '' (T \ cut) ∩ O := fun x => by
    rw [mem_inter_iff, mem_inter_iff, ← hψO (ψ.symm x), ψ.apply_symm_apply]
    exact and_congr_left' ⟨fun hx => ⟨_, hx, ψ.apply_symm_apply x⟩,
      fun ⟨y, hy, e⟩ => e ▸ (ψ.symm_apply_apply y).symm ▸ hy⟩
  let r : (ψ '' (T \ cut) ∩ O : Set X) → (T ∩ O : Set X) := fun x =>
    ⟨ψ.symm x, ((hrT x).2 x.2).1.1, ((hrT x).2 x.2).2⟩
  have hr : IsOpenEmbedding r := by
    have h1 : IsOpenEmbedding (inclusion (inter_subset_inter_left O sdiff_subset :
        (T \ cut) ∩ O ⊆ T ∩ O)) := by
      refine IsOpenEmbedding.inclusion _ ?_
      convert hcut.isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ T ∩ O))) using 1
      ext x
      exact ⟨fun hx => hx.1.2, fun hx => ⟨⟨x.2.1, hx⟩, x.2.2⟩⟩
    exact h1.comp (ψ.symm.subtype fun x => (hrT x).symm).isOpenEmbedding
  let left' : (S ∩ O : Set X) × Ioo (-1 : ℝ) 1 → X := fun q =>
    C.left (RE.shift (q.1, 2 * e * q.2), s q.2)
  let right' : (ψ '' (T \ cut) ∩ O : Set X) × Ioo (-1 : ℝ) 1 → X := fun q =>
    ψ (C.right (RT.shift (r q.1, 2 * e * q.2), s q.2))
  let ι : (S ∩ ψ '' (T \ cut) ∩ O : Set X) → (S ∩ T ∩ O : Set X) := fun p =>
    ⟨p, (hmeet.subset p.2).1⟩
  have hι : IsOpenEmbedding ι := by
    refine ⟨.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsEmbedding.subtypeVal, ?_⟩
    have hr' : range ι = M' ∪ RE.rim := by
      ext q
      constructor
      · rintro ⟨p, rfl⟩
        by_cases hp : ι p ∈ RE.rim
        · exact .inr hp
        · refine .inl ⟨fun hK' => hp ?_, hp⟩
          obtain ⟨p', hp', e'⟩ := (hmeet.subset p.2).2 hK'
          exact (Subtype.ext e' : p' = ι p) ▸ hp'
      · intro hq
        refine ⟨⟨q, hmeet.superset ⟨q.2, fun hK' => ?_⟩⟩, rfl⟩
        exact ⟨q, hq.resolve_left fun h' => h'.1 hK', rfl⟩
    rw [hr']
    exact hkeep.1.union RE.isClopen_rim.isOpen
  let χ : (S ∩ T ∩ O : Set X) → ℝ := RE.rim.indicator fun _ => 1
  have hχ : Continuous χ := continuous_const.indicator fun a ha => by
    simp [RE.isClopen_rim.frontier_eq] at ha
  have hχ1 : ∀ p ∈ RE.rim, χ p = 1 := fun p hp => indicator_of_mem hp _
  have hχ0 : ∀ p ∉ RE.rim, χ p = 0 := fun p hp => indicator_of_notMem hp _
  let g : (S ∩ T ∩ O : Set X) → ℝ → ℝ → ℝ := fun p a b => (1 - 2 * χ p) * b - 2 * χ p * a
  have hgabs : ∀ p (a b : Ioo (-1 : ℝ) 1), |e * g p a b| ≤ 3 * e := fun p a b => by
    obtain ⟨ha1, ha2⟩ := a.2
    obtain ⟨hb1, hb2⟩ := b.2
    rw [abs_mul, abs_of_pos he, mul_comm 3 e]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ?_) he.le
    by_cases hp : p ∈ RE.rim
    · simp only [g, hχ1 p hp]
      constructor <;> linarith
    · simp only [g, hχ0 p hp]
      constructor <;> linarith
  let L : (S ∩ T ∩ O : Set X) × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 →
      (S ∩ T ∩ O : Set X) × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 := fun q =>
    (q.1, s q.2.1, halfClamp (e * g q.1 q.2.1 q.2.2))
  have hLval : ∀ p a b, (halfClamp (e * g p (a : Ioo (-1 : ℝ) 1) (b : Ioo (-1 : ℝ) 1)) : ℝ) =
      e * g p a b := fun p a b => hhc _ ((hgabs p a b).trans (by linarith))
  have hL : IsOpenEmbedding L := by
    let Φ : (S ∩ T ∩ O : Set X) × ℝ × ℝ ≃ₜ (S ∩ T ∩ O : Set X) × ℝ × ℝ :=
      { toFun := fun q => (q.1, e * q.2.1, e * g q.1 q.2.1 q.2.2)
        invFun := fun q => (q.1, q.2.1 / e,
          (1 - 2 * χ q.1) * (q.2.2 / e + 2 * χ q.1 * (q.2.1 / e)))
        left_inv := fun q => by
          have hsq : (1 - 2 * χ q.1) * (1 - 2 * χ q.1) = 1 := by
            by_cases hp : q.1 ∈ RE.rim
            · rw [hχ1 _ hp]; norm_num
            · rw [hχ0 _ hp]; norm_num
          refine Prod.ext rfl (Prod.ext ?_ ?_)
          · simp [he.ne']
          · simp only [g, mul_div_cancel_left₀ _ he.ne', sub_add_cancel]
            rw [← mul_assoc, hsq, one_mul]
        right_inv := fun q => by
          have hsq : (1 - 2 * χ q.1) * (1 - 2 * χ q.1) = 1 := by
            by_cases hp : q.1 ∈ RE.rim
            · rw [hχ1 _ hp]; norm_num
            · rw [hχ0 _ hp]; norm_num
          refine Prod.ext rfl (Prod.ext (mul_div_cancel₀ _ he.ne') ?_)
          simp only [g, ← mul_assoc, hsq, one_mul]
          rw [add_sub_cancel_right, mul_div_cancel₀ _ he.ne']
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hv : IsOpenEmbedding (Subtype.val : Ioo (-1 : ℝ) 1 → ℝ) :=
      isOpen_Ioo.isOpenEmbedding_subtypeVal
    refine .of_comp (g := Prod.map id (Prod.map Subtype.val Subtype.val)) L
      (IsOpenEmbedding.id.prodMap (hv.prodMap hv)) ?_
    convert Φ.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap (hv.prodMap hv)) using 1
    funext ⟨p, a, b⟩
    exact Prod.ext rfl (Prod.ext rfl (hLval p a b))
  have hslope : ∀ {R R' : Set X} {D : Crossing R R' O} (A : D.Rim), A.width = RE.width →
      ∀ p ∈ A.rim, ∀ β t : ℝ, |β| ≤ 4 * e → |t| ≤ 2 * e →
        A.shift (D.crossLeft (p, halfClamp β), t) = D.crossLeft (p, halfClamp (β - t)) := by
    intro R R' D A hA p hp β t hβ ht
    rw [A.shift_crossLeft hp (by rw [hhc _ (by linarith), hA]; linarith),
      A.slope_of_le (by rw [hhc _ (by linarith), hA]; linarith),
      A.smallClamp_of_le (by rw [hA]; linarith), one_mul, hhc _ (by linarith)]
  refine ⟨{
    left := left'
    right := right'
    tube := fun q => C.tube (L (ι q.1, q.2))
    isCompact_inter := ?hc
    isOpenEmbedding_left := C.isOpenEmbedding_left.comp
      (RE.isOpenEmbedding_shear hY he he1 (2 * e))
    isOpenEmbedding_right := ψ.isOpenEmbedding.comp (C.isOpenEmbedding_right.comp
      ((RT.isOpenEmbedding_shear hYT he he1 (2 * e)).comp (hr.prodMap IsOpenEmbedding.id)))
    isOpenEmbedding_tube := C.isOpenEmbedding_tube.comp
      (hL.comp (hι.prodMap IsOpenEmbedding.id))
    left_zero := fun x => by
      show C.left (RE.shift (x, 2 * e * 0), s _) = _
      rw [mul_zero, RE.shift_zero, hs0, C.left_zero]
    right_zero := fun x => by
      show ψ (C.right (RT.shift (r x, 2 * e * 0), s _)) = _
      rw [mul_zero, RT.shift_zero, hs0, C.right_zero]
      exact ψ.apply_symm_apply x
    tube_zero := fun p => by
      show C.tube (ι p, s _, halfClamp (e * g (ι p) 0 0)) = _
      rw [show e * g (ι p) 0 0 = 0 by simp [g], halfClamp_zero, hs0, C.tube_zero]
    range_left := fun _ ⟨q, hq⟩ => C.range_left ⟨_, hq⟩
    range_right := fun _ ⟨q, hq⟩ => hq ▸ (hψO _).2 (C.range_right ⟨_, rfl⟩)
    left_tube := fun p a b => ?hleft
    right_tube := fun p a b => ?hright }, ?_⟩
  case hc =>
    have e' : S ∩ ψ '' (T \ cut) ∩ O = Subtype.val '' (M' ∪ RE.rim) := by
      rw [hmeet]
      ext x
      refine ⟨fun ⟨hx, hxK⟩ => ?_, ?_⟩
      · by_cases hK' : x ∈ K
        · obtain ⟨p, hp, rfl⟩ := hxK hK'
          exact ⟨p, .inr hp, rfl⟩
        · by_cases hp : (⟨x, hx⟩ : (S ∩ T ∩ O : Set X)) ∈ RE.rim
          exacts [⟨_, .inr hp, rfl⟩, ⟨⟨x, hx⟩, .inl ⟨hK', hp⟩, rfl⟩]
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.2, fun hK' => ⟨p, hp.resolve_left fun h' => h'.1 hK', rfl⟩⟩
    rw [e']
    exact (hkeep.2.union RE.isCompact_rim).image continuous_subtype_val
  case hleft =>
    set β := halfClamp (e * g (ι p) 0 b)
    have hβ : (β : ℝ) = e * g (ι p) 0 b := hLval (ι p) ⟨0, by simp⟩ b
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show C.tube (ι p, s _, β) ∈ S
      rw [hs0, C.tube_mem_left]
    · exact C.tube_mem _
    refine (congrArg (fun y => C.left (RE.shift (y, 2 * e * (a : ℝ)), s a)) (Subtype.ext ?_ :
      _ = C.crossLeft (ι p, β))).trans ?_
    · show C.tube (ι p, s _, β) = _
      rw [hs0]
      rfl
    by_cases hp : ι p ∈ RE.rim
    · rw [show β = halfClamp (β : ℝ) from
          Subtype.ext (hhc _ (by rw [hβ]; exact (hgabs _ ⟨0, by simp⟩ b).trans (by linarith))).symm,
        hslope RE rfl _ hp _ _ (by rw [hβ]; exact (hgabs _ ⟨0, by simp⟩ b).trans (by linarith))
          (by rw [mul_assoc, abs_mul, abs_two]; linarith [(hsval a).2]), C.left_crossLeft]
      show C.tube (ι p, s a, halfClamp _) = C.tube (ι p, s a, halfClamp _)
      congr 4
      rw [hβ]
      simp only [g, hχ1 _ hp]
      ring
    · rw [RE.shift_of_notMem fun ⟨q, hq, e'⟩ => hp
        ((show q.1 = ι p from (Prod.ext_iff.1 (C.injective_crossLeft e')).1) ▸ hq.1),
          C.left_crossLeft]
      show C.tube (ι p, s a, β) = C.tube (ι p, s a, _)
      congr 3
      simp [β, g, hχ0 _ hp]
  case hright =>
    have hkept : ι p ∉ RE.rim → ι p ∈ M' := fun hp => ⟨fun hK' => hp (by
      obtain ⟨p', hp', e'⟩ := (hmeet.subset p.2).2 hK'
      exact (Subtype.ext e' : p' = ι p) ▸ hp'), hp⟩
    have hfix' : ∀ a b, ι p ∉ RE.rim →
        ψ (C.tube (L (ι p, a, b))) = C.tube (ι p, s a, s b) := fun a b hp => by
      have hL0 : L (ι p, a, b) = (ι p, s a, s b) := Prod.ext rfl (Prod.ext rfl (Subtype.ext (by
        show (halfClamp _ : ℝ) = _
        rw [hLval]
        simp [g, hχ0 _ hp, s])))
      rw [hL0]
      exact hψfix _ (hsK _ (hkept hp) a b)
    -- the preimage of the new middle line
    set α : ℝ := e * (a : ℝ) * (1 - 2 * χ (ι p))
    have hα : |α| ≤ e := by
      by_cases hp : ι p ∈ RE.rim
      · simp only [α, hχ1 _ hp]
        rw [abs_mul, show |(1 : ℝ) - 2 * 1| = 1 by norm_num, mul_one]
        exact (hsval a).2
      · simp only [α, hχ0 _ hp, mul_zero, sub_zero, mul_one]
        exact (hsval a).2
    have hmid : ψ (C.tube (ι p, halfClamp α, ⟨0, by simp⟩)) =
        C.tube (L (ι p, a, ⟨0, by simp⟩)) := by
      by_cases hp : ι p ∈ RE.rim
      · rw [← halfClamp_zero, hmove (ι p) hp α 0 (hα.trans (by linarith))
          (by simp; linarith)]
        refine congrArg C.tube (Prod.ext rfl (Prod.ext (Subtype.ext ?_) ?_))
        · show (halfClamp _ : ℝ) = e * a
          rw [hhc _ (by rw [show -α - 2 * 0 = -α by ring, abs_neg]; linarith)]
          simp only [α, hχ1 _ hp]
          ring
        · show halfClamp _ = halfClamp _
          simp [α, g, hχ1 _ hp, halfClamp_zero]
          congr 1
          ring
      · refine (congrArg ψ (congrArg C.tube ?_)).trans
          (hψfix _ (?_ : C.tube (L (ι p, a, ⟨0, by simp⟩)) ∉ K))
        · refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) ?_)
          · rw [hhc _ (hα.trans (by linarith))]
            simp [α, L, s, hχ0 _ hp]
          · simp [L, g, hχ0 _ hp, halfClamp_zero]
        · have hL0 : L (ι p, a, ⟨0, by simp⟩) = (ι p, s a, s ⟨0, by simp⟩) := by
            refine Prod.ext rfl (Prod.ext rfl ?_)
            simp [L, g, hχ0 _ hp, hs0, halfClamp_zero]
          rw [hL0]
          exact hsK _ (hkept hp) _ _
    have hmem : C.tube (L (ι p, a, ⟨0, by simp⟩)) ∈ ψ '' (T \ cut) ∩ O := by
      refine ⟨⟨_, ⟨(C.tube_mem_right (ι p) (halfClamp α) ⟨0, by simp⟩).2 rfl, ?_⟩, hmid⟩,
        C.tube_mem _⟩
      exact hcut' (ι p) α (hα.trans (by linarith))
    refine ⟨hmem, ?_⟩
    refine (congrArg (fun y => ψ (C.right (RT.shift (y, 2 * e * (b : ℝ)), s b)))
      (Subtype.ext ?_ : r ⟨_, hmem⟩ =
        C.swap.crossLeft (⟨ι p, (ι p).2.1.symm, (ι p).2.2⟩, halfClamp α))).trans ?_
    · exact ψ.symm_apply_eq.2 hmid.symm
    by_cases hp : ι p ∈ RE.rim
    · rw [hslope RT rfl _ hp α _ (hα.trans (by linarith))
        (by rw [mul_assoc, abs_mul, abs_two]; linarith [(hsval b).2])]
      show ψ (C.right (C.crossRight (ι p, halfClamp (α - 2 * e * b)), s b)) = _
      rw [C.right_crossRight, show s b = halfClamp (e * (b : ℝ)) from Subtype.ext
        (hhc _ ((hsval b).2.trans (by linarith))).symm,
        hmove (ι p) hp (α - 2 * e * b) (e * b) ((abs_sub _ _).trans (by
          rw [mul_assoc 2 e, abs_mul 2, abs_two]; linarith [(hsval b).2]))
          ((hsval b).2.trans (by linarith))]
      refine congrArg C.tube (Prod.ext rfl (Prod.ext (Subtype.ext ?_) ?_))
      · show (halfClamp _ : ℝ) = e * a
        rw [show -(α - 2 * e * (b : ℝ)) - 2 * (e * b) = -α by ring,
          hhc _ (by rw [abs_neg]; linarith)]
        simp only [α, hχ1 _ hp]
        ring
      · show halfClamp _ = halfClamp _
        congr 1
        simp only [α, g, hχ1 _ hp]
        ring
    · rw [RT.shift_of_notMem fun ⟨q, hq, e'⟩ => hp ((show ι p = ⟨(q.1 : X), q.1.2.1.symm, q.1.2.2⟩
          from Subtype.ext (congrArg (fun q => (q.1 : X)) (C.swap.injective_crossLeft e')).symm) ▸
          hq.1)]
      show ψ (C.right (C.crossRight (ι p, halfClamp α), s b)) = _
      rw [C.right_crossRight]
      have hL0 : L (ι p, a, b) = (ι p, halfClamp α, s b) := by
        refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
        · rw [hhc _ (hα.trans (by linarith))]
          simp [α, L, s, hχ0 _ hp]
        · show (halfClamp _ : ℝ) = _
          rw [hLval]
          simp [g, hχ0 _ hp, s]
      rw [← hL0, hfix' a b hp, hL0]
      congr 3
      exact Subtype.ext (by rw [hhc _ (hα.trans (by linarith))]; simp [α, s, hχ0 _ hp])
  · refine ⟨fun p => hC.nonneg (ι p), hC.isClopen_edge.preimage hι.continuous, fun p h0 => ?_⟩
    by_cases hp : ι p ∈ RE.rim
    · refine ⟨-1, -1, .inr rfl, .inr rfl, fun a b => ?_⟩
      obtain ⟨h1, h2⟩ := hsign _ hp (s a) (halfClamp (e * g (ι p) a b))
      simp only [L, hLval, (hsval a).1] at h1 h2 ⊢
      simp only [g, hχ1 _ hp] at h1 h2 ⊢
      have e1 : e * (a : ℝ) + e * ((1 - 2 * 1) * (b : ℝ) - 2 * 1 * a) =
          e * (-1 * a + -1 * b) := by ring
      rw [h1, h2, e1, mul_eq_zero, or_iff_right he.ne']
      exact ⟨mul_nonneg_iff_of_pos_left he, Iff.rfl⟩
    · obtain ⟨sl, sr, hsl, hsr, hst⟩ := hC.exists_signs (ι p) h0
      refine ⟨sl, sr, hsl, hsr, fun a b => ?_⟩
      obtain ⟨h1, h2⟩ := hst (s a) (halfClamp (e * g (ι p) a b))
      simp only [L, hLval, (hsval a).1] at h1 h2 ⊢
      simp only [g, hχ0 _ hp] at h1 h2 ⊢
      have e1 : sl * (e * (a : ℝ)) + sr * (e * ((1 - 2 * 0) * (b : ℝ) - 2 * 0 * a)) =
          e * (sl * a + sr * b) := by ring
      rw [h1, h2, e1, mul_eq_zero, or_iff_right he.ne']
      exact ⟨mul_nonneg_iff_of_pos_left he, Iff.rfl⟩

end Crossing

end Canon

end
