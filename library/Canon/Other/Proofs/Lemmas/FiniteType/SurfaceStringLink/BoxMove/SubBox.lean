import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.InsertionUnique
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Reinsert
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Stack

/-!
# Boxes inside boxes

An insertion followed by one in a smaller box is a single insertion. So an insertion is undone
by the inverse braid in a box of the moved tangle, and in one chart all insertions of a pure
braid give isotopic tangles.

## Main results

* `Canon.SlabTangle.IsInserted.trans_sub`
* `Canon.SlabTangle.IsInserted.exists_back`
* `Canon.SlabTangle.IsInserted.isIsotopic_of_insertions`
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function
open Real (smoothTransition)
open Canon.BraidWord (strand)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h N M : ℕ} {e j : V → V} {obst : Finset (Fin N)} {obst' : Finset (Fin M)}
  {γ δ ε : SlabTangle n h} {A B X Y : Fin N → Set V} {g g' : BraidGroup N}

/-- The slots inserted in the slots change nothing. -/
theorem Crosses.isInserted_self (hc : Crosses e obst γ) : IsInserted e obst slot γ γ :=
  ⟨hc.isPositiveEmbedding, hc.height, hc.fixed, hc.straight, hc.straight, fun _ => rfl⟩

/-- A tangle with arcs inserted crosses a smaller box in straight slots if the arcs do. -/
theorem IsInserted.crosses_sub (hI : IsInserted e obst A γ δ)
    (he : Skein.IsPositiveEmbedding (standardOrientation 3) (e ∘ j))
    (hj : MapsTo j (slotBox M) (slotBox N))
    (hfix : (⋃ p ∈ obst, slot p) ∩ j '' slotBox M = j '' ⋃ q ∈ obst', slot q)
    (hA : (⋃ p ∉ obst, A p) ∩ j '' slotBox M = j '' ⋃ q ∉ obst', slot q) :
    Crosses (e ∘ j) obst' δ := by
  obtain ⟨hpos, hht, hf, -, hδ, -⟩ := hI
  have hinj : Injective e := hpos.1.injective
  have hsub : e '' slotBox N ∩ e '' (j '' slotBox M) = e '' (j '' slotBox M) :=
    inter_eq_right.2 (image_mono hj.image_subset)
  refine ⟨he, fun x hx => hht _ (hj hx), ?_, ?_⟩
  · rw [image_comp, image_comp, ← hfix, image_inter hinj, ← hf, inter_assoc, hsub]
  · rw [image_comp, image_comp, ← hA, image_inter hinj, ← hδ, inter_assoc, hsub]

/-- An insertion followed by one in a smaller box is one insertion. -/
theorem IsInserted.trans_sub {X' : Fin M → Set V} (hI : IsInserted e obst A γ δ)
    (hI' : IsInserted (e ∘ j) obst' X' δ ε) (hj : MapsTo j (slotBox M) (slotBox N))
    (hB : (⋃ p ∉ obst, B p) =
      ((⋃ p ∉ obst, A p) \ j '' slotBox M) ∪ j '' ⋃ q ∉ obst', X' q) :
    IsInserted e obst B γ ε := by
  obtain ⟨hpos, hht, hf, hγ, hδ, hout⟩ := hI
  obtain ⟨-, -, -, -, hε, hout'⟩ := hI'
  rw [image_comp, image_comp] at hε
  rw [image_comp] at hout'
  have hinj : Injective e := hpos.1.injective
  have hsub : e '' (j '' slotBox M) ⊆ e '' slotBox N := image_mono hj.image_subset
  have hmem : ∀ y ∉ e '' (j '' slotBox M), y ∈ ε.image ↔ y ∈ δ.image := fun y hy => by
    simp only [SlabTangle.image, mem_iUnion]
    exact exists_congr fun i =>
      ⟨fun h => ((hout' i).ge ⟨h, hy⟩).1, fun h => ((hout' i).le ⟨h, hy⟩).1⟩
  refine ⟨hpos, hht, hf, hγ, ?_, fun i => ?_⟩
  · rw [hB, image_union, image_sdiff hinj, ← hε, ← hδ]
    ext y
    constructor
    · rintro ⟨hy, hb⟩
      by_cases hs : y ∈ e '' (j '' slotBox M)
      · exact Or.inr ⟨hy, hs⟩
      · exact Or.inl ⟨⟨(hmem y hs).1 hy, hb⟩, hs⟩
    · rintro (⟨⟨hy, hb⟩, hs⟩ | ⟨hy, hs⟩)
      · exact ⟨(hmem y hs).2 hy, hb⟩
      · exact ⟨hy, hsub hs⟩
  · ext y
    refine ⟨fun ⟨hy, hb⟩ => ?_, fun ⟨hy, hb⟩ => ?_⟩
    · exact ⟨((hout' i).le ⟨((hout i).le ⟨hy, hb⟩).1, fun h => hb (hsub h)⟩).1, hb⟩
    · exact ⟨((hout i).ge ⟨((hout' i).ge ⟨hy, fun h => hb (hsub h)⟩).1, hb⟩).1, hb⟩

/-- An insertion moved by a diffeomorphism supported in the box that keeps the obstacles inserts
the same braid. -/
theorem IsInsertion.map {Ψ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V} (hX : IsInsertion obst g X)
    (hΨ : ∀ x ∉ slotBox N, Ψ x = x) (hobst : ∀ p ∈ obst, Ψ '' slot p = slot p) :
    IsInsertion obst g fun p => Ψ '' X p := by
  obtain ⟨w, Φ, hw, hΦ, hXs, hXo⟩ := hX
  refine ⟨w, Φ.trans Ψ, hw, fun x hx => trans_eq_self hΦ hΨ hx, fun p => ?_, fun p hp => ?_⟩
  · beta_reduce
    rw [hXs, Diffeomorph.coe_trans, image_comp]
  · beta_reduce
    rw [hXo p hp, hobst p hp]

/-- Sets that meet a box in the images of given sets, together. -/
theorem biUnion_inter_image {ι : Type*} {s : ι → Prop} {S T : ι → Set V} {C : Set V}
    {f : V → V} (hST : ∀ i, s i → S i ∩ C = f '' T i) :
    (⋃ (i) (_ : s i), S i) ∩ C = f '' ⋃ (i) (_ : s i), T i := by
  rw [iUnion₂_inter, image_iUnion₂]
  exact iUnion₂_congr hST

/-- The union of sets that are given sets changed in a fixed set. -/
theorem biUnion_eq_sdiff_union {ι α : Type*} {s : ι → Prop} {S T U : ι → Set α} {C : Set α}
    (hS : ∀ i, s i → S i = T i \ C ∪ U i) :
    (⋃ (i) (_ : s i), S i) = ((⋃ (i) (_ : s i), T i) \ C) ∪ ⋃ (i) (_ : s i), U i := by
  rw [iUnion₂_congr hS]
  ext x
  simp only [mem_iUnion, mem_union, mem_sdiff]
  grind

/-! ### The halves -/

theorem mapsTo_upperHalf : MapsTo upperHalf (slotBox N) (slotBox N) := fun _ hx =>
  (upperHalf_mem.1 (mem_image_of_mem _ hx)).1

theorem slot_inter_upperHalf (p : Fin N) :
    slot p ∩ upperHalf '' slotBox N = upperHalf '' slot p := by
  have h := (stack_inter (isInsertion_slot (∅ : Finset (Fin N))) (map_one _)
    (isInsertion_slot ∅) (map_one _) p).1
  rwa [stack_slot] at h

/-- Only the upper half of a stack changes with the upper insertion. -/
theorem stack_eq_sdiff_union (hX : IsInsertion obst g X) (hg : BraidGroup.toPerm g = 1)
    (hY : IsInsertion obst g' Y) (hg' : BraidGroup.toPerm g' = 1) (p : Fin N) :
    stack X Y p = stack slot Y p \ upperHalf '' slotBox N ∪ upperHalf '' X p := by
  have hslot : upperHalf '' slot p ⊆ upperHalf '' slotBox N :=
    slot_inter_upperHalf p ▸ inter_subset_right
  have hlow : lowerHalf '' Y p ∩ upperHalf '' slotBox N ⊆ upperHalf '' X p :=
    ((stack_inter hX hg hY hg' p).1).subset.trans' (inter_subset_inter_left _ subset_union_right)
  rw [stack, stack, union_sdiff_distrib, sdiff_eq_empty.2 hslot, empty_union]
  ext x
  constructor
  · rintro (hx | hx)
    · exact Or.inr hx
    · by_cases hu : x ∈ upperHalf '' slotBox N
      · exact Or.inr (hlow ⟨hx, hu⟩)
      · exact Or.inl ⟨hx, hu⟩
  · rintro (hx | hx)
    · exact Or.inr hx.1
    · exact Or.inl hx

/-- In a chart whose upper half is straight, an insertion in the upper half makes a stack. -/
theorem IsInserted.exists_upperHalf (hI : IsInserted e obst (stack slot Y) γ δ)
    (hY : IsInsertion obst g' Y) (hg' : BraidGroup.toPerm g' = 1)
    (hX : IsInsertion obst g X) (hg : BraidGroup.toPerm g = 1) :
    ∃ ε, IsInserted (e ∘ upperHalf) obst X δ ε ∧ IsInserted e obst (stack X Y) γ ε := by
  have hc : Crosses (e ∘ upperHalf) obst δ := hI.crosses_sub
    (isPositiveEmbedding_comp_heightMap hI.1 (by norm_num)) mapsTo_upperHalf
    (biUnion_inter_image fun p _ => slot_inter_upperHalf p)
    (biUnion_inter_image fun p _ =>
      (stack_inter (isInsertion_slot obst) (map_one _) hY hg' p).1)
  obtain ⟨ε, hε⟩ := hc.exists_inserted hX hg
  refine ⟨ε, hε, hI.trans_sub hε mapsTo_upperHalf ?_⟩
  rw [image_iUnion₂]
  exact biUnion_eq_sdiff_union fun p _ => stack_eq_sdiff_union hX hg hY hg' p

/-- An insertion is undone by an insertion of the inverse in a box of the moved tangle. -/
theorem IsInserted.exists_back (hI : IsInserted e obst X γ δ) (hX : IsInsertion obst g X)
    (hg : BraidGroup.toPerm g = 1) (hY : IsInsertion obst g⁻¹ Y) :
    ∃ (e' : V → V) (γ' : SlabTangle n h), IsInserted e' obst Y δ γ' ∧ γ'.IsIsotopic γ := by
  have hS : IsInsertion obst g (stack slot X) := by
    simpa using (isInsertion_slot obst).stack (map_one _) hX hg
  obtain ⟨Ψ, hΨ, hΨX, hΨo⟩ := hX.exists_change hS
  have hΨ' : ∀ x ∉ slotBox N, Ψ.symm x = x := fun x hx => symm_eq_self hΨ hx
  have hback : ∀ S : Set V, Ψ.symm '' (Ψ '' S) = S := fun S => by simp [image_image]
  have hg' : BraidGroup.toPerm g⁻¹ = 1 := by rw [map_inv, hg, inv_one]
  set j : V → V := Ψ.symm ∘ upperHalf with hj
  have hjbox : MapsTo j (slotBox N) (slotBox N) := fun x hx =>
    mapsTo_support hΨ' (mapsTo_upperHalf hx)
  have hjim : ∀ S : Set V, j '' S = Ψ.symm '' (upperHalf '' S) := fun S => image_comp _ _ _
  have hinj : Injective Ψ.symm := fun _ _ h => Ψ.symm.injective h
  have hpos : Skein.IsPositiveEmbedding (standardOrientation 3) (e ∘ j) := by
    rw [hj, ← comp_assoc]
    exact isPositiveEmbedding_comp_heightMap (isPositiveEmbedding_comp_support hI.1 hΨ')
      (by norm_num)
  have hslot : ∀ p ∈ obst, slot p ∩ j '' slotBox N = j '' slot p := fun p hp => by
    have e₁ : Ψ.symm '' slot p = slot p := by conv_lhs => rw [← hΨo p hp, hback]
    rw [hjim, hjim]
    conv_lhs => rw [← e₁]
    rw [← image_inter hinj, slot_inter_upperHalf]
  have harcs : ∀ p, X p ∩ j '' slotBox N = j '' slot p := fun p => by
    rw [hjim, hjim]
    conv_lhs => rw [← hback (X p), hΨX]
    rw [← image_inter hinj,
      (stack_inter (isInsertion_slot obst) (map_one _) hX hg p).1]
  have hc : Crosses (e ∘ j) obst δ := hI.crosses_sub
    hpos hjbox
    (biUnion_inter_image hslot)
    (biUnion_inter_image fun p _ => harcs p)
  obtain ⟨γ', hγ'⟩ := hc.exists_inserted hY hg'
  refine ⟨e ∘ j, γ', hγ', ?_⟩
  have hZ : IsInsertion obst (g⁻¹ * g) fun p => Ψ.symm '' stack Y X p :=
    (hY.stack hg' hX hg).map hΨ' fun p hp => by conv_lhs => rw [← hΨo p hp, hback]
  rw [inv_mul_cancel] at hZ
  refine IsInserted.isIsotopic_of_one hZ (hI.trans_sub hγ' hjbox ?_)
  rw [image_iUnion₂]
  refine biUnion_eq_sdiff_union fun p _ => ?_
  rw [stack_eq_sdiff_union hY hg' hX hg p, image_union, image_sdiff hinj,
    ← hjim, ← hjim, ← hΨX p, hback]

/-! ### Insertions of one braid in one chart -/

/-- The height scale in the squeeze onto the upper half at the time `s`. -/
private def squeezeScale (s : ℝ) : ℝ := 1 - smoothTransition s / 2

private lemma squeezeScale_pos (s : ℝ) : 0 < squeezeScale s := by
  unfold squeezeScale
  linarith [smoothTransition.le_one s]

/-- An insertion squeezed onto the upper half gives an isotopic tangle. -/
private theorem exists_squeezed (hI : IsInserted e obst X γ δ) (hX : IsInsertion obst g X)
    (hg : BraidGroup.toPerm g = 1) :
    ∃ ε, IsInserted e obst (stack X slot) γ ε ∧ δ.IsIsotopic ε := by
  obtain ⟨A, hA, hXA⟩ := hX.exists_arcs hg
  set H : ℝ → V → V := fun s x => !₂[x 0, x 1, squeezeScale s * x 2 + smoothTransition s]
  set u : ℝ → ℝ → ℝ := fun s z => (z - smoothTransition s) / squeezeScale s
  set F : ℝ → Fin N → ℝ → V := fun s p z => H s (A p (u s z))
  have hHline : ∀ s p t, H s (slotLine p t) =
      slotLine (N := N) p (squeezeScale s * t + smoothTransition s) := fun s p t => by
    simp [H, slotLine_eq]
  have hu : ∀ s z, squeezeScale s * u s z + smoothTransition s = z := fun s z => by
    simp only [u]
    field_simp [(squeezeScale_pos s).ne']
    ring
  have hline : ∀ s p z, u s z ∉ Ioo (-1 : ℝ) 2 → F s p z = slotLine p z := fun s p z hz => by
    simp only [F, hA.straight p _ hz, hHline, hu]
  have hout : ∀ s z, z ∉ Ioo (-1 : ℝ) 2 → u s z ∉ Ioo (-1 : ℝ) 2 := fun s z hz ⟨h1, h2⟩ => by
    have := squeezeScale_pos s
    refine hz ⟨?_, ?_⟩ <;> rw [← hu s z]
    · nlinarith [mul_lt_mul_of_pos_left h1 this, smoothTransition.nonneg s, this,
        show squeezeScale s = 1 - smoothTransition s / 2 from rfl]
    · nlinarith [mul_lt_mul_of_pos_left h2 this,
        show squeezeScale s = 1 - smoothTransition s / 2 from rfl]
  have hrecover : ∀ s p t,
      A p t = !₂[F s p (squeezeScale s * t + smoothTransition s) 0,
        F s p (squeezeScale s * t + smoothTransition s) 1,
        (F s p (squeezeScale s * t + smoothTransition s) 2 - smoothTransition s) /
          squeezeScale s] := fun s p t => by
    have := (squeezeScale_pos s).ne'
    have e1 : u s (squeezeScale s * t + smoothTransition s) = t := by simp [u, this]
    simp only [F, e1]
    ext i
    fin_cases i <;> simp [H, this]
  have hHinj : ∀ s, Injective (H s) := fun s x y e => by
    have := (squeezeScale_pos s).ne'
    have e0 := congrArg (fun v : V => v 0) e
    have e1 := congrArg (fun v : V => v 1) e
    have e2 := congrArg (fun v : V => v 2) e
    simp [H, this] at e0 e1 e2
    ext i
    fin_cases i <;> assumption
  have hFs : ∀ p, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 p q.2 := fun p => by
    have hσ : ContDiff ℝ ∞ fun q : ℝ × ℝ => smoothTransition q.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    have ha : ContDiff ℝ ∞ fun q : ℝ × ℝ => squeezeScale q.1 :=
      contDiff_const.sub (hσ.div_const 2)
    have hA' : ContDiff ℝ ∞ fun q : ℝ × ℝ => A p (u q.1 q.2) := (hA.contDiff p).comp
      ((contDiff_snd.sub hσ).div ha fun q => (squeezeScale_pos q.1).ne')
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × ℝ => A p (u q.1 q.2) i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hA'
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · simpa [F, H] using hc 0
    · simpa [F, H] using hc 1
    · simpa [F, H] using (ha.mul (hc 2)).add hσ
  have hF : ∀ s, IsSlotArcs obst (F s) := fun s => by
    have hpos := squeezeScale_pos s
    have hmemA : ∀ p t, A p t ∈ slotBox N ↔ t ∈ Icc (-1 : ℝ) 2 := fun p t =>
      ⟨fun hm => by
        by_contra ht
        rw [hA.straight p t fun h => ht (Ioo_subset_Icc_self h)] at hm
        exact ht (by simpa [slotLine_two] using hm.2.2), hA.mem p t⟩
    refine ⟨fun p => (hFs p).comp (contDiff_const.prodMk contDiff_id), fun p z h0 => ?_,
      fun p z hz => hline s p z (hout s z hz), fun p z hz => ?_,
      fun p q z _ z' _ e' => ?_, fun p hp q hq z _ => ?_⟩
    · have hd : HasDerivAt (F s p) 0 z := h0 ▸ (((hFs p).comp
        (contDiff_const.prodMk contDiff_id)).differentiable (by simp) z).hasDerivAt
      set G : V → V := fun x => !₂[x 0, x 1, (x 2 - smoothTransition s) / squeezeScale s]
      have hG : Differentiable ℝ G := by
        refine (contDiff_euclidean.2 fun i => ?_ : ContDiff ℝ 1 G).differentiable (by simp)
        fin_cases i <;> simp [G] <;> fun_prop
      have hz : squeezeScale s * u s z + smoothTransition s = z := hu s z
      have h2 : HasDerivAt (fun t => squeezeScale s * t + smoothTransition s) (squeezeScale s)
          (u s z) := by
        simpa using ((hasDerivAt_id (u s z)).const_mul _).add_const (smoothTransition s)
      have h3 := ((hG _).hasFDerivAt.comp_hasDerivAt (u s z)
        (HasDerivAt.scomp (u s z) (hz.symm ▸ hd) h2))
      rw [smul_zero, map_zero] at h3
      exact hA.deriv_ne_zero p (u s z)
        (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hrecover s p t)).deriv
    · by_cases hz' : u s z ∈ Icc (-1 : ℝ) 2
      · obtain ⟨h0, h1, h2⟩ := hA.mem p _ hz'
        refine ⟨by simpa [F, H] using h0, by simpa [F, H] using h1, ?_⟩
        have hσ0 := smoothTransition.nonneg s
        have ha : squeezeScale s = 1 - smoothTransition s / 2 := rfl
        simp only [F, H]
        simp
        constructor <;> nlinarith [h2.1, h2.2]
      · rw [hline s p z fun h => hz' (Ioo_subset_Icc_self h)]
        exact slotLine_mem_slotBox p hz
    · have e₁ : A p (u s z) = A q (u s z') := hHinj s e'
      have key : p = q ∧ u s z = u s z' := by
        by_cases hz : u s z ∈ Icc (-1 : ℝ) 2
        · exact hA.injective p q _ hz _ ((hmemA q _).1 (e₁ ▸ (hmemA p _).2 hz)) e₁
        · have hz' : u s z' ∉ Icc (-1 : ℝ) 2 := fun h =>
            hz ((hmemA p _).1 (e₁.symm ▸ (hmemA q _).2 h))
          rw [hA.straight p _ fun h => hz (Ioo_subset_Icc_self h),
            hA.straight q _ fun h => hz' (Ioo_subset_Icc_self h)] at e₁
          exact BraidWord.strand_injective _ e₁
      exact ⟨key.1, by rw [← hu s z, key.2, hu]⟩
    · rintro ⟨z', -, e'⟩
      have e₁ : A p (u s z) = slotLine q (u s z') := hHinj s (by
        rw [hHline, hu]
        exact e'.symm)
      by_cases hz : u s z ∈ Icc (-1 : ℝ) 2
      · refine hA.avoids p hp q hq _ hz ⟨u s z', ?_, e₁.symm⟩
        have := hA.mem p _ hz
        rw [e₁] at this
        simpa [slotLine_two] using this.2.2
      · rw [hA.straight p _ fun h => hz (Ioo_subset_Icc_self h)] at e₁
        exact hp ((BraidWord.strand_injective _ e₁).1 ▸ hq)
  have hF0 : (fun p => F 0 p '' Icc (-1 : ℝ) 2) = X := funext fun p => by
    rw [hXA]
    refine image_congr fun z _ => ?_
    ext i
    fin_cases i <;> simp [F, H, u, squeezeScale, smoothTransition.zero_of_nonpos le_rfl]
  have hF1 : (fun p => F 1 p '' Icc (-1 : ℝ) 2) = stack X slot := funext fun p => by
    have e1 : ∀ z, F 1 p z = upperHalf (A p (2 * z - 2)) := fun z => by
      ext i
      fin_cases i <;> simp [F, H, u, squeezeScale, upperHalf_apply,
        smoothTransition.one_of_one_le le_rfl] <;> ring_nf
    rw [stack, hXA]
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨z, hz, rfl⟩
      rcases le_total (1 / 2) z with h | h
      · exact Or.inl ⟨_, ⟨2 * z - 2, ⟨by linarith, by linarith [hz.2]⟩, rfl⟩, (e1 z).symm⟩
      · refine Or.inr ⟨_, ⟨2 * z + 1, ⟨by linarith [hz.1], by linarith⟩, rfl⟩, ?_⟩
        rw [e1, hA.straight p _ (by simp; intros; linarith), strand_nil_lowerHalf,
          strand_nil_upperHalf]
        ring_nf
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨1 / 2 * z + 1, ⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩
      rw [e1]
      ring_nf
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨1 / 2 * z + -1 / 2, ⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩
      rw [e1, hA.straight p _ (by simp; intros; linarith [hz.2]), strand_nil_lowerHalf,
        strand_nil_upperHalf]
      ring_nf
  have hc := hI.crosses
  refine ⟨hc.insertArcs (hF 1), hF1 ▸ hc.isInserted_insertArcs (hF 1), ?_⟩
  exact .trans _ _ _ (hI.isIsotopic hg hX (hF0 ▸ hc.isInserted_insertArcs (hF 0)))
    (.rel _ _ (hc.joined_insertArcs hFs hF))

/-- The middle half of the box. -/
private def midHalf : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V := heightMap (1 / 2) (1 / 4) (by norm_num)

private lemma midHalf_mem {x : V} :
    x ∈ midHalf '' slotBox N ↔ x ∈ slotBox N ∧ x 2 ∈ Icc (-1 / 4 : ℝ) (5 / 4) := by
  constructor
  · rintro ⟨y, ⟨h0, h1, h2, h3⟩, rfl⟩
    simp [midHalf, heightMap_apply, slotBox, h0.1, h0.2, h1.1, h1.2]
    constructor <;> constructor <;> linarith
  · rintro ⟨⟨h0, h1, -⟩, h2, h3⟩
    refine ⟨midHalf.symm x, ⟨?_, ?_, ?_⟩, midHalf.apply_symm_apply x⟩ <;>
      simp [midHalf, heightMap_symm_apply, h0.1, h0.2, h1.1, h1.2]
    constructor <;> linarith

private lemma midHalf_comp :
    (midHalf : V → V) ∘ upperHalf = upperHalf ∘ lowerHalf ∧
      (midHalf : V → V) ∘ lowerHalf = lowerHalf ∘ upperHalf := by
  constructor <;> funext x <;> ext i <;> fin_cases i <;>
    simp [midHalf, heightMap_apply, upperHalf_apply, lowerHalf_apply] <;> ring

/-- Insertions of one braid, one in the top and the other low in the box, give isotopic
tangles. -/
private theorem exists_quarters {X' : Fin N → Set V} (hc : Crosses e obst γ)
    (hX : IsInsertion obst g X) (hX' : IsInsertion obst g X') (hg : BraidGroup.toPerm g = 1) :
    ∃ δ δ', IsInserted e obst (stack (stack X slot) slot) γ δ ∧
      IsInserted e obst (stack slot (stack X' slot)) γ δ' ∧ δ.IsIsotopic δ' := by
  have hone : IsInsertion obst 1 (slot : Fin N → Set V) := isInsertion_slot obst
  obtain ⟨Y, hM⟩ : ∃ Y, IsInsertion obst g⁻¹ Y := ⟨_, hX.mirror hg⟩
  have hg' : BraidGroup.toPerm g⁻¹ = 1 := by rw [map_inv, hg, inv_one]
  have hU : IsInsertion obst g (stack X slot) := by simpa using hX.stack hg hone (map_one _)
  have hU' : IsInsertion obst g (stack X' slot) := by simpa using hX'.stack hg hone (map_one _)
  have hT : IsInsertion obst g (stack (stack X slot) slot) := by
    simpa using hU.stack hg hone (map_one _)
  have hB : IsInsertion obst g (stack slot (stack X' slot)) := by
    simpa using hone.stack (map_one _) hU' hg
  have hP : IsInsertion obst 1 (stack X Y) := by simpa using hX.stack hg hM hg'
  have hW : IsInsertion obst 1 (stack Y X') := by simpa using hM.stack hg' hX' hg
  have hZ : IsInsertion obst g (stack (stack X Y) (stack X' slot)) := by
    simpa using hP.stack (map_one _) hU' hg
  obtain ⟨δ', hδ'⟩ := hc.exists_inserted hB hg
  obtain ⟨ε', hε', hεZ'⟩ := hδ'.exists_upperHalf hU' hg hP (map_one _)
  obtain ⟨δ, hδ⟩ := hc.exists_inserted hT hg
  obtain ⟨hmid₁, hmid₂⟩ :
      (∀ S : Set V, midHalf '' (upperHalf '' S) = upperHalf '' (lowerHalf '' S)) ∧
        ∀ S : Set V, midHalf '' (lowerHalf '' S) = lowerHalf '' (upperHalf '' S) :=
    ⟨fun S => by rw [← image_comp, midHalf_comp.1, image_comp],
      fun S => by rw [← image_comp, midHalf_comp.2, image_comp]⟩
  have hmaps : MapsTo midHalf (slotBox N) (slotBox N) := fun x hx =>
    (midHalf_mem.1 (mem_image_of_mem _ hx)).1
  have hend : ∀ (p : Fin N) z, midHalf (slotLine p z) = slotLine p (1 / 2 * z + 1 / 4) :=
    fun p z => by simp [midHalf, heightMap_apply, slotLine_eq]
  have hslot : ∀ p, slot p ∩ midHalf '' slotBox N = midHalf '' slot p := fun p => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, -, rfl⟩, hm⟩
      have h := (midHalf_mem.1 hm).2
      rw [BraidWord.strand_two] at h
      refine ⟨_, ⟨2 * z - 1 / 2, ⟨by linarith [h.1], by linarith [h.2]⟩, rfl⟩, ?_⟩
      rw [hend]
      ring_nf
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨⟨1 / 2 * z + 1 / 4, ⟨by linarith [hz.1], by linarith [hz.2]⟩, (hend p z).symm⟩,
        mem_image_of_mem _ (slotLine_mem_slotBox p hz)⟩
  -- what meets the middle half in the top quarter is on the slot
  have htop : ∀ p, upperHalf '' (upperHalf '' X p) ∩ midHalf '' slotBox N ⊆
      {slotLine p (5 / 4)} := by
    rintro p _ ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hm⟩
    have h := (midHalf_mem.1 hm).2.2
    obtain ⟨hs, hends⟩ := hX.mem_iff hg p
    simp [upperHalf_apply] at h
    have h2 : x 2 = -1 := le_antisymm (by linarith) (hs hx).2.2.1
    rw [(hends x (by simp [h2])).1 hx, h2, strand_nil_upperHalf, strand_nil_upperHalf]
    norm_num
  have hlow : ∀ p, lowerHalf '' (lowerHalf '' slot p) ∩ midHalf '' slotBox N ⊆
      {slotLine (N := N) p (-1 / 4)} := by
    rintro p _ ⟨⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩, hm⟩
    have h := (midHalf_mem.1 hm).2.1
    simp [lowerHalf_apply, BraidWord.strand_two] at h
    rw [strand_nil_lowerHalf, strand_nil_lowerHalf,
      show z = 2 from le_antisymm hz.2 (by linarith)]
    norm_num
  have hmidW : ∀ p, midHalf '' stack Y X' p =
      upperHalf '' (lowerHalf '' Y p) ∪ lowerHalf '' (upperHalf '' X' p) := fun p => by
    rw [stack, image_union, hmid₁, hmid₂]
  have hmidS : ∀ p : Fin N, midHalf '' slot p =
      upperHalf '' (lowerHalf '' slot p) ∪ lowerHalf '' (upperHalf '' slot p) := fun p => by
    conv_lhs => rw [← stack_slot p, stack, image_union, hmid₁, hmid₂]
  have hTp : ∀ p, stack (stack X slot) slot p = upperHalf '' (upperHalf '' X p) ∪
      midHalf '' slot p ∪ lowerHalf '' (lowerHalf '' slot p) := fun p => by
    rw [stack, stack, hmidS]
    conv_lhs => arg 2; rw [← stack_slot p, stack, image_union]
    rw [image_union]
    ac_rfl
  have hline : ∀ (p : Fin N), ∀ z ∈ ({-1 / 4, 5 / 4} : Set ℝ),
      slotLine p z ∈ midHalf '' slot p ∧ slotLine p z ∈ midHalf '' stack Y X' p := fun p z hz => by
    have hz' : 2 * z - 1 / 2 ∈ ({-1, 2} : Set ℝ) := by
      rcases hz with rfl | rfl <;> norm_num
    have e : slotLine p z = midHalf (slotLine p (2 * z - 1 / 2)) := by
      rw [hend]
      ring_nf
    rw [e]
    refine ⟨mem_image_of_mem _ ⟨_, by rcases hz' with h | h <;> simp_all <;> norm_num, rfl⟩,
      mem_image_of_mem _ (((hW.mem_iff (map_one _) p).2 _ (by rwa [slotLine_two])).2
        (by rw [slotLine_two]))⟩
  have hTmid : ∀ p, stack (stack X slot) slot p ∩ midHalf '' slotBox N = midHalf '' slot p :=
      fun p => by
    rw [hTp, union_inter_distrib_right, union_inter_distrib_right]
    refine Subset.antisymm (union_subset (union_subset ((htop p).trans ?_) inter_subset_left)
      ((hlow p).trans ?_)) fun x hx => Or.inl (Or.inr ⟨hx, ?_⟩)
    · exact singleton_subset_iff.2 (hline p _ (by simp)).1
    · exact singleton_subset_iff.2 (hline p _ (by simp)).1
    · exact (hslot p ▸ hx : x ∈ slot p ∩ midHalf '' slotBox N).2
  have hcross : Crosses (e ∘ midHalf) obst δ := hδ.crosses_sub
    (isPositiveEmbedding_comp_heightMap hδ.1 (by norm_num)) hmaps
    (biUnion_inter_image fun p _ => hslot p)
    (biUnion_inter_image fun p _ => hTmid p)
  obtain ⟨ε, hε⟩ := hcross.exists_inserted hW (map_one _)
  have hεZ : IsInserted e obst (stack (stack X Y) (stack X' slot)) γ ε := by
    refine hδ.trans_sub hε hmaps ?_
    rw [image_iUnion₂]
    refine biUnion_eq_sdiff_union fun p _ => ?_
    have hmS : midHalf '' slot p ⊆ midHalf '' slotBox N := hslot p ▸ inter_subset_right
    rw [hTp, union_sdiff_distrib, union_sdiff_distrib, sdiff_eq_empty.2 hmS, union_empty,
      stack, stack, stack, image_union, image_union, hmidW]
    ext x
    constructor
    · rintro ((hx | hx) | (hx | hx))
      · by_cases hm : x ∈ midHalf '' slotBox N
        · exact Or.inr (hmidW p ▸ (htop p ⟨hx, hm⟩ : x = _) ▸ (hline p _ (by simp)).2)
        · exact Or.inl (Or.inl ⟨hx, hm⟩)
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hx)
      · by_cases hm : x ∈ midHalf '' slotBox N
        · exact Or.inr (hmidW p ▸ (hlow p ⟨hx, hm⟩ : x = _) ▸ (hline p _ (by simp)).2)
        · exact Or.inl (Or.inr ⟨hx, hm⟩)
    · rintro ((hx | hx) | (hx | hx))
      · exact Or.inl (Or.inl hx.1)
      · exact Or.inr (Or.inr hx.1)
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (Or.inl hx)
  exact ⟨δ, δ', hδ, hδ', .trans _ _ _ (.symm _ _ (hε.isIsotopic_of_one hW))
    (.trans _ _ _ (hεZ.isIsotopic hg hZ hεZ') (hε'.isIsotopic_of_one hP))⟩

/-- In one chart all insertions of a pure braid give isotopic tangles. -/
theorem IsInserted.isIsotopic_of_insertions {X' : Fin N → Set V} (hI : IsInserted e obst X γ δ)
    (hI' : IsInserted e obst X' γ ε) (hX : IsInsertion obst g X) (hX' : IsInsertion obst g X')
    (hg : BraidGroup.toPerm g = 1) : δ.IsIsotopic ε := by
  have hone : IsInsertion obst 1 (slot : Fin N → Set V) := isInsertion_slot obst
  have key : ∀ {Z : Fin N → Set V} {η : SlabTangle n h}, IsInserted e obst Z γ η →
      IsInsertion obst g Z → ∃ η', IsInserted e obst (stack (stack Z slot) slot) γ η' ∧
        η.IsIsotopic η' := fun {Z η} h hZ => by
    obtain ⟨η₁, h1, e1⟩ := exists_squeezed h hZ hg
    obtain ⟨η₂, h2, e2⟩ :=
      exists_squeezed h1 (by simpa using hZ.stack hg hone (map_one _)) hg
    exact ⟨η₂, h2, .trans _ _ _ e1 e2⟩
  have hstack : ∀ Z : Fin N → Set V, IsInsertion obst g Z →
      IsInsertion obst g (stack (stack Z slot) slot) := fun Z hZ => by
    have h1 : IsInsertion obst g (stack Z slot) := by simpa using hZ.stack hg hone (map_one _)
    simpa using h1.stack hg hone (map_one _)
  have hlow : IsInsertion obst g (stack slot (stack X slot)) := by
    simpa using hone.stack (map_one _)
      (show IsInsertion obst g (stack X slot) by simpa using hX.stack hg hone (map_one _)) hg
  obtain ⟨δ₁, hδ₁, eδ⟩ := key hI hX
  obtain ⟨ε₁, hε₁, eε⟩ := key hI' hX'
  obtain ⟨a, a', ha, ha', ea⟩ := exists_quarters hI.crosses hX hX hg
  obtain ⟨b, b', hb, hb', eb⟩ := exists_quarters hI.crosses hX' hX hg
  exact .trans _ _ _ eδ (.trans _ _ _ (hδ₁.isIsotopic hg (hstack X hX) ha)
    (.trans _ _ _ ea (.trans _ _ _ (ha'.isIsotopic hg hlow hb') (.trans _ _ _ (.symm _ _ eb)
      (.trans _ _ _ (hb.isIsotopic hg (hstack X' hX') hε₁) (.symm _ _ eε))))))

end Canon.SlabTangle
