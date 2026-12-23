import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Crossing
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Crossings after a move

A crossing of `S` and `T` in `O` gives one of `S` and the image of `T` under a homeomorphism that
moves only points of a compact subset of `O`, when the points in which they then meet are those in
which they met outside that set: bands and tube are made thinner, and the second band is carried
along.

## Main results

* `Canon.Crossing.exists_shrink_notMem`, `Canon.Crossing.exists_moved_sdiff`,
  `Canon.Crossing.exists_moved`

## Main definitions

* `Canon.Crossing.IsShrunk`
-/

noncomputable section

open Set Topology

namespace Canon

/-- The interval made smaller by a factor. -/
def shrinkIoo {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (t : Ioo (-1 : ℝ) 1) : Ioo (-1 : ℝ) 1 :=
  ⟨η * t, by
    have h1 := t.2.1
    have h2 := t.2.2
    constructor <;> nlinarith⟩

@[simp]
theorem coe_shrinkIoo {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (t : Ioo (-1 : ℝ) 1) :
    (shrinkIoo hη hη1 t : ℝ) = η * t := rfl

theorem shrinkIoo_zero {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    shrinkIoo hη hη1 ⟨0, by simp⟩ = ⟨0, by simp⟩ := Subtype.ext (mul_zero η)

theorem isOpenEmbedding_shrinkIoo {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    IsOpenEmbedding (shrinkIoo hη hη1) := by
  refine .of_comp _ (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal ?_
  exact ((Homeomorph.mulLeft₀ η hη.ne').isOpenEmbedding.comp
    (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal :)

variable {X : Type*} [TopologicalSpace X] {S T O : Set X}

/-- The tubes of `C'` are tubes of `C` with both coordinates shrunk by one factor, so that the
common part of the first crossing lies in that of the second. -/
def Crossing.IsShrunk {S' T' O' : Set X} (C' : Crossing S' T' O') (C : Crossing S T O) : Prop :=
  ∃ (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1), ∀ p : (S' ∩ T' ∩ O' : Set X), ∃ hp : (p : X) ∈ S ∩ T ∩ O,
    ∀ a b, C'.tube (p, a, b) = C.tube (⟨p, hp⟩, shrinkIoo hη hη1 a, shrinkIoo hη hη1 b)

/-- A crossing is shrunk from itself. -/
theorem Crossing.isShrunk_refl (C : Crossing S T O) : C.IsShrunk C :=
  ⟨1, one_pos, le_rfl, fun p => ⟨p.2, fun a b => by
    rw [show shrinkIoo one_pos le_rfl a = a from Subtype.ext (one_mul _),
      show shrinkIoo one_pos le_rfl b = b from Subtype.ext (one_mul _)]⟩⟩

/-- Shrinking twice is shrinking. -/
theorem Crossing.IsShrunk.trans {S' T' O' S'' T'' O'' : Set X} {C : Crossing S T O}
    {C' : Crossing S' T' O'} {C'' : Crossing S'' T'' O''} (h' : C''.IsShrunk C')
    (h : C'.IsShrunk C) : C''.IsShrunk C := by
  obtain ⟨μ, hμ, hμ1, h'⟩ := h'
  obtain ⟨η, hη, hη1, h⟩ := h
  refine ⟨η * μ, mul_pos hη hμ, mul_le_one₀ hη1 hμ.le hμ1, fun p => ?_⟩
  obtain ⟨hp', e'⟩ := h' p
  obtain ⟨hp, e⟩ := h ⟨p, hp'⟩
  refine ⟨hp, fun a b => ?_⟩
  rw [e', e]
  congr 3 <;> exact Subtype.ext (mul_assoc _ _ _).symm

/-- Shrinking makes the common part smaller. -/
theorem Crossing.IsShrunk.subset {S' T' O' : Set X} {C : Crossing S T O}
    {C' : Crossing S' T' O'} (h : C'.IsShrunk C) : S' ∩ T' ∩ O' ⊆ S ∩ T ∩ O := fun x hx => by
  obtain ⟨_, _, _, h⟩ := h
  exact (h ⟨x, hx⟩).1

/-- A compact part of the common part outside a closed set has a tube outside it, and all thinner
tubes are outside it as well. -/
theorem Crossing.exists_shrink_notMem [T2Space X] (C : Crossing S T O) {K : Set X}
    (hK : IsClosed K) {M : Set (S ∩ T ∩ O : Set X)} (hMc : IsCompact M)
    (hM : ∀ p ∈ M, (p : X) ∉ K) :
    ∃ ε > 0, ∀ η (hη : 0 < η) (hη1 : η ≤ 1), η ≤ ε →
      ∀ p ∈ M, ∀ a b, C.tube (p, shrinkIoo hη hη1 a, shrinkIoo hη hη1 b) ∉ K := by
  obtain ⟨u, v, -, hv, hMu, h0v, huv⟩ := generalized_tube_lemma hMc
    (isCompact_singleton (x := ((⟨0, by simp⟩, ⟨0, by simp⟩) :
      Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1)))
    (hK.isOpen_compl.preimage C.isOpenEmbedding_tube.continuous) (by
      rintro ⟨p, z⟩ ⟨hp, (rfl : z = _)⟩
      show C.tube _ ∉ K
      rw [C.tube_zero]
      exact hM p hp)
  obtain ⟨v₁, v₂, hv₁, h₁, hv₂, h₂, hvv⟩ := mem_nhds_prod_iff'.1
    (hv.mem_nhds (singleton_subset_iff.1 h0v))
  obtain ⟨e₁, he₁, hb₁⟩ := Metric.isOpen_iff.1 hv₁ _ h₁
  obtain ⟨e₂, he₂, hb₂⟩ := Metric.isOpen_iff.1 hv₂ _ h₂
  refine ⟨min e₁ e₂ / 2, half_pos (lt_min he₁ he₂), fun η hη hη1 h3 p hp a b =>
    huv ⟨hMu hp, hvv ⟨hb₁ ?_, hb₂ ?_⟩⟩⟩ <;>
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, coe_shrinkIoo]
    simp only [sub_zero, abs_mul, abs_of_pos hη]
    have h1 : |(a : ℝ)| ≤ 1 := abs_le.2 ⟨a.2.1.le, a.2.2.le⟩
    have h2 : |(b : ℝ)| ≤ 1 := abs_le.2 ⟨b.2.1.le, b.2.2.le⟩
    nlinarith [min_le_left e₁ e₂, min_le_right e₁ e₂, abs_nonneg (a : ℝ), abs_nonneg (b : ℝ)]

/-- A homeomorphism that moves only a compact part of `O` and after which what is left of `S` meets
the image of what is left of `T`, closed sets being removed from both, where they met outside all
these carries a crossing to one of what is left. -/
theorem Crossing.exists_moved_sdiff [T2Space X] (C : Crossing S T O) {ψ : X ≃ₜ X} {K A B : Set X}
    (hK : IsCompact K) (hKO : K ⊆ O) (hψ : ∀ x ∉ K, ψ x = x) (hA : IsClosed A) (hB : IsClosed B)
    (hmeet : (S \ A) ∩ ψ '' (T \ B) ∩ O = (S ∩ T ∩ O) \ (K ∪ (A ∪ B)))
    (hc : IsCompact ((S ∩ T ∩ O) \ (K ∪ (A ∪ B)))) :
    ∃ C' : Crossing (S \ A) (ψ '' (T \ B)) O, C'.IsShrunk C := by
  have hψO : ∀ x, ψ x ∈ O ↔ x ∈ O := fun x => by
    by_cases hx : x ∈ K
    · refine iff_of_true (hKO ?_) (hKO hx)
      by_contra h
      exact h ((ψ.injective (hψ _ h)).symm ▸ hx)
    · rw [hψ x hx]
  set Z := K ∪ (A ∪ B)
  have hZ : IsClosed Z := hK.isClosed.union (hA.union hB)
  set M' : Set (S ∩ T ∩ O : Set X) := Subtype.val ⁻¹' Zᶜ
  have hM'c : IsCompact M' := by
    refine Subtype.isCompact_iff.2 ?_
    rwa [show Subtype.val '' M' = (S ∩ T ∩ O) \ Z from Subtype.image_preimage_coe _ _]
  obtain ⟨η, hη, hη1, hηK⟩ : ∃ η : ℝ, ∃ hη : 0 < η, ∃ hη1 : η ≤ 1,
      ∀ p ∈ M', ∀ a b, C.tube (p, shrinkIoo hη hη1 a, shrinkIoo hη hη1 b) ∉ Z := by
    obtain ⟨ε, hε, h⟩ := C.exists_shrink_notMem hZ hM'c fun p hp => hp
    exact ⟨min 1 ε, lt_min one_pos hε, min_le_left _ _, h _ _ _ (min_le_right _ _)⟩
  set s := shrinkIoo hη hη1
  have hs := isOpenEmbedding_shrinkIoo hη hη1
  have hincl : ∀ x ∈ (S \ A) ∩ ψ '' (T \ B) ∩ O, x ∈ S ∩ T ∩ O ∧ x ∉ Z := fun x hx =>
    hmeet.subset hx
  let ι : ((S \ A) ∩ ψ '' (T \ B) ∩ O : Set X) → (S ∩ T ∩ O : Set X) := fun p =>
    ⟨p, (hincl p p.2).1⟩
  have hι : IsOpenEmbedding ι := by
    refine ⟨.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsEmbedding.subtypeVal, ?_⟩
    convert (hZ.isOpen_compl.preimage continuous_subtype_val) using 1
    ext q
    exact ⟨fun ⟨p, hp⟩ => hp ▸ (hincl p p.2).2,
      fun hq => ⟨⟨q, hmeet.superset ⟨q.2, hq⟩⟩, rfl⟩⟩
  have hout : ∀ {R D : Set X}, IsClosed D → IsOpenEmbedding (inclusion
      (inter_subset_inter_left O sdiff_subset : (R \ D) ∩ O ⊆ R ∩ O)) := fun {R D} hD => by
    refine IsOpenEmbedding.inclusion _ ?_
    convert hD.isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ R ∩ O))) using 1
    ext x
    exact ⟨fun hx => hx.1.2, fun hx => ⟨⟨x.2.1, hx⟩, x.2.2⟩⟩
  let r : (ψ '' (T \ B) ∩ O : Set X) → (T ∩ O : Set X) :=
    inclusion (inter_subset_inter_left O sdiff_subset) ∘ ψ.symm.subtype (fun x => by
      rw [mem_inter_iff, mem_inter_iff, ← hψO (ψ.symm x), ψ.apply_symm_apply]
      exact and_congr_left' ⟨fun ⟨y, hy, e⟩ => e ▸ (ψ.symm_apply_apply y).symm ▸ hy,
        fun h => ⟨_, h, ψ.apply_symm_apply x⟩⟩)
  have hro : IsOpenEmbedding r := (hout hB).comp (Homeomorph.isOpenEmbedding _)
  have hr : ∀ x, (r x : X) = ψ.symm x := fun _ => rfl
  have e0 : s ⟨0, by simp⟩ = ⟨0, by simp⟩ := shrinkIoo_zero hη hη1
  exact ⟨{
    left := fun q => C.left (inclusion (inter_subset_inter_left O sdiff_subset) q.1, s q.2)
    right := fun q => ψ (C.right (r q.1, s q.2))
    tube := fun q => C.tube (ι q.1, s q.2.1, s q.2.2)
    isCompact_inter := by rw [hmeet]; exact hc
    isOpenEmbedding_left := C.isOpenEmbedding_left.comp ((hout hA).prodMap hs)
    isOpenEmbedding_right := ψ.isOpenEmbedding.comp
      (C.isOpenEmbedding_right.comp (hro.prodMap hs))
    isOpenEmbedding_tube := C.isOpenEmbedding_tube.comp (hι.prodMap (hs.prodMap hs))
    left_zero := fun x => by
      show C.left (_, s _) = _
      rw [e0, C.left_zero]
    right_zero := fun x => by
      show ψ (C.right (r x, s _)) = _
      rw [e0, C.right_zero, hr, ψ.apply_symm_apply]
    tube_zero := fun p => by
      show C.tube (_, s _, s _) = _
      rw [e0, C.tube_zero]
    range_left := fun _ ⟨q, hq⟩ => C.range_left ⟨_, hq⟩
    range_right := fun _ ⟨q, hq⟩ => hq ▸ (hψO _).2 (C.range_right ⟨_, rfl⟩)
    left_tube := fun p a b => by
      obtain ⟨h, he⟩ := C.left_tube (ι p) (s a) (s b)
      have hn := hηK (ι p) (hincl p p.2).2 ⟨0, by simp⟩ b
      change C.tube (ι p, s _, s b) ∉ Z at hn
      simp only [e0] at hn ⊢
      exact ⟨⟨⟨h.1, fun h' => hn (.inr (.inl h'))⟩, h.2⟩, he⟩
    right_tube := fun p a b => by
      obtain ⟨h, he⟩ := C.right_tube (ι p) (s a) (s b)
      have hfix : ∀ a b, ψ (C.tube (ι p, s a, s b)) = C.tube (ι p, s a, s b) := fun a b =>
        hψ _ fun hK' => hηK (ι p) (hincl p p.2).2 a b (.inl hK')
      have hn := hηK (ι p) (hincl p p.2).2 a ⟨0, by simp⟩
      have hf0 := hfix a ⟨0, by simp⟩
      change C.tube (ι p, s a, s _) ∉ Z at hn
      rw [e0] at hf0 hn
      simp only [e0]
      refine ⟨⟨⟨_, ⟨h.1, fun h' => hn (.inr (.inr h'))⟩, hf0⟩, h.2⟩, ?_⟩
      refine (congrArg (fun x => ψ (C.right (x, s b))) (Subtype.ext ?_ : r _ =
        ⟨C.tube (ι p, s a, ⟨0, by simp⟩), h⟩)).trans ((congrArg ψ he).trans (hfix a b))
      rw [hr]
      exact (ψ.symm_apply_eq).2 hf0.symm },
    η, hη, hη1, fun p => ⟨(hincl p p.2).1, fun a b => rfl⟩⟩

/-- A homeomorphism that moves only a compact part of `O` and after which `S` meets the image of
`T` where it met `T` outside that part carries a crossing to one. -/
theorem Crossing.exists_moved [T2Space X] (C : Crossing S T O) {ψ : X ≃ₜ X} {K : Set X}
    (hK : IsCompact K) (hKO : K ⊆ O) (hψ : ∀ x ∉ K, ψ x = x)
    (hmeet : S ∩ ψ '' T ∩ O = (S ∩ T ∩ O) \ K) (hc : IsCompact ((S ∩ T ∩ O) \ K)) :
    ∃ C' : Crossing S (ψ '' T) O, C'.IsShrunk C := by
  have h := C.exists_moved_sdiff (A := ∅) (B := ∅) hK hKO hψ isClosed_empty isClosed_empty
    (by simpa using hmeet) (by simpa using hc)
  rwa [sdiff_empty, sdiff_empty] at h

end Canon

end
