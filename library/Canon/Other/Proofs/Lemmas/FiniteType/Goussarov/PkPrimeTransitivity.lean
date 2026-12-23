import Canon.Other.Proofs.Lemmas.FiniteType.Box.Join
import Canon.Other.Proofs.Lemmas.FiniteType.Box.Transport
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.Relations
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.Reversal
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.SideBySideWords

/-!
# Symmetry and transitivity of the equivalence by lower central series braids

A replacement read backwards inserts the inverse braid. In a connected manifold the boxes of two
such insertions into one link are carried apart and joined into one box, where their quotient is a
single insertion. So the relation of Habiro is symmetric and transitive.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}
  {o : ManifoldOrientation J M} {k : ℕ} {L L' L'' : ProperLink J M c a}

namespace BraidWord

open Layer

variable {m : ℕ}

/-- The strands of a pure word are strands. -/
lemma isStrands_strand_of_toPerm {w : BraidWord m}
    (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1) : IsStrands (strand w) :=
  strand_eq_strands w ▸ isStrands_strands (Layer.ofWord w)
    (by rw [bottom_ofWord, hw, inv_one]) (isSigned_ofWord w)

/-- The strands of a word stay strictly inside the box. -/
lemma isInner_strand (w : BraidWord m) : IsInner (strand w) := fun p z _ => by
  obtain ⟨⟨h₀, h₁⟩, h₂⟩ := strand_mem_box w p (w.length * (1 - z))
  rw [abs_le] at h₂
  simp only [strand, mem_Ioo]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith

/-- A replacement puts the braid into a box that meets the other link in straight strands. -/
theorem exists_straight_box {u : BraidWord m}
    (hu : BraidGroup.toPerm (BraidGroup.ofWord u) = 1) (hr : L'.ReplacesBraid o u L) :
    ∃ e, Skein.IsPositiveEmbedding o e ∧ ∃ h : SeesBraidIn e ([] : BraidWord m) L,
      ∀ hS : IsStrands (strand u), (h.relinkLink hS).IsIsotopic L' := by
  obtain ⟨e, hpos, hin, hin', hag⟩ := hr
  let h : SeesBraidIn e ([] : BraidWord m) L :=
    ⟨hpos.1, hpos.2.1, hpos.bijective_mfderiv, by simp [BraidGroup.ofWord], hin'⟩
  refine ⟨e, hpos, h, fun hS => h.isIsotopic_relinkLink_of_agreeOutside hu hin ⟨fun i => ?_,
    fun i => ?_⟩ hS⟩
  · exact ⟨(hag.1 i).1.symm, fun s t hst hs =>
      ((hag.1 i).2 t s hst.symm (hst ▸ hs)).symm⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hag.2 i
    exact ⟨h₁.symm, h₂.symm, h₃.symm, fun s hs t ht hst hb =>
      (h₄ t ht s hs hst.symm (hst ▸ hb)).symm⟩

/-- Of two words in one box the strands of one are obtained by inserting a quotient into those of
the other. -/
theorem isPkPrimeEquivalent_relinkLink {e : V → M} (hpos : Skein.IsPositiveEmbedding o e)
    {n : ProperLink J M c a} (h : SeesBraidIn e ([] : BraidWord m) n) {u v : BraidWord m}
    (hu : BraidGroup.ofWord u ∈ BraidGroup.pureBraidGroup m)
    (hv : BraidGroup.ofWord v ∈ BraidGroup.pureBraidGroup m)
    (hu' : (⟨_, hu⟩ : BraidGroup.pureBraidGroup m) ∈
      (⊤ : Subgroup (BraidGroup.pureBraidGroup m)).lowerCentralSeries (k - 1))
    (hv' : (⟨_, hv⟩ : BraidGroup.pureBraidGroup m) ∈
      (⊤ : Subgroup (BraidGroup.pureBraidGroup m)).lowerCentralSeries (k - 1))
    (hS : IsStrands (strand u)) (hS' : IsStrands (strand v)) :
    (h.relinkLink hS).IsPkPrimeEquivalent o k (h.relinkLink hS') := by
  have hofz : BraidGroup.ofWord (List.append v (invWord u)) =
      BraidGroup.ofWord v * (BraidGroup.ofWord u)⁻¹ := by
    rw [List.append_eq, BraidGroup.ofWord_append, braid_invWord]
  set z : BraidWord m := List.append v (invWord u) with hz
  have hzp : BraidGroup.ofWord z ∈ BraidGroup.pureBraidGroup m :=
    hofz ▸ mul_mem hv (inv_mem hu)
  have hzm : (⟨_, hzp⟩ : BraidGroup.pureBraidGroup m) ∈
      (⊤ : Subgroup (BraidGroup.pureBraidGroup m)).lowerCentralSeries (k - 1) := by
    convert mul_mem hv' (inv_mem hu') using 1
    exact Subtype.ext hofz
  rcases eq_or_ne z [] with h0 | hne
  · obtain ⟨rfl, hi⟩ := List.append_eq_nil_iff.1 (hz ▸ h0 : List.append v (invWord u) = [])
    obtain rfl : u = [] := by_contra fun hne => invWord_ne_nil hne hi
    refine ⟨h.relinkLink hS, h.relinkLink hS', .refl _, .refl _, m, [], ?_, ?_, ?_⟩
    · simp [BraidGroup.ofWord]
    · simpa [BraidGroup.ofWord] using hu'
    · have himg : (h.relinkLink hS).image = n.image := by
        simp only [SeesBraidIn.relinkLink, ProperLink.image, SeesBraidIn.relink_self]
      exact ⟨e, hpos, by rw [himg]; exact h.inter_box, by rw [himg]; exact h.inter_box,
        agreeOutside_of_eq h.isClosed_image_box (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
          fun _ => ⟨rfl, rfl⟩⟩
  set A := Layer.ofWord u with hA
  set B := Layer.ofWord v with hB
  have hAb : bottom A = 1 := by rw [hA, bottom_ofWord, MonoidHom.mem_ker.1 hu, inv_one]
  have hBb : bottom B = 1 := by rw [hB, bottom_ofWord, MonoidHom.mem_ker.1 hv, inv_one]
  have hAs : IsSigned A := isSigned_ofWord u
  have hBs : IsSigned B := isSigned_ofWord v
  have hwid : widen le_rfl z = B ++ inv A := by
    have hid : widen le_rfl z = Layer.ofWord z := by simp [widen]
    rw [hid, hz, hA, hB, ← ofWord_invWord]
    simp [Layer.ofWord]
  have h₁ : IsStrands (Layer.strands ([] ++ widen le_rfl z ++ A)) := by
    rw [hwid]
    exact isStrands_strands _ (by simp [bottom_append, bottom_inv, hAb, hBb])
      ((hBs.append hAs.inv).append hAs)
  have h₀ : IsStrands (Layer.strands ([] ++ List.replicate z.length none ++ A)) :=
    isStrands_strands _ (by simp [bottom_append, bottom_replicate, hAb])
      ((isSigned_replicate _).append hAs)
  refine ⟨h.relinkLink h₀, h.relinkLink h₁, ?_, ?_, m, z, hzp, hzm,
    h.replacesBraid_block hpos le_rfl hzp hne [] A h₁ h₀⟩
  · refine isIsotopic_of_type_eq ?_
    rw [← h.relinkClass_eq hS, ← h.relinkClass_eq h₀, List.nil_append,
      h.relinkClass_replicate_append hAb hAs, hA, strand_eq_strands]
  · refine isIsotopic_of_type_eq ?_
    have hn := h.relinkClass_nested (pre := B) (post := []) hBs hAs.inv
      (fun l hl => by simp at hl) (by simp [hBb, bottom]) 0
    simp only [inv_inv, List.replicate_zero, List.append_nil] at hn
    rw [← h.relinkClass_eq h₁, ← h.relinkClass_eq hS', List.nil_append, hwid, List.append_assoc,
      hn]
    have hb := h.relinkClass_blank hBs isSigned_nil (by simp [hBb, bottom])
      (2 * (inv A).length + 0)
    simp only [List.append_nil] at hb
    rw [hb, hB, strand_eq_strands]

end BraidWord

namespace ProperLink

open BraidWord

/-- The equivalence by lower central series braids is symmetric. -/
theorem IsPkPrimeEquivalent.symm (h : L.IsPkPrimeEquivalent o k L') :
    L'.IsPkPrimeEquivalent o k L := by
  obtain ⟨g, g', h₁, h₂, n, w, hw, hmem, hr⟩ := h
  obtain ⟨f, f', k₁, k₂, hr'⟩ := exists_replacesBraid_invWord (MonoidHom.mem_ker.1 hw) hr
  have hw' : BraidGroup.ofWord (invWord w) ∈ BraidGroup.pureBraidGroup n := by
    rw [braid_invWord]; exact inv_mem hw
  refine ⟨f, f', .trans _ _ _ (.symm _ _ h₂) (.symm _ _ k₂),
    .symm _ _ (.trans _ _ _ h₁ k₁), n, invWord w, hw', ?_, hr'⟩
  convert inv_mem hmem using 1
  exact Subtype.ext (braid_invWord w)

/-- In a connected manifold the equivalence by lower central series braids is transitive. -/
theorem IsPkPrimeEquivalent.trans [ConnectedSpace M] (h : L.IsPkPrimeEquivalent o k L')
    (h' : L'.IsPkPrimeEquivalent o k L'') : L.IsPkPrimeEquivalent o k L'' := by
  obtain ⟨f, f', hf, hf', m₁, u, hu, humem, hru⟩ := h.symm
  obtain ⟨g, g', hg, hg', m₂, v, hv, hvmem, hrv⟩ := h'
  obtain ⟨e₁, he₁, k₁, hk₁⟩ := exists_straight_box (MonoidHom.mem_ker.1 hu) hru
  obtain ⟨e₂, he₂, k₂, hk₂⟩ := exists_straight_box (MonoidHom.mem_ker.1 hv) hrv
  have hSu := isStrands_strand_of_toPerm (MonoidHom.mem_ker.1 hu)
  have hSv := isStrands_strand_of_toPerm (MonoidHom.mem_ker.1 hv)
  obtain ⟨n, e, he, j₁, j₂, hj₁, hj₂⟩ := exists_common_link he₁ k₁ k₂
    (.trans _ _ _ (.symm _ _ hf) hg) hSu (isInner_strand u) hSv (isInner_strand v)
  obtain ⟨d₁, d₂, hd₁, hd₂, hdis, i₁, i₂, hi₁, hi₂⟩ := exists_disjoint_boxes he he₂ j₁ j₂
  obtain ⟨d, hd, hN, hleft, hright⟩ := exists_joined_box hd₁ hd₂ i₁ i₂ hdis
  let r : Fin (m₁ - 1) → Fin (m₂ + m₁ - 1) := fun i => ⟨m₂ + i, by omega⟩
  let l : Fin (m₂ - 1) → Fin (m₂ + m₁ - 1) := fun i => ⟨i, by omega⟩
  set U : BraidWord (m₂ + m₁) := u.map fun x => (r x.1, x.2) with hU
  set W : BraidWord (m₂ + m₁) := v.map fun x => (l x.1, x.2) with hW
  have hUs : strand U = sideBySide (strand []) (strand u) := strand_map_shift r (fun _ => rfl) u
  have hWs : strand W = sideBySide (strand v) (strand []) := strand_map_first l (fun _ => rfl) v
  have hshift : ∀ y ∈ BraidGroup.pureBraidGroup m₁,
      BraidGroup.shift m₂ le_rfl y ∈ BraidGroup.pureBraidGroup (m₂ + m₁) := fun y hy => by
    obtain ⟨y, rfl⟩ := BraidGroup.ofWord_surjective y
    rw [← BraidGroup.ofWord_map_shift le_rfl y r fun _ => rfl]
    exact MonoidHom.mem_ker.2 (toPerm_map_shift r (fun _ => rfl) (MonoidHom.mem_ker.1 hy))
  have eU := BraidGroup.ofWord_map_shift le_rfl u r fun _ => rfl
  have eW := BraidGroup.ofWord_map_inclusion (Nat.le_add_right m₂ m₁) v l fun _ => rfl
  have hUp : BraidGroup.ofWord U ∈ BraidGroup.pureBraidGroup (m₂ + m₁) := eU ▸ hshift _ hu
  have hWp : BraidGroup.ofWord W ∈ BraidGroup.pureBraidGroup (m₂ + m₁) :=
    eW ▸ BraidGroup.inclusion_mem_pure _ hv
  have hSU := isStrands_strand_of_toPerm (MonoidHom.mem_ker.1 hUp)
  have hSW := isStrands_strand_of_toPerm (MonoidHom.mem_ker.1 hWp)
  have hA : (hN.relinkLink hSU).IsIsotopic L := by
    refine .trans _ _ _ ?_ (.trans _ _ _ (.trans _ _ _ (.trans _ _ _
      (hright hSu (isNarrow_strand u) (hUs ▸ hSU)) (hi₁ hSu)) hj₁) (.trans _ _ _ (hk₁ hSu) hf'))
    simp only [hUs]
    exact .refl _
  have hC : (hN.relinkLink hSW).IsIsotopic L'' := by
    refine .trans _ _ _ ?_ (.trans _ _ _ (.trans _ _ _ (.trans _ _ _
      (hleft hSv (isNarrow_strand v) (hWs ▸ hSW)) (hi₂ hSv)) hj₂) (.trans _ _ _ (hk₂ hSv) hg'))
    simp only [hWs]
    exact .refl _
  obtain ⟨q, q', hq, hq', rest⟩ := isPkPrimeEquivalent_relinkLink (k := k) hd hN hUp hWp
    (by convert map_mem_lowerCentralSeries _ hshift humem using 1; exact Subtype.ext eU)
    (by
      convert map_mem_lowerCentralSeries _ (fun y hy => BraidGroup.inclusion_mem_pure
        (Nat.le_add_right m₂ m₁) hy) hvmem using 1
      exact Subtype.ext eW) hSU hSW
  exact ⟨q, q', .trans _ _ _ (.symm _ _ hA) hq, .trans _ _ _ hq' hC, rest⟩

end ProperLink

end Canon
