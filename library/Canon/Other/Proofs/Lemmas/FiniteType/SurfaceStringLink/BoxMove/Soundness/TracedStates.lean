import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.RealisationObstacles
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.Box
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.TracedWords
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.SubBox
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.TubeMove
import Canon.Other.Proofs.Lemmas.Skein.Grading

/-!
# Tangles with a labelled traced braid in a box

A tangle shows a labelled traced braid in a box when, after a change of coordinates supported in
the box, the parts with the labels of the obstacles are the straight slots and the other parts are
what the tangle has there. Surgery on a realised braid in a band of the traced braid makes an
`A_k`-equivalent tangle that shows the traced braid with the braid put in the band.

## Main definitions

* `Canon.SlabTangle.Shows`: a tangle shows a labelled traced braid.

## Main results

* `Canon.SlabTangle.Shows.of_carries`
* `Canon.SlabTangle.IsInserted.exists_shows`, `Canon.SlabTangle.Shows.isIsotopic`
* `Canon.SlabTangle.Shows.exists_isAkEquivalent`
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function
open Canon.BraidGroup (ofWord)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h M N N' : ℕ}

/-- A diffeomorphism supported in a compact set is carried by a positive embedding of the space
to one supported in its image. -/
theorem exists_conjugate_embedding {j : V → V}
    (hj : Skein.IsPositiveEmbedding (standardOrientation 3) j) (Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V) {C : Set V}
    (hC : IsCompact C) (hΦ : ∀ x ∉ C, Φ x = x) :
    ∃ G : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, (∀ x, G (j x) = j (Φ x)) ∧ ∀ y ∉ j '' C, G y = y := by
  obtain ⟨he, hs, -, -⟩ := id hj
  set E := he.toOpenPartialHomeomorph with hE
  have hsymm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ E.symm E.target := fun y hy => by
    set L := (LinearEquiv.ofBijective (fderiv ℝ j (E.symm y)).toLinearMap (by
      rw [← mfderiv_eq_fderiv]
      exact hj.bijective_mfderiv _)).toContinuousLinearEquiv
    have hd : HasFDerivAt E (L : V →L[ℝ] V) (E.symm y) :=
      ((hs.contDiff.differentiable (by simp) _).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    exact (E.contDiffAt_symm hy hd hs.contDiff.contDiffAt).contMDiffAt.contMDiffWithinAt
  obtain ⟨G, hG, hGout⟩ := Chartwise.exists_diffeomorph_supported E hs.contMDiffOn hsymm Φ hC
    (by simp [E]) hΦ
  exact ⟨G, fun x => hG x (by simp [E]), hGout⟩

/-- The part with labels among given ones is made of the parts of the single labels. -/
theorem tracedPart_eq_iUnion {ι : Type*} (p : ℕ) (w : BraidWord N) (f : ℕ → ℕ) (l : ι → ℕ)
    (P : ι → Prop) :
    tracedPart p w f {i | ∃ q, P q ∧ l q = i} = ⋃ (q) (_ : P q), tracedPart p w f {l q} := by
  ext x
  simp only [mem_iUnion, mem_tracedPart, mem_ofPred_eq, mem_singleton_iff, exists_prop]
  constructor
  · rintro (⟨q, ⟨a, ha, e⟩, hx⟩ | ⟨q, ⟨hq, a, ha, e⟩, hx⟩ | ⟨q, ⟨hq, a, ha, e⟩, hx⟩ |
      ⟨q, ⟨hq, a, ha, e⟩, hx⟩)
    · exact ⟨a, ha, Or.inl ⟨q, e.symm, hx⟩⟩
    · exact ⟨a, ha, Or.inr (Or.inl ⟨q, ⟨hq, e.symm⟩, hx⟩)⟩
    · exact ⟨a, ha, Or.inr (Or.inr (Or.inl ⟨q, ⟨hq, e.symm⟩, hx⟩))⟩
    · exact ⟨a, ha, Or.inr (Or.inr (Or.inr ⟨q, ⟨hq, e.symm⟩, hx⟩))⟩
  · rintro ⟨a, ha, ⟨q, e, hx⟩ | ⟨q, ⟨hq, e⟩, hx⟩ | ⟨q, ⟨hq, e⟩, hx⟩ | ⟨q, ⟨hq, e⟩, hx⟩⟩
    · exact Or.inl ⟨q, ⟨a, ha, e.symm⟩, hx⟩
    · exact Or.inr (Or.inl ⟨q, ⟨hq, a, ha, e.symm⟩, hx⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨q, ⟨hq, a, ha, e.symm⟩, hx⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨q, ⟨hq, a, ha, e.symm⟩, hx⟩))

/-- The tangle `δ` is `γ` with the labelled traced braid in the box of `e`, the parts labelled by
the obstacles brought back to the slots. -/
def Shows (e : V → V) (obst : Finset (Fin M)) (γ : SlabTangle n h) (w : BraidWord N) (f : ℕ → ℕ)
    (δ : SlabTangle n h) : Prop :=
  ∃ D : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, (∀ y ∉ slotBox M, D y = y) ∧
    (∀ p ∈ obst, D '' tracedPart M w f {(p : ℕ)} = slot p) ∧
    IsInserted e obst (fun p => D '' tracedPart M w f {(p : ℕ)}) γ δ

variable {e : V → V} {obst : Finset (Fin M)} {γ δ : SlabTangle n h} {v : BraidWord N}
  {w : BraidWord N'} {f g : ℕ → ℕ}

/-- A tangle shows what is carried to what it shows. -/
theorem Shows.of_carries (hs : Shows e obst γ v f δ) (hc : TracedCarries M v f w g) :
    Shows e obst γ w g δ := by
  obtain ⟨D, hD, hobst, hins⟩ := hs
  obtain ⟨Φ, hΦ, hpart⟩ := hc.symm
  have e : ∀ s, (Φ.trans D) '' tracedPart M w g s = D '' tracedPart M v f s := fun s => by
    rw [Diffeomorph.coe_trans, image_comp, hpart]
  exact ⟨Φ.trans D, fun y hy => trans_eq_self hΦ hD hy, fun p hp => (e _).trans (hobst p hp),
    (funext fun p => e {((p : Fin M) : ℕ)}) ▸ hins⟩

/-- A tangle shows the inserted braid on the slots, with the slots as labels. -/
theorem IsInserted.exists_shows {e : V → V} {obst : Finset (Fin M)} {γ δ : SlabTangle n h}
    {g : BraidGroup M} {X : Fin M → Set V} (hI : IsInserted e obst X γ δ)
    (hX : IsInsertion obst g X) :
    ∃ w : BraidWord M, ofWord w = g ∧ Shows e obst γ w id δ := by
  obtain ⟨w, Φ, hw, hΦ, hXs, hXo⟩ := hX
  obtain ⟨Ψ, hΨ, hpart⟩ := exists_tracedPart_straighten (κ := ℕ) w
  have e : ∀ p : Fin M, (Ψ.trans Φ) '' tracedPart M w id {(p : ℕ)} = X p := fun p => by
    rw [Diffeomorph.coe_trans, image_comp, hpart, hXs]
    congr 1
    ext
    simp [Fin.val_inj]
  exact ⟨w, hw, Ψ.trans Φ, fun y hy => trans_eq_self hΨ hΦ hy,
    fun p hp => (e p).trans (hXo p hp), (funext e).symm ▸ hI⟩

/-- A tangle that shows straight slots is isotopic to the first one. -/
theorem Shows.isIsotopic {e : V → V} {obst : Finset (Fin M)} {γ δ : SlabTangle n h}
    {w : BraidWord M} (hw : ofWord w = 1) (hs : Shows e obst γ w id δ) : δ.IsIsotopic γ := by
  obtain ⟨D, hD, hobst, hins⟩ :=
    hs.of_carries (tracedCarries_of_ofWord_eq (w := []) (by simpa using hw) id)
  obtain ⟨Ψ, hΨ, hpart⟩ := exists_tracedPart_straighten (κ := ℕ) ([] : BraidWord M)
  have e : ∀ p : Fin M, D '' tracedPart M ([] : BraidWord M) id {(p : ℕ)} =
      (Ψ.symm.trans D) '' slot p := fun p => by
    rw [Diffeomorph.coe_trans, image_comp, show slot p = Ψ '' tracedPart M [] id {(p : ℕ)} by
      rw [hpart]; ext; simp [slot, Fin.val_inj]]
    simp [image_image]
  refine IsInserted.isIsotopic_of_one ⟨[], Ψ.symm.trans D, by simp,
    fun y hy => trans_eq_self (fun z hz => symm_eq_self hΨ hz) hD hy, fun p => rfl,
    fun p hp => ?_⟩ ((funext e) ▸ hins)
  exact (e p).symm.trans (hobst p hp)

end Canon.SlabTangle

namespace Canon.SlabTangle

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)} {n h M N : ℕ}
  {x : Fin n → S}

/-- A realised braid put in a band with a strand off the obstacles gives an `A_k`-equivalent
tangle that shows the new traced braid. -/
theorem Shows.exists_isAkEquivalent {F : SlabMap o x h} {e : V → V} {obst : Finset (Fin M)}
    {γ δ : SlabTangle n h} {v w : BraidWord N} {f : ℕ → ℕ} {L : SurfaceStringLink I x}
    (hs : Shows e obst γ v f δ) (hL : F.IsImage δ L)
    {k k' K : ℕ} {b : BraidWord k} (hb : BraidGroup.toPerm (BraidGroup.ofWord b) = 1)
    (hreal : IsRealised k' b) (hK : 1 ≤ K) (hKk : K ≤ k' + 1)
    {j : V → V} (hj : Skein.IsPositiveEmbedding (standardOrientation 3) j)
    (hjm : MapsTo j (slotBox k) (slotBox M)) {l : Fin k → ℕ} (hl : ∀ q, l q < M)
    (hfree : ∃ q, ∃ p ∉ obst, ((p : Fin M) : ℕ) = l q)
    (hinter : ∀ s, tracedPart M v f s ∩ j '' slotBox k = j '' ⋃ (q : Fin k) (_ : l q ∈ s), slot q)
    {Ψ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V} (hΨ : ∀ y ∉ slotBox M, Ψ y = y)
    (hw : ∀ s, Ψ '' tracedPart M w f s = (tracedPart M v f s \ j '' slotBox k) ∪
      j '' ⋃ (q : Fin k) (_ : l q ∈ s), BraidWord.strand b q '' Icc (-1) 2) :
    ∃ (δ' : SlabTangle n h) (L' : SurfaceStringLink I x), Shows e obst γ w f δ' ∧
      F.IsImage δ' L' ∧ L.toProperLink.IsAkEquivalent o K L'.toProperLink := by
  classical
  obtain ⟨D, hD, hobst, hins⟩ := hs
  set obst' : Finset (Fin k) :=
    Finset.univ.filter fun q => ∃ p ∈ obst, ((p : Fin M) : ℕ) = l q with hobst'
  obtain ⟨q₀, p₀, hp₀, hpq⟩ := hfree
  have hne : obst' ≠ Finset.univ := fun e₀ => by
    obtain ⟨p, hp, hpl⟩ := (Finset.mem_filter.1 (e₀ ▸ Finset.mem_univ q₀ : q₀ ∈ obst')).2
    exact hp₀ (Fin.ext (hpl.trans hpq.symm) ▸ hp)
  obtain ⟨Xb, G, ψ, hXb, hadm, hreg, hfor, hdeg, hψ, -, hψX⟩ := hreal.exists_insertion hne
  have hoff : ∀ q, q ∉ obst' ↔ l q ∈ {i | ∃ p : Fin M, p ∉ obst ∧ (p : ℕ) = i} := fun q => by
    simp only [hobst', Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
    refine ⟨fun hno => ⟨⟨l q, hl q⟩, fun hp => hno ⟨_, hp, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨p, hp, hpl⟩ ⟨p', hp', hpl'⟩
    exact hp (Fin.ext (hpl.trans hpl'.symm) ▸ hp')
  have hon : ∀ q, q ∈ obst' ↔ l q ∈ {i | ∃ p : Fin M, p ∈ obst ∧ (p : ℕ) = i} := fun q => by
    simp [hobst']
  set E : Set ℕ := {i | ∃ p : Fin M, p ∉ obst ∧ (p : ℕ) = i} with hE
  set O : Set ℕ := {i | ∃ p : Fin M, p ∈ obst ∧ (p : ℕ) = i} with hO
  have hpartO : (⋃ p ∈ obst, slot p) = D '' tracedPart M v f O := by
    rw [hO, tracedPart_eq_iUnion, image_iUnion₂]
    exact iUnion₂_congr fun p hp => (hobst p hp).symm
  have hunion : ∀ (u : BraidWord N) (Θ : V → V),
      (⋃ p ∉ obst, Θ '' tracedPart M u f {((p : Fin M) : ℕ)}) = Θ '' tracedPart M u f E := by
    intro u Θ
    rw [hE, tracedPart_eq_iUnion, image_iUnion₂]
  have hDinj : Injective D := D.injective
  set j' : V → V := D ∘ j with hj'
  have hj'm : MapsTo j' (slotBox k) (slotBox M) := fun y hy => mapsTo_support hD (hjm hy)
  have hj'im : ∀ A : Set V, j' '' A = D '' (j '' A) := fun A => image_comp _ _ _
  have hpos : Skein.IsPositiveEmbedding (standardOrientation 3) (e ∘ j') := by
    rw [hj', ← comp_assoc]
    have hp := isPositiveEmbedding_comp_support hins.1 hD
    exact hj.comp hp.2.1 hp.1.injective hp.isOrientationPreserving
  have hcross : Crosses (e ∘ j') obst' δ := by
    refine hins.crosses_sub hpos hj'm ?_ ?_
    · rw [hpartO, hj'im, ← image_inter hDinj, hinter, hj'im]
      simp only [hon]
    · rw [hunion, hj'im, ← image_inter hDinj, hinter, hj'im]
      simp only [hoff]
  obtain ⟨δ', hδ'⟩ := hcross.exists_inserted hXb hb
  obtain ⟨L', hL'⟩ := F.exists_isImage δ'
  obtain ⟨u, Φ, hu, hΦ, hXbs, hXbo⟩ := id hXb
  obtain ⟨D₀, hD₀, hD₀s⟩ := carries_of_ofWord_eq hu.symm
  have hΘ : ∀ y ∉ slotBox k, D₀.trans Φ y = y := fun y hy =>
    trans_eq_self (fun z hz => hD₀ z fun hb => hz (box_subset_slotBox hb)) hΦ hy
  obtain ⟨R, hR, hRout⟩ := exists_conjugate_embedding hj _ (isCompact_slotBox k) hΘ
  set D' := Ψ.trans (R.trans D) with hD'
  have hRfix : ∀ y ∈ (j '' slotBox k)ᶜ, R y = y := hRout
  have hRb : ∀ q : Fin k, R '' (j '' (BraidWord.strand b q '' Icc (-1) 2)) = j '' Xb q := by
    intro q
    simp only [hXbs q, image_image]
    refine image_congr fun z _ => ?_
    simp [hR, hD₀s]
  have hchange : ∀ s, D' '' tracedPart M w f s =
      (D '' tracedPart M v f s \ j' '' slotBox k) ∪ j' '' ⋃ (q : Fin k) (_ : l q ∈ s), Xb q := by
    intro s
    rw [hD', Diffeomorph.coe_trans, image_comp, hw, Diffeomorph.coe_trans, image_comp, image_union,
      image_union, image_congr fun y hy => hRfix y hy.2, image_id', image_sdiff hDinj, hj'im,
      hj'im]
    simp only [image_iUnion₂, hRb]
  refine ⟨δ', L', ⟨D', fun y hy => trans_eq_self hΨ (fun z hz => trans_eq_self
    (fun t ht => hRout t fun hm => ht (hjm.image_subset hm)) hD hz) hy, fun p hp => ?_, ?_⟩,
    hL', SlabMap.isAkEquivalent_of_isInserted hL hL' hδ' hadm hreg hfor hψ (fun q _ => hψX q)
      hK ?_⟩
  · have hslots : (⋃ (q : Fin k) (_ : l q ∈ ({((p : Fin M) : ℕ)} : Set ℕ)), Xb q) =
        ⋃ (q : Fin k) (_ : l q ∈ ({((p : Fin M) : ℕ)} : Set ℕ)), slot q :=
      iUnion₂_congr fun q hq => hXbo q ((hon q).2 ⟨p, hp, (mem_singleton_iff.1 hq).symm⟩)
    rw [hchange, hslots, hj'im, hj'im, ← hinter, image_inter hDinj, ← hobst p hp,
      sdiff_union_inter]
  · refine hins.trans_sub hδ' hj'm ?_
    rw [hunion, hunion, hchange]
    simp only [hoff]
  · have : obst'.card < k := by simpa using Finset.card_lt_univ_of_notMem (x := q₀) (fun hm => by
      obtain ⟨p, hp, hpl⟩ := (Finset.mem_filter.1 hm).2
      exact hp₀ (Fin.ext (hpl.trans hpq.symm) ▸ hp))
    omega

end Canon.SlabTangle
