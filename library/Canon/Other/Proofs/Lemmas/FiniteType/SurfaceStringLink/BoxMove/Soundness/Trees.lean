import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.OpenBraid
import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.RootLoops
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.RealisationBrunnian
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.Lift
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.TracedBoxes
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.TracedEquiv

/-!
# Box moves of trees are `A_k`-moves

Inserting the braid of a tree with `N` nodes changes images by `A_k`-moves once `k ≤ N + 1`: the
braid is joined to the trivial one by equivalences of labelled traced braids and by boxes of
the Brunnian braid with a strand off the obstacles. So tangles congruent modulo box moves of
weight at least `2 k` have `A_k`-equivalent images.

## Main results

* `Canon.SlabMap.isAkEquivalent_of_treeWord`
* `Canon.SlabMap.isAkEquivalent_of_isCongruent_two_mul`
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function

namespace Canon

open BraidGroup (ofWord toPerm inclusion)
open BraidWord (brunnianWord invWord)
open TracedBraid (Labelled LabelEquiv IsConsistent strandPerm BoxStep)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

namespace SlabMap

open SlabTangle

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)} {n h N : ℕ}
  {x : Fin n → S}

/-- Along a chain of equivalences and boxes, the tangles that show either end have images
`A_k`-equivalent to those of tangles that show the other. -/
theorem showsUpTo_of_eqvGen {F : SlabMap o x h} {e : V → V} {obst : Finset (Fin (N + 2))}
    {γ : SlabTangle n h} {k : ℕ} (hk : 1 ≤ k) (hN : k ≤ N + 1) {z z' : Labelled ℕ}
    (hzz : Relation.EqvGen (fun z z' => LabelEquiv (N + 2) z z' ∨
      BoxStep N {i | ∃ p ∉ obst, ((p : Fin (N + 2)) : ℕ) = i} z z') z z') :
    (IsSlotLabelled (N + 2) z ↔ IsSlotLabelled (N + 2) z') ∧ (IsSlotLabelled (N + 2) z →
      ShowsUpTo F e obst γ k z z' ∧ ShowsUpTo F e obst γ k z' z) := by
  induction hzz with
  | refl z => exact ⟨Iff.rfl, fun _ => ⟨fun δ L hs hL => ⟨δ, L, hs, hL, .refl _⟩,
      fun δ L hs hL => ⟨δ, L, hs, hL, .refl _⟩⟩⟩
  | symm z z' _ ih => exact ⟨ih.1.symm, fun hz => ((ih.2 (ih.1.2 hz))).symm⟩
  | trans z z' z'' _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hz => ⟨fun δ L hs hL => ?_, fun δ L hs hL => ?_⟩⟩
    · obtain ⟨δ₁, L₁, hs₁, hL₁, e₁⟩ := (ih.2 hz).1 δ L hs hL
      obtain ⟨δ₂, L₂, hs₂, hL₂, e₂⟩ := (ih'.2 (ih.1.1 hz)).1 δ₁ L₁ hs₁ hL₁
      exact ⟨δ₂, L₂, hs₂, hL₂, .trans _ _ _ e₁ e₂⟩
    · obtain ⟨δ₁, L₁, hs₁, hL₁, e₁⟩ := (ih'.2 (ih.1.1 hz)).2 δ L hs hL
      obtain ⟨δ₂, L₂, hs₂, hL₂, e₂⟩ := (ih.2 hz).2 δ₁ L₁ hs₁ hL₁
      exact ⟨δ₂, L₂, hs₂, hL₂, .trans _ _ _ e₁ e₂⟩
  | rel z z' hzz =>
    rcases hzz with hl | ⟨m, hm, c, β, f, hfree, rfl, rfl⟩
    · refine ⟨isSlotLabelled_iff_of_labelEquiv hl, fun hz => ?_⟩
      exact ⟨fun δ L ⟨v, hv, hs⟩ hL => by
          obtain ⟨w, hw⟩ := BraidGroup.ofWord_surjective z'.1.2
          exact ⟨δ, L, ⟨w, hw, hs.of_carries (tracedCarries_of_labelEquiv hl hz.1 hz.2.1 hv hw)⟩,
            hL, .refl _⟩,
        fun δ L ⟨v, hv, hs⟩ hL => by
          obtain ⟨w, hw⟩ := BraidGroup.ofWord_surjective z.1.2
          exact ⟨δ, L,
            ⟨w, hw, hs.of_carries (tracedCarries_of_labelEquiv hl hz.1 hz.2.1 hw hv).symm⟩,
            hL, .refl _⟩⟩
    have hB := BraidWord.toPerm_brunnianWord N
    have hB' : toPerm (ofWord (invWord (brunnianWord N))) = 1 := by
      rw [BraidWord.braid_invWord, map_inv, hB, inv_one]
    have hperm : strandPerm m (c * inclusion hm (ofWord (brunnianWord N)) * c⁻¹) = 1 := by
      rw [strandPerm, MonoidHom.comp_apply, map_mul toPerm, map_mul toPerm,
        BraidGroup.toPerm_inclusion _ _ hB,
        map_inv, mul_one, mul_inv_cancel, map_one]
    have hcons : IsConsistent (N + 2)
        ((⟨m, c * inclusion hm (ofWord (brunnianWord N)) * c⁻¹ * β⟩ : Σ k, BraidGroup k), f) ↔
        IsConsistent (N + 2) ((⟨m, β⟩ : Σ k, BraidGroup k), f) := by
      simp only [IsConsistent, map_mul (strandPerm m) _ β, hperm, one_mul]
    refine ⟨and_congr Iff.rfl (and_congr hcons Iff.rfl), fun hz => ⟨?_,
      showsUpTo_mul hk hN hB (isRealised_brunnianWord N) hm c β hz.2.2 hfree⟩⟩
    have := showsUpTo_mul (F := F) (e := e) (γ := γ) hk hN hB' (isRealised_invWord_brunnianWord N)
      hm c (c * inclusion hm (ofWord (brunnianWord N)) * c⁻¹ * β) hz.2.2 hfree
    rwa [show c * inclusion hm (ofWord (invWord (brunnianWord N))) * c⁻¹ *
        (c * inclusion hm (ofWord (brunnianWord N)) * c⁻¹ * β) = β by
      rw [BraidWord.braid_invWord, map_inv]; group] at this

/-- A box move of a tree with `N` nodes changes images by `A_k`-moves once `k ≤ N + 1`. -/
theorem isAkEquivalent_of_treeWord {F : SlabMap o x h} {γ γ' : SlabTangle n h}
    {L L' : SurfaceStringLink I x} (hL : F.IsImage γ L) (hL' : F.IsImage γ' L')
    {t : BraidWord (N + 2)} (ht : BraidWord.IsTreeWord N t)
    {obst : Finset (Fin (N + 2))} (hobst : obst ≠ Finset.univ) {X : Fin (N + 2) → Set V}
    {e : V → V} (hX : IsInsertion obst (ofWord t) X) (hI : IsInserted e obst X γ γ')
    {k : ℕ} (hk : 1 ≤ k) (hN : k ≤ N + 1) :
    L.toProperLink.IsAkEquivalent o k L'.toProperLink := by
  obtain ⟨p, hp⟩ : ∃ p, p ∉ obst := by
    by_contra! hall
    exact hobst (Finset.eq_univ_of_forall hall)
  set u := BraidGroup.toLast (N + 1) (p : ℕ)
  have hu := BraidGroup.conj_treeWord_mem_loopTerm ht u
  have hlast : id (strandPerm (N + 2) u⁻¹ (N + 1)) ∈
      {i | ∃ p' ∉ obst, ((p' : Fin (N + 2)) : ℕ) = i} := by
    refine ⟨p, hp, ?_⟩
    rw [TracedBraid.strandPerm_apply _ (show N + 1 < N + 2 by omega), map_inv,
      Equiv.Perm.inv_def]
    exact congrArg Fin.val
      ((Equiv.symm_apply_eq _).2 (BraidGroup.toPerm_toLast (N + 1) p).symm).symm
  obtain ⟨w, hw, hs⟩ := hI.exists_shows hX
  have key := (showsUpTo_of_eqvGen (F := F) (e := e) (γ := γ) hk hN
    (TracedBraid.eqvGen_of_conj_mem_loopTerm hu hlast)).2
    ⟨le_rfl, fun q hq hq' => absurd hq (not_le.2 hq'), fun q hq => hq⟩
  obtain ⟨δ, M, ⟨v, hv, hsδ⟩, hM, e₁⟩ := key.1 γ' L' ⟨w, hw, hs⟩ hL'
  exact .trans _ _ _ (.rel _ _ (Or.inr (F.isIsotopic_of_isImage
    (.symm _ _ (hsδ.isIsotopic hv)) hL hM))) (.symm _ _ e₁)

/-- Tangles congruent modulo box moves of weight at least `2 * k` have `A_k`-equivalent
images. -/
theorem isAkEquivalent_of_isCongruent_two_mul (F : SlabMap o x h) {k w : ℕ} (hk : 1 ≤ k)
    (hw : 2 * k ≤ w) {γ γ' : SlabTangle n h} (hc : IsCongruent w γ γ')
    {L L' : SurfaceStringLink I x} (hL : F.IsImage γ L) (hL' : F.IsImage γ' L') :
    L.toProperLink.IsAkEquivalent o k L'.toProperLink :=
  isAkEquivalent_of_isCongruent F (fun _ _ _ _ _ _ _ _ _ ht hobst hwt hX hI hL hL' =>
    isAkEquivalent_of_treeWord hL hL' ht hobst hX hI hk (by omega)) hc hL hL'

end SlabMap

end Canon
