import Canon.Lemmas.FurtherTheory.CutPieces.Annuli
import Canon.Lemmas.FurtherTheory.CutPieces.Minimal
import Canon.Lemmas.Surface.EulerType
import Canon.Lemmas.Surface.Puncture
import Canon.Teichmuller.TwistCoordinate

/-!
# The number of curves of a pants system

Finitely many curves that cut a surface of genus `g` with `n` punctures into pairs of pants are
`3 g - 3 + n` in number: the closed surface is cut along the same curves, and the ends of the pieces
are the two sides of the curves and the punctures.

## Main results

* `Teichmuller.IsPantsSystem.card_add_three`
-/

open Set Function Topology Surface FurtherTheory.CutPieces

noncomputable section

namespace Teichmuller

variable {S κ : Type*} [TopologicalSpace S] {c : κ → C(Circle, S)}

/-- **The number of curves of a pants system**: the curves that cut a surface of genus `g` with `n`
punctures into pairs of pants are `3 g - 3 + n` in number. -/
theorem IsPantsSystem.card_add_three (hc : IsPantsSystem c) {g n : ℕ} (hS : IsOfType S g 0 n) :
    Nat.card κ + 3 = 3 * g + n := by
  classical
  have : Finite κ := hc.2.2.2.2
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := hS
  -- the surface in the closed surface
  let j : S → standard g := fun x => (e x).1
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hjP : range j = (P : Set (standard g))ᶜ := by
    have h1 : range j = ((⋃ i, D i '' Metric.ball 0 1) ∪ (P : Set (standard g)))ᶜ := by
      rw [show j = Subtype.val ∘ e from rfl, range_comp, e.surjective.range_eq, image_univ,
        Subtype.range_val]
    rw [h1, iUnion_of_empty, empty_union]
  have hs : IsOfType (standard g) g 0 0 := isOfType_of_homeomorph_standard (.refl _)
  -- the pieces of the closed surface
  obtain ⟨b, hb, hbd, hbc⟩ := exists_annuli hs (c := fun i => j '' range (c i))
    (fun i => ⟨j ∘ c i, hj.comp (hc.1 i), range_comp _ _⟩) fun i i' hii' =>
      (disjoint_image_iff hj.injective).2 (hc.2.1 hii')
  obtain ⟨J, hJ, K, h, m, hKo, hKd, hKu, hKt, hm, hh⟩ := exists_pieces hs hb hbd
  simp only [hbc] at hKu
  have hU : ⋃ a, j ⁻¹' K a = (⋃ i, range (c i))ᶜ := by
    rw [← preimage_iUnion, hKu, preimage_compl, preimage_iUnion]
    exact congrArg _ (iUnion_congr fun i => preimage_image_eq _ hj.injective)
  -- the ends of a piece
  have key : ∀ a, h a = 0 ∧ m a + (P.filter (· ∈ K a)).card = 3 := fun a => by
    have hV := (hKt a).compl_finset (P.subtype (· ∈ K a))
    rw [Finset.card_subtype] at hV
    have hf : IsEmbedding fun x : ↥(j ⁻¹' K a) => (⟨j x, x.2⟩ : K a) :=
      (hj.comp .subtypeVal).codRestrict _ _
    have hr : (range fun x : ↥(j ⁻¹' K a) => (⟨j x, x.2⟩ : K a)) =
        {x | x ∉ P.subtype (· ∈ K a)} := by
      ext x
      rw [mem_ofPred_eq, Finset.mem_subtype]
      refine ⟨?_, fun hx => ?_⟩
      · rintro ⟨y, rfl⟩
        exact hjP.le (mem_range_self y.1)
      · obtain ⟨y, hy⟩ := hjP.ge hx
        exact ⟨⟨y, show j y ∈ K a from hy ▸ x.2⟩, Subtype.ext hy⟩
    have hT : IsOfType ↥(j ⁻¹' K a) (h a) 0 (m a + (P.filter (· ∈ K a)).card) :=
      hV.of_homeomorph (hf.toHomeomorph.trans (.setCongr hr)).symm
    have := hT.connectedSpace
    obtain ⟨y, hy⟩ : Nonempty ↥(j ⁻¹' K a) := inferInstance
    have hyU : y ∈ (⋃ i, range (c i))ᶜ := hU.le (mem_iUnion.2 ⟨a, hy⟩)
    have h1 := hc.2.2.1 y hyU
    rw [← hU, connectedComponentIn_iUnion (fun a => (hKo a).preimage hj.continuous)
      (fun a a' haa' => (hKd haa').preimage j)
      (isPreconnected_iff_preconnectedSpace.2 inferInstance) hy] at h1
    have h2 := hT.genus_unique h1
    have h3 := hT.eulerCharacteristic_eq_of_punctured.symm.trans
      h1.eulerCharacteristic_eq_of_punctured
    omega
  have hsum : ∑ a, (P.filter (· ∈ K a)).card = n := by
    have hd : (↑(Finset.univ : Finset J) : Set J).PairwiseDisjoint fun a => P.filter (· ∈ K a) :=
      fun a _ a' _ haa' => Finset.disjoint_left.2 fun x hx hx' =>
        disjoint_left.1 (hKd haa') (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx').2
    refine (Finset.card_biUnion hd).symm.trans (Eq.trans (congrArg _ (Finset.ext fun x => ?_)) hP)
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ?_⟩
    have hx' : x ∉ ⋃ i, j '' range (c i) := fun h => by
      obtain ⟨i, y, -, hy⟩ := mem_iUnion.1 h
      exact hjP.le ⟨y, hy⟩ hx
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hKu.ge hx')
    exact ⟨a, hx, ha⟩
  have h1 : 2 * Nat.card κ + n = Fintype.card J * 3 := by
    rw [← hm, ← hsum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun a _ => (key a).2,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have h2 : (Fintype.card J : ℤ) = 1 - g + Nat.card κ := by
    rw [← hh, Finset.sum_congr rfl fun a _ => by rw [(key a).1, Nat.cast_zero, sub_zero]]
    simp
  omega

end Teichmuller
