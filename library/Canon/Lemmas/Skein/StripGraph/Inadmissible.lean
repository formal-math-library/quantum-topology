/-
A banded graph whose colours are inadmissible at a vertex has no state.
-/
import Canon.Lemmas.Skein.StripGraph.StateUnique

/-!
# Inadmissible colours at a vertex

In the disc of a vertex a state consists of arcs between ends of strands of different half-edges.
So the ends pair off: their number, the sum of the colours at the vertex, is even, and no colour
exceeds the sum of the others.  Hence a banded graph coloured otherwise has no skein element.

## Main results

* `Skein.StripGraph.exists_pairing_of_isState`, `Skein.StripGraph.exists_pairing_of_isTangleState`:
  the pairing of the ends at a vertex.
* `Skein.StripGraph.even_sum_of_pairing`, `Skein.StripGraph.even_sum_of_isState`: the colours at a
  vertex have even sum.
* `Skein.StripGraph.two_mul_le_sum_of_pairing`, `Skein.StripGraph.two_mul_le_sum_of_isState`: none
  exceeds the sum of the others.
* `Skein.StripGraph.not_isColouredSkein_of_odd`,
  `Skein.StripGraph.not_isColouredSkein_of_lt`: otherwise there is no skein element.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.StripGraph

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ}
  {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C : Set F}

/-- Arcs in the disc of a vertex between ends of strands of different half-edges pair off these
ends. -/
theorem exists_pairing_of_components {v : Fin nV} (hm : G.vertexPoints colour v ⊆ C ∩ G.disc v)
    (hC : ∀ x ∈ C ∩ G.disc v, ∃ h ∈ G.halfEdges v, ∃ h' ∈ G.halfEdges v, h ≠ h' ∧ ∃ k k',
      connectedComponentIn (C ∩ G.disc v) x ∩ G.vertexPoints colour v =
        {G.endPoint colour h.1 h.2 k, G.endPoint colour h'.1 h'.2 k'}) :
    ∃ f : (Σ h : G.halfEdges v, Fin (colour h.1.1)) → Σ h : G.halfEdges v, Fin (colour h.1.1),
      (∀ i, f (f i) = i) ∧ ∀ i, (f i).1 ≠ i.1 := by
  classical
  let pt : (Σ h : G.halfEdges v, Fin (colour h.1.1)) → F := fun i =>
    G.endPoint colour i.1.1.1 i.1.1.2 i.2
  have hmem : ∀ i, pt i ∈ G.vertexPoints colour v := fun i => ⟨i.1.1, i.1.2, i.2, rfl⟩
  have hinj : Function.Injective pt := fun i j hij => by
    obtain ⟨⟨⟨e, b⟩, hh⟩, k⟩ := i
    obtain ⟨⟨⟨e', b'⟩, hh'⟩, k'⟩ := j
    obtain ⟨h1, h2⟩ := (G.endPoint_eq_iff colour).1 hij
    simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    obtain rfl : k = k' := Fin.ext h2
    rfl
  have hex : ∀ i, ∃ j, j.1 ≠ i.1 ∧
      connectedComponentIn (C ∩ G.disc v) (pt i) ∩ G.vertexPoints colour v = {pt i, pt j} := by
    intro i
    have hi : pt i ∈ C ∩ G.disc v := hm (hmem i)
    obtain ⟨h, hh, h', hh', hne, k, k', hk⟩ := hC _ hi
    have hin : pt i ∈ ({G.endPoint colour h.1 h.2 k, G.endPoint colour h'.1 h'.2 k'} : Set F) :=
      hk ▸ ⟨mem_connectedComponentIn hi, hmem i⟩
    rcases hin with hin | hin
    · obtain rfl : i = ⟨⟨h, hh⟩, k⟩ := hinj hin
      exact ⟨⟨⟨h', hh'⟩, k'⟩, fun he => hne (congrArg Subtype.val he).symm, hk⟩
    · obtain rfl : i = ⟨⟨h', hh'⟩, k'⟩ := hinj hin
      exact ⟨⟨⟨h, hh⟩, k⟩, fun he => hne (congrArg Subtype.val he), hk.trans (pair_comm _ _)⟩
  choose f hf1 hf2 using hex
  refine ⟨f, fun i => ?_, hf1⟩
  have hj : pt (f i) ∈ connectedComponentIn (C ∩ G.disc v) (pt i) :=
    (show pt (f i) ∈ connectedComponentIn (C ∩ G.disc v) (pt i) ∩ G.vertexPoints colour v from
      (hf2 i).symm ▸ Or.inr rfl).1
  have hset : ({pt (f i), pt (f (f i))} : Set F) = {pt i, pt (f i)} := by
    rw [← hf2 (f i), ← hf2 i, connectedComponentIn_eq hj]
  have hi' : pt i ∈ ({pt (f i), pt (f (f i))} : Set F) := hset ▸ Or.inl rfl
  rcases hi' with h | h
  · exact absurd (congrArg Sigma.fst (hinj h)).symm (hf1 i)
  · exact (hinj h).symm

/-- The arcs of a state in the disc of a vertex pair the ends of strands there, two of different
half-edges each. -/
theorem exists_pairing_of_isState (hC : G.IsState colour D C) (v : Fin nV) :
    ∃ f : (Σ h : G.halfEdges v, Fin (colour h.1.1)) → Σ h : G.halfEdges v, Fin (colour h.1.1),
      (∀ i, f (f i) = i) ∧ ∀ i, (f i).1 ≠ i.1 :=
  exists_pairing_of_components (marked_subset_of_isState hC (Sum.inl v)) (hC.2.2.2 v)

/-- The same for a graph with coloured points, at the other vertices. -/
theorem exists_pairing_of_isTangleState (hC : G.IsTangleState colour D C) {v : Fin nV}
    (hv : (G.halfEdges v).card ≠ 1) :
    ∃ f : (Σ h : G.halfEdges v, Fin (colour h.1.1)) → Σ h : G.halfEdges v, Fin (colour h.1.1),
      (∀ i, f (f i) = i) ∧ ∀ i, (f i).1 ≠ i.1 := by
  refine exists_pairing_of_components ?_ (hC.2.2.2 v hv)
  rintro _ ⟨h, hh, k, rfl⟩
  refine ⟨((hC.2.1 h.1 h.2).superset ⟨k, rfl⟩).1, ((G.strip_inter_disc h.1 v).superset ?_).2⟩
  exact ⟨h.2, (Finset.mem_filter.1 hh).2, _, Ioo_subset_Icc_self (cableCentre_mem_Ioo k), rfl⟩

section

variable {v : Fin nV}
  {f : (Σ h : G.halfEdges v, Fin (colour h.1.1)) → Σ h : G.halfEdges v, Fin (colour h.1.1)}
  (hff : ∀ i, f (f i) = i) (hf : ∀ i, (f i).1 ≠ i.1)
include hff hf

/-- If the ends at a vertex pair off, the colours there have even sum. -/
theorem even_sum_of_pairing : Even (∑ h ∈ G.halfEdges v, colour h.1) := by
  classical
  have h0 : ((Fintype.card (Σ h : G.halfEdges v, Fin (colour h.1.1)) : ℕ) : ZMod 2) = 0 := by
    rw [Fintype.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_involution (fun i _ => f i) (fun _ _ => CharTwo.add_self_eq_zero _)
      (fun i _ _ he => hf i (congrArg Sigma.fst he)) (fun _ _ => Finset.mem_univ _)
      fun i _ => hff i
  rw [ZMod.natCast_eq_zero_iff_even, Fintype.card_sigma] at h0
  simp only [Fintype.card_fin] at h0
  rwa [← Finset.sum_coe_sort]

/-- If ends of different half-edges pair off, no colour exceeds the sum of the others. -/
theorem two_mul_le_sum_of_pairing {h : Fin nE × Bool} (hh : h ∈ G.halfEdges v) :
    2 * colour h.1 ≤ ∑ h' ∈ G.halfEdges v, colour h'.1 := by
  classical
  let g : Fin (colour h.1) ⊕ Fin (colour h.1) → Σ h : G.halfEdges v, Fin (colour h.1.1) :=
    Sum.elim (fun k => ⟨⟨h, hh⟩, k⟩) fun k => f ⟨⟨h, hh⟩, k⟩
  have hg : Function.Injective g := by
    rintro (k | k) (k' | k') he <;> simp only [g, Sum.elim_inl, Sum.elim_inr] at he
    · exact congrArg _ (eq_of_heq (Sigma.mk.inj_iff.1 he).2)
    · exact absurd (congrArg Sigma.fst he).symm (hf _)
    · exact absurd (congrArg Sigma.fst he) (hf _)
    · have := Function.Involutive.injective hff he
      exact congrArg _ (eq_of_heq (Sigma.mk.inj_iff.1 this).2)
  have hcard := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin] at hcard
  rw [← Finset.sum_coe_sort (G.halfEdges v) (fun h' => colour h'.1)]
  omega

end

/-- The colours at a vertex of a graph with a state have even sum. -/
theorem even_sum_of_isState (hC : G.IsState colour D C) (v : Fin nV) :
    Even (∑ h ∈ G.halfEdges v, colour h.1) := by
  obtain ⟨f, hff, hf⟩ := exists_pairing_of_isState hC v
  exact even_sum_of_pairing hff hf

/-- No colour at a vertex of a graph with a state exceeds the sum of the others. -/
theorem two_mul_le_sum_of_isState (hC : G.IsState colour D C) {v : Fin nV}
    {h : Fin nE × Bool} (hh : h ∈ G.halfEdges v) :
    2 * colour h.1 ≤ ∑ h' ∈ G.halfEdges v, colour h'.1 := by
  obtain ⟨f, hff, hf⟩ := exists_pairing_of_isState hC v
  exact two_mul_le_sum_of_pairing hff hf hh

variable [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- Colours of odd sum at some vertex give no skein element. -/
theorem not_isColouredSkein_of_odd {v : Fin nV} (hodd : Odd (∑ h ∈ G.halfEdges v, colour h.1))
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) (x : SkeinModule (thickenedOrientation o) ℂ A) :
    ¬ G.IsColouredSkein o A colour x := by
  rintro ⟨L, hL, -⟩
  obtain ⟨C, hC, -⟩ := hL fun e => TemperleyLiebB.Diagram.id (colour e)
  exact Nat.not_even_iff_odd.2 hodd (even_sum_of_isState hC v)

/-- A colour at some vertex larger than the sum of the others gives no skein element. -/
theorem not_isColouredSkein_of_lt {v : Fin nV} {h : Fin nE × Bool} (hh : h ∈ G.halfEdges v)
    (hlt : ∑ h' ∈ G.halfEdges v, colour h'.1 < 2 * colour h.1)
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) (x : SkeinModule (thickenedOrientation o) ℂ A) :
    ¬ G.IsColouredSkein o A colour x := by
  rintro ⟨L, hL, -⟩
  obtain ⟨C, hC, -⟩ := hL fun e => TemperleyLiebB.Diagram.id (colour e)
  exact (two_mul_le_sum_of_isState hC hh).not_gt hlt

end Skein.StripGraph

end
