import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Merge
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Standard

/-!
# Groups of polygons glued in pairs

The classification of surfaces for presentations: polygons whose sides are glued in pairs, no
proper set of them closing up and all corners at one vertex, present a standard surface group.

## Main results

* `Canon.SurfaceWord.exists_mulEquiv_surfaceGroup`: the normal form, with the number of
  generators.
* `Canon.SurfaceWord.exists_mulEquiv_orientableWord`: the orientable case.
-/

universe u

namespace Canon.SurfaceWord

open FreeGroup

variable {α : Type u} [DecidableEq α]

/-- A single polygon with one vertex presents a standard group, orientable when every generator
occurs with both exponents. -/
theorem exists_mulEquiv_of_single_word {L : List (α × Bool)}
    (hc : ∀ a, L.countP (fun l => l.1 = a) = 2) (hv : OneVertex fun _ : Unit => L) :
    (∃ g, 2 * g = Nat.card α ∧
        Nonempty (PresentedGroup {FreeGroup.mk L} ≃* PresentedGroup {orientableWord g})) ∨
      ((¬∀ a s, (a, s) ∈ L) ∧ ∃ k, 1 ≤ k ∧ k = Nat.card α ∧
        Nonempty (PresentedGroup {FreeGroup.mk L} ≃* PresentedGroup {squaresWord k})) := by
  obtain ⟨S, C, hrel, hcount, hboth⟩ := exists_related_standard hc hv
  have hnames : ∀ a, (S ++ C.flatMap fun p => [p.1, p.2]).count a = 1 := fun a => by
    have := hcount a
    rw [List.countP_append, countP_squareWord, countP_commutatorWord] at this
    rw [List.count_append]
    omega
  obtain ⟨e⟩ := hrel.nonempty_mulEquiv
  rcases List.eq_nil_or_concat' S with rfl | ⟨S₀, c, rfl⟩
  · left
    obtain ⟨hcard, ⟨e'⟩⟩ := nonempty_mulEquiv_orientableWord (C := C)
      (List.nodup_iff_count_le_one.2 fun a => by simpa using (hnames a).le)
      (fun a => List.count_pos_iff.1 (by simpa using (hnames a).ge))
    exact ⟨C.length, hcard.symm, ⟨e.trans e'⟩⟩
  · right
    refine ⟨fun h => by simpa using hboth h, ?_⟩
    obtain ⟨S', c', hperm, hrel'⟩ :=
      related_squareWord_commutatorWord S₀ C c fun a => (hcount a).le
    obtain ⟨e₁⟩ := hrel'.nonempty_mulEquiv
    obtain ⟨hcard, ⟨e₂⟩⟩ := nonempty_mulEquiv_squaresWord (S := S' ++ [c'])
      (hperm.nodup_iff.2 (List.nodup_iff_count_le_one.2 fun a => (hnames a).le))
      (fun a => hperm.mem_iff.2 (List.count_pos_iff.1 (hnames a).ge))
    exact ⟨_, by simp, hcard.symm, ⟨(e.trans e₁).trans e₂⟩⟩

/-- Polygons glued in pairs, with no proper set closing up and one vertex, present a product of
`g` commutators, or of `k ≥ 1` squares if some generator is glued without reversal. -/
theorem exists_mulEquiv_surfaceGroup [Finite α] {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → List (α × Bool)) (h2 : ∀ a, letterCount w Finset.univ a = 2)
    (hS : ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ → ∃ a, letterCount w S a = 1)
    (hv : OneVertex w) :
    (∃ g, 2 * g + Fintype.card ι = Nat.card α + 1 ∧
        Nonempty (WordGroup w ≃* PresentedGroup {orientableWord g})) ∨
      ((¬∀ a s, ∃ i, (a, s) ∈ w i) ∧ ∃ k, 1 ≤ k ∧ k + Fintype.card ι = Nat.card α + 1 ∧
        Nonempty (WordGroup w ≃* PresentedGroup {squaresWord k})) := by
  obtain ⟨β, _, _, L, hL, hLv, hboth, hcard, ⟨e⟩⟩ := exists_single_word w h2 hS hv
  rcases exists_mulEquiv_of_single_word hL hLv with ⟨g, hg, ⟨e'⟩⟩ | ⟨hn, k, hk, hkc, ⟨e'⟩⟩
  · exact Or.inl ⟨g, by omega, ⟨e.trans e'⟩⟩
  · exact Or.inr ⟨fun h => hn (hboth h), k, hk, by omega, ⟨e.trans e'⟩⟩

/-- Polygons glued in pairs with reversal present a product of commutators. -/
theorem exists_mulEquiv_orientableWord [Finite α] {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → List (α × Bool)) (h2 : ∀ a, letterCount w Finset.univ a = 2)
    (hS : ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ → ∃ a, letterCount w S a = 1)
    (hv : OneVertex w) (ho : ∀ a s, ∃ i, (a, s) ∈ w i) :
    ∃ g, 2 * g + Fintype.card ι = Nat.card α + 1 ∧
      Nonempty (WordGroup w ≃* PresentedGroup {orientableWord g}) :=
  (exists_mulEquiv_surfaceGroup w h2 hS hv).resolve_right fun h => h.1 ho

end Canon.SurfaceWord
