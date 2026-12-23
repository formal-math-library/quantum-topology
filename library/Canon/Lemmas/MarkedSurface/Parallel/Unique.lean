/-
The lamination behind a diagram of parallel copies is determined up to isotopy.
-/
import Canon.MarkedSurface.Lamination
import Canon.MarkedSurface.LaminationIsotopy
import Canon.Lemmas.MarkedSurface.Parallel.Basic
import Canon.Lemmas.MarkedSurface.OpenArcCover
import Canon.Lemmas.MarkedSurface.Isotopy

/-!
# Isotopic diagrams of parallel copies come from isotopic laminations

The diagram of parallel copies of an integer lamination `μ` is the union of `μ C` copies of each
curve `C` of `μ`.  This file recovers the lamination from the diagram: an ambient isotopy
between the diagrams of copies of two integer laminations gives an isotopy of the laminations.

The copies without their marked points are the finitely many connected pieces of the diagram
without its marked points, each copy is the closure of its piece, and a homeomorphism that fixes
the marked points matches the pieces of the two diagrams.  Matched copies belong to ambient
isotopic curves, and different curves of a lamination are not ambient isotopic, so the matching
is a bijection of the curves that keeps the weights.  The isotopy of the laminations slides each
curve of `μ` onto its first copy, follows the given isotopy, and slides back along `ν`.

## Main results

* `MarkedSurface.exists_subset_of_isPreconnected_of_inter_subset`: a connected set off `M` that
  is covered by finitely many closed sets meeting one another only in `M` lies in one of them.
* `MarkedSurface.exists_image_eq_of_image_iUnion_eq`: a homeomorphism that fixes `M` and maps a
  finite union of pieces onto another one maps each piece onto a piece.
* `MarkedSurface.IsCopies.exists_image_eq`: the same for the counted copies of two integer
  laminations.
* `MarkedSurface.IsCopies.laminationIsotopic`: ambient isotopic diagrams of copies of two integer
  laminations come from isotopic laminations.
-/

open Set

namespace MarkedSurface

section Pieces

variable {X : Type*} [TopologicalSpace X] {M : Set X}

/-- A nonempty preconnected set that misses `M` and is covered by finitely many closed sets, any
two of which meet only in `M`, lies in one of them. -/
theorem exists_subset_of_isPreconnected_of_inter_subset {ι : Type*} [Finite ι] {s : Set X}
    {B : ι → Set X}
    (hs : IsPreconnected s) (hne : s.Nonempty) (hsM : Disjoint s M) (hB : ∀ b, IsClosed (B b))
    (hd : ∀ b b', b ≠ b' → B b ∩ B b' ⊆ M) (hsub : s ⊆ ⋃ b, B b) : ∃ b, s ⊆ B b := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨b, hb⟩ := mem_iUnion.1 (hsub hx)
  refine ⟨b, ?_⟩
  have hv : IsClosed (⋃ b' ∈ {b' | b' ≠ b}, B b') :=
    (Set.toFinite _).isClosed_biUnion fun b' _ => hB b'
  have huv : B b ∩ ⋃ b' ∈ {b' | b' ≠ b}, B b' ⊆ M := by
    rintro y ⟨hy, hy'⟩
    obtain ⟨b', hb', hyb'⟩ := mem_iUnion₂.1 hy'
    exact hd b b' (Ne.symm hb') ⟨hy, hyb'⟩
  have hcov : s ⊆ B b ∪ ⋃ b' ∈ {b' | b' ≠ b}, B b' := by
    intro y hy
    obtain ⟨b', hb'⟩ := mem_iUnion.1 (hsub hy)
    by_cases hbb : b' = b
    · exact Or.inl (hbb ▸ hb')
    · exact Or.inr (mem_iUnion₂.2 ⟨b', hbb, hb'⟩)
  have hint : s ∩ (B b ∩ ⋃ b' ∈ {b' | b' ≠ b}, B b') = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy => Set.disjoint_left.1 hsM hy.1 (huv hy.2)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hs _ _ (hB b) hv hcov hint with h | h
  · exact h
  · exact absurd (huv ⟨hb, h hx⟩) (Set.disjoint_left.1 hsM hx)

/-- A homeomorphism that fixes the points of `M` maps the part of a set off `M` onto the part of
its image off `M`. -/
theorem image_diff_of_forall_eq (f : X ≃ₜ X) (hf : ∀ x ∈ M, f x = x) (K : Set X) :
    f '' (K \ M) = f '' K \ M := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxM⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, fun hy => hxM ?_⟩
    have hfx : f x = x := f.injective (hf (f x) hy)
    exact hfx ▸ hy
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, fun hxM => hy (by rw [hf x hxM]; exact hxM)⟩, rfl⟩

/-- The inverse of a homeomorphism that fixes the points of `M` fixes them. -/
theorem symm_apply_eq_of_forall_eq (f : X ≃ₜ X) (hf : ∀ x ∈ M, f x = x) {x : X} (hx : x ∈ M) :
    f.symm x = x := by
  rw [Homeomorph.symm_apply_eq, hf x hx]

/-- The image of a connected piece off `M` under a homeomorphism that fixes `M` lies in one of
finitely many closed sets that cover the image and meet one another only in `M`. -/
private theorem exists_image_diff_subset {ι κ : Type*} [Finite κ] {A : ι → Set X}
    {B : κ → Set X} (f : X ≃ₜ X) (hf : ∀ x ∈ M, f x = x) (hAc : ∀ a, IsConnected (A a \ M))
    (hB : ∀ b, IsClosed (B b)) (hBd : ∀ b b', b ≠ b' → B b ∩ B b' ⊆ M)
    (h : f '' (⋃ a, A a) ⊆ ⋃ b, B b) (a : ι) : ∃ b, f '' (A a \ M) ⊆ B b := by
  refine exists_subset_of_isPreconnected_of_inter_subset
    ((hAc a).isPreconnected.image f f.continuous.continuousOn) ((hAc a).nonempty.image f) ?_
    hB hBd ?_
  · rw [image_diff_of_forall_eq f hf]
    exact disjoint_sdiff_left
  · exact (image_mono (sdiff_subset.trans (subset_iUnion A a))).trans h

/-- Let `A a` and `B b` be two finite families of closed sets, any two sets of one family meeting
only in `M`, each set being the closure of its part off `M`, which is connected.  A
homeomorphism that fixes the points of `M` and maps the union of the `A a` onto the union of the
`B b` maps each `A a` onto some `B b`. -/
theorem exists_image_eq_of_image_iUnion_eq {ι κ : Type*} [Finite ι] [Finite κ]
    {A : ι → Set X} {B : κ → Set X} (f : X ≃ₜ X) (hf : ∀ x ∈ M, f x = x)
    (hA : ∀ a, IsClosed (A a)) (hAc : ∀ a, IsConnected (A a \ M))
    (hAcl : ∀ a, A a ⊆ closure (A a \ M)) (hAd : ∀ a a', a ≠ a' → A a ∩ A a' ⊆ M)
    (hB : ∀ b, IsClosed (B b)) (hBc : ∀ b, IsConnected (B b \ M))
    (hBcl : ∀ b, B b ⊆ closure (B b \ M)) (hBd : ∀ b b', b ≠ b' → B b ∩ B b' ⊆ M)
    (h : f '' (⋃ a, A a) = ⋃ b, B b) (a : ι) : ∃ b, f '' A a = B b := by
  have hf' : ∀ x ∈ M, f.symm x = x := fun x hx => symm_apply_eq_of_forall_eq f hf hx
  have h' : f.symm '' (⋃ b, B b) ⊆ ⋃ a, A a := by
    rw [← h, f.image_symm, f.injective.preimage_image]
  obtain ⟨b, hb⟩ := exists_image_diff_subset f hf hAc hB hBd h.subset a
  obtain ⟨a', ha'⟩ := exists_image_diff_subset f.symm hf' hBc hA hAd h' b
  have hsub : A a \ M ⊆ A a' := by
    intro x hx
    have h1 : f x ∈ f '' (A a \ M) := ⟨x, hx, rfl⟩
    rw [image_diff_of_forall_eq f hf] at h1
    simpa using ha' ⟨f x, ⟨hb ⟨x, hx, rfl⟩, h1.2⟩, rfl⟩
  have haa : a' = a := by
    by_contra hne
    obtain ⟨x, hx⟩ := (hAc a).nonempty
    exact hx.2 (hAd a a' (Ne.symm hne) ⟨hx.1, hsub hx⟩)
  subst haa
  refine ⟨b, Subset.antisymm ?_ ?_⟩
  · calc f '' A a' ⊆ f '' closure (A a' \ M) := image_mono (hAcl a')
      _ = closure (f '' (A a' \ M)) := f.image_closure _
      _ ⊆ closure (B b) := closure_mono hb
      _ = B b := (hB b).closure_eq
  · have h2 : B b \ M ⊆ f '' A a' := fun y hy =>
      ⟨f.symm y, ha' ⟨y, hy, rfl⟩, f.apply_symm_apply y⟩
    exact (hBcl b).trans (closure_minimal h2 (f.isClosedMap _ (hA a')))

/-- If each of the first `m` terms of a sequence `a`, which are different, is one of the first
`n` terms of a sequence `b`, then `m ≤ n`. -/
private theorem le_of_forall_exists_eq {α : Type*} {m n : ℕ} {a b : ℕ → α}
    (ha : ∀ i < m, ∀ i' < m, a i = a i' → i = i') (h : ∀ i < m, ∃ i' < n, a i = b i') :
    m ≤ n := by
  choose! f hf using h
  have hcard := Finset.card_le_card_of_injOn (s := Finset.range m) (t := Finset.range n) f
    (fun i hi => Finset.mem_coe.2 (Finset.mem_range.2 (hf i (Finset.mem_range.1 hi)).1)) ?_
  · simpa using hcard
  · intro i hi i' hi' hii'
    have hi := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi')
    exact ha i hi i' hi' (by rw [(hf i hi).2, (hf i' hi').2, hii'])

end Pieces

section Copies

variable {S : Type*} {μ ν : Set S →₀ ℕ} {P P' : Set S → ℕ → Set S}

/-- The diagram of parallel copies is the union of the counted copies. -/
theorem copiesDiagram_eq_iUnion (μ : Set S →₀ ℕ) (P : Set S → ℕ → Set S) :
    copiesDiagram μ P = ⋃ x : (Σ C : μ.support, Fin (μ C)), P x.1 x.2 := by
  ext y
  simp only [mem_copiesDiagram, mem_iUnion]
  constructor
  · rintro ⟨C, hC, i, hi, hy⟩
    exact ⟨⟨⟨C, hC⟩, ⟨i, hi⟩⟩, hy⟩
  · rintro ⟨⟨⟨C, hC⟩, ⟨i, hi⟩⟩, hy⟩
    exact ⟨C, hC, i, hi, hy⟩

/-- Two different counted copies differ in the curve or in the number of the copy. -/
private theorem ne_or_ne_of_ne {x y : Σ C : μ.support, Fin (μ C)} (hxy : x ≠ y) :
    (x.1 : Set S) ≠ y.1 ∨ (x.2 : ℕ) ≠ y.2 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨⟨C, hC⟩, ⟨i, hi⟩⟩ := x
  obtain ⟨⟨C₂, hC₂⟩, ⟨i₂, hi₂⟩⟩ := y
  obtain ⟨h1, h2⟩ := hcon
  simp only at h1 h2
  subst h1 h2
  exact hxy rfl

variable [TopologicalSpace S] {M : Set S}

/-- A copy of a curve of an integer lamination is connected off the marked points. -/
theorem IsCopies.isConnected_diff (hP : IsCopies M μ P) (hμ : IsIntegerLamination M μ)
    {C : Set S} (hC : C ∈ μ.support) (i : ℕ) : IsConnected (P C i \ M) := by
  obtain ⟨h, -, -, hM, h1⟩ := hP.ambientIsotopic hC i
  rw [← h1, ← image_diff_of_forall_eq (h 1) (hM 1)]
  exact (hμ.1 C hC).2.image _ (h 1).continuous.continuousOn

/-- Copies of curves of an integer lamination that agree as sets are the same copy of the same
curve. -/
theorem IsCopies.eq_and_eq_of_eq (hP : IsCopies M μ P) (hμ : IsIntegerLamination M μ)
    {C C' : Set S} (hC : C ∈ μ.support) (hC' : C' ∈ μ.support) {i i' : ℕ}
    (h : P C i = P C' i') : C = C' ∧ i = i' := by
  by_contra hcon
  obtain ⟨x, hx⟩ := (hP.isConnected_diff hμ hC i).nonempty
  exact hx.2 (hP.inter_subset C hC C' hC' i i' (not_and_or.1 hcon) ⟨hx.1, h ▸ hx.1⟩)

variable [T2Space S]

/-- A copy of a curve of an integer lamination is closed. -/
theorem IsCopies.isClosed (hP : IsCopies M μ P) (hμ : IsIntegerLamination M μ) {C : Set S}
    (hC : C ∈ μ.support) (i : ℕ) : IsClosed (P C i) := by
  obtain ⟨h, -, -, -, h1⟩ := hP.ambientIsotopic hC i
  rw [← h1]
  exact (h 1).isClosedMap _ (hμ.1 C hC).1.1.isCompact.isClosed

/-- A copy of a curve of an integer lamination is the closure of its part off the marked
points. -/
theorem IsCopies.subset_closure_diff (hP : IsCopies M μ P) (hμ : IsIntegerLamination M μ)
    {C : Set S} (hC : C ∈ μ.support) (i : ℕ) : P C i ⊆ closure (P C i \ M) := by
  obtain ⟨h, -, -, hM, h1⟩ := hP.ambientIsotopic hC i
  have hK : IsCurveDiagram M C := (hμ.1 C hC).1.1
  have hcl : C ⊆ closure (C \ M) := fun x hx => by
    by_cases hxM : x ∈ M
    · exact hK.mem_closure_diff ⟨hx, hxM⟩
    · exact subset_closure ⟨hx, hxM⟩
  rw [← h1, ← image_diff_of_forall_eq (h 1) (hM 1), ← (h 1).image_closure]
  exact image_mono hcl

/-- A homeomorphism that fixes the marked points and maps the diagram of copies of an integer
lamination onto that of another one maps each counted copy onto a counted copy. -/
theorem IsCopies.exists_image_eq (hP : IsCopies M μ P) (hP' : IsCopies M ν P')
    (hμ : IsIntegerLamination M μ) (hν : IsIntegerLamination M ν) (f : S ≃ₜ S)
    (hf : ∀ x ∈ M, f x = x) (h : f '' copiesDiagram μ P = copiesDiagram ν P') {C : Set S}
    (hC : C ∈ μ.support) {i : ℕ} (hi : i < μ C) :
    ∃ C' ∈ ν.support, ∃ i' < ν C', f '' P C i = P' C' i' := by
  rw [copiesDiagram_eq_iUnion, copiesDiagram_eq_iUnion] at h
  obtain ⟨⟨⟨C', hC'⟩, ⟨i', hi'⟩⟩, hb⟩ := exists_image_eq_of_image_iUnion_eq
    (A := fun x : (Σ C : μ.support, Fin (μ C)) => P x.1 x.2)
    (B := fun x : (Σ C : ν.support, Fin (ν C)) => P' x.1 x.2) f hf
    (fun x => hP.isClosed hμ x.1.2 x.2) (fun x => hP.isConnected_diff hμ x.1.2 x.2)
    (fun x => hP.subset_closure_diff hμ x.1.2 x.2)
    (fun x y hxy => hP.inter_subset _ x.1.2 _ y.1.2 _ _ (ne_or_ne_of_ne hxy))
    (fun x => hP'.isClosed hν x.1.2 x.2) (fun x => hP'.isConnected_diff hν x.1.2 x.2)
    (fun x => hP'.subset_closure_diff hν x.1.2 x.2)
    (fun x y hxy => hP'.inter_subset _ x.1.2 _ y.1.2 _ _ (ne_or_ne_of_ne hxy))
    h ⟨⟨C, hC⟩, ⟨i, hi⟩⟩
  exact ⟨C', hC', i', hi', hb⟩

/-- An ambient isotopy between the diagrams of parallel copies of two integer laminations gives
an isotopy of the laminations: the copies are the closures of the connected pieces of a diagram
of copies off the marked points, the end of the ambient isotopy matches the pieces, matched
copies belong to ambient isotopic curves, and the weights agree because the matching is
bijective.  The isotopy of the laminations slides every curve of `μ` onto its first copy,
follows the given isotopy, and slides the copies reached back onto the curves of `ν`. -/
theorem IsCopies.laminationIsotopic (hμ : IsIntegerLamination M μ)
    (hν : IsIntegerLamination M ν) (hP : IsCopies M μ P) (hP' : IsCopies M ν P')
    (h : AmbientIsotopic M (copiesDiagram μ P) (copiesDiagram ν P')) :
    LaminationIsotopic M μ ν := by
  classical
  obtain ⟨g, hgc, hg0, hgM, hg1⟩ := h
  -- the end of the isotopy matches the counted copies, in both directions
  have hR : ∀ C ∈ μ.support, ∀ i < μ C, ∃ C' ∈ ν.support, ∃ i' < ν C',
      g 1 '' P C i = P' C' i' :=
    fun C hC i hi => hP.exists_image_eq hP' hμ hν (g 1) (hgM 1) hg1 hC hi
  have hR' : ∀ C' ∈ ν.support, ∀ i' < ν C', ∃ C ∈ μ.support, ∃ i < μ C,
      g 1 '' P C i = P' C' i' := by
    intro C' hC' i' hi'
    obtain ⟨C, hC, i, hi, hCi⟩ := hP'.exists_image_eq hP hν hμ (g 1).symm
      (fun x hx => symm_apply_eq_of_forall_eq (g 1) (hgM 1) hx)
      (by rw [← hg1, (g 1).image_symm, (g 1).injective.preimage_image]) hC' hi'
    exact ⟨C, hC, i, hi, by
      rw [← hCi, (g 1).image_symm, (g 1).surjective.image_preimage]⟩
  -- matched copies belong to ambient isotopic curves
  have hiso : ∀ C ∈ μ.support, ∀ C' ∈ ν.support, ∀ i i', g 1 '' P C i = P' C' i' →
      AmbientIsotopic M C C' := by
    intro C hC C' hC' i i' hCi
    exact exists_isotopy_trans
      (exists_isotopy_trans (hP.ambientIsotopic hC i) ⟨g, hgc, hg0, hgM, hCi⟩)
      (exists_isotopy_symm (hP'.ambientIsotopic hC' i'))
  -- a curve is ambient isotopic to at most one curve of the other lamination
  have huν : ∀ C ∈ μ.support, ∀ C₁ ∈ ν.support, ∀ C₂ ∈ ν.support, AmbientIsotopic M C C₁ →
      AmbientIsotopic M C C₂ → C₁ = C₂ := by
    intro C _ C₁ hC₁ C₂ hC₂ h₁ h₂
    by_contra hne
    exact (hν.2 C₁ hC₁ C₂ hC₂ hne).2 (exists_isotopy_trans (exists_isotopy_symm h₁) h₂)
  have huμ : ∀ C' ∈ ν.support, ∀ C₁ ∈ μ.support, ∀ C₂ ∈ μ.support, AmbientIsotopic M C₁ C' →
      AmbientIsotopic M C₂ C' → C₁ = C₂ := by
    intro C' _ C₁ hC₁ C₂ hC₂ h₁ h₂
    by_contra hne
    exact (hμ.2 C₁ hC₁ C₂ hC₂ hne).2 (exists_isotopy_trans h₁ (exists_isotopy_symm h₂))
  -- ambient isotopic curves of the two laminations have the same weight
  have hw : ∀ C ∈ μ.support, ∀ C' ∈ ν.support, AmbientIsotopic M C C' → μ C = ν C' := by
    intro C hC C' hC' hCC'
    apply le_antisymm
    · refine le_of_forall_exists_eq (a := fun i => g 1 '' P C i) (b := fun i' => P' C' i')
        ?_ ?_
      · intro i _ i' _ hii'
        exact (hP.eq_and_eq_of_eq hμ hC hC ((g 1).injective.image_injective hii')).2
      · intro i hi
        obtain ⟨C₂, hC₂, i', hi', hCi⟩ := hR C hC i hi
        have hCC : C₂ = C' := huν C hC C₂ hC₂ C' hC' (hiso C hC C₂ hC₂ i i' hCi) hCC'
        subst hCC
        exact ⟨i', hi', hCi⟩
    · refine le_of_forall_exists_eq (a := fun i' => P' C' i') (b := fun i => g 1 '' P C i)
        ?_ ?_
      · intro i _ i' _ hii'
        exact (hP'.eq_and_eq_of_eq hν hC' hC' hii').2
      · intro i' hi'
        obtain ⟨C₂, hC₂, i, hi, hCi⟩ := hR' C' hC' i' hi'
        have hCC : C₂ = C := huμ C' hC' C₂ hC₂ C hC (hiso C₂ hC₂ C' hC' i i' hCi) hCC'
        subst hCC
        exact ⟨i, hi, hCi.symm⟩
  -- the copy of each curve of `ν` onto which the first copy of a curve of `μ` is mapped
  have hpos : ∀ C ∈ μ.support, 0 < μ C := fun C hC =>
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hC)
  have hdag : ∀ C' ∈ ν.support, ∃ i', ∃ C ∈ μ.support, g 1 '' P C 0 = P' C' i' := by
    intro C' hC'
    obtain ⟨C, hC, i, -, hCi⟩ := hR' C' hC' 0 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hC'))
    obtain ⟨C₂, hC₂, i', -, hC0⟩ := hR C hC 0 (hpos C hC)
    have hCC : C₂ = C' := huν C hC C₂ hC₂ C' hC' (hiso C hC C₂ hC₂ 0 i' hC0)
      (hiso C hC C' hC' i 0 hCi)
    subst hCC
    exact ⟨i', C, hC, hC0⟩
  choose! j hj using hdag
  have hstar : ∀ C ∈ μ.support, ∃ C' ∈ ν.support, g 1 '' P C 0 = P' C' (j C') ∧ ν C' = μ C := by
    intro C hC
    obtain ⟨C', hC', i', -, hC0⟩ := hR C hC 0 (hpos C hC)
    obtain ⟨C₂, hC₂, hC₂0⟩ := hj C' hC'
    have hCC' := hiso C hC C' hC' 0 i' hC0
    have hCC : C₂ = C := huμ C' hC' C₂ hC₂ C hC (hiso C₂ hC₂ C' hC' 0 _ hC₂0) hCC'
    subst hCC
    exact ⟨C', hC', hC₂0, (hw C₂ hC C' hC' hCC').symm⟩
  -- the isotopy: slide along `μ`, follow `g`, slide back along `ν`
  obtain ⟨s, hsc, hs0, hsM, hs1⟩ := hP.slide fun _ => 0
  obtain ⟨k, hkc, hk0, hkM, hk1⟩ := hP'.slide j
  let H : unitInterval → S ≃ₜ S := fun t =>
    ((s t).trans (g t)).trans ((k 1).symm.trans (k (unitInterval.symm t)))
  have hH : ∀ C ∈ μ.support, ∀ C' ∈ ν.support, g 1 '' P C 0 = P' C' (j C') → H 1 '' C = C' := by
    intro C hC C' hC' hC0
    have hH1 : H 1 '' C = (k 1).symm '' (g 1 '' (s 1 '' C)) := by
      ext y
      simp [H, hk0]
    rw [hH1, hs1 C hC, hC0, ← hk1 C' hC', (k 1).image_symm, (k 1).injective.preimage_image]
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · have h1 : Continuous fun x : unitInterval × S => g x.1 (s x.1 x.2) :=
      hgc.comp (continuous_fst.prodMk hsc)
    exact hkc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      ((k 1).symm.continuous.comp h1))
  · ext x
    simp [H, hs0, hg0]
  · intro t x hx
    have hk1x : (k 1).symm x = x := symm_apply_eq_of_forall_eq (k 1) (hkM 1) hx
    simp only [H, Homeomorph.trans_apply, hsM t x hx, hgM t x hx, hk1x, hkM _ x hx]
  · intro K
    by_cases hK : K ∈ μ.support
    · obtain ⟨C', hC', hC0, hwC⟩ := hstar K hK
      rw [hH K hK C' hC' hC0, hwC]
    · rw [Finsupp.notMem_support_iff.1 hK]
      by_contra hne
      have hK' : H 1 '' K ∈ ν.support := Finsupp.mem_support_iff.2 hne
      obtain ⟨C, hC, hC0⟩ := hj _ hK'
      exact hK ((H 1).injective.image_injective (hH C hC _ hK' hC0) ▸ hC)

end Copies

end MarkedSurface
