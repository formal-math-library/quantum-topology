import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.IteratedExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.StrataFunctor
import Canon.StatementNotions.WebsterWilliamson.Charts.Site

/-!
# Extensions from the open cells, on the strata

Let `j` be the inclusion of the open substack where a function is invertible, and `i` that of its
complement. Then `i^! j_*` and `i^* j_!` are zero. On the intersection of several such open
substacks, the extensions from them do not change a complex.

## Main results

* `WebsterWilliamson.QuotientStack.isZero_closedPart_extension`
* `WebsterWilliamson.nonempty_openStratum_iso`
-/

open CategoryTheory Limits DerivedCategory Pretriangulated StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts

namespace QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- The restriction to the complement of an open substack kills the extensions from the open
substack: the sections with support there kill the direct image, and the inverse image kills the
extension by zero. -/
theorem isZero_closedPart_extension (U : OpenPart S) (b : Bool) (X : Plus (WeilSheaf S F R)) :
    IsZero ((closedPart F R U b).obj ((extension F R U b).obj X)) :=
  match b with
  | true => (isLocalisation_directImage (extensionByZeroAdjunction F R U)
      (restrictionAdjunction F R U)).2.1 X
  | false => (isLocalisation_extension (extensionByZeroAdjunction F R U)
      (restrictionAdjunction F R U)).2.2 X

variable {ι : Type*} (c : ι → SemiInvariant S) {l : List ι} {a : ι} {K : Plus (WeilSheaf S F R)}

theorem isZero_foldr_extension_false (ha : a ∈ l)
    (h : IsZero ((extension F R (c a).openPart false).obj K)) :
    IsZero (l.foldr (fun a ↦ (extension F R (c a).openPart false).obj) K) := by
  let adj (a : ι) := extensionByZeroAdjunction F R (c a).openPart
  let adj' (a : ι) := restrictionAdjunction F R (c a).openPart
  have h₁ (l : List ι) : IsZero ((extension F R (c a).openPart false).obj
      (l.foldr (fun a ↦ (extension F R (c a).openPart false).obj) K)) := by
    induction l with
    | nil => exact h
    | cons b l ih =>
      exact (isZero_extension_iff (adj a) (adj' a) _).2 fun n ↦ isZero_homology_extension (adj b)
        (adj' b) ((isZero_extension_iff (adj a) (adj' a) _).1 ih n)
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons b l ih =>
    obtain rfl | ha := List.mem_cons.1 ha
    · exact h₁ l
    · exact (extension F R (c b).openPart false).map_isZero (ih ha)

/-- On the intersection of several open substacks, an extension from one of them does not change a
complex. -/
theorem nonempty_foldr_extension_false_iso (ha : a ∈ l) (s : Bool) :
    Nonempty (l.foldr (fun a ↦ (extension F R (c a).openPart false).obj)
      ((extension F R (c a).openPart s).obj K) ≅
      l.foldr (fun a ↦ (extension F R (c a).openPart false).obj) K) := by
  obtain ⟨G, _, _, hG⟩ := exists_functor_foldr
    (fun a ↦ exists_isTriangulated_extension F R (c a).openPart false) l
    (H := id) ⟨𝟭 _, inferInstance, inferInstance, fun _ ↦ rfl⟩
  replace hG K : G.obj K = l.foldr (fun a ↦ (extension F R (c a).openPart false).obj) K := hG K
  have key {K'} (h : IsZero ((extension F R (c a).openPart false).obj K')) : IsZero (G.obj K') := by
    rw [hG]
    exact isZero_foldr_extension_false c ha h
  let adj := extensionByZeroAdjunction F R (c a).openPart
  let adj' := restrictionAdjunction F R (c a).openPart
  rw [← hG, ← hG]
  cases s
  · obtain ⟨δ, hδ⟩ := (isLocalisation_extension adj adj').1 K
    have := (Triangle.isZero₃_iff_isIso₁ _ (G.map_distinguished _ hδ)).1
      (key ((isLocalisation_extension adj adj').2.1 K))
    exact ⟨@asIso _ _ _ _ _ this⟩
  · obtain ⟨δ, hδ⟩ := (isLocalisation_directImage adj adj').1 K
    have := (Triangle.isZero₁_iff_isIso₂ _ (G.map_distinguished _ hδ)).1 (key
      (isZero_extension_of_directImage adj adj' ((isLocalisation_directImage adj adj').2.2 K)))
    exact ⟨(@asIso _ _ _ _ _ this).symm⟩

end QuotientStack

open QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {O : Type} [CommRing O]

/-- On the stratum where the matrices of all crossings lie in the open cells, the extensions from
the open cells do not change a complex. -/
theorem nonempty_openStratum_iso (s : Fin w.length → Bool) (l : List (Fin w.length)) {d : ℤ}
    {K K' : Plus (WeilSheaf (braidStack w k) F O)}
    (h : Nonempty (K' ≅
      (l.foldr (fun a ↦ (extension F O (braidStack.letter w k a).openPart (s a)).obj) K)⟦d⟧)) :
    Nonempty (stratumPart ∅ false K' ≅ stratumPart ∅ false (K⟦d⟧)) := by
  obtain ⟨G, _, _, hG⟩ :=
    exists_isTriangulated_stratumPart (k := k) (F := F) (O := O) (w := w) ∅ false
  have h' (K : Plus (WeilSheaf (braidStack w k) F O)) : G.obj K = (List.finRange w.length).foldr
      (fun a ↦ (extension F O (braidStack.letter w k a).openPart false).obj) K := by
    simp [hG, stratumPart]
  have key (l : List (Fin w.length)) : Nonempty (G.obj (l.foldr
      (fun a ↦ (extension F O (braidStack.letter w k a).openPart (s a)).obj) K) ≅ G.obj K) := by
    induction l with
    | nil => exact ⟨Iso.refl _⟩
    | cons a l ih =>
      obtain ⟨e⟩ := nonempty_foldr_extension_false_iso (braidStack.letter w k) (List.mem_finRange a)
        (s a)
        (K := l.foldr (fun a ↦ (extension F O (braidStack.letter w k a).openPart (s a)).obj) K)
      rw [← h', ← h'] at e
      exact ⟨e ≪≫ ih.some⟩
  rw [← hG, ← hG]
  exact ⟨G.mapIso h.some ≪≫ (G.commShiftIso d).app _ ≪≫ (shiftFunctor _ d).mapIso (key l).some ≪≫
    (G.commShiftIso d).symm.app _⟩

end WebsterWilliamson
