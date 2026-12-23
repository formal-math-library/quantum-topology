/-
The bracket of a tangle diagram code whose end points are renamed.
-/
import Canon.Lemmas.Tangle.Raw.KauffmanBracket
import Canon.Lemmas.Tangle.ClosureCode

/-!
# The bracket of a diagram code with renamed end points

Renaming the end points of a tangle diagram code along a bijection `e` that keeps their places
on the boundary of the strip renames the end points in every term of its bracket: the curves of
a resolution of the renamed code are those of the code, with their end points renamed.  Hence
two oriented codes have the same normalised bracket as soon as the renamed codes have.

## Main results

* `TemperleyLiebB.foldl_joinStep_conj`: joining points in turn commutes with a bijection of the
  points.
* `TangleB.RawPD.reindex_bracket`: the bracket of the renamed code.
* `TangleB.RawPD.normalizedBracket_eq_of_reindex`: the normalised bracket of an oriented code is
  determined by that of the renamed code.
-/

namespace TemperleyLiebB

section Conj

variable {W W' : Type*} [DecidableEq W] [DecidableEq W']

/-- Joining two points commutes with a bijection of the points. -/
theorem splice_conj (θ : W ≃ W') (σ : W → W) (y y' : W) :
    splice (θ ∘ σ ∘ θ.symm) (θ y) (θ y') = θ ∘ splice σ y y' ∘ θ.symm := by
  funext w
  obtain ⟨w, rfl⟩ := θ.surjective w
  simp only [splice, Function.comp_apply, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
  split_ifs <;> rfl

/-- One step of stacking commutes with a bijection of the points. -/
theorem joinStep_conj (θ : W ≃ W') (s : (W → W) × ℕ) (y : W × W) :
    joinStep (θ ∘ s.1 ∘ θ.symm, s.2) (θ y.1, θ y.2) =
      (θ ∘ (joinStep s y).1 ∘ θ.symm, (joinStep s y).2) := by
  simp only [joinStep, splice_conj, Function.comp_apply, Equiv.symm_apply_apply,
    EmbeddingLike.apply_eq_iff_eq]

/-- Joining the pairs of a list in turn commutes with a bijection of the points. -/
theorem foldl_joinStep_conj (θ : W ≃ W') (L : List (W × W)) (s : (W → W) × ℕ) :
    (L.map (Prod.map θ θ)).foldl joinStep (θ ∘ s.1 ∘ θ.symm, s.2) =
      (θ ∘ (L.foldl joinStep s).1 ∘ θ.symm, (L.foldl joinStep s).2) := by
  induction L generalizing s with
  | nil => rfl
  | cons y L ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons,
      show Prod.map θ θ y = (θ y.1, θ y.2) from rfl, joinStep_conj]
    exact ih (joinStep s y)

end Conj

section Diagram

variable {m n m' n' : ℕ}

/-- A renaming of the boundary points that keeps their places on the boundary keeps the
crossingless pairings. -/
theorem isDiagram_conj_iff (e : Fin m ⊕ Fin n ≃ Fin m' ⊕ Fin n')
    (he : ∀ p, boundaryPos (e p) = boundaryPos p) (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) :
    IsDiagram (e ∘ f ∘ e.symm) ↔ IsDiagram f := by
  have he' : ∀ p, boundaryPos (e.symm p) = boundaryPos p := fun p => by
    rw [← he (e.symm p), Equiv.apply_symm_apply]
  unfold IsDiagram
  simp only [Function.comp_apply, Equiv.symm_apply_apply, he]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x => ?_, fun x hx => ?_, fun x y hxy hy hf => ?_⟩
    · have h := h1 (e x)
      rwa [Equiv.symm_apply_apply, e.apply_eq_iff_eq] at h
    · refine h2 (e x) ?_
      rw [Equiv.symm_apply_apply, hx]
    · have h := h3 (e x) (e y)
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, he, he] at h
      exact h hxy hy hf
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x => ?_, fun x hx => ?_, fun x y hxy hy hf => ?_⟩
    · rw [h1, Equiv.apply_symm_apply]
    · exact h2 (e.symm x) ((Equiv.eq_symm_apply e).2 hx)
    · have h := h3 (e.symm x) (e.symm y)
      rw [he', he'] at h
      exact h hxy hy hf

/-- A crossingless pairing with its boundary points renamed along a bijection that keeps their
places on the boundary. -/
def Diagram.reindex (e : Fin m ⊕ Fin n ≃ Fin m' ⊕ Fin n')
    (he : ∀ p, boundaryPos (e p) = boundaryPos p) (d : Diagram m n) : Diagram m' n' :=
  ⟨e ∘ d.1 ∘ e.symm, (isDiagram_conj_iff e he d.1).2 d.2⟩

/-- Different crossingless pairings stay different when their boundary points are renamed. -/
theorem Diagram.reindex_injective (e : Fin m ⊕ Fin n ≃ Fin m' ⊕ Fin n')
    (he : ∀ p, boundaryPos (e p) = boundaryPos p) :
    Function.Injective (Diagram.reindex e he) := by
  intro d d' h
  have h1 : e ∘ d.1 ∘ e.symm = e ∘ d'.1 ∘ e.symm := congrArg Subtype.val h
  refine Subtype.ext (funext fun x => ?_)
  have h2 := congrFun h1 (e x)
  simpa only [Function.comp_apply, Equiv.symm_apply_apply, e.apply_eq_iff_eq] using h2

end Diagram

end TemperleyLiebB

namespace TangleB.RawPD

variable {a b a' b' : ℕ}

/-- The joins of a resolution of the renamed code are those of the code. -/
theorem reindex_joins (D : RawPD a b) (e : Fin a ⊕ Fin b ≃ Fin a' ⊕ Fin b') (s : D.State) :
    (D.reindex e).joins s = (D.joins s).map
      (Prod.map (reindexDart D.numCrossings e) (reindexDart D.numCrossings e)) := by
  unfold joins
  rw [List.map_flatMap]
  rfl

/-- The curves of a resolution of the renamed code are those of the code, with their end points
renamed. -/
theorem reindex_resolve (D : RawPD a b) (e : Fin a ⊕ Fin b ≃ Fin a' ⊕ Fin b') (s : D.State) :
    (D.reindex e).resolve s =
      (reindexDart D.numCrossings e ∘ (D.resolve s).1 ∘ (reindexDart D.numCrossings e).symm,
        (D.resolve s).2) := by
  unfold resolve
  rw [reindex_joins]
  exact TemperleyLiebB.foldl_joinStep_conj (reindexDart D.numCrossings e) (D.joins s)
    (D.edge, D.loops)

/-- The curves of a resolution of the renamed code join the renamed end points. -/
theorem reindex_partner (D : RawPD a b) (e : Fin a ⊕ Fin b ≃ Fin a' ⊕ Fin b') (s : D.State)
    (p : Fin a' ⊕ Fin b') : (D.reindex e).partner s p = e (D.partner s (e.symm p)) := by
  unfold partner
  rw [reindex_resolve]
  change Sum.elim (fun _ => p) id
    (reindexDart D.numCrossings e ((D.resolve s).1 (Sum.inr (e.symm p)))) = _
  rcases (D.resolve s).1 (Sum.inr (e.symm p)) with x | q
  · exact (e.apply_symm_apply p).symm
  · rfl

/-- A resolution of the renamed code has as many closed curves as that of the code. -/
theorem reindex_numCircles (D : RawPD a b) (e : Fin a ⊕ Fin b ≃ Fin a' ⊕ Fin b') (s : D.State) :
    (D.reindex e).numCircles s = D.numCircles s := by
  unfold numCircles
  rw [reindex_resolve]

/-- The term of a resolution in the bracket of the renamed code is its term in the bracket of the
code, with the end points of the crossingless pairing renamed. -/
theorem reindex_bracket_term (D : RawPD a b) (e : Fin a ⊕ Fin b ≃ Fin a' ⊕ Fin b')
    (he : ∀ p, TemperleyLiebB.boundaryPos (e p) = TemperleyLiebB.boundaryPos p) (s : D.State) :
    (if h : TemperleyLiebB.IsDiagram ((D.reindex e).partner s) then
      Finsupp.single ((D.reindex e).pairing s h)
        ((-LaurentPolynomial.T (-1)) ^ (Finset.univ.filter fun c => s c = true).card *
          (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ (D.reindex e).numCircles s)
    else 0 : TemperleyLiebB.Diagram a' b' →₀ LaurentPolynomial ℤ) =
      Finsupp.mapDomain (TemperleyLiebB.Diagram.reindex e he)
        (if h : TemperleyLiebB.IsDiagram (D.partner s) then
          Finsupp.single (D.pairing s h)
            ((-LaurentPolynomial.T (-1)) ^ (Finset.univ.filter fun c => s c = true).card *
              (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ D.numCircles s)
        else 0) := by
  have hp : (D.reindex e).partner s = e ∘ D.partner s ∘ e.symm :=
    funext (reindex_partner D e s)
  by_cases h : TemperleyLiebB.IsDiagram (D.partner s)
  · have h' : TemperleyLiebB.IsDiagram ((D.reindex e).partner s) := by
      rw [hp]
      exact (TemperleyLiebB.isDiagram_conj_iff e he _).2 h
    rw [dif_pos h, dif_pos h', Finsupp.mapDomain_single, reindex_numCircles]
    exact congrArg₂ Finsupp.single (Subtype.ext hp) rfl
  · have h' : ¬ TemperleyLiebB.IsDiagram ((D.reindex e).partner s) := by
      rw [hp, TemperleyLiebB.isDiagram_conj_iff e he]
      exact h
    rw [dif_neg h, dif_neg h', Finsupp.mapDomain_zero]

/-- The bracket of the renamed code is the bracket of the code, with the end points of its
crossingless pairings renamed. -/
theorem reindex_bracket (D : RawPD a b) (e : Fin a ⊕ Fin b ≃ Fin a' ⊕ Fin b')
    (he : ∀ p, TemperleyLiebB.boundaryPos (e p) = TemperleyLiebB.boundaryPos p) :
    (D.reindex e).bracket =
      Finsupp.mapDomain (TemperleyLiebB.Diagram.reindex e he) D.bracket := by
  unfold bracket
  rw [Finsupp.mapDomain_finsetSum]
  exact Finset.sum_congr rfl fun s _ => reindex_bracket_term D e he s

/-- Renaming the end points does not change the number of crossings whose `1`-resolution
respects the orientation. -/
theorem reindex_xCount (D : RawPD a b) (o : D.Orientation) (e : Fin a ⊕ Fin b ≃ Fin a' ⊕ Fin b') :
    (D.reindex e).xCount (o.reindex e) = D.xCount o :=
  rfl

/-- Renaming the end points does not change the number of crossings whose `0`-resolution
respects the orientation. -/
theorem reindex_yCount (D : RawPD a b) (o : D.Orientation) (e : Fin a ⊕ Fin b ≃ Fin a' ⊕ Fin b') :
    (D.reindex e).yCount (o.reindex e) = D.yCount o :=
  rfl

/-- The normalised bracket of the renamed oriented code is that of the code, with the end points
of its crossingless pairings renamed. -/
theorem reindex_normalizedBracket (D : RawPD a b) (o : D.Orientation)
    (e : Fin a ⊕ Fin b ≃ Fin a' ⊕ Fin b')
    (he : ∀ p, TemperleyLiebB.boundaryPos (e p) = TemperleyLiebB.boundaryPos p) :
    (D.reindex e).normalizedBracket (o.reindex e) =
      Finsupp.mapDomain (TemperleyLiebB.Diagram.reindex e he) (D.normalizedBracket o) := by
  unfold normalizedBracket
  rw [reindex_xCount, reindex_yCount, reindex_bracket D e he, Finsupp.mapDomain_smul]

/-- Two oriented codes have the same normalised bracket as soon as the codes obtained from them
by one renaming of the end points, which keeps their places on the boundary of the strip,
have. -/
theorem normalizedBracket_eq_of_reindex {a' b' : ℕ} (e : Fin a ⊕ Fin b ≃ Fin a' ⊕ Fin b')
    (he : ∀ p, TemperleyLiebB.boundaryPos (e p) = TemperleyLiebB.boundaryPos p)
    {P P' : RawPD a b} {o : P.Orientation} {o' : P'.Orientation}
    (h : (P.reindex e).normalizedBracket (o.reindex e) =
      (P'.reindex e).normalizedBracket (o'.reindex e)) :
    P.normalizedBracket o = P'.normalizedBracket o' := by
  rw [reindex_normalizedBracket P o e he, reindex_normalizedBracket P' o' e he] at h
  exact Finsupp.mapDomain_injective (TemperleyLiebB.Diagram.reindex_injective e he) h

end TangleB.RawPD
