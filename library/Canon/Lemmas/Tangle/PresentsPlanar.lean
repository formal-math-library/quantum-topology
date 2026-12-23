/-
The code of the plane diagram of an even tangle is planar.
-/
import Canon.Lemmas.Tangle.ClosureAssembly
import Canon.Lemmas.Tangle.ExistsMarking
import Canon.Lemmas.Tangle.WordExamples
import Canon.Lemmas.Tangle.FlowPlanar

/-!
# Codes of plane diagrams are planar

The raw code read off the plane diagram of a tangle with `2 n` bottom and `2 m` top end points is
planar (`TangleB.RawPD.Presents.isPlanar_of_isEvenTangle`): it satisfies Euler's formula for the
diagram drawn on the sphere.  So it is a diagram code, and every such tangle in generic position
has a diagram code (`TangleB.PD.exists_presents_of_isEvenTangle`).

The tangle is bent so that all its end points lie on the bottom face, half twists along a sweep
and along a word that sorts the end points are added, and the result is closed up to a link: the
closed-up code is a diagram of that link, hence planar, and a code whose swept and closed-up
code is planar is planar (`TangleB.RawPD.euler_of_isPlanar_closeCups`).  Bending does not change
the places of the end points on the boundary of the strip, so planarity passes back to the given
code (`TangleB.RawPD.isPlanar_of_reindex`).
-/

open TemperleyLiebB

namespace TangleB

/-- The rotation of `Fin N` depends on `N` and on the value of its argument only. -/
theorem val_finRotate_symm_congr {N N' : ℕ} (h : N = N') (x : Fin N) (x' : Fin N')
    (hx : (x : ℕ) = x') :
    (((finRotate N).symm x : Fin N) : ℕ) = ((finRotate N').symm x' : Fin N') := by
  subst h
  rw [Fin.ext hx]

namespace RawPD

variable {a b a' b' : ℕ}

/-- A code is planar if it is planar after a renaming of its end points that keeps their places
on the boundary of the strip. -/
theorem isPlanar_of_reindex (D : RawPD a b) (e : Fin a ⊕ Fin b ≃ Fin a' ⊕ Fin b')
    (he : ∀ p, boundaryPos (e p) = boundaryPos p) (h : (D.reindex e).IsPlanar) : D.IsPlanar := by
  have hab : a + b = a' + b' := by
    have := Fintype.card_congr e
    simpa using this
  rw [isPlanar_iff_hasPotentials] at h ⊢
  refine h.of_injective (reindexDart D.numCrossings e) (reindexDart D.numCrossings e).injective
    (fun d => ?_) (fun d => (D.reindex_edge e d).symm)
  rcases d with x | p
  · rfl
  · rw [rotPerm_apply_inr]
    show (Sum.inr (e _) : (D.reindex e).Dart) = (D.reindex e).rotPerm (Sum.inr (e p))
    rw [rotPerm_apply_inr]
    congr 1
    rw [Equiv.eq_symm_apply]
    apply Fin.ext
    rw [val_boundaryEquiv, he, ← val_boundaryEquiv, Equiv.apply_symm_apply]
    exact val_finRotate_symm_congr hab _ _
      ((val_boundaryEquiv p).trans ((he p).symm.trans (val_boundaryEquiv (e p)).symm))

/-- **The code of the plane diagram of an even tangle is planar.** -/
theorem Presents.isPlanar_of_isEvenTangle {m n c : ℕ} {T : TangleB (n + m) c}
    {P : RawPD (2 * n) (2 * m)} {o : P.Orientation} (hP : P.Presents o T)
    (hT : T.IsEvenTangle m n) : P.IsPlanar := by
  have hc : 2 * n + 2 * m = 2 * (n + m) := by ring
  obtain ⟨B, η, ζ, hB, hE, hcol, hX, hX', -⟩ :=
    exists_bent_codes m n T T hT hT (IsotopicB.refl T) P P o o hP hP hc
  obtain ⟨ρ, hρ, hρM⟩ := (hcol 0).exists_hasPlaces
  have hρi := hρ.injective
  have hcard : Fintype.card (Fin (n + m) × Bool) = 2 * (n + m) := by
    simp [Fintype.card_prod, mul_comm]
  -- the sorted arrangement of the places
  let τ : Fin (n + m) × Bool → ℕ := fun x => 2 * (x.1 : ℕ) + if x.2 then 1 else 0
  have hτi : Function.Injective τ := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ e
    have e' : 2 * (i : ℕ) + (if b then 1 else 0) = 2 * (i' : ℕ) + if b' then 1 else 0 := e
    cases b <;> cases b' <;> simp at e' <;> first
      | exact Prod.ext (Fin.ext (by omega)) rfl
      | omega
  have hτM : ∀ x, τ x < 2 * (n + m) := by
    rintro ⟨i, b⟩
    have := i.isLt
    show 2 * (i : ℕ) + (if b then 1 else 0) < 2 * (n + m)
    cases b
    · simp only [Bool.false_eq_true, if_false]
      omega
    · simp only [if_true]
      omega
  have hτs : IsSortedPlaces τ := fun i => ⟨i, Or.inl ⟨by simp [τ], by simp [τ]⟩⟩
  obtain ⟨v, hv⟩ := exists_wordPlaces_eq hcard
    (wordPlaces_injective (RawPD.sweepWord (2 * (n + m))) hρi)
    (wordPlaces_lt (RawPD.sweepWord (2 * (n + m))) hρM) hτi hτM
  have hs : IsSortedPlaces
      (wordPlaces (2 * (n + m)) (RawPD.sweepWord (2 * (n + m)) ++ v) ρ) := by
    rw [wordPlaces_append, hv]
    exact hτs
  obtain ⟨-, -, hpl, -, -⟩ := closed_codes_of_sorted hB hE hcol hρ ⟨_, _⟩ ⟨_, _⟩ hX hX' _ hs
  rw [swapLetters_eq, finWord_append, finWord_sweepWord] at hpl
  exact P.isPlanar_of_reindex _ (boundaryPos_bendEquiv hc)
    ((isPlanar_iff_euler _).2 (euler_of_isPlanar_closeCups _ _ hpl))

end RawPD

namespace PD

/-- **Every even tangle in generic position has a diagram code.**  An `(m, n)`-tangle in generic
position is presented by an oriented diagram code with `2 n` bottom and `2 m` top end points. -/
theorem exists_presents_of_isEvenTangle {k l m n : ℕ} (T : TangleB k l)
    (hT : T.IsEvenTangle m n) (hg : T.HasGenericProjection) :
    ∃ (P : PD (2 * n) (2 * m)) (o : P.Orientation), P.Presents o T := by
  have hcard := card_ends_of_range_endPoint T hT.1 hT.2.1
  have hk : k = n + m := by
    have h1 := (card_ends_eq_length_words T).1
    have h2 := (card_ends_eq_length_words T).2
    have h3 := T.length_topWord_add_length_botWord
    omega
  subst hk
  obtain ⟨R, o, comp, par, h⟩ := exists_marking T hg hcard.1 hcard.2
  have hR : R.Presents o T := ⟨hg, comp, par, h⟩
  have hpl : R.IsPlanar := hR.isPlanar_of_isEvenTangle hT
  exact ⟨R.toPD hpl, Orientation.ofRaw (D := R.toPD hpl) o,
    (presents_toRaw (R.toPD hpl) (Orientation.ofRaw (D := R.toPD hpl) o) T).1 hR⟩

end PD

end TangleB
