import Canon.Lemmas.Links3.Proofs.Virtual.GaussDiagrams
import Canon.Published3.Virtual.GaussMoves
import Canon.Published3.Virtual.LinkOfGauss

/-!
# The moves of Gauss diagrams and their virtual links

`LinkGaussDiagram` and `Canon.GaussDiagram` are the same Gauss diagrams on unnumbered circles; the
tail of an arrow is marked by `false` in the first and by `true` in the second
(`Published3.Links.GaussDiagrams.linkGaussEquiv`).  Signs, isomorphisms, the three Reidemeister
moves and the virtual links of Gauss diagrams agree.

## Main results

* `sign_linkGaussEquiv`: the signs of the arrows.
* `isIso_linkGaussEquiv_iff`: isomorphisms.
* `linkGaussEquiv_circles`: the circles without arrows.
* `isFirstMove_linkGaussEquiv_iff`, `isSecondMove_linkGaussEquiv_iff`,
  `isThirdMove_linkGaussEquiv_iff`: the three moves.
* `virtualLinkEquiv_toVirtualLink`: the virtual link of a Gauss diagram.
* `isKnot_virtualLinkEquiv_iff`: virtual knots.
-/

open Function GaussDiagramB SharedLemmasB

namespace Published3.Links.GaussDiagrams

variable (A B : LinkGaussDiagram)

/-- **Signs.**  The arrows of a Gauss diagram have the same signs in both forms. -/
theorem sign_linkGaussEquiv (a : Fin A.m) : (linkGaussEquiv A).sign a = A.sign a := by
  show (if decide (A.sign a = 1) = true then (1 : ℤ) else -1) = A.sign a
  rcases Int.units_eq_one_or (A.sign a) with h | h <;> simp [h]

/-- A step along a circle, with the other marking of tails and heads. -/
theorem linkGaussEquiv_next (p : Fin A.m × Bool) :
    (linkGaussEquiv A).next (endFlip A.m p) = endFlip A.m (A.next p) :=
  successorForm_next A rfl

/-- Two arrows have the same sign in one form exactly when they do in the other. -/
theorem isPositive_linkGaussEquiv_eq_iff (a : Fin A.m) (b : Fin B.m) :
    (linkGaussEquiv B).isPositive b = (linkGaussEquiv A).isPositive a ↔
      B.sign b = A.sign a := by
  show decide (B.sign b = 1) = decide (A.sign a = 1) ↔ _
  rcases Int.units_eq_one_or (A.sign a) with h | h <;>
    rcases Int.units_eq_one_or (B.sign b) with h' | h' <;> simp [h, h']

/-- **Isomorphisms.**  Two Gauss diagrams are isomorphic exactly when their other forms are. -/
theorem isIso_linkGaussEquiv_iff :
    (linkGaussEquiv A).IsIso (linkGaussEquiv B) ↔ GaussDiagram.IsIso A B := by
  have hn : ∀ σ : Fin A.m ≃ Fin B.m,
      (∀ x, (linkGaussEquiv B).next (Prod.map σ id x) =
        Prod.map σ id ((linkGaussEquiv A).next x)) ↔
          ∀ p, B.next (Prod.map σ id p) = Prod.map σ id (A.next p) := fun σ => by
    refine ((endFlip A.m).forall_congr fun p => ?_).symm
    refine (endFlip B.m).apply_eq_iff_eq.symm.trans (iff_of_eq (congrArg₂ _ ?_ ?_))
    · exact (linkGaussEquiv_next B (Prod.map σ id p)).symm
    · exact congrArg (Prod.map σ id) (linkGaussEquiv_next A p).symm
  constructor
  · rintro ⟨hf, σ, hp, h⟩
    exact ⟨σ, fun a => (isPositive_linkGaussEquiv_eq_iff A B a _).1 (hp a), (hn σ).1 h, hf⟩
  · rintro ⟨σ, hp, h, hf⟩
    exact ⟨hf, σ, fun a => (isPositive_linkGaussEquiv_eq_iff A B a _).2 (hp a), (hn σ).2 h⟩

/-- **Circles without arrows.**  The trivial Gauss diagrams agree. -/
theorem linkGaussEquiv_circles (n : ℕ) :
    linkGaussEquiv (GaussDiagram.circles n) = Canon.GaussDiagram.circles n := by
  refine congrArg₂ (fun f s => (⟨0, n, f, s⟩ : Canon.GaussDiagram)) ?_ ?_
  · exact Equiv.ext fun x => x.1.elim0
  · exact funext fun a => a.elim0

/-- **Deleting arrows.**  One Gauss diagram arises from another by deleting some arrows exactly when
its other form arises by erasing them. -/
theorem isErasure_linkGaussEquiv_iff (S : Finset (Fin A.m)) :
    (linkGaussEquiv A).IsErasure (linkGaussEquiv B) S ↔ A.IsDeletion S B := by
  refine ⟨?_, isErasure_successorForm⟩
  rintro ⟨hc, (e : Fin B.m ↪ Fin A.m), hr, hs, hk⟩
  have hS : ∀ a : Fin A.m, a ∉ S ↔ a ∈ ((Sᶜ : Finset (Fin A.m)) : Set (Fin A.m)) := by simp
  refine ⟨e, Set.ext fun a => (hr a).trans (hS a), fun a =>
    (isPositive_linkGaussEquiv_eq_iff A B _ a).1 (hs a), fun p q => ?_,
    (numCircles_linkGaussEquiv B).symm.trans (hc.trans (numCircles_linkGaussEquiv A))⟩
  have hit : ∀ (k : ℕ) (p : Fin B.m × Bool), (linkGaussEquiv A).next^[k]
      (Prod.map e id (endFlip B.m p)) = endFlip A.m ((A.next ^ k) (Prod.map e id p)) := fun k p =>
    successorForm_iterate A k (Prod.map e id p)
  have hout : ∀ q : Fin B.m × Bool, (Prod.map e id q).1 ∉ S := fun q => (hr _).1 ⟨q.1, rfl⟩
  obtain ⟨k, hk0, hk1, hk2⟩ := hk (endFlip B.m p)
  have hk1' : (A.next ^ k) (Prod.map e id p) = Prod.map e id (B.next p) := by
    refine (endFlip A.m).injective ((hit k p).symm.trans (hk1.trans ?_))
    exact congrArg (Prod.map e id) (linkGaussEquiv_next B p)
  have hk2' : ∀ j, 0 < j → j < k → ((A.next ^ j) (Prod.map e id p)).1 ∈ S := fun j h0 h1 =>
    (congrArg (fun x : Fin A.m × Bool => x.1 ∈ S) (hit j p)).mp (hk2 j h0 h1)
  constructor
  · rintro rfl
    exact ⟨k, hk0, hk1', hk2'⟩
  · rintro ⟨l, hl0, hl1, hl2⟩
    have hkl : k = l := by
      rcases lt_trichotomy k l with h | h | h
      · exact absurd (hl2 k hk0 h) (by rw [hk1']; exact hout _)
      · exact h
      · exact absurd (hk2' l hl0 h) (by rw [hl1]; exact hout _)
    subst hkl
    exact e.injective.prodMap injective_id (hk1'.symm.trans hl1)

/-- Two arrow ends are adjacent exactly when they are in the other form. -/
theorem areAdjacent_linkGaussEquiv_iff (p q : Fin A.m × Bool) :
    (linkGaussEquiv A).AreAdjacent (endFlip A.m p) (endFlip A.m q) ↔ A.Adjacent p q := by
  refine or_congr ?_ ?_
  · rw [linkGaussEquiv_next]
    exact (endFlip A.m).apply_eq_iff_eq
  · rw [linkGaussEquiv_next]
    exact (endFlip A.m).apply_eq_iff_eq

/-- **The first move.**  Two Gauss diagrams differ by a first Reidemeister move exactly when their
other forms do. -/
theorem isFirstMove_linkGaussEquiv_iff :
    (linkGaussEquiv A).IsFirstMove (linkGaussEquiv B) ↔ GaussDiagram.IsFirstMove A B := by
  refine exists_congr fun (a : Fin A.m) => ?_
  rw [exists_and_right, Bool.exists_bool]
  exact and_congr (or_comm.trans (areAdjacent_linkGaussEquiv_iff A (a, false) (a, true)))
    (isErasure_linkGaussEquiv_iff A B {a})

/-- **The second move.**  Two Gauss diagrams differ by a second Reidemeister move exactly when their
other forms do. -/
theorem isSecondMove_linkGaussEquiv_iff :
    (linkGaussEquiv A).IsSecondMove (linkGaussEquiv B) ↔ GaussDiagram.IsSecondMove A B :=
  exists_congr fun a => exists_congr fun b => and_congr Iff.rfl (and_congr
    ((not_congr (isPositive_linkGaussEquiv_eq_iff A A b a)).trans Int.units_ne_iff_eq_neg)
      (and_congr (areAdjacent_linkGaussEquiv_iff A (a, false) (b, false)) (and_congr
        (areAdjacent_linkGaussEquiv_iff A (a, true) (b, true))
        (isErasure_linkGaussEquiv_iff A B {a, b}))))

/-- The exchange of arrow ends in a third move, with the swaps written the other way round. -/
theorem exchange_eq {m : ℕ} (x : Fin 3 → Fin m) : GaussDiagram.exchange x =
    Equiv.swap (x 2, false) (x 1, false) * Equiv.swap (x 0, false) (x 2, true) *
      Equiv.swap (x 1, true) (x 0, true) := by
  rw [GaussDiagram.exchange, Equiv.swap_comm (x 1, false), Equiv.swap_comm (x 0, true)]

/-- **The third move.**  Two Gauss diagrams differ by a third Reidemeister move exactly when their
other forms do. -/
theorem isThirdMove_linkGaussEquiv_iff :
    (linkGaussEquiv A).IsThirdMove (linkGaussEquiv B) ↔ GaussDiagram.IsThirdMove A B := by
  constructor
  · rintro ⟨(a : Fin A.m), (b : Fin A.m), (c : Fin A.m), hab, hbc, hac, oT, oM, oB, hT, hM, hB,
      h1, h2, hI⟩
    have hs : ∀ p q : Fin A.m × Bool, (linkGaussEquiv A).next (endFlip A.m p) = endFlip A.m q →
        A.next p = q := fun p q h => (endFlip A.m).injective ((linkGaussEquiv_next A p).symm.trans h)
    have h1' : oM = oB ↔ A.sign a = A.sign b :=
      h1.trans (isPositive_linkGaussEquiv_eq_iff A A b a)
    have h2' : oT = oM ↔ A.sign b = A.sign c :=
      h2.trans (isPositive_linkGaussEquiv_eq_iff A A c b)
    have k0 : ((if oT then (1 : ℤˣ) else -1) = 1 → A.next (a, false) = (b, false)) ∧
        ((if oT then (1 : ℤˣ) else -1) = -1 → A.next (b, false) = (a, false)) := by
      cases oT
      · exact ⟨fun h => absurd h (by decide), fun _ => hs _ _ hT⟩
      · exact ⟨fun _ => hs _ _ hT, fun h => absurd h (by decide)⟩
    have k1 : ((if oM then (-1 : ℤˣ) else 1) = 1 → A.next (c, false) = (a, true)) ∧
        ((if oM then (-1 : ℤˣ) else 1) = -1 → A.next (a, true) = (c, false)) := by
      cases oM
      · exact ⟨fun _ => hs _ _ hM, fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd h (by decide), fun _ => hs _ _ hM⟩
    have k2 : ((if oB then (1 : ℤˣ) else -1) = 1 → A.next (b, true) = (c, true)) ∧
        ((if oB then (1 : ℤˣ) else -1) = -1 → A.next (c, true) = (b, true)) := by
      cases oB
      · exact ⟨fun h => absurd h (by decide), fun _ => hs _ _ hB⟩
      · exact ⟨fun _ => hs _ _ hB, fun h => absurd h (by decide)⟩
    have hsign : ∀ (s t u : ℤˣ) (oT oM oB : Bool), (oM = oB ↔ s = t) → (oT = oM ↔ t = u) →
        s * 1 * (if oT then 1 else -1) * -(if oM then -1 else 1) =
            u * 1 * (if oM then -1 else 1) * -(if oB then 1 else -1) ∧
          u * 1 * (if oM then -1 else 1) * -(if oB then 1 else -1) =
            t * -1 * (if oB then 1 else -1) * -(if oT then 1 else -1) := by decide
    have hq := hsign _ _ _ oT oM oB h1' h2'
    refine ⟨![c, b, a], ![if oT then 1 else -1, if oM then -1 else 1, if oB then 1 else -1],
      ⟨fun i => ?_, fun i j h => ?_, hq.1, hq.2⟩, (isIso_linkGaussEquiv_iff _ _).1 ?_⟩
    · fin_cases i
      exacts [k0, k1, k2]
    · fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd h hab | exact absurd h hbc | exact absurd h hac |
          exact absurd h.symm hab | exact absurd h.symm hbc | exact absurd h.symm hac
    · rw [exchange_eq]
      exact (congrArg (fun q => Canon.GaussDiagram.IsIso ⟨A.m, A.free, q,
        (linkGaussEquiv A).isPositive⟩ (linkGaussEquiv B))
          (triangle_permCongr hab hbc hac A.next)).mpr hI
  · rintro ⟨x, f, hx, hI⟩
    refine isThirdMove_congr (isThirdMove_successorForm hx) (Canon.GaussDiagram.isIso_refl _)
      ((isIso_linkGaussEquiv_iff _ _).2 ?_)
    rwa [exchange_eq] at hI

/-! ### Virtual links -/

/-- The virtual links of both forms of Gauss diagrams. -/
noncomputable def virtualLinkEquiv : VirtualLink ≃ Canon.VirtualLink :=
  exists_virtualLink_equiv.choose

/-- **The virtual link of a Gauss diagram.**  A Gauss diagram gives the same virtual link in both
forms. -/
theorem virtualLinkEquiv_toVirtualLink :
    virtualLinkEquiv (GaussDiagram.toVirtualLink A) = (linkGaussEquiv A).toVirtualLink :=
  exists_virtualLink_equiv.choose_spec A

/-- **Virtual knots.**  A virtual link is a virtual knot in one form exactly when it is in the
other. -/
theorem isKnot_virtualLinkEquiv_iff (V : VirtualLink) :
    (virtualLinkEquiv V).IsKnot ↔ IsVirtualKnot V := by
  constructor
  · rintro ⟨G, hG, h1⟩
    obtain ⟨A, rfl⟩ := linkGaussEquiv.surjective G
    exact ⟨A, (numCircles_linkGaussEquiv A).symm.trans h1,
      virtualLinkEquiv.injective ((virtualLinkEquiv_toVirtualLink A).trans hG)⟩
  · rintro ⟨A, h1, rfl⟩
    exact ⟨linkGaussEquiv A, (virtualLinkEquiv_toVirtualLink A).symm,
      (numCircles_linkGaussEquiv A).trans h1⟩

end Published3.Links.GaussDiagrams
