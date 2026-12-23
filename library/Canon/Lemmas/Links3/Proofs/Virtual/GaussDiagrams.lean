import Canon.GaussDiagram.VirtualMoves
import Canon.Lemmas.SharedLemmasB.Proofs.VirtualLinks
import Canon.Lemmas.GaussDiagram.PlaneDiagram
import Canon.Bridge.Proofs.Virtual.PlaneDiagram
import Canon.Other.Proofs.Lemmas.Knot.GaussCodeIso
import Canon.Other.Proofs.Lemmas.Knot.GaussMovesLift
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode

/-!
# Gauss diagrams and their moves

`Canon.GaussDiagram` stores the successor map of the arrow ends and the number of circles without
ends.  Here it is compared with the two official forms of a Gauss diagram: `LinkGaussDiagram`, on
unnumbered circles, and `GaussDiagramB n`, on `n` numbered circles.

## Main results

* `numCircles_linkGaussEquiv`: the number of circles.
* `virtualSetoid_toSuccessor_iff`, `virtualSetoid_iff`: the equivalence that the moves generate.
* `exists_virtualKnot_equiv`: virtual knots.
* `virtualStep_iff`: a single move.
* `isIso_gaussDiagram_iff`: the Gauss diagram of a link diagram.
-/

open Function GaussDiagramB SharedLemmasB
open scoped Manifold

namespace Published3.Links.GaussDiagrams

variable {n : ℕ}

/-! ### The number of circles -/

/-- The Gauss diagrams on unnumbered circles, with the tails of the arrows marked by `false` and by
`true`. -/
def linkGaussEquiv : LinkGaussDiagram ≃ Canon.GaussDiagram where
  toFun := successorForm
  invFun G := ⟨G.numArrows, (endFlip G.numArrows).symm.permCongr G.next,
    fun a => if G.isPositive a then 1 else -1, G.numEmptyCircles⟩
  left_inv A := successorForm_injective <| by
    simp only [successorForm, Canon.GaussDiagram.mk.injEq, heq_eq_eq, true_and]
    refine ⟨?_, funext fun a => ?_⟩
    · ext x <;> simp
    · rcases Int.units_eq_one_or (A.sign a) with h | h <;> simp [h]
  right_inv G := by
    obtain ⟨a, k, f, s⟩ := G
    simp only [successorForm, Canon.GaussDiagram.mk.injEq, heq_eq_eq, true_and]
    refine ⟨?_, funext fun a => ?_⟩
    · ext x <;> simp
    · by_cases h : s a = true <;> simp [h]

/-- **The number of circles.**  A Gauss diagram has as many circles in both forms. -/
theorem numCircles_linkGaussEquiv (A : LinkGaussDiagram) :
    (linkGaussEquiv A).numCircles = A.numCircles :=
  numCircles_successorForm A

/-! ### Virtual equivalence -/

/-- **Virtual equivalence.**  Two Gauss diagrams on `n` circles are virtually equivalent exactly if
their successor forms are. -/
theorem virtualSetoid_toSuccessor_iff (G G' : GaussDiagramB n) :
    Canon.GaussDiagram.virtualSetoid G.toSuccessor G'.toSuccessor ↔ G.VirtualEquiv G' :=
  ⟨virtualEquiv_of_toSuccessor, VirtualEquiv.toSuccessor⟩

/-- The virtually equivalent diagrams given by successor maps are the successor forms of virtually
equivalent diagrams on the same number of numbered circles. -/
theorem virtualSetoid_iff (H H' : Canon.GaussDiagram) :
    Canon.GaussDiagram.virtualSetoid H H' ↔ ∃ (n : ℕ) (G G' : GaussDiagramB n),
      G.toSuccessor = H ∧ G'.toSuccessor = H' ∧ G.VirtualEquiv G' := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ : ∃ n, H.numCircles = n := ⟨_, rfl⟩
    obtain ⟨G', rfl⟩ := exists_toSuccessor_eq H'
      ((Canon.GaussDiagram.IsVirtuallyEquivalent.numCircles_eq h).symm.trans hn)
    obtain ⟨G, rfl⟩ := exists_toSuccessor_eq H hn
    exact ⟨n, G, G', rfl, rfl, virtualEquiv_of_toSuccessor h⟩
  · rintro ⟨n, G, G', rfl, rfl, h⟩
    exact h.toSuccessor

/-- **Virtual knots.**  The virtual knots agree, and a Gauss diagram on one circle has the same
virtual knot in both. -/
theorem exists_virtualKnot_equiv :
    ∃ e : Virtual.VirtualKnot ≃ Canon.VirtualKnot, ∀ G : GaussDiagramB 1,
      (e (.ofDiagram G)).toVirtualLink = G.toSuccessor.toVirtualLink :=
  SharedLemmasB.exists_virtualKnot_equiv

/-! ### Single moves -/

section Iso

variable {A A' B B' : Canon.GaussDiagram}

/-- Isomorphisms of Gauss diagrams compose. -/
theorem isIso_trans {C : Canon.GaussDiagram} (h : A.IsIso B) (h' : B.IsIso C) : A.IsIso C := by
  obtain ⟨hf, e, hp, hn⟩ := h
  obtain ⟨hf', e', hp', hn'⟩ := h'
  exact ⟨hf.trans hf', e.trans e', fun a => (hp' _).trans (hp a), fun x =>
    (hn' (Prod.map e id x)).trans (congrArg (Prod.map e' id) (hn x))⟩

/-- What is erased from a Gauss diagram can be erased from an isomorphic one. -/
theorem isErasure_of_equiv {S : Finset (Fin A.numArrows)} (h : A.IsErasure B S)
    (hc : A'.numCircles = A.numCircles) (e : Fin A.numArrows ≃ Fin A'.numArrows)
    (hp : ∀ a, A'.isPositive (e a) = A.isPositive a)
    (hn : ∀ x, A'.next (Prod.map e id x) = Prod.map e id (A.next x)) :
    A'.IsErasure B (S.map e.toEmbedding) := by
  obtain ⟨hB, f, hr, hs, hk⟩ := h
  have hit : ∀ k x, A'.next^[k] (Prod.map e id x) = Prod.map e id (A.next^[k] x) := fun k x =>
    ((show Semiconj (Prod.map e id) A.next A'.next from fun x => (hn x).symm).iterate_right k
      x).symm
  refine ⟨hB.trans hc.symm, f.trans e.toEmbedding, fun a => ?_, fun a => ?_, fun x => ?_⟩
  · obtain ⟨a, rfl⟩ := e.surjective a
    simpa using hr a
  · exact (hs a).trans (hp (f a)).symm
  · obtain ⟨k, hk0, hk1, hk2⟩ := hk x
    refine ⟨k, hk0, (hit k (Prod.map f id x)).trans (congrArg _ hk1), fun j h0 h1 => ?_⟩
    have hj : A'.next^[j] (Prod.map (f.trans e.toEmbedding) id x) =
        Prod.map e id (A.next^[j] (Prod.map f id x)) := hit j (Prod.map f id x)
    rw [hj]
    exact Finset.mem_map_of_mem e.toEmbedding (hk2 j h0 h1)

/-- A diagram isomorphic to the result of an erasure is a result of the same erasure. -/
theorem isErasure_of_isIso {S : Finset (Fin A.numArrows)} (h : A.IsErasure B S)
    (i : B.IsIso B') : A.IsErasure B' S := by
  have hc := i.numCircles_eq
  obtain ⟨hB, f, hr, hs, hk⟩ := h
  obtain ⟨-, e, hp, hn⟩ := i
  refine ⟨hc.symm.trans hB, e.symm.toEmbedding.trans f, fun a => ?_, fun a => ?_, fun x => ?_⟩
  · rw [← hr a]
    exact ⟨fun ⟨b, hb⟩ => ⟨e.symm b, hb⟩, fun ⟨b, hb⟩ => ⟨e b, by simpa using hb⟩⟩
  · obtain ⟨a, rfl⟩ := e.surjective a
    simpa [hp] using hs a
  · obtain ⟨x, rfl⟩ := (e.prodCongr (Equiv.refl Bool)).surjective x
    obtain ⟨k, hk0, hk1, hk2⟩ := hk x
    have hx : Prod.map (e.symm.toEmbedding.trans f) id (Prod.map e id x) = Prod.map f id x := by
      simp [Prod.map]
    refine ⟨k, hk0, ?_, fun j h0 h1 => ?_⟩
    · refine (congrArg _ hx).trans (hk1.trans ?_)
      refine Eq.trans ?_ (congrArg (Prod.map (e.symm.toEmbedding.trans f) id) (hn x)).symm
      simp [Prod.map]
    · refine (congrArg (fun y => (A.next^[j] y).1 ∈ S) hx).mpr (hk2 j h0 h1)

/-- Isomorphic diagrams have the same first moves. -/
theorem isFirstMove_congr (h : A.IsFirstMove B) (i : A.IsIso A') (j : B.IsIso B') :
    A'.IsFirstMove B' := by
  have hc := i.numCircles_eq
  obtain ⟨a, b, hab, hE⟩ := h
  obtain ⟨-, e, hp, hn⟩ := i
  refine ⟨e a, b, (hn (a, b)).trans (congrArg _ hab), ?_⟩
  simpa using isErasure_of_isIso (isErasure_of_equiv hE hc.symm e hp hn) j

/-- Isomorphic diagrams have the same second moves. -/
theorem isSecondMove_congr (h : A.IsSecondMove B) (i : A.IsIso A') (j : B.IsIso B') :
    A'.IsSecondMove B' := by
  have hc := i.numCircles_eq
  obtain ⟨a, a', hne, hs, ht, hh, hE⟩ := h
  obtain ⟨-, e, hp, hn⟩ := i
  refine ⟨e a, e a', e.injective.ne hne, by rwa [hp, hp],
    ht.imp (fun h => (hn (a, true)).trans (congrArg _ h))
      fun h => (hn (a', true)).trans (congrArg _ h),
    hh.imp (fun h => (hn (a, false)).trans (congrArg _ h))
      fun h => (hn (a', false)).trans (congrArg _ h), ?_⟩
  simpa using isErasure_of_isIso (isErasure_of_equiv hE hc.symm e hp hn) j

/-- Isomorphic diagrams have the same third moves. -/
theorem isThirdMove_congr (h : A.IsThirdMove B) (i : A.IsIso A') (j : B.IsIso B') :
    A'.IsThirdMove B' := by
  obtain ⟨a, b, c, hab, hbc, hac, oT, oM, oB, hT, hM, hB, h1, h2, hf', e', hp', hn'⟩ := h
  obtain ⟨hf, e, hp, hn⟩ := i
  obtain ⟨hg, g, hq, hm⟩ := j
  have hif : ∀ (o : Bool) (x y : Fin A.numArrows × Bool),
      (if o then A.next x = y else A.next y = x) →
        if o then A'.next (Prod.map e id x) = Prod.map e id y
          else A'.next (Prod.map e id y) = Prod.map e id x := by
    rintro (_ | _) x y h
    · exact (hn y).trans (congrArg _ h)
    · exact (hn x).trans (congrArg _ h)
  have hsw : ∀ x, A'.triangleSwap (e a) (e b) (e c) (Prod.map e id x) =
      Prod.map e id (A.triangleSwap a b c x) := fun x => by
    have he : Injective (Prod.map e id : Fin A.numArrows × Bool → _) :=
      e.injective.prodMap injective_id
    simp only [Canon.GaussDiagram.triangleSwap, Equiv.Perm.mul_apply, he.map_swap]
    rfl
  refine ⟨e a, e b, e c, e.injective.ne hab, e.injective.ne hbc, e.injective.ne hac, oT, oM, oB,
    hif oT _ _ hT, hif oM _ _ hM, hif oB _ _ hB, by rwa [hp, hp], by rwa [hp, hp],
    (hf.symm.trans hf').trans hg, e.symm.trans (e'.trans g), fun x => ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    simpa [hp] using (hq _).trans (hp' x)
  · obtain ⟨x, rfl⟩ := (e.prodCongr (Equiv.refl Bool)).surjective x
    have key : (A'.triangleSwap (e a) (e b) (e c) * A'.next * A'.triangleSwap (e a) (e b) (e c))
        (Prod.map e id x) =
        Prod.map e id ((A.triangleSwap a b c * A.next * A.triangleSwap a b c) x) := by
      simp only [Equiv.Perm.mul_apply, hsw, hn]
    have hx : ∀ y : Fin A.numArrows × Bool, Prod.map (e.symm.trans (e'.trans g)) id
        (Prod.map e id y) = Prod.map g id (Prod.map e' id y) := fun y => by simp [Prod.map]
    refine (congrArg B'.next (hx x)).trans ((hm _).trans ?_)
    refine (congrArg (Prod.map g id) (hn' x)).trans ?_
    exact (hx _).symm.trans (congrArg _ key.symm)

/-- The exchange of the ends in a third move is its own inverse. -/
theorem triangleSwap_mul_self (G : Canon.GaussDiagram) {a b c : Fin G.numArrows} (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) : G.triangleSwap a b c * G.triangleSwap a b c = 1 := by
  have h12 : Commute (Equiv.swap (a, true) (b, true)) (Equiv.swap (a, false) (c, true)) :=
    (Equiv.Perm.disjoint_swap_swap (by simp [hab, hac, hbc])).commute
  have h13 : Commute (Equiv.swap (a, true) (b, true)) (Equiv.swap (b, false) (c, false)) :=
    (Equiv.Perm.disjoint_swap_swap (by simp [hab, hbc])).commute
  have h23 : Commute (Equiv.swap (a, false) (c, true)) (Equiv.swap (b, false) (c, false)) :=
    (Equiv.Perm.disjoint_swap_swap (by simp [hab, hac, hbc])).commute
  rw [Canon.GaussDiagram.triangleSwap, ← pow_two, (h13.mul_left h23).mul_pow, h12.mul_pow, pow_two,
    pow_two, pow_two, Equiv.swap_mul_self, Equiv.swap_mul_self, Equiv.swap_mul_self, one_mul,
    one_mul]

/-- A third move is undone by a third move on the same three arrows. -/
theorem isThirdMove_symm (h : A.IsThirdMove B) : B.IsThirdMove A := by
  obtain ⟨a, b, c, hab, hbc, hac, oT, oM, oB, hT, hM, hB, h1, h2, hI⟩ := h
  have hs := triangleSwap_mul_self A hab hbc hac
  have e1 : A.triangleSwap a b c (a, true) = (b, true) := by
    simp [Canon.GaussDiagram.triangleSwap, Equiv.swap_apply_def, hac]
  have e2 : A.triangleSwap a b c (a, false) = (c, true) := by
    simp [Canon.GaussDiagram.triangleSwap, Equiv.swap_apply_def, hab, hac, hac.symm, hbc.symm]
  have e3 : A.triangleSwap a b c (b, false) = (c, false) := by
    simp [Canon.GaussDiagram.triangleSwap, Equiv.swap_apply_def, hac.symm]
  let K : Canon.GaussDiagram := { A with
    next := A.triangleSwap a b c * A.next * A.triangleSwap a b c }
  have key (o : Bool) (x y) (hxy : A.triangleSwap a b c x = y)
      (h : if o then A.next x = y else A.next y = x) :
      if !o then K.next x = y else K.next y = x := by
    have hy : A.triangleSwap a b c y = x := by
      rw [← hxy, ← Equiv.Perm.mul_apply, hs, Equiv.Perm.one_apply]
    have hK (v) : K.next v = A.triangleSwap a b c (A.next (A.triangleSwap a b c v)) := rfl
    cases o
    · exact (hK x).trans ((congrArg _ ((congrArg _ hxy).trans h)).trans hxy)
    · exact (hK y).trans ((congrArg _ ((congrArg _ hy).trans h)).trans hy)
  have hK : K.IsThirdMove A := ⟨a, b, c, hab, hbc, hac, !oT, !oM, !oB, key oT _ _ e1 hT,
    key oM _ _ e2 hM, key oB _ _ e3 hB, Bool.not_inj_iff.trans h1, Bool.not_inj_iff.trans h2, by
      have h : A.triangleSwap a b c * (A.triangleSwap a b c * A.next * A.triangleSwap a b c) *
          A.triangleSwap a b c = A.next := by
        rw [mul_assoc, mul_assoc, hs, mul_one, ← mul_assoc, hs, one_mul]
      exact (congrArg (fun f => Canon.GaussDiagram.IsIso ⟨A.numArrows, A.numEmptyCircles, f,
        A.isPositive⟩ A) h).mpr (Canon.GaussDiagram.isIso_refl A)⟩
  exact isThirdMove_congr hK hI (Canon.GaussDiagram.isIso_refl _)

end Iso

/-- The exchange of the ends of a triangle on the words of the circles. -/
def triangleExchange (G : GaussDiagramB n) {a b c : Fin G.arrows} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : GaussDiagramB n where
  arrows := G.arrows
  circle i := (G.circle i).map (triangleSwap a b c)
  nodup i := by
    obtain ⟨m, hm⟩ := exists_list_eq_cycle (G.circle i)
    have h := G.nodup i
    rw [hm] at h ⊢
    exact h.map (triangleSwap a b c).injective
  mem_iff e := by
    obtain ⟨i, hi⟩ := G.mem_iff (triangleSwap a b c e)
    refine ⟨i, fun j => Cycle.mem_map.trans ⟨?_, fun hj =>
      ⟨_, (hi j).2 hj, triangleSwap_triangleSwap hab hac hbc e⟩⟩⟩
    rintro ⟨v, hv, rfl⟩
    exact (hi j).1 ((triangleSwap_triangleSwap hab hac hbc v).symm ▸ hv)
  sign := G.sign

/-- A reducing step between successor forms is a renumbering, or a move followed by one. -/
theorem exists_move_of_virtualStep {G G' : GaussDiagramB n}
    (h : G.toSuccessor.VirtualStep G'.toSuccessor) :
    G.Iso G' ∨ ∃ H, G.IsVirtualReidemeisterMove H ∧ H.Iso G' := by
  have hsucc : ∀ (x y : Fin G.arrows × Bool),
      G.toSuccessor.next (endFlip _ x) = endFlip _ y → G.next x = y := fun x y hxy =>
    (endFlip G.arrows).injective ((G.toSuccessor_next x).symm.trans hxy)
  rcases h with h | ⟨a, b, hab, hE⟩ | ⟨a, a', hne, hs, ht, hh, hE⟩ | h
  · exact Or.inl (iso_of_isIso_toSuccessor h)
  · obtain ⟨H, ι, hr, hsub, hiso⟩ := exists_subdiagram_iso hE
    refine Or.inr ⟨H, Or.inr (Or.inl ⟨a, ι, fun x => by simpa using hr x, ?_, hsub⟩), hiso⟩
    cases b
    · exact Or.inr (hsucc (head a) (tail a) hab)
    · exact Or.inl (hsucc (tail a) (head a) hab)
  · obtain ⟨H, ι, hr, hsub, hiso⟩ := exists_subdiagram_iso hE
    refine Or.inr ⟨H, Or.inr (Or.inr (Or.inl ⟨a, a', ι, hne, fun x => by simpa using hr x, ?_,
      ht.imp (hsucc (tail a) (tail a')) (hsucc (tail a') (tail a)),
      hh.imp (hsucc (head a) (head a')) (hsucc (head a') (head a)), hsub⟩)), hiso⟩
    rcases Int.units_eq_one_or (G.sign a) with h1 | h1 <;>
      rcases Int.units_eq_one_or (G.sign a') with h2 | h2 <;> simp [h1, h2] at hs ⊢
  · obtain ⟨a, b, c, hab, hbc, hac, oT, oM, oB, hT, hM, hB, h1, h2, hiso⟩ := h
    have hfol : ∀ (d : Bool) (u : ℤˣ) (x y : Fin G.arrows × Bool), u = (if d then 1 else -1) →
        (if d then G.toSuccessor.next (endFlip _ x) = endFlip _ y
          else G.toSuccessor.next (endFlip _ y) = endFlip _ x) → G.Follows u x y := by
      rintro (_ | _) u x y rfl hd
      · exact Or.inr ⟨by simp, hsucc y x hd⟩
      · exact Or.inl ⟨by simp, hsucc x y hd⟩
    have hu : (if oB then 1 else -1) * G.sign a * G.sign c = (if oT then 1 else -1) ∧
        (if oB then 1 else -1) * G.sign a * G.sign b = (if oM then 1 else -1) := by
      rcases Int.units_eq_one_or (G.sign a) with ha | ha <;>
        rcases Int.units_eq_one_or (G.sign b) with hb | hb <;>
        rcases Int.units_eq_one_or (G.sign c) with hc | hc <;>
        cases oT <;> cases oM <;> cases oB <;> simp [ha, hb, hc] at h1 h2 ⊢
    have hc : ∀ i, (triangleExchange G hab hac hbc).circle i = (G.circle i).map
        (Prod.map (Equiv.refl (Fin G.arrows)) id ∘ triangleSwap a b c) := fun _ => rfl
    refine Or.inr ⟨triangleExchange G hab hac hbc, Or.inl (Or.inr (Or.inr ⟨a, b, c,
      if oB then 1 else -1, Equiv.refl _, hab, hac, hbc, hfol oT _ _ _ hu.1 hT,
      hfol oM _ _ _ hu.2 hM, hfol oB _ _ _ rfl hB, hc, fun _ => rfl⟩)), ?_⟩
    exact iso_of_isIso_toSuccessor (isIso_trans
      (isIso_toSuccessor_triangle (G' := triangleExchange G hab hac hbc) hab hac hbc
        (Equiv.refl _) hc fun _ => rfl).symm hiso)

/-- **A single move.**  Up to the numbering of the circles and the arrows, two Gauss diagrams differ
by one move exactly if their successor forms do. -/
theorem virtualStep_iff (G G' : GaussDiagramB n) :
    (G.toSuccessor.VirtualStep G'.toSuccessor ∨ G'.toSuccessor.VirtualStep G.toSuccessor) ↔
      G.Iso G' ∨ ∃ H H', G.Iso H ∧ H.IsVirtualReidemeisterMove H' ∧ H'.Iso G' := by
  have hrefl : ∀ K : GaussDiagramB n, K.Iso K := fun K =>
    iso_of_isIso_toSuccessor K.toSuccessor.isIso_refl
  have hsymm : ∀ {K K' : GaussDiagramB n}, K.Iso K' → K'.Iso K := fun h =>
    iso_of_isIso_toSuccessor (isIso_toSuccessor h).symm
  constructor
  · rintro (h | h)
    · exact (exists_move_of_virtualStep h).imp id fun ⟨H, hm, hi⟩ => ⟨G, H, hrefl G, hm, hi⟩
    · refine (exists_move_of_virtualStep h).imp hsymm fun ⟨H, hm, hi⟩ =>
        ⟨H, G', hsymm hi, ?_, hrefl G'⟩
      exact hm.symm
  · rintro (h | ⟨H, H', hi, h, hi'⟩)
    · exact Or.inl (Or.inl (isIso_toSuccessor h))
    · have i := (isIso_toSuccessor hi).symm
      have i' := isIso_toSuccessor hi'
      rcases h with (h | h | h) | h | h | h
      · exact Or.inr (Or.inr (Or.inl (isFirstMove_congr (isFirstMove_toSuccessor h) i' i)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          (isSecondMove_congr (isSecondMove_toSuccessor h) i' i))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr
          (isThirdMove_congr (isThirdMove_toSuccessor h) i i'))))
      · exact Or.inl (Or.inr (Or.inl (isFirstMove_congr (isFirstMove_toSuccessor h) i i')))
      · exact Or.inl (Or.inr (Or.inr (Or.inl
          (isSecondMove_congr (isSecondMove_toSuccessor h) i i'))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (isThirdMove_congr (isThirdMove_toSuccessor h) i' i))))

/-! ### The Gauss diagram of a link diagram -/

/-- **The Gauss diagram of a link diagram.**  Let the plane diagram `P` and the code `D` be the
projections of one link.  Then the Gauss diagrams isomorphic to that of `D` are the Gauss diagrams
of `P`, up to the numbering of the circles and the arrows. -/
theorem isIso_gaussDiagram_iff {P : Diagram.PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hP : P.IsProjectionOf L) {D : Canon.LinkDiagram} (hD : D.IsProjectionOf L.toPeriodOne)
    (G : GaussDiagramB n) :
    G.toSuccessor.IsIso D.gaussDiagram ↔ ∃ G', P.HasGaussDiagram G' ∧ G'.Iso G := by
  have key : ∀ G' : GaussDiagramB n, P.HasGaussDiagram G' →
      G'.toSuccessor.IsIso D.gaussDiagram := fun G' h => by
    have h1 := Canon.LinkDiagram.isIso_iff_gaussDiagram.1
      ((isProjectionOf_toSuccessor h hP).isIso hD)
    rwa [Canon.GaussDiagram.gaussDiagram_toLinkDiagram_eq] at h1
  constructor
  · intro h
    obtain ⟨G', ends, θ, hG'⟩ := P.exists_gaussDiagram fun i s _ _ => P.localWrithe (P i s) = 1
    have hG' : P.HasGaussDiagram G' := ⟨ends, θ, hG'⟩
    exact ⟨G', hG', iso_of_isIso_toSuccessor (isIso_trans (key G' hG') h.symm)⟩
  · rintro ⟨G', hG', hi⟩
    exact isIso_trans (isIso_toSuccessor hi).symm (key G' hG')

end Published3.Links.GaussDiagrams
