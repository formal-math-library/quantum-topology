import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.Tubes

/-!
# Pairs of points carried where the height is kept

A twin map is only known, and only matters, where it does not raise the height off the switched
crossings. A pair of points is carried there if these entries pass its tubes. Twins see no other
entries either, so the handle less the tube passes such a map between twins with its sign changed.

## Main definitions

* `LinkHomology.CarriesPairKept`.

## Main results

* `LinkHomology.CarriesPairKept.comp`, `LinkHomology.CarriesPairKept.congr`;
* `LinkHomology.CarriesPairKept.handleMinusTube_comp`;
* `LinkHomology.Twin.IsTwinMap.congr`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory
open VirtualTangleDiagram (ofLinkDiagram)

variable {k : Type*} [CommRing k] {D E H : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hE : (ofLinkDiagram E).IsPlanar} {hH : (ofLinkDiagram H).IsPlanar}

/-- Where the height off two sets of crossings does not rise, the entries of the matrix carry the
tubes at a pair of points to those at another pair. -/
structure CarriesPairKept (arc : Finset (Fin D.numCrossings)) (arc' : Finset (Fin E.numCrossings))
    (F : allStates k hD ⟶ allStates k hE) (p q : MarkedPoint D.toUnorientedDiagram)
    (p' q' : MarkedPoint E.toUnorientedDiagram) : Prop where
  /-- The handle at the first point. -/
  first : ∀ B C, restHeight arc' C ≤ restHeight arc B →
    tubeEnd k hD B p p ≫ F B C = (F B C ≫ tubeEnd k hE C p' p' : StateHom k hD hE B C)
  /-- The tube between the two. -/
  tube : ∀ B C, restHeight arc' C ≤ restHeight arc B →
    tubeEnd k hD B p q ≫ F B C = (F B C ≫ tubeEnd k hE C p' q' : StateHom k hD hE B C)
  /-- The handle at the second point. -/
  second : ∀ B C, restHeight arc' C ≤ restHeight arc B →
    tubeEnd k hD B q q ≫ F B C = (F B C ≫ tubeEnd k hE C q' q' : StateHom k hD hE B C)

variable {arc : Finset (Fin D.numCrossings)} {arc' : Finset (Fin E.numCrossings)}
  {arc'' : Finset (Fin H.numCrossings)} {F : allStates k hD ⟶ allStates k hE}
  {G : allStates k hE ⟶ allStates k hH} {p q p₁ q₁ : MarkedPoint D.toUnorientedDiagram}
  {p' q' p'₁ q'₁ : MarkedPoint E.toUnorientedDiagram}
  {p'' q'' : MarkedPoint H.toUnorientedDiagram}

/-- A matrix that carries a pair does so where the height is kept. -/
theorem CarriesPair.kept (h : CarriesPair F p q p' q') :
    CarriesPairKept arc arc' F p q p' q' := by
  classical
  have key : ∀ (α : ∀ B, StateHom k hD hD B B) (β : ∀ C, StateHom k hE hE C C),
      (Mat_.diagonal α : allStates k hD ⟶ allStates k hD) ≫ F = F ≫ Mat_.diagonal β →
      ∀ B C, α B ≫ F B C = (F B C ≫ β C : StateHom k hD hE B C) := fun α β e B C =>
    (Mat_.diagonal_comp α F B C).symm.trans
      ((congrFun (congrFun e B) C).trans (Mat_.comp_diagonal β F B C))
  exact ⟨fun B C _ => key _ _ h.first B C, fun B C _ => key _ _ h.tube B C,
    fun B C _ => key _ _ h.second B C⟩

namespace CarriesPairKept

/-- The points matter up to their circles in every state. -/
theorem congr (h : CarriesPairKept arc arc' F p q p' q')
    (hp : ∀ B, markedCircle p₁ B = markedCircle p B)
    (hq : ∀ B, markedCircle q₁ B = markedCircle q B)
    (hp' : ∀ C, markedCircle p'₁ C = markedCircle p' C)
    (hq' : ∀ C, markedCircle q'₁ C = markedCircle q' C) :
    CarriesPairKept arc arc' F p₁ q₁ p'₁ q'₁ := by
  refine ⟨fun B C hle => ?_, fun B C hle => ?_, fun B C hle => ?_⟩
  · rw [tubeEnd_congr (hp B) (hp B), tubeEnd_congr (hp' C) (hp' C)]
    exact h.first B C hle
  · rw [tubeEnd_congr (hp B) (hq B), tubeEnd_congr (hp' C) (hq' C)]
    exact h.tube B C hle
  · rw [tubeEnd_congr (hq B) (hq B), tubeEnd_congr (hq' C) (hq' C)]
    exact h.second B C hle

/-- The pair in the other order is carried as well. -/
theorem swap (h : CarriesPairKept arc arc' F p q p' q') :
    CarriesPairKept arc arc' F q p q' p' where
  first := h.second
  tube B C hle := by
    rw [tubeEnd_comm B q p, tubeEnd_comm C q' p']
    exact h.tube B C hle
  second := h.first

/-- Matrices that do not lower the height and carry pairs in turn where they keep it carry them
in one. -/
theorem comp (hF : CarriesPairKept arc arc' F p q p' q')
    (hG : CarriesPairKept arc' arc'' G p' q' p'' q'')
    (hF₀ : ∀ B A, restHeight arc' A < restHeight arc B → F B A = 0)
    (hG₀ : ∀ A C, restHeight arc'' C < restHeight arc' A → G A C = 0) :
    CarriesPairKept arc arc'' (F ≫ G) p q p'' q'' := by
  have key : ∀ {a b a' b' a'' b''}, (∀ B A, restHeight arc' A ≤ restHeight arc B →
      tubeEnd k hD B a b ≫ F B A = (F B A ≫ tubeEnd k hE A a' b' : StateHom k hD hE B A)) →
      (∀ A C, restHeight arc'' C ≤ restHeight arc' A →
        tubeEnd k hE A a' b' ≫ G A C =
          (G A C ≫ tubeEnd k hH C a'' b'' : StateHom k hE hH A C)) →
      ∀ B C, restHeight arc'' C ≤ restHeight arc B →
        tubeEnd k hD B a b ≫ (F ≫ G) B C =
          ((F ≫ G) B C ≫ tubeEnd k hH C a'' b'' : StateHom k hD hH B C) := by
    intro a b a' b' a'' b'' e₁ e₂ B C hle
    have eq : (F ≫ G) B C = (∑ A : Finset (Fin E.numCrossings),
        (F B A ≫ G A C : StateHom k hD hH B C)) := Mat_.comp_apply F G B C
    rw [eq, Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun A _ => ?_
    rcases lt_trichotomy (restHeight arc' A) (restHeight arc B) with hA | hA | hA
    · rw [hF₀ B A hA]
      simp
    · rw [← Category.assoc, e₁ B A hA.le, Category.assoc, e₂ A C (hle.trans hA.ge),
        Category.assoc]
    · rw [hG₀ A C (hle.trans_lt hA)]
      simp
  exact ⟨key hF.first hG.first, key hF.tube hG.tube, key hF.second hG.second⟩

/-- The handle less the tube passes the kept entries with its sign changed. -/
theorem handleMinusTube_comp (h : CarriesPairKept arc arc' F p q p' q')
    {B : Finset (Fin D.numCrossings)} {C : Finset (Fin E.numCrossings)}
    (hle : restHeight arc' C ≤ restHeight arc B) :
    (handleMinusTube k hD p q ≫ F) B C = (-(F ≫ handleMinusTube k hE q' p')) B C := by
  rw [← Preadditive.comp_neg, ← handleMinusTube_swap]
  refine (Mat_.diagonal_comp (fun B => tubeEnd k hD B p p - tubeEnd k hD B p q) F B C).trans
    (Eq.trans ?_
      (Mat_.comp_diagonal (fun C => tubeEnd k hE C p' p' - tubeEnd k hE C p' q') F B C).symm)
  rw [Preadditive.sub_comp, Preadditive.comp_sub, h.first B C hle, h.tube B C hle]

end CarriesPairKept

namespace Twin

variable {D' E' : LinkDiagram} {hD' : (ofLinkDiagram D').IsPlanar}
  {hE' : (ofLinkDiagram E').IsPlanar} {τ : Twin D D'} {τ' : Twin E E'}
  {F' : allStates k hD' ⟶ allStates k hE'}

/-- Whether two matrices are twins depends on the first only where it does not raise the
height. -/
theorem IsTwinMap.congr (h : IsTwinMap τ τ' k F F') {F₁ : allStates k hD ⟶ allStates k hE}
    (e : ∀ B C, restHeight τ'.arc C ≤ restHeight τ.arc B → F₁ B C = F B C) :
    IsTwinMap τ τ' k F₁ F' := by
  obtain ⟨ε, hε⟩ := h.agrees
  refine ⟨fun B C hlt => (e B C hlt.le).trans (h.eq_zero B C hlt), h.eq_zero',
    fun B C hB he hC => (e B C he.le).trans (h.balanced B C hB he hC), ε, fun B C hB he => ?_⟩
  rw [e B C he.le]
  exact hε B C hB he

end Twin

end Canon.LinkHomology

end
