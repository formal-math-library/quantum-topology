import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.LinkHomology.BracketSymmetry
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.DiagramEquivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.Reindex

/-!
# Khovanov spectra of isomorphic codes

Isomorphic planar codes differ by a renumbering of the crossings. It carries a Khovanov functor to
the renumbered one and a spatial refinement to one with homeomorphic realisation, so the Khovanov
spectra are stably equivalent.
-/

noncomputable section

namespace Canon.LinkHomology

open UnorientedDiagram

variable {D D' : LinkDiagram} (M : SlotMatch D.toUnorientedDiagram D'.toUnorientedDiagram)

theorem stateEquiv_vertexState (hf : M.flips = false) (v : CubeVertex D'.numCrossings) :
    M.stateEquiv (vertexState (reindexVertex M.crossing v)) = vertexState v := by
  refine Finset.ext fun c => ?_
  obtain ⟨c, rfl⟩ := M.crossing.surjective c
  rw [M.mem_stateEquiv]
  refine Iff.trans ?_ (by simp [vertexState] : v (M.crossing c) = true ↔ _)
  simp only [hf, iff_true]
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem circleThrough_slot_iff (hshift : ∀ c, M.shift c = 0) (B : Finset (Fin D.numCrossings))
    (x y : Fin D.numCrossings × Fin 4) :
    D'.circleThrough (M.stateEquiv B) (M.crossing x.1, x.2) =
        D'.circleThrough (M.stateEquiv B) (M.crossing y.1, y.2) ↔
      D.circleThrough B x = D.circleThrough B y := by
  have h : D'.circleOf _ (M.point (.inl x)) = D'.circleOf _ (M.point (.inl y)) ↔
      D.circleOf B (.inl x) = D.circleOf B (.inl y) := M.circleOf_point_iff B (.inl x) (.inl y)
  simpa [SlotMatch.point, SlotMatch.slot_apply, circleOf, hshift] using h

/-- A renumbering that keeps the numbers of positive and of negative crossings carries the
Khovanov functors of a diagram to those of the renumbered diagram. -/
theorem IsKhovanovFunctor.reindex (hf : M.flips = false) (hshift : ∀ c, M.shift c = 0)
    (hpos : D'.numPositive = D.numPositive) (hneg : D'.numNegative = D.numNegative)
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) {J : Set ℤ} {F : BurnsideCubeFunctor D.numCrossings}
    {P : Bool} (hF : IsKhovanovFunctor D J F P) :
    IsKhovanovFunctor D' J (F.reindex M.crossing) P := by
  obtain ⟨gen, hedge, hface⟩ := hF
  let f := reindexVertex M.crossing
  let G := M.generatorEquiv (Equiv.refl _)
  have hst : ∀ v, M.stateEquiv (vertexState (f v)) = vertexState v := stateEquiv_vertexState M hf
  have hsub : ∀ (v : CubeVertex D'.numCrossings) (g : KhovanovGenerator D.toUnorientedDiagram),
      g.state = vertexState (f v) ∧ KhovanovGenerator.quantumDegree (D := D) g ∈ J ↔
        (G g).state = vertexState v ∧ KhovanovGenerator.quantumDegree (D := D') (G g) ∈ J := by
    intro v g
    have hc : (G g).state.card = g.state.card := by
      simp [G, M.generatorEquiv_state, SlotMatch.stateEquiv, hf]
    have hd : (G g).bracketDegree = g.bracketDegree :=
      congrArg₂ (· + ·) (M.sum_degree_label _ g) (congrArg _ hc)
    have hq : KhovanovGenerator.quantumDegree (D := D') (G g) =
        KhovanovGenerator.quantumDegree (D := D) g := by
      rw [KhovanovGenerator.quantumDegree, KhovanovGenerator.quantumDegree, hd, hpos, hneg]
    rw [hq, M.generatorEquiv_state, ← hst v, M.stateEquiv.injective.eq_iff]
  refine ⟨fun v => (gen (f v)).trans (G.subtypeEquiv (hsub v)), fun u v h hc x y => ?_, ?_⟩
  · have hcard : ∀ v, (vertexState (f v)).card = (vertexState v).card := fun v => by
      conv_rhs => rw [← hst v]
      simp [SlotMatch.stateEquiv, hf]
    refine (hedge (f u) (f v) (f.strictMono h) (by rw [hcard, hcard, hc]) x y).trans
      (if_congr ?_ rfl rfl)
    have key : khovanovDifferential ℤ D' (Pi.single (G (gen (f v) y).1) 1) (G (gen (f u) x).1) =
        _ := (bracketDifferential_single (0 : ℤ) 0 _ _).trans
      (M.differentialCoeff_of_not_flips (0 : ℤ) 0 hf hD hD' (gen (f v) y).1 (gen (f u) x).1)
    show _ ↔
      khovanovDifferential ℤ D' (Pi.single (G (gen (f v) y).1) 1) (G (gen (f u) x).1) ≠ 0
    rw [key, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (by decide)),
      ← bracketDifferential_single (0 : ℤ) 0]
    rfl
  · intro u v v' w huv hvw huv' hv'w i i' hv hv' hu hlad p q hpq s hs
    obtain ⟨i, rfl⟩ := M.crossing.surjective i
    obtain ⟨i', rfl⟩ := M.crossing.surjective i'
    have hins : ∀ a B, M.stateEquiv (insert a B) = insert (M.crossing a) (M.stateEquiv B) :=
      fun a B => by simp [SlotMatch.stateEquiv, hf, Finset.map_insert]
    rw [← hst v, ← hst w, ← hins, M.stateEquiv.injective.eq_iff] at hv
    rw [← hst v', ← hst w, ← hins, M.stateEquiv.injective.eq_iff] at hv'
    rw [← hst u, ← hst w, ← hins, ← hins, M.stateEquiv.injective.eq_iff] at hu
    have hlad' : IsLadybug D.toUnorientedDiagram (vertexState (f w)) i i' := by
      obtain ⟨hne, hi, hi', h₁, h₂, h₃, h₄⟩ := hlad
      rw [← hst w] at hi hi' h₁ h₂ h₃ h₄
      rw [← hins] at h₄
      refine ⟨fun e => hne (e ▸ rfl), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [M.mem_stateEquiv, hf] using hi
      · simpa [M.mem_stateEquiv, hf] using hi'
      · exact (circleThrough_slot_iff M hshift _ _ _).1 h₁
      · exact (circleThrough_slot_iff M hshift _ _ _).1 h₂
      · exact (circleThrough_slot_iff M hshift _ _ _).1 h₃
      · exact fun e => h₄ ((circleThrough_slot_iff M hshift _ (i', 0) (i', 2)).2 e)
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ ladybugSlots P i, s = (M.crossing t.1, t.2) := by
      cases P <;> simp_all [ladybugSlots]
    have hlabel : ∀ g, (G g).label (D'.circleThrough (G g).state (M.crossing t.1, t.2)) =
        g.label (D.circleThrough g.state t) := fun g => by
      have h := M.generatorEquiv_label (Equiv.refl _) g (.inl t)
      simpa [SlotMatch.point, SlotMatch.slot_apply, circleOf, hshift, G,
        M.generatorEquiv_state] using h
    exact (hlabel _).trans ((hface (f u) (f v) (f v') (f w) (f.strictMono huv) (f.strictMono hvw)
      (f.strictMono huv') (f.strictMono hv'w) i i' hv hv' hu hlad' p q hpq t ht).trans
        (hlabel _).symm)

/-- Isomorphic planar codes have equivalent Khovanov spectra. -/
theorem haveEquivalentSpectra_of_isIso (h : D.IsIso D') (hD : D.IsPlanar) (left : Bool) (j : ℤ) :
    HaveEquivalentSpectra left j D D' := by
  have hD' : D'.IsPlanar := h.toUnoriented.isPlanar_iff.1 hD
  have hn : D'.numCrossings = D.numCrossings := h.toUnoriented.numCrossings_eq.symm
  have hpos := h.numPositive_eq.symm
  have hneg := h.numNegative_eq.symm
  obtain ⟨hfree, e, -, hedge⟩ := h
  let M : SlotMatch D.toUnorientedDiagram D'.toUnorientedDiagram :=
    { crossing := e
      shift := fun _ => 0
      free := finCongr hfree
      flips := false
      shift_mod := fun _ => rfl
      edge_eq := fun x => by simpa [Prod.map] using hedge x }
  obtain ⟨F, hF⟩ := exists_isKhovanovFunctor_pair hD {j} left
  obtain ⟨r⟩ := nonempty_spatialRefinement F (Nat.le_succ D.numCrossings)
  refine ⟨F, hF, _, r, F.reindex e, hF.reindex M rfl (fun _ => rfl) hpos hneg hD hD', _,
    r.reindex e, Nat.lt_succ_self _, Nat.lt_succ_iff.2 hn.le, ?_⟩
  refine ⟨(D.numCrossings + 1 : ℕ) + D.numNegative, 0, 0, ?_, ?_,
    (r.areBasedHomotopyEquivalent_reindex e).symm.suspension 0⟩
  · show ((0 : ℕ) : ℤ) = ((D.numCrossings + 1 : ℕ) : ℤ) + D.numNegative -
      (((D.numCrossings + 1 : ℕ) : ℤ) + D.numNegative)
    simp
  · show ((0 : ℕ) : ℤ) = ((D.numCrossings + 1 : ℕ) : ℤ) + D.numNegative -
      (((D.numCrossings + 1 : ℕ) : ℤ) + D'.numNegative)
    simp [hneg]

end Canon.LinkHomology

end
