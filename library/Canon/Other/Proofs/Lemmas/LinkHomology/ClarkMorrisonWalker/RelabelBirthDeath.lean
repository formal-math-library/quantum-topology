import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.CarriedSteps
import Canon.Other.Proofs.Lemmas.LinkHomology.MorseMoves
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Movie

/-!
# The maps of relabellings, births and deaths

These steps have disoriented chain maps, of degree zero for a relabelling and one for a birth or a
death. The sign of a relabelling is changed by an edge as the sign of the edge is.

## Main results

* `MovieStep.exists_isDisorientedStepMap_relabel`, `MovieStep.exists_isDisorientedStepMap_birth`,
  `MovieStep.exists_isDisorientedStepMap_death`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology Function Sum CategoryTheory

variable {D D' : LinkDiagram}

/-- The edge signs at the two sides of a relabelling differ by its signs at the ends. -/
theorem relabelSign_mul_edgeSign (M : D.Relabelling D') {B C : Finset (Fin D.numCrossings)}
    (h : IsEdge B C) :
    MovieStep.relabelSign M.crossing B * edgeSign D' (B.image M.crossing) (C.image M.crossing) =
      edgeSign D B C * MovieStep.relabelSign M.crossing C := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1
    (show (C \ B).card = 1 by rw [Finset.card_sdiff_of_subset h.1, h.2]; omega)
  have hdis : ∀ x, x ≠ c → (IsDisorientedAt D B x ↔ IsDisorientedAt D C x) := fun x hx => by
    have : x ∈ B ↔ x ∈ C := ⟨fun hB => h.1 hB, fun hC => by_contra fun hB =>
      hx (Finset.mem_singleton.1 (hc ▸ Finset.mem_sdiff.2 ⟨hC, hB⟩))⟩
    simp [IsDisorientedAt, this]
  have hflip : IsDisorientedAt D C c ↔ ¬IsDisorientedAt D B c := by
    have := Finset.mem_sdiff.1 (hc.symm ▸ Finset.mem_singleton_self c : c ∈ C \ B)
    cases hp : D.isPositive c <;> simp [IsDisorientedAt, this.1, this.2, hp]
  set S := (Finset.univ.filter (IsDisorientedAt D B)).erase c
  have hS : S = (Finset.univ.filter (IsDisorientedAt D C)).erase c := by
    ext x
    by_cases hx : x = c <;> simp [S, hx, hdis]
  have hlater : edgeSign D B C = (-1) ^ (S.filter fun b => c < b).card := by
    rw [edgeSign, laterDisoriented, hc, Finset.sum_singleton]
    refine congrArg (fun s => (-1 : ℤ) ^ Finset.card s) (Finset.ext fun x => ?_)
    simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
    exact ⟨fun hx => ⟨⟨(ne_of_lt hx.1).symm, hx.2⟩, hx.1⟩, fun hx => ⟨hx.2, hx.1.2⟩⟩
  have hlater' : edgeSign D' (B.image M.crossing) (C.image M.crossing) =
      (-1) ^ ((S.map M.crossing.toEmbedding).filter fun b => M.crossing c < b).card := by
    rw [edgeSign, laterDisoriented, ← Finset.image_sdiff _ _ M.crossing.injective, hc,
      Finset.image_singleton, Finset.sum_singleton]
    refine congrArg (fun s => (-1 : ℤ) ^ Finset.card s) (Finset.ext fun y => ?_)
    obtain ⟨x, rfl⟩ := M.crossing.surjective y
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_apply_apply, Finset.mem_erase]
    have hx : IsDisorientedAt D' (B.image M.crossing) (M.crossing x) ↔ IsDisorientedAt D B x := by
      simp [IsDisorientedAt, M.isPositive_eq, M.crossing.injective.eq_iff]
    rw [hx]
    exact ⟨fun h => ⟨⟨fun e => (e ▸ h.1).false, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  have hpar := M.slotMatch.even_inversionsOn_insert (B := S) (a := c) (Finset.notMem_erase c _)
  change Even (inversionsOn M.crossing S + inversionsOn M.crossing (insert c S) +
    (S.filter fun b => c < b).card +
    ((S.map M.crossing.toEmbedding).filter fun b => M.crossing c < b).card) at hpar
  rw [hlater, hlater', MovieStep.relabelSign, MovieStep.relabelSign, ← pow_add, ← pow_add]
  refine neg_one_pow_congr ?_
  by_cases hB : IsDisorientedAt D B c
  · rw [← Finset.insert_erase (s := Finset.univ.filter (IsDisorientedAt D B)) (a := c)
      (by simp [hB]), show Finset.univ.filter (IsDisorientedAt D C) = S by
        rw [hS, Finset.erase_eq_of_notMem]; simp [hflip, hB]]
    simp only [Nat.even_add] at hpar ⊢
    tauto
  · rw [← Finset.insert_erase (s := Finset.univ.filter (IsDisorientedAt D C)) (a := c)
      (by simp [hflip, hB]), ← hS, show Finset.univ.filter (IsDisorientedAt D B) = S from
        (Finset.erase_eq_of_notMem (by simp [hB])).symm]
    simp only [Nat.even_add] at hpar ⊢
    tauto

/-- The point of `D` at a point of `D` with one more circle, if it has one. -/
def keptOf (D : LinkDiagram) :
    MarkedPoint D.addCircle.toUnorientedDiagram → Option (MarkedPoint D.toUnorientedDiagram)
  | .inl x => some (.inl x)
  | .inr i => if h : (i : ℕ) < D.numFreeCircles then some (.inr ⟨i, h⟩) else none

theorem keptOf_eq_some_iff {e : MarkedPoint D.addCircle.toUnorientedDiagram}
    {P : MarkedPoint D.toUnorientedDiagram} : keptOf D e = some P ↔ e = keptPoint D P := by
  refine ⟨fun he => ?_, fun he => he ▸ ?_⟩
  · rcases e with x | i
    · obtain rfl := Option.some.inj he
      rfl
    · simp only [keptOf] at he
      split at he
      · obtain rfl := Option.some.inj he
        rfl
      · exact absurd he (Option.some_ne_none P).symm
  · rcases P with y | k
    · rfl
    · exact dif_pos k.2

theorem isCarried_birth (D : LinkDiagram) :
    IsCarried (D := D) (D' := D.addCircle) (Equiv.refl _) (keptOf D) some Sum.inl where
  isPositive_eq _ := rfl
  edge_eq _ := rfl
  lower_eq _ _ := keptOf_eq_some_iff
  upper_eq _ _ := Option.some_inj
  existsUnique_lower P :=
    ⟨keptPoint D P, keptOf_eq_some_iff.2 rfl, fun _ h => keptOf_eq_some_iff.1 h⟩
  existsUnique_upper P := ⟨P, rfl, fun _ h => Option.some.inj h⟩

theorem isCarried_death (D : LinkDiagram) :
    IsCarried (D := D.addCircle) (D' := D) (Equiv.refl _) some (keptOf D) Sum.inl where
  isPositive_eq _ := rfl
  edge_eq _ := rfl
  lower_eq _ _ := Option.some_inj
  upper_eq _ _ := keptOf_eq_some_iff
  existsUnique_lower P := ⟨P, rfl, fun _ h => Option.some.inj h⟩
  existsUnique_upper P :=
    ⟨keptPoint D P, keptOf_eq_some_iff.2 rfl, fun _ h => keptOf_eq_some_iff.1 h⟩

theorem isCarried_relabel (M : D.Relabelling D') :
    IsCarried (D := D) (D' := D') M.crossing some (fun e => some (M.point e)) Sum.inl where
  isPositive_eq := M.isPositive_eq
  edge_eq := M.edge_eq
  lower_eq _ _ := Option.some_inj
  upper_eq e x := by
    rcases e with y | i <;>
      simp [LinkDiagram.Relabelling.point,
        (M.crossing.injective.prodMap (injective_id (α := Fin 4))).eq_iff]
  existsUnique_lower P := ⟨P, rfl, fun _ h => Option.some.inj h⟩
  existsUnique_upper Q := by
    obtain ⟨P, hP⟩ := ((M.crossing.prodCongr (Equiv.refl (Fin 4))).sumCongr M.circle).surjective Q
    exact ⟨P, congrArg some hP, fun e he =>
      ((M.crossing.prodCongr (Equiv.refl (Fin 4))).sumCongr M.circle).injective
        ((Option.some.inj he).trans hP.symm)⟩

/-- The weights of a birth add up to those of a disc. -/
theorem sum_cylinderWeight_birth (D : LinkDiagram) :
    ∑ e, cylinderWeight (D := D) (D' := D.addCircle) (Equiv.refl _) (keptOf D) some ∅
      ((∅ : Finset (Fin D.numCrossings)).image (Equiv.refl _)) e = 4 * 1 := by
  rw [Fintype.sum_sum_type]
  show _ + ∑ i : Fin (D.numFreeCircles + 1), _ = _
  rw [Fin.sum_univ_castSucc]
  simp [cylinderWeight, keptOf]
  exact Finset.sum_eq_zero fun x _ => if_pos Iff.rfl

/-- The weights of a death add up to those of a disc. -/
theorem sum_cylinderWeight_death (D : LinkDiagram) :
    ∑ e, cylinderWeight (D := D.addCircle) (D' := D) (Equiv.refl _) some (keptOf D) ∅
      ((∅ : Finset (Fin D.addCircle.numCrossings)).image (Equiv.refl _)) e = 4 * 1 := by
  rw [Fintype.sum_sum_type]
  show _ + ∑ i : Fin (D.numFreeCircles + 1), _ = _
  rw [Fin.sum_univ_castSucc]
  simp [cylinderWeight, keptOf]
  exact Finset.sum_eq_zero fun x _ => if_pos Iff.rfl

end Canon.ClarkMorrisonWalker

namespace Canon.LinkHomology.MovieStep

open ClarkMorrisonWalker CategoryTheory Sum

variable {D D' : LinkDiagram} {R : Type} [CommRing R] {ω : Rˣ}

/-- A relabelling has a disoriented map of degree zero. -/
theorem exists_isDisorientedStepMap_relabel (M : D.Relabelling D') (h : IsSquareZero R ω D)
    (h' : IsSquareZero R ω D') :
    ∃ φ : disorientedComplex D h ⟶ disorientedComplex D' h',
      (MovieStep.relabel M).IsDisorientedStepMap φ ∧ IsHomogeneous φ 0 := by
  have hc := isCarried_relabel M
  have hjoin : ∀ z z', alongMap M.point z z' ↔
      ∃ e P Q, z = inl P ∧ z' = inr Q ∧ some e = some P ∧ some (M.point e) = some Q :=
    fun z z' => ⟨fun ⟨x, hz, hz'⟩ => ⟨x, x, _, hz, hz', rfl, rfl⟩,
      fun ⟨e, P, Q, hz, hz', hP, hQ⟩ => ⟨P, hz, hz'.trans (congrArg inr
        ((Option.some.inj hQ).symm.trans (congrArg M.point (Option.some.inj hP))))⟩⟩
  obtain ⟨φ, hφ⟩ := hc.exists_stepMap hjoin (hD := h) (hD' := h') (s := relabelSign M.crossing)
    fun B C he => relabelSign_mul_edgeSign M he
  refine ⟨φ, fun B B' => ?_, hc.isHomogeneous_stepMap hjoin hφ ?_⟩
  · rw [hφ]
    rfl
  · refine Finset.sum_eq_zero fun e _ => ?_
    rcases e with x | i <;> simp [cylinderWeight, IsDisorientedAt, M.isPositive_eq]

/-- A birth has a disoriented map of degree one. -/
theorem exists_isDisorientedStepMap_birth (D : LinkDiagram) (h : IsSquareZero R ω D)
    (h' : IsSquareZero R ω D.addCircle) :
    ∃ φ : disorientedComplex D h ⟶ disorientedComplex D.addCircle h',
      (MovieStep.birth D).IsDisorientedStepMap φ ∧ IsHomogeneous φ 1 := by
  have hjoin : ∀ z z', birthJoin D z z' ↔
      ∃ e P Q, z = inl P ∧ z' = inr Q ∧ keptOf D e = some P ∧ some e = some Q :=
    fun z z' => ⟨fun ⟨x, hz, hz'⟩ => ⟨_, x, _, hz, hz', keptOf_eq_some_iff.2 rfl, rfl⟩,
      fun ⟨e, P, Q, hz, hz', hP, hQ⟩ => ⟨P, hz, hz'.trans (congrArg inr
        ((Option.some.inj hQ).symm.trans (keptOf_eq_some_iff.1 hP)))⟩⟩
  obtain ⟨φ, hφ⟩ := (isCarried_birth D).exists_stepMap hjoin (hD := h) (hD' := h')
    (s := fun _ => 1) fun B C _ => by
      rw [one_mul, mul_one]
      exact congrArg₂ (edgeSign D) Finset.image_id Finset.image_id
  refine ⟨φ, fun B B' => ?_,
    (isCarried_birth D).isHomogeneous_stepMap hjoin hφ (sum_cylinderWeight_birth D)⟩
  rw [hφ]
  simp only [Int.cast_one, one_smul]
  rfl

/-- A death has a disoriented map of degree one. -/
theorem exists_isDisorientedStepMap_death (D : LinkDiagram) (h : IsSquareZero R ω D.addCircle)
    (h' : IsSquareZero R ω D) :
    ∃ φ : disorientedComplex D.addCircle h ⟶ disorientedComplex D h',
      (MovieStep.death D).IsDisorientedStepMap φ ∧ IsHomogeneous φ 1 := by
  have hjoin : ∀ z z', deathJoin D z z' ↔
      ∃ e P Q, z = inl P ∧ z' = inr Q ∧ some e = some P ∧ keptOf D e = some Q :=
    fun z z' => ⟨fun ⟨x, hz, hz'⟩ => ⟨_, _, x, hz, hz', rfl, keptOf_eq_some_iff.2 rfl⟩,
      fun ⟨e, P, Q, hz, hz', hP, hQ⟩ => ⟨Q, hz.trans (congrArg inl
        ((Option.some.inj hP).symm.trans (keptOf_eq_some_iff.1 hQ))), hz'⟩⟩
  obtain ⟨φ, hφ⟩ := (isCarried_death D).exists_stepMap hjoin (hD := h) (hD' := h')
    (s := fun _ => 1) fun B C _ => by
      rw [one_mul, mul_one]
      exact congrArg₂ (edgeSign D.addCircle) Finset.image_id Finset.image_id
  refine ⟨φ, fun B B' => ?_,
    (isCarried_death D).isHomogeneous_stepMap hjoin hφ (sum_cylinderWeight_death D)⟩
  rw [hφ]
  simp only [Int.cast_one, one_smul]
  rfl

end Canon.LinkHomology.MovieStep
