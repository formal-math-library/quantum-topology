/-
Fat maps of a fat graph to itself all of whose words are single darts.
-/
import Canon.Lemmas.Surface.FatGraph.CyclicOrder
import Canon.Lemmas.Surface.FatGraph.Represents
import Mathlib.GroupTheory.OrderOfElement

/-!
# Fat maps with unit words

A fat map of a fat graph to itself all of whose words are single darts and which reaches every
dart is an automorphism of the fat graph: the cyclic orders of the strands at the vertices make
it commute with the rotation.  Its map of the blown up graph is then the map of a permutation of
darts, which extends to the strips and has finite order there.

## Main results

* `Surface.FatGraph.FatMap.forall_exists_mem_word`: an irreducible map reaches every dart.
* `Surface.FatGraph.FatMap.exists_perm_of_unit`: the permutation of the darts.
* `Surface.FatGraph.FatMap.exists_homeomorph_of_unit`: the homeomorphism of the thickening of the
  blown up graph.
-/

noncomputable section

open Classical unitInterval

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- A concatenation over the positions of a list with one member. -/
theorem flatMap_finRange_of_eq_singleton {α β : Type*} {l : List α} {a : α} (hl : l = [a])
    {f : Fin l.length → List β} {b : List β} (hf : ∀ i, f i = b) :
    (List.finRange l.length).flatMap f = b := by
  subst hl
  simp [List.finRange, hf]

/-- A permutation of the darts which commutes with reversal and rotation maps the strips to
strips. -/
def stripPerm (P : Equiv.Perm G.Dart) (hσ : ∀ d, P (G.σ d) = G.σ (P d))
    (hτ : ∀ d, P (G.τ d) = G.τ (P d)) : G.Thickening ≃ₜ G.Thickening where
  toFun := Quot.map (fun p => (P p.1, p.2)) fun _ _ h => by
    cases h with
    | bottom d t => rw [hτ]; exact .bottom _ t
    | side d y =>
      rw [show P (G.next d) = G.next (P d) by simp only [next, hσ, hτ]]
      exact .side _ y
  invFun := Quot.map (fun p => (P.symm p.1, p.2)) fun _ _ h => by
    cases h with
    | bottom d t =>
      rw [show P.symm (G.τ d) = G.τ (P.symm d) by
        rw [Equiv.symm_apply_eq, hτ, P.apply_symm_apply]]
      exact .bottom _ t
    | side d y =>
      rw [show P.symm (G.next d) = G.next (P.symm d) by
        rw [Equiv.symm_apply_eq, next, next, hσ, hτ, P.apply_symm_apply]]
      exact .side _ y
  left_inv := by rintro ⟨d, p⟩; exact congrArg (Quot.mk _) (by simp)
  right_inv := by rintro ⟨d, p⟩; exact congrArg (Quot.mk _) (by simp)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp (by fun_prop))
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp (by fun_prop))

/-- The powers of the map of the strips are the maps of the powers. -/
theorem stripPerm_pow_mk (P : Equiv.Perm G.Dart) (hσ : ∀ d, P (G.σ d) = G.σ (P d))
    (hτ : ∀ d, P (G.τ d) = G.τ (P d)) (m : ℕ) (d : G.Dart) (t : I) (y : NNReal) :
    (stripPerm P hσ hτ ^ m) (Thickening.mk d t y) = Thickening.mk ((P ^ m) d) t y := by
  induction m generalizing d with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact ih (P d)

/-- The map of the strips has finite order. -/
theorem stripPerm_pow_orderOf (P : Equiv.Perm G.Dart) (hσ : ∀ d, P (G.σ d) = G.σ (P d))
    (hτ : ∀ d, P (G.τ d) = G.τ (P d)) : stripPerm P hσ hτ ^ orderOf P = 1 :=
  Homeomorph.ext <| by
    rintro ⟨d, t, y⟩
    refine (stripPerm_pow_mk P hσ hτ (orderOf P) d t y).trans ?_
    rw [pow_orderOf_eq_one]
    rfl

/-- In the blown up graph the dart at a marked vertex is followed by its circle. -/
theorem blowUp_σ_inl_of_mem {d : G.Dart} (h : d ∈ G.marked) :
    G.blowUp.σ (.inl d) = .inr (⟨d, h⟩, true) :=
  show dite (d ∈ G.marked) (fun h => (Sum.inr (⟨d, h⟩, true) :
    G.Dart ⊕ ({d // d ∈ G.marked} × Bool))) (fun _ => Sum.inl (G.σ d)) = _ from dif_pos h

/-- Elsewhere the rotation is the given one. -/
theorem blowUp_σ_inl_of_notMem {d : G.Dart} (h : d ∉ G.marked) :
    G.blowUp.σ (.inl d) = .inl (G.σ d) :=
  show dite (d ∈ G.marked) (fun h => (Sum.inr (⟨d, h⟩, true) :
    G.Dart ⊕ ({d // d ∈ G.marked} × Bool))) (fun _ => Sum.inl (G.σ d)) = _ from dif_neg h

namespace FatMap

variable (g : FatMap G G)

/-- An irreducible map reaches every dart. -/
theorem forall_exists_mem_word (h : g.IsIrreducible) (e : G.Dart) : ∃ d, e ∈ g.word d := by
  have hA := h {e | ∃ d, e ∈ g.word d}
    ⟨(g.word e).head (g.word_ne_nil e), e, List.head_mem _⟩
    (by
      rintro a ⟨d, ha⟩
      refine ⟨G.τ d, ?_⟩
      rw [g.word_τ, revWalk, List.mem_map]
      exact ⟨a, List.mem_reverse.2 ha, rfl⟩)
    fun d _ a ha => ⟨d, ha⟩
  exact (Set.ext_iff.1 hA e).2 (Set.mem_univ e)

/-- A map with unit words which reaches every dart is given by a permutation of the darts which
commutes with rotation and reversal and keeps the marked darts. -/
theorem exists_perm_of_unit (h1 : ∀ d, (g.word d).length = 1)
    (hsurj : ∀ e, ∃ d, e ∈ g.word d) :
    ∃ e : Equiv.Perm G.Dart, (∀ d, g.word d = [e d]) ∧ (∀ d, e (G.σ d) = G.σ (e d)) ∧
      (∀ d, e (G.τ d) = G.τ (e d)) ∧ ∀ d, d ∈ G.marked ↔ e d ∈ G.marked := by
  have hw : ∀ d, g.word d = [g.base d] := fun d => by
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (h1 d)
    simp [g.base_eq, ha]
  have hs : Function.Surjective g.base := fun e => by
    obtain ⟨d, hd⟩ := hsurj e
    rw [hw, List.mem_singleton] at hd
    exact ⟨d, hd.symm⟩
  let e : Equiv.Perm G.Dart :=
    Equiv.ofBijective g.base ⟨Finite.injective_iff_surjective.2 hs, hs⟩
  -- vertices go to vertices, bijectively
  have hv : ∀ {a b}, G.SameVertex a b → G.SameVertex (e a) (e b) := fun {a b} h =>
    g.toWalkMap.sameVertex_base h
  let Vtx := Quotient (Equiv.Perm.SameCycle.setoid G.σ)
  let q : Vtx → Vtx := Quotient.map e fun a b h => hv h
  have hq : Function.Injective q := by
    refine Finite.injective_iff_surjective.2 fun v => ?_
    induction v using Quotient.inductionOn with
    | h b => exact ⟨Quotient.mk _ (e.symm b), Quotient.sound (by rw [e.apply_symm_apply])⟩
  have hv' : ∀ {a b}, G.SameVertex (e a) (e b) → G.SameVertex a b := fun {a b} h =>
    Quotient.exact (hq (a₁ := Quotient.mk _ a) (a₂ := Quotient.mk _ b) (Quotient.sound h))
  have hover : ∀ d, (g.first d).over = e d := fun d => by
    simp [first, Strand.over, hw]
    rfl
  refine ⟨e, hw, fun d => ?_, fun d => ?_, ?_⟩
  · by_contra hne
    obtain ⟨c, hc⟩ := e.surjective (G.σ (e d))
    have hdc : G.SameVertex d c := hv' (by
      rw [hc]
      exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))
    have hdσ : G.SameVertex d (G.σ d) :=
      Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
    have hcσ : c ≠ G.σ d := fun h => hne (by rw [← h, hc])
    have hdne : d ≠ G.σ d := fun h => by
      obtain ⟨i, hi⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hdc
      rw [show ∀ i : ℕ, (G.σ ^ i) d = d from fun i => Equiv.Perm.pow_apply_eq_self_of_apply_eq_self
        h.symm i] at hi
      exact hcσ (hi ▸ h)
    have hcd : c ≠ d := fun h => by
      subst h
      obtain ⟨i, hi⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (hv hdσ)
      rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hc.symm i] at hi
      exact hdne (e.injective hi)
    have hb : G.Btw d (G.σ d) c := by
      refine ⟨hdσ, hdc, hdne, hcd.symm, ?_⟩
      rw [steps_σ_self]
      refine lt_of_le_of_ne (steps_pos hdc) fun h => hcσ ?_
      rw [← pow_steps hdc, ← h]
      rfl
    have hcyc := g.ordered (g.first d) (g.first (G.σ d)) (g.first c) rfl rfl rfl hb
    simp only [CycBtw, hover, e.injective.eq_iff] at hcyc
    have hbtw : G.Btw (e d) (e (G.σ d)) (e c) := by
      rcases hcyc with h | h | h | h | h
      · exact h
      · exact absurd h.1 hdne
      · exact absurd h.1 hcσ.symm
      · exact absurd h.1 hcd
      · exact absurd h.1 hdne
    have := hbtw.2.2.2.2
    rw [hc, steps_σ_self] at this
    have := steps_pos hbtw.1
    omega
  · have := g.word_τ d
    rw [hw, hw] at this
    simp [revWalk] at this
    exact this
  · have him : ∀ d ∈ G.marked, e d ∈ G.marked := g.base_mem_marked
    have hbij := Set.BijOn.image_eq ((Set.toFinite G.marked).injOn_iff_bijOn_of_mapsTo him |>.1
      e.injective.injOn)
    refine fun d => ⟨him d, fun h => ?_⟩
    rw [← hbij] at h
    obtain ⟨d', hd', hdd⟩ := h
    exact e.injective hdd ▸ hd'

/-- The permutation of the darts of the blown up graph. -/
def blowUpPerm (e : Equiv.Perm G.Dart) (hm : ∀ d, d ∈ G.marked ↔ e d ∈ G.marked) :
    Equiv.Perm G.blowUp.Dart :=
  Equiv.sumCongr e ((e.subtypeEquiv hm).prodCongr (Equiv.refl Bool))

variable {g} {e : Equiv.Perm G.Dart}

/-- The permutation of the darts of the blown up graph commutes with rotation. -/
theorem blowUpPerm_σ (hm : ∀ d, d ∈ G.marked ↔ e d ∈ G.marked)
    (hσ : ∀ d, e (G.σ d) = G.σ (e d)) (x : G.blowUp.Dart) :
    blowUpPerm e hm (G.blowUp.σ x) = G.blowUp.σ (blowUpPerm e hm x) := by
  have hσ' : ∀ d, e (G.σ⁻¹ d) = G.σ⁻¹ (e d) := fun d => by
    rw [← G.σ.symm_apply_apply (e (G.σ⁻¹ d)), ← hσ]
    simp
  rcases x with d | ⟨d, _ | _⟩
  · by_cases h : d ∈ G.marked
    · rw [blowUp_σ_inl_of_mem h]
      exact (blowUp_σ_inl_of_mem ((hm d).1 h)).symm
    · rw [blowUp_σ_inl_of_notMem h]
      exact (congrArg Sum.inl (hσ d)).trans
        (blowUp_σ_inl_of_notMem fun h' => h ((hm d).2 h')).symm
  · exact congrArg Sum.inl (hσ d.1)
  · exact congrArg Sum.inr (Prod.ext (Subtype.ext (hσ' d.1)) rfl)

/-- The permutation of the darts of the blown up graph commutes with reversal. -/
theorem blowUpPerm_τ (hm : ∀ d, d ∈ G.marked ↔ e d ∈ G.marked)
    (hτ : ∀ d, e (G.τ d) = G.τ (e d)) (x : G.blowUp.Dart) :
    blowUpPerm e hm (G.blowUp.τ x) = G.blowUp.τ (blowUpPerm e hm x) := by
  rcases x with d | ⟨d, b⟩
  · exact congrArg Sum.inl (hτ d)
  · rfl

/-- Junctions of a map with unit words are empty. -/
theorem junction_first_rep (hw : ∀ d, g.word d = [e d])
    (hm : ∀ d, d ∈ G.marked ↔ e d ∈ G.marked) (d : G.Dart) :
    g.junction (g.first (rep G d)) (g.first d) = [] ∧
      g.junction (g.first d) (g.first (rep G d)) = [] := by
  by_cases hd : d ∈ G.marked
  · simp [rep, hd, junction]
  · have hr : rep G d ∉ G.marked := by
      rw [rep, if_neg hd]
      exact fun h => hd ((SameVertex.mem_marked (Quotient.mk_out (s :=
        Equiv.Perm.SameCycle.setoid G.σ) d)).1 h)
    have key : ∀ a b, a ∉ G.marked → g.forwardArc (g.first a) (g.first b) = [] := fun a b ha => by
      rw [forwardArc, dif_neg]
      simpa [first, Strand.over, hw, ← hm a] using ha
    constructor <;> simp only [junction, key _ _ hd, key _ _ hr] <;>
      simp [revWalk]

/-- The map of the blown up graph is the permutation. -/
theorem blowUpWord_of_unit (hw : ∀ d, g.word d = [e d])
    (hσ : ∀ d, e (G.σ d) = G.σ (e d))
    (hm : ∀ d, d ∈ G.marked ↔ e d ∈ G.marked) (x : G.blowUp.Dart) :
    g.blowUpWord x = [blowUpPerm e hm x] := by
  have hin : ∀ d, g.blowUpWord (.inl d) = [.inl (e d)] := fun d => by
    show g.edgeWord d = _
    rw [edgeWord, (junction_first_rep hw hm d).1, (junction_first_rep hw hm (G.τ d)).2]
    rw [List.nil_append, List.append_nil]
    refine flatMap_finRange_of_eq_singleton (hw d) fun i => ?_
    have hi : (i : ℕ) = 0 := by
      have := i.2
      simp only [hw, List.length_singleton] at this
      omega
    rw [dif_neg (by omega), List.nil_append]
    simp [hw]
  have harc : ∀ d (h : d ∈ G.marked), g.forwardArc (g.first d) (g.first (G.σ d)) =
      [(.inr (⟨e d, (hm d).1 h⟩, true) : G.blowUp.Dart)] := fun d h => by
    have ho : ∀ a, (g.first a).over = e a := fun a => by simp [first, Strand.over, hw]
    have hnot : ¬ ((g.first d).over = (g.first (G.σ d)).over ∧
        g.lt (g.first d) (g.first (G.σ d))) := fun ⟨ho', hlt⟩ => by
      rw [ho, ho] at ho'
      rw [← e.injective ho'] at hlt
      exact g.lt_irrefl _ hlt
    rw [forwardArc, dif_pos (by rw [ho]; exact (hm d).1 h), if_neg hnot]
    simp [ho, hσ, steps_σ_self, List.range_succ]
    rfl
  rcases x with d | ⟨⟨d, h⟩, b⟩
  · exact hin d
  · cases b
    · show G.blowUp.revWalk (g.forwardArc (g.first d) (g.first (G.σ d))) = _
      rw [harc d h]
      rfl
    · exact harc d h

end FatMap

/-- A map of graphs whose words are single darts moves every point along its dart. -/
theorem WalkMap.IsSpaceMap.apply_mk_of_unit {H : FatGraph} {p : WalkMap G H}
    {F : C(G.Space, H.Space)} (hF : p.IsSpaceMap F) {P : G.Dart → H.Dart}
    (hP : ∀ d, p.word d = [P d]) (d : G.Dart) (t : I) :
    F (Space.mk d t) = Space.mk (P d) t := by
  simp [hF d t, WalkMap.spaceFun, pathPoint, hP]

namespace FatMap

/-- A map with unit words which reaches every dart is, on the blown up graph, the restriction of
a homeomorphism of finite order of the thickening, which maps strips to strips. -/
theorem exists_homeomorph_of_unit (g : FatMap G G) (h1 : ∀ d, (g.word d).length = 1)
    (hsurj : ∀ e, ∃ d, e ∈ g.word d) :
    ∃ Ψ : G.blowUp.Thickening ≃ₜ G.blowUp.Thickening, (∃ m : ℕ, 1 ≤ m ∧ Ψ ^ m = 1) ∧
      (∃ P : G.blowUp.Dart → G.blowUp.Dart,
        ∀ d t y, Ψ (Thickening.mk d t y) = Thickening.mk (P d) t y) ∧
      ∀ (gb : WalkMap G.blowUp G.blowUp) (F : C(G.blowUp.Space, G.blowUp.Space)),
        gb.word = g.blowUpWord → gb.IsSpaceMap F →
          ∀ x, G.blowUp.toThickening (F x) = Ψ (G.blowUp.toThickening x) := by
  obtain ⟨e, hw, hσ, hτ, hm⟩ := g.exists_perm_of_unit h1 hsurj
  refine ⟨stripPerm _ (blowUpPerm_σ hm hσ) (blowUpPerm_τ hm hτ),
    ⟨_, orderOf_pos (blowUpPerm e hm), stripPerm_pow_orderOf _ _ _⟩,
    ⟨blowUpPerm e hm, fun _ _ _ => rfl⟩, fun gb F hgb hF x => ?_⟩
  induction x using Quot.ind with
  | mk p =>
    show G.blowUp.toThickening (F (Space.mk p.1 p.2)) = _
    rw [hF.apply_mk_of_unit (fun d => (congrFun hgb d).trans (blowUpWord_of_unit hw hσ hm d))]
    rfl

end FatMap

end FatGraph

end Surface

end
