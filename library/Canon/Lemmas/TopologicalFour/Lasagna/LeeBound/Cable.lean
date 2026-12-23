/-
The lower bound for the Khovanov homology of a cable from the movies of its arrangements.
-/
import Canon.Lemmas.Diagram.PlaneMovieReverse
import Canon.Lemmas.TopologicalFour.Lasagna.Arrangement
import Canon.Lemmas.TopologicalFour.Lasagna.LeeBound.LowerBound

/-!
# Lee's classes of a cable with one strand more in one direction

In the cable of a knot diagram with `2r + 1` copies, the arrangements with `r + 1` copies along
the diagram all have as many negative crossings, and their oriented states are different.  Each
carries two alternating states.  So, when every arrangement is joined by a connected movie to a
circle, the bound of `LowerBound` gives `2 * choose (2r + 1) r` classes.

* `TopologicalFour.LeeBound.writhe_arrangement`
* `TopologicalFour.LeeBound.exists_planeMovie_of_presents`
* `TopologicalFour.LeeBound.two_mul_choose_le_sum_finrank_homology`
-/

namespace TopologicalFour.LeeBound

open Diagram Diagram.PD KhovanovB Module

variable {P : PD} (o : P.Orientation) (n : ℕ)

/-- The direction of a copy in an arrangement, as a sign. -/
def copySign (S : Finset ℕ) (i : ℕ) : ℤ := if i ∈ S then 1 else -1

/-- The two copies through a crossing of the cable, with the crossing of the diagram. -/
def crossingCopies (q : (P.cable fun _ => n).Crossing) : P.Crossing × ℕ × ℕ :=
  ((P.cableTriple (fun _ => n) q).1, P.cableIdx (fun _ => n) o (q, 0),
    P.cableIdx (fun _ => n) o (q, 1))

/-- The sign of a crossing of an arrangement. -/
theorem sign_arrangement (S : Finset ℕ) (q : (P.cable fun _ => n).Crossing) :
    (P.cable fun _ => n).sign (arrangement o (fun _ => n) S) q =
      P.sign o (crossingCopies o n q).1 * copySign S (crossingCopies o n q).2.1 *
        copySign S (crossingCopies o n q).2.2 := by
  have hodd : (P.cable fun _ => n).oddOver q = P.oddOver (P.cableTriple (fun _ => n) q).1 := rfl
  unfold PD.sign copySign crossingCopies
  rw [arrangement_out, arrangement_out, hodd]
  change (if ((o.out ((P.cableTriple (fun _ => n) q).1, 0) == _) ==
    (o.out ((P.cableTriple (fun _ => n) q).1, 1) == _)) != _ then (1 : ℤ) else -1) = _
  by_cases h₀ : P.cableIdx (fun _ => n) o (q, 0) ∈ S <;>
    by_cases h₁ : P.cableIdx (fun _ => n) o (q, 1) ∈ S <;>
      cases o.out ((P.cableTriple (fun _ => n) q).1, 0) <;>
        cases o.out ((P.cableTriple (fun _ => n) q).1, 1) <;>
          cases P.oddOver (P.cableTriple (fun _ => n) q).1 <;> simp [h₀, h₁]

/-- The crossings of the cable are the crossings of the diagram with two numbers of copies. -/
theorem bijective_crossingCopies :
    (∀ q, (crossingCopies o n q).2.1 < n ∧ (crossingCopies o n q).2.2 < n) ∧
      Function.Injective (crossingCopies o n) ∧
      ∀ c, ∀ i < n, ∀ j < n, ∃ q, crossingCopies o n q = (c, i, j) := by
  have hmult : ∀ d, P.strandMult (fun _ => n) d = n := fun _ => rfl
  have hrot : ∀ q : (P.cable fun _ => n).Crossing,
      (P.cable fun _ => n).rot (q, 0) = (q, 1) := fun q => rfl
  refine ⟨fun q => ⟨(P.cableIdx_lt _ o _).trans_eq (hmult _),
    (P.cableIdx_lt _ o _).trans_eq (hmult _)⟩, fun q q' e => ?_, fun c i hi j hj => ?_⟩
  · simp only [crossingCopies, Prod.mk.injEq] at e
    have := cableIdx_ext o (x := (q, 0)) (y := (q', 0))
      (show ((P.cableTriple (fun _ => n) q).1, (0 : ZMod 4)) = _ by rw [e.1]; rfl) e.2.1
      (by rw [hrot, hrot]; exact e.2.2)
    exact congrArg Prod.fst this
  · obtain ⟨⟨q, k⟩, hx, hxi, hxj⟩ := P.exists_cableIdx_eq (fun _ => n) o (c, 0)
      (hi.trans_eq (hmult _).symm) (hj.trans_eq (hmult _).symm)
    obtain ⟨hc, rfl⟩ := Prod.mk.inj
      (show ((P.cableTriple (fun _ => n) q).1, k) = (c, 0) from hx)
    exact ⟨q, Prod.ext hc (Prod.ext hxi ((congrArg _ (hrot q)).symm.trans hxj))⟩

/-- **The writhe of an arrangement.** -/
theorem writhe_arrangement {S : Finset ℕ} (hS : S ⊆ Finset.range n) :
    (P.cable fun _ => n).writhe (arrangement o (fun _ => n) S) =
      P.writhe o * (2 * (S.card : ℤ) - n) ^ 2 := by
  obtain ⟨hlt, hinj, hsurj⟩ := bijective_crossingCopies o n
  have h : (P.cable fun _ => n).writhe (arrangement o (fun _ => n) S) =
      ∑ w ∈ (Finset.univ : Finset P.Crossing) ×ˢ Finset.range n ×ˢ Finset.range n,
        P.sign o w.1 * copySign S w.2.1 * copySign S w.2.2 := by
    refine Finset.sum_nbij (crossingCopies o n) (fun q _ => ?_) hinj.injOn (fun w hw => ?_)
      fun q _ => sign_arrangement o n S q
    · simp [hlt q]
    · simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at hw
      obtain ⟨q, hq⟩ := hsurj w.1 w.2.1 hw.2.1 w.2.2 hw.2.2
      exact ⟨q, Finset.mem_coe.2 (Finset.mem_univ q), hq⟩
  have hsum : ∑ i ∈ Finset.range n, copySign S i = 2 * (S.card : ℤ) - n := by
    unfold copySign
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hS, Finset.filter_not,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hS, Finset.card_sdiff_of_subset hS,
      Finset.card_range, nsmul_eq_mul, nsmul_eq_mul,
      Nat.cast_sub ((Finset.card_le_card hS).trans_eq (Finset.card_range n))]
    ring
  rw [h, Finset.sum_product, PD.writhe, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_product, sq, ← hsum, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Arrangements with the same oriented state, and as many copies along the diagram, are equal,
when the number of copies is odd. -/
theorem arrangement_injOn {r : ℕ} (hc : 0 < P.numCrossings) {S S' : Finset ℕ}
    (hS : S ⊆ Finset.range (2 * r + 1)) (hS' : S' ⊆ Finset.range (2 * r + 1))
    (hcard : S.card = r + 1) (hcard' : S'.card = r + 1)
    (h : (P.cable fun _ => 2 * r + 1).orientedState (arrangement o (fun _ => 2 * r + 1) S) =
      (P.cable fun _ => 2 * r + 1).orientedState (arrangement o (fun _ => 2 * r + 1) S')) :
    S = S' := by
  obtain ⟨-, -, hsurj⟩ := bijective_crossingCopies o (2 * r + 1)
  have key : ∀ i < 2 * r + 1, (i ∈ S ↔ 0 ∈ S) ↔ (i ∈ S' ↔ 0 ∈ S') := by
    intro i hi
    obtain ⟨q, hq⟩ := hsurj ⟨0, hc⟩ i hi 0 (by omega)
    have e := sign_arrangement o (2 * r + 1) S q
    rw [sign_eq_ite_orientedState, h, ← sign_eq_ite_orientedState, sign_arrangement, hq] at e
    revert e
    unfold copySign
    have : P.sign o ⟨0, hc⟩ = 1 ∨ P.sign o ⟨0, hc⟩ = -1 := by
      unfold PD.sign
      split_ifs <;> simp
    rcases this with e' | e' <;> rw [e'] <;> by_cases i ∈ S <;> by_cases 0 ∈ S <;>
      by_cases i ∈ S' <;> by_cases 0 ∈ S' <;> simp [*]
  by_cases h0 : 0 ∈ S ↔ 0 ∈ S'
  · ext i
    by_cases hi : i < 2 * r + 1
    · have := key i hi
      tauto
    · exact iff_of_false (fun h => hi (Finset.mem_range.1 (hS h)))
        fun h => hi (Finset.mem_range.1 (hS' h))
  · have hco : S' = Finset.range (2 * r + 1) \ S := by
      ext i
      rw [Finset.mem_sdiff, Finset.mem_range]
      constructor
      · intro h'
        have hi := Finset.mem_range.1 (hS' h')
        have := key i hi
        exact ⟨hi, by tauto⟩
      · rintro ⟨hi, h'⟩
        have := key i hi
        tauto
    rw [hco, Finset.card_sdiff_of_subset hS, Finset.card_range, hcard] at hcard'
    omega

/-- A movie from a circle to a diagram equivalent to a presented one, read backwards with the
chain of moves in front. -/
theorem exists_planeMovie_of_presents {D : PD} {oD : D.Orientation} {m : ℕ}
    {Pl D₁ : PlaneDiagram m} (h : D.Presents oD Pl)
    (hPl : Pl.NumberedEquivalentWithin Set.univ D₁) {D₀ : PlaneDiagram 1} (M : PlaneMovie)
    (h0 : M.level 0 = ⟨1, D₀⟩) (hN : M.level (Fin.last M.length) = ⟨m, D₁⟩)
    (hM : ∀ T : ∀ i, Fin (M.level i).1 → Bool,
      (∀ (i : Fin M.length) a b, (M.step i).Rel a b → T i.castSucc a = T i.succ b) →
      ∀ i a j b, T i a = T j b) :
    ∃ (Pl : PlaneDiagram m) (M' : PlaneMovie), D.Presents oD Pl ∧
      (∀ T : ∀ i, Fin (M'.level i).1 → Bool,
        (∀ (i : Fin M'.length) a b, (M'.step i).Rel a b → T i.castSucc a = T i.succ b) →
        ∀ i a j b, T i a = T j b) ∧
      M'.level 0 = ⟨m, Pl⟩ ∧ M'.level (Fin.last M'.length) = ⟨1, D₀⟩ ∧ M'.euler = M.euler := by
  obtain ⟨R, hR0, hRN, hRe, hRc⟩ := M.exists_reverse
  rw [hN] at hR0
  let st : PlaneStep ⟨m, Pl⟩ (R.level 0) := hR0 ▸ PlaneStep.chain hPl
  refine ⟨Pl, ⟨R.length + 1, Fin.cons (⟨m, Pl⟩ : PlaneLevel) R.level,
    Fin.cases st fun i => R.step i⟩, h, fun T hT => ?_, rfl, ?_, ?_⟩
  · have key := hRc hM (fun i a => T i.succ a) fun i a b hab => hT i.succ a b hab
    have hrel : ∀ (L : PlaneLevel) (e : L = ⟨m, D₁⟩) (a : Fin m),
        PlaneStep.Rel (e ▸ PlaneStep.chain hPl : PlaneStep ⟨m, Pl⟩ L) a
          (Fin.cast (congrArg Sigma.fst e).symm a) := by
      rintro _ rfl a
      rfl
    have hfirst : ∀ a : Fin m, T 0 a = T (Fin.succ 0) (Fin.cast (congrArg Sigma.fst hR0).symm a) :=
      fun a => hT 0 a _ (hrel _ hR0 a)
    intro i a j b
    have hto : ∀ (i : Fin (R.length + 1 + 1))
        (a : Fin ((Fin.cons (⟨m, Pl⟩ : PlaneLevel) R.level : Fin (R.length + 1 + 1) → _) i).1),
        ∃ (k : Fin (R.length + 1)) (c : Fin (R.level k).1), T i a = T k.succ c := by
      intro i
      refine Fin.cases (fun a => ⟨0, _, hfirst a⟩) (fun k a => ⟨k, a, rfl⟩) i
    obtain ⟨k, c, e⟩ := hto i a
    obtain ⟨k', c', e'⟩ := hto j b
    rw [e, e']
    exact key k c k' c'
  · exact hRN.trans h0
  · have hst : ∀ (L : PlaneLevel) (e : L = ⟨m, D₁⟩),
        (e ▸ PlaneStep.chain hPl : PlaneStep ⟨m, Pl⟩ L).euler = 0 := by
      rintro _ rfl
      rfl
    rw [← hRe]
    unfold PlaneMovie.euler
    exact (Fin.sum_univ_succ _).trans
      ((congrArg₂ (· + ·) (hst _ hR0) rfl).trans (zero_add _))

/-- **The Lee bound for a cable.**  Let `P` be the code of a knot diagram with a crossing, and let
every arrangement of its cable with `2r + 1` copies, `r + 1` of them along the diagram, be joined
from some diagram by a connected movie of Euler characteristic greater than `1 - p` to a circle.
Then the rational Khovanov homology of degree `0` of such an arrangement in quantum degrees below
`p` has dimension at least `2 * choose (2r + 1) r`. -/
theorem two_mul_choose_le_sum_finrank_homology (hc : 0 < P.numCrossings) (r : ℕ) (p : ℤ)
    (hmovie : ∀ S : Finset ℕ, S ⊆ Finset.range (2 * r + 1) → S.card = r + 1 →
      ∃ (m : ℕ) (Pl : PlaneDiagram m) (M : PlaneMovie) (D₁ : PlaneDiagram 1),
        (P.cable fun _ => 2 * r + 1).Presents (arrangement o (fun _ => 2 * r + 1) S) Pl ∧
        (∀ T : ∀ i, Fin (M.level i).1 → Bool,
          (∀ (i : Fin M.length) a b, (M.step i).Rel a b → T i.castSucc a = T i.succ b) →
          ∀ i a j b, T i a = T j b) ∧
        M.level 0 = ⟨m, Pl⟩ ∧ M.level (Fin.last M.length) = ⟨1, D₁⟩ ∧ D₁.crossings = ∅ ∧
        1 < p + M.euler)
    {S₀ : Finset ℕ} (hS₀ : S₀ ⊆ Finset.range (2 * r + 1)) (hcard₀ : S₀.card = r + 1) :
    ∃ s : Finset ℤ, (∀ j ∈ s, j < p) ∧ 2 * (2 * r + 1).choose r ≤ ∑ j ∈ s, finrank ℚ
      (homology ℚ (P.cable fun _ => 2 * r + 1) (arrangement o (fun _ => 2 * r + 1) S₀) 0 j) := by
  classical
  set Q := P.cable fun _ => 2 * r + 1
  let oS : Finset ℕ → Q.Orientation := fun S => arrangement o (fun _ => 2 * r + 1) S
  obtain ⟨q₀, -⟩ := (bijective_crossingCopies o (2 * r + 1)).2.2 ⟨0, hc⟩ 0 (by omega) 0 (by omega)
  let C₀ : Q.Component := Q.componentOf (q₀, 0)
  have htwo : ∀ S, ∃ x : Bool → {x : EnhancedState Q // x.IsAlternating},
      (∀ b, (x b).1.state = Q.orientedState (oS S)) ∧ x true ≠ x false := by
    intro S
    obtain ⟨x, hx⟩ := exists_isAlternating_orientedState Q.isPlanar (oS S)
    obtain ⟨y, hy⟩ := exists_altDiff_eq Q.isNumbering_edgeComponent x fun _ => 1
    refine ⟨fun b => if b then x else y, fun b => ?_, fun e => ?_⟩
    · cases b
      · refine Eq.trans (funext fun c => ?_) hx
        simp only [Bool.false_eq_true, if_false]
        rw [EnhancedState.IsAlternating.state_eq_bne_altDiff x y c, hy]
        simp
      · exact hx
    · simp only [Bool.false_eq_true, if_false, if_true] at e
      have h2 := congrFun (altDiff_add Q.isNumbering_edgeComponent x x x) C₀
      rw [Pi.add_apply, add_eq_left] at h2
      rw [← e] at hy
      exact one_ne_zero ((congrFun hy C₀).symm.trans h2)
  choose x hx hxne using htwo
  let I := (Finset.range (2 * r + 1)).powersetCard (r + 1) ×ˢ (Finset.univ : Finset Bool)
  have hinj : Set.InjOn (fun w : Finset ℕ × Bool => x w.1 w.2) I := by
    rintro ⟨S, b⟩ hS ⟨S', b'⟩ hS' e
    simp only [I, Finset.coe_product, Set.mem_prod, Finset.mem_coe,
      Finset.mem_powersetCard] at hS hS'
    obtain rfl : S = S' := arrangement_injOn o hc hS.1.1 hS'.1.1 hS.1.2 hS'.1.2
      (((hx S b).symm.trans (congrArg (·.1.state) e)).trans (hx S' b'))
    cases b <;> cases b'
    · rfl
    · exact absurd e.symm (hxne S)
    · exact absurd e (hxne S)
    · rfl
  obtain ⟨s, hs, hle⟩ := card_le_sum_finrank_homology_of_planeMovies Q.isPlanar (oS S₀) p
    (I.image fun w => x w.1 w.2) fun y hy => by
      obtain ⟨⟨S, b⟩, hw, rfl⟩ := Finset.mem_image.1 hy
      simp only [I, Finset.mem_product, Finset.mem_powersetCard] at hw
      obtain ⟨m, Pl, M, D₁, hPl, hM, h0, hN, hD₁, hp⟩ := hmovie S hw.1.1 hw.1.2
      refine ⟨?_, oS S, m, Pl, M, D₁, hx S b, ?_, hPl, hM, h0, hN, hD₁, hp⟩
      · change (x S b).1.height = _
        have hneg : ∀ S, Q.writhe (oS S) = (Q.numCrossings : ℤ) -
            2 * ((Finset.univ.filter fun c => Q.sign (oS S) c = -1).card : ℤ) := fun S => by
          have : ∀ c, Q.sign (oS S) c = 1 - 2 * (if Q.sign (oS S) c = -1 then 1 else 0) :=
            fun c => by
              rw [sign_eq_ite_orientedState]
              cases Q.orientedState (oS S) c <;> simp
          rw [PD.writhe, Finset.sum_congr rfl fun c _ => this c, Finset.sum_sub_distrib,
            ← Finset.mul_sum, Finset.sum_boole]
          simp
        have e := (hneg S).symm.trans (writhe_arrangement o _ hw.1.1)
        have e₀ := (hneg S₀).symm.trans (writhe_arrangement o _ hS₀)
        rw [hw.1.2] at e
        rw [hcard₀] at e₀
        have hh : (x S b).1.height =
            ((Finset.univ.filter fun c => Q.sign (oS S) c = -1).card : ℤ) := by
          unfold EnhancedState.height
          rw [hx S b]
          congr 2
          refine Finset.filter_congr fun c _ => ?_
          rw [sign_eq_ite_orientedState]
          cases Q.orientedState (oS S) c <;> simp
        omega
      · rw [← hPl.numComponents_eq, ← Q.card_component]
        exact Fintype.card_pos_iff.2 ⟨C₀⟩
  refine ⟨s, hs, le_trans (le_of_eq ?_) hle⟩
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_powersetCard,
    Finset.card_range, Finset.card_univ, Fintype.card_bool, Nat.choose_symm_half, mul_comm]

end TopologicalFour.LeeBound
