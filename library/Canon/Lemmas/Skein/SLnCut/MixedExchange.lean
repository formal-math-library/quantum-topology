/-
Two legs of opposite directions in positive order, expanded over negatively ordered ones.
-/
import Canon.Lemmas.Skein.SLnCut.NearTurn
import Canon.Lemmas.Skein.SLnCut.CapRemoval
import Canon.Lemmas.Skein.SLnCut.TurnNest
import Canon.Lemmas.Skein.SLnCut.ParallelExchange

/-!
# The exchange of two legs of opposite directions

Two legs of opposite directions in positive order are brought to negative order: the higher line
is bent into two turns, the turn near the wall is expanded, the resulting parallel pair is
exchanged and the remaining arc is removed.

## Main results

* `Skein.WallTangle.IsBase.mk_plug_level_mixed`: the expansion.
-/

open scoped Manifold ContDiff Topology
open Set Real

universe u

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

/-- Two different elements of a set of two exhaust it. -/
theorem Fin2.eq_or_eq {i j : Fin 2} (h : i ≠ j) (x : Fin 2) : x = i ∨ x = j := by
  omega

/-- Appending two new different values to an injective family keeps it injective. -/
theorem injective_append_pair {α : Type*} {k : ℕ} {g : Fin k → α} {x y : α}
    (hg : Function.Injective g) (hx : ∀ i, g i ≠ x) (hy : ∀ i, g i ≠ y) (hxy : x ≠ y) :
    Function.Injective (Fin.append g ![x, y]) := by
  intro p q he
  induction p using Fin.addCases <;> induction q using Fin.addCases <;>
    simp only [Fin.append_left, Fin.append_right] at he
  · rw [hg he]
  · rename_i p q
    fin_cases q <;> simp at he
    exacts [absurd he (hx p), absurd he (hy p)]
  · rename_i p q
    fin_cases p <;> simp at he
    exacts [absurd he.symm (hx q), absurd he.symm (hy q)]
  · rename_i p q
    fin_cases p <;> fin_cases q <;> simp at he
    exacts [rfl, absurd he hxy, absurd he.symm hxy, rfl]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n nC nE : ℕ}
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc : Fin 2 → Fin nE × Bool} {δ line : Fin 2 → ℝ}
  {R : Type*} [CommRing R] {v : Rˣ}

/-- A positively ordered pair of legs of opposite directions, expanded over negatively ordered
pairs with the weights of a negative crossing and of trivial arcs. -/
theorem IsBase.mk_plug_level_mixed (hbase : IsBase o ψ f n c e loc δ line)
    (s : Fin nE → Bool → Fin n) {a h : Fin 2 → ℝ} {st : Fin 2 → Fin n} {i j : Fin 2}
    (hl : ∀ x, |line x| ≤ 2) (ha : ∀ x, |a x| ≤ 3) (hh : ∀ x, |h x| ≤ 3)
    (hij : line i < line j) (hside : (loc i).2 ≠ (loc j).2) (hlt : h j < h i)
    (hT : IsTangle (fun x => (loc x).2) line (levelTangle (fun x => (loc x).2) line a h st))
    (hT' : ∀ g : Fin 2 → Fin n, IsTangle (fun x => (loc x).2) line
      (levelTangle (fun x => (loc x).2) line a (h ∘ Equiv.swap i j) g)) :
    StatedSLnSkein.mk o R v (hbase.plug s hT) =
      SLnSkein.negSwap v (st i) (Fin.rev (st j)) •
          StatedSLnSkein.mk o R v (hbase.plug s (hT' st)) +
        capWeight v (st j) (st i) • ∑ x : Fin n,
          ((((SLnSkein.wallConst v (Fin.rev x))⁻¹ : Rˣ) : R) * SLnSkein.negStay v (st i) x) •
            StatedSLnSkein.mk o R v
              (hbase.plug s (hT' (Function.update (Function.update st i x) j (Fin.rev x)))) := by
  classical
  have hne : i ≠ j := fun he => hij.ne (congrArg line he)
  have htwo : ∀ x, x = i ∨ x = j := fun x => Fin2.eq_or_eq hne x
  have hline : Function.Injective line := fun x y he => by
    rcases htwo x with rfl | rfl <;> rcases htwo y with rfl | rfl <;>
      first | rfl | exact absurd he hij.ne | exact absurd he hij.ne'
  have hinjh : Function.Injective h := fun x y he => by
    rcases htwo x with rfl | rfl <;> rcases htwo y with rfl | rfl <;>
      first | rfl | exact absurd he hlt.ne | exact absurd he hlt.ne'
  have hl3 : ∀ x, |line x| ≤ 3 := fun x => (hl x).trans (by norm_num)
  set rev : Bool := (loc j).2 with hrev
  have hsi : (loc i).2 = !rev := Bool.eq_not.2 hside
  set l := line j with hlj
  set μ := (line j - line i) / 16 with hμdef
  obtain ⟨hi2, hi2'⟩ := abs_le.1 (hl i)
  obtain ⟨hj2, hj2'⟩ := abs_le.1 (hl j)
  have hμ : 0 < μ := by linarith
  have hb : |l - μ / 2| + 3 * μ ≤ 3 := by
    rcases abs_cases (l - μ / 2) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> linarith
  have hlow : -3 ≤ l - 4 * μ := by linarith
  have hgap : ∀ x, x ≠ j → line x < l - 4 * μ := fun x hx => by
    obtain rfl := (htwo x).resolve_right hx
    linarith
  -- the normal forms of the heights
  let h0 : Fin 2 → ℝ := Function.update (fun _ => -1) j (-2)
  let h1 : Fin 2 → ℝ := Function.update h0 j (1 / 8)
  let h2 : Fin 2 → ℝ := Function.update (fun _ => -1 / 8) j (1 / 8)
  have hh0 : ∀ x, |h0 x| ≤ 3 := fun x => by
    rcases htwo x with rfl | rfl <;> simp [h0, hne] <;> norm_num
  have hh2 : ∀ x, |h2 x| ≤ 3 := fun x => by
    rcases htwo x with rfl | rfl <;> simp [h2, hne] <;> norm_num
  have hinj0 : Function.Injective h0 := fun x y he => by
    rcases htwo x with rfl | rfl <;> rcases htwo y with rfl | rfl <;>
      simp [h0, hne] at he ⊢
  have hinj2 : Function.Injective h2 := fun x y he => by
    rcases htwo x with rfl | rfl <;> rcases htwo y with rfl | rfl <;>
      simp [h2, hne] at he ⊢ <;> norm_num at he
  have hL0 := isTangle_level (side := fun x => (loc x).2) (st := st) hl3 hline hl3 hh0 hinj0
  have hS : IsTangle (fun x => (loc x).2) line
      (legTangle (fun x => (loc x).2) line h0 j (fun d => sPoint l μ (sTime d)) st) := by
    have := isTangle_bend (side := fun x => (loc x).2) (st := st) (h := h0) (j := j) hl3 hline hh0
      hinj0 (by simp [h0]) hμ hlow hgap (r := 1) ⟨zero_le_one, le_rfl⟩
    rwa [show bendPoint (line j) μ 1 = fun d => sPoint l μ (sTime d) from
      funext (bendPoint_one _ _)] at this
  have step1 : StatedSLnSkein.mk o R v (hbase.plug s hT) =
      StatedSLnSkein.mk o R v (hbase.plug s hS) := by
    refine (hbase.mk_plug_level_congr s hl3 hline (fun x => ⟨ha x, hl3 x⟩)
      (fun x => ⟨hh x, hh0 x⟩) hinjh (fun x y hxy => ?_) hT hL0).trans
      (hbase.mk_plug_level_sLeg s hl3 hline hh0 hinj0 (by simp [h0]) hμ hlow hgap hL0 hS)
    rcases htwo x with rfl | rfl <;> rcases htwo y with rfl | rfl <;>
      simp [h0, hne] at hxy ⊢ <;> linarith
  -- the arc next to the legs
  set aA := bif rev then l - μ else l - 4 * μ with haA
  set bA := bif rev then l - 4 * μ else l - μ with hbA
  have hab : aA ≠ bA := by
    cases hr : rev <;> simp only [aA, bA, hr, cond_true, cond_false] <;> intro he <;> linarith
  have ha3 : |aA| ≤ 3 := by
    cases hr : rev <;> simp only [aA, hr, cond_true, cond_false] <;> rw [abs_le] <;>
      constructor <;> linarith
  have hb3 : |bA| ≤ 3 := by
    cases hr : rev <;> simp only [bA, hr, cond_true, cond_false] <;> rw [abs_le] <;>
      constructor <;> linarith
  have hout : ∀ x, line x ∉ uIcc aA bA := by
    intro x hx
    have hm : line x ∈ Icc (l - 4 * μ) (l - μ) := by
      cases hr : rev <;> simp only [aA, bA, hr, cond_true, cond_false] at hx
      · rwa [uIcc_of_le (by linarith)] at hx
      · rwa [uIcc_of_ge (by linarith)] at hx
    rcases htwo x with rfl | rfl <;> linarith [hm.1, hm.2]
  let tT : (Fin 2 → ℝ) → ℝ → (Fin 2 → Fin n) → Fin n → Data n 2 1 := fun hs hA g y =>
    turnTangle (fun x => (loc x).2) line hs aA bA (bif rev then hA else -2)
      (bif rev then -2 else hA) g (bif rev then y else st j) (bif rev then st j else y)
  have hh1 : ∀ x, |h1 x| ≤ 3 := fun x => by
    rcases htwo x with rfl | rfl <;> simp [h1, h0, hne] <;> norm_num
  have hinjA : Function.Injective
      (Fin.append h1 ![bif rev then -1 / 8 else -2, bif rev then -2 else -1 / 8]) := by
    refine injective_append_pair (fun x y he => ?_) (fun x he => ?_) (fun x he => ?_) ?_
    · rcases htwo x with rfl | rfl <;> rcases htwo y with rfl | rfl <;>
        simp [h1, h0, hne] at he ⊢ <;> norm_num at he
    · rcases htwo x with rfl | rfl <;> cases hr : rev <;> simp [h1, h0, hne, hr] at he <;>
        norm_num at he
    · rcases htwo x with rfl | rfl <;> cases hr : rev <;> simp [h1, h0, hne, hr] at he <;>
        norm_num at he
    · cases rev <;> norm_num
  have hinjB : Function.Injective
      (Fin.append h2 ![bif rev then -1 else -2, bif rev then -2 else -1]) := by
    refine injective_append_pair hinj2 (fun x he => ?_) (fun x he => ?_) ?_
    · rcases htwo x with rfl | rfl <;> cases hr : rev <;> simp [h2, hne, hr] at he <;>
        norm_num at he
    · rcases htwo x with rfl | rfl <;> cases hr : rev <;> simp [h2, hne, hr] at he <;>
        norm_num at he
    · cases rev <;> norm_num
  have hW : ∀ x : Fin n, IsTangle (fun x => (loc x).2) line
      (tT h1 (-1 / 8) (Function.update st j (Fin.rev x)) x) := fun x =>
    isTangle_turn hl3 hline hh1 ha3 hb3 (by cases rev <;> norm_num) (by cases rev <;> norm_num)
      hab hout hinjA
  have hW2 : ∀ (g : Fin 2 → Fin n) (y : Fin n),
      IsTangle (fun x => (loc x).2) line (tT h2 (-1) g y) := fun g y =>
    isTangle_turn hl3 hline hh2 ha3 hb3 (by cases rev <;> norm_num) (by cases rev <;> norm_num)
      hab hout hinjB
  have step2 := hbase.mk_plug_sLeg (R := R) (v := v) (h := h0) (j := j) (st := st) s rfl hμ hb
    hlow hgap (fun x hx => by
      obtain rfl := (htwo x).resolve_right hx
      simp [h0, hne]
      norm_num) hS hW
  -- removing the arc
  have hcap : ∀ (g : Fin 2 → Fin n) (y : Fin n),
      StatedSLnSkein.mk o R v (hbase.plug s (hW2 g y)) =
        capWeight v (st j) y • StatedSLnSkein.mk o R v (hbase.plug s (hT' g)) := by
    intro g y
    have hL2 := isTangle_level (side := fun x => (loc x).2) (st := g) hl3 hline hl3 hh2 hinj2
    rw [hbase.mk_plug_turn_neg s hl3 hline hh2 hinj2 ha3 hb3 (by cases rev <;> norm_num)
      (by cases rev <;> norm_num) hab (by cases rev <;> norm_num) ?_ hout ?_ (hW2 g y) hL2,
      hbase.mk_plug_level_congr s hl3 hline (fun x => ⟨hl3 x, ha x⟩)
        (fun x => ⟨hh2 x, hh _⟩) hinj2 (fun x z hxz => ?_) hL2 (hT' g)]
    · congr 1
      cases hr : rev <;> simp only [aA, bA, hr, cond_true, cond_false]
      · rw [if_pos (by linarith)]
      · rw [if_neg (by linarith)]
    · rcases htwo x with rfl | rfl <;> rcases htwo z with rfl | rfl <;>
        simp [h2, hne] at hxz ⊢ <;> linarith
    · cases hr : rev <;> simp only [aA, bA, hr, cond_true, cond_false] <;> constructor <;>
        intro hh' <;> linarith
    · intro x hx
      have hm : h2 x ∈ Icc (-2 : ℝ) (-1) := by
        cases hr : rev <;> simp only [hr, cond_true, cond_false] at hx
        · rwa [uIcc_of_le (by norm_num)] at hx
        · rwa [uIcc_of_ge (by norm_num)] at hx
      rcases htwo x with rfl | rfl <;> simp [h2, hne] at hm <;> linarith [hm.1, hm.2]
  -- exchanging the parallel pair
  have step3 : ∀ x : Fin n, StatedSLnSkein.mk o R v (hbase.plug s (hW x)) =
      SLnSkein.negStay v (st i) x • StatedSLnSkein.mk o R v (hbase.plug s
          (hW2 (Function.update (Function.update st i x) j (Fin.rev x)) (st i))) +
        SLnSkein.negSwap v (st i) x • StatedSLnSkein.mk o R v (hbase.plug s
          (hW2 (Function.update st j (Fin.rev x)) x)) := by
    intro x
    set hA8 : ℝ := bif rev then -1 / 8 else -2
    set hB8 : ℝ := bif rev then -2 else -1 / 8
    set st1 := Function.update st j (Fin.rev x)
    set l4 := Fin.append line ![aA, bA]
    set h4 := Fin.append h1 ![hA8, hB8]
    set g4 := Fin.append st1 ![bif rev then x else st j, bif rev then st j else x]
    have hl4 : ∀ y, |l4 y| ≤ 3 := fun y => by
      induction y using Fin.addCases with
      | left y => simpa [l4] using hl3 y
      | right y => simp only [l4, Fin.append_right]; fin_cases y <;> simp [ha3, hb3]
    have hh4 : ∀ y, |h4 y| ≤ 3 := fun y => by
      induction y using Fin.addCases with
      | left y => simpa [h4] using hh1 y
      | right y =>
        simp only [h4, Fin.append_right]
        cases hr : rev <;> fin_cases y <;> simp [hA8, hB8, hr] <;> norm_num
    have hline4 : Function.Injective l4 := injective_append_pair hline
      (fun y he => hout y (he ▸ left_mem_uIcc)) (fun y he => hout y (he ▸ right_mem_uIcc)) hab
    set B := hbase.isBase_turn hl4 hh4 (hW x)
    set p : Fin (2 + 2) := Fin.castAdd 2 i
    set z : Fin 2 := bif rev then 0 else 1 with hz
    set q : Fin (2 + 2) := Fin.natAdd 2 z
    have hlr : ∀ u w : Fin 2, Fin.castAdd 2 u ≠ Fin.natAdd 2 w := fun u w =>
      Fin.ne_of_lt (by simp [Fin.lt_def]; omega)
    have hq : ∀ {α : Type} (g : Fin 2 → α) (u w : α),
        Fin.append g ![u, w] q = bif rev then u else w := fun g u w => by
      simp only [q, Fin.append_right]
      cases hr : rev <;> simp [z, hr]
    have hfix : ∀ y : Fin (2 + 2), y ≠ p → y ≠ q → Equiv.swap p q y = y := fun y =>
      Equiv.swap_apply_of_ne_of_ne
    have hlev : ∀ (hs : Fin (2 + 2) → ℝ) (gs : Fin (2 + 2) → Fin n), (∀ y, |hs y| ≤ 3) →
        Function.Injective hs →
        IsTangle (fun y => (nestLoc loc (turnEnds fun x => (loc x).2) y).2) l4
          (levelTangle (fun y => (nestLoc loc (turnEnds fun x => (loc x).2) y).2) l4 l4 hs gs) :=
      fun hs gs h3 hi => isTangle_level hl4 hline4 hl4 h3 hi
    have hsw3 : ∀ y, |(h4 ∘ Equiv.swap p q) y| ≤ 3 := fun y => hh4 _
    have hswi : Function.Injective (h4 ∘ Equiv.swap p q) := hinjA.comp (Equiv.injective _)
    have hneg := B.mk_plug_level_neg (R := R) (v := v) (a := l4) (h := h4) (st := g4) (i := p)
      (j := q) (plugState s loc (tT h1 (-1 / 8) st1 x)) hl4 hline4 hl4 hh4 hinjA ?_ ?_ ?_ ?_
        (hlev _ _ hh4 hinjA)
      (hlev _ _ hsw3 hswi) (hlev _ _ hsw3 hswi)
    · rw [hbase.plug_turn s hl4 hh4 (hW x) hh4 (hW x)] at hneg
      have e2 : h4 ∘ Equiv.swap p q =
          Fin.append h2 ![bif rev then -1 else -2, bif rev then -2 else -1] := by
        funext y
        induction y using Fin.addCases with
        | left y =>
          rw [Function.comp_apply, Fin.append_left]
          rcases htwo y with rfl | rfl
          · rw [Equiv.swap_apply_left]
            show Fin.append h1 _ q = _
            rw [hq]
            cases hr : rev <;> simp [h2, hA8, hB8, hr, hne]
          · rw [hfix _ (fun he => hne (Fin.castAdd_injective _ _ he).symm) (hlr _ _)]
            simp only [h4, Fin.append_left]
            simp [h1, h2]
        | right y =>
          rw [Function.comp_apply, Fin.append_right]
          by_cases hy : y = z
          · subst hy
            rw [Equiv.swap_apply_right]
            simp only [h4, p, Fin.append_left]
            cases hr : rev <;> simp [h1, h0, z, hr, hne]
          · rw [hfix _ (hlr _ _).symm (fun he => hy (Fin.natAdd_injective _ _ he))]
            simp only [h4, Fin.append_right]
            cases hr : rev <;> fin_cases y <;> simp [z, hr, hA8, hB8] at hy ⊢
      have e3 : g4 ∘ Equiv.swap p q =
          Fin.append (Function.update (Function.update st i x) j (Fin.rev x))
            ![bif rev then st i else st j, bif rev then st j else st i] := by
        funext y
        induction y using Fin.addCases with
        | left y =>
          rw [Function.comp_apply, Fin.append_left]
          rcases htwo y with rfl | rfl
          · rw [Equiv.swap_apply_left]
            show Fin.append st1 _ q = _
            rw [hq]
            cases hr : rev <;> simp [hne]
          · rw [hfix _ (fun he => hne (Fin.castAdd_injective _ _ he).symm) (hlr _ _)]
            simp only [g4, Fin.append_left]
            simp [st1]
        | right y =>
          rw [Function.comp_apply, Fin.append_right]
          by_cases hy : y = z
          · subst hy
            rw [Equiv.swap_apply_right]
            simp only [g4, p, Fin.append_left]
            cases hr : rev <;> simp [st1, z, hr, hne]
          · rw [hfix _ (hlr _ _).symm (fun he => hy (Fin.natAdd_injective _ _ he))]
            simp only [g4, Fin.append_right]
            cases hr : rev <;> fin_cases y <;> simp [z, hr] at hy ⊢
      have eI : g4 p = st i := by
        simp only [g4, p, Fin.append_left]
        simp [st1, hne]
      have eA : g4 q = x := by
        show Fin.append st1 _ q = x
        rw [hq]
        cases rev <;> rfl
      simp only [e2, e3, eI, eA] at hneg
      rw [hbase.plug_turn s hl4 hh4 (hW x) (fun y => by rw [← e2]; exact hsw3 y) (hW2 _ _),
        hbase.plug_turn s hl4 hh4 (hW x) (fun y => by rw [← e2]; exact hsw3 y) (hW2 _ _)] at hneg
      exact hneg
    · show Fin.append line _ p < Fin.append line _ q
      rw [hq, Fin.append_left]
      cases hr : rev <;> simp [aA, bA, hr] <;> linarith
    · simp only [nestLoc, turnEnds, p, q, Fin.append_left, Fin.append_right, hsi]
      cases hr : rev <;> simp [z, hr]
    · show Fin.append h1 _ p < Fin.append h1 _ q
      rw [hq, Fin.append_left]
      cases hr : rev <;> simp [h1, h0, hA8, hB8, hr, hne] <;> norm_num
    · intro y hy hy'
      induction y using Fin.addCases with
      | left y =>
        rcases htwo y with rfl | rfl
        · exact absurd rfl hy
        · right
          show Fin.append h1 _ q < Fin.append h1 _ _
          rw [hq, Fin.append_left]
          cases hr : rev <;> simp [h1, hA8, hB8, hr] <;> norm_num
      | right y =>
        left
        have hy2 : y ≠ z := fun he => hy' (he ▸ rfl)
        simp only [h4, p, Fin.append_left, Fin.append_right]
        cases hr : rev <;> fin_cases y <;> simp [z, hr] at hy2 <;>
          simp [h1, h0, hA8, hB8, hr, hne]
  rw [step1, step2]
  simp only [step3, hcap, smul_add, smul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  rw [add_comm]
  congr 1
  · rw [Finset.sum_eq_single (Fin.rev (st j))]
    · rw [Fin.rev_rev, Function.update_eq_self, capWeight, if_pos (by rw [Fin.rev_rev]),
        mul_comm (SLnSkein.negSwap v _ _), ← mul_assoc, Units.inv_mul, one_mul]
    · intro x _ hx
      rw [capWeight, if_neg fun he => hx (by rw [he, Fin.rev_rev]), mul_zero, mul_zero, zero_smul]
    · exact fun h => absurd (Finset.mem_univ _) h
  · refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    ring

end WallTangle

end Skein
