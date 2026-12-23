import Canon.Other.Proofs.Lemmas.Knot.Tangle.Insertion
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.PairPermutations

/-!
# Pure short-circuit forms of changes by pure braid boxes

When a short-circuit shape closes to one component, the pairs of its minima and of its maxima
can be permuted so that its braid becomes pure. So a change of a knot word by a pure braid box is
a change of a pure braid under the short-circuit closure.

## Main definitions

* `Canon.SlicedTangle.shortCircuitColours`: the line of a short-circuit closure with colours.

## Main results

* `Canon.SlicedTangle.not_plainIsotopic_nil`: a connected word that is not empty is not isotopic
  to the empty word.
* `Canon.SlicedTangle.GammaChange.exists_shortCircuit`
-/

namespace Canon.SlicedTangle

open CodeValue (Word)

/-- Colouring twice to the one colour of plain words gives the word back. -/
theorem recolour_colourStrands {κ : Type} (c : Unit → κ) (w : Word) :
    recolour (fun _ : κ => ()) (w.map (Slice.colourStrands c)) = w := by
  rw [recolour, List.map_map]
  refine (List.map_congr_left fun x _ => ?_).trans (List.map_id _)
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon box => exact nomatch box
  | _ => simp [Slice.colourStrands, Generator.colourStrands, Prod.map, Function.comp_def]

/-- A connected word that is not empty is not isotopic to the empty word. -/
theorem not_plainIsotopic_nil {v : Word} (hc : ColourConnected v) (hv : v ≠ []) :
    ¬ PlainIsotopic [] [] v [] := by
  intro e
  obtain ⟨x, v, rfl⟩ := List.exists_cons_of_ne_nil hv
  let o : Word := [⟨[], .cup downEnd, []⟩, ⟨[], .cap downEnd, []⟩]
  have po : IsPath [] o [] := by
    simp [o, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have ho : ColourConnected o := by
    intro κ f q hq he
    obtain ⟨y, q, rfl, hy, he⟩ := List.map_eq_cons_iff.1 he
    obtain ⟨z, q, rfl, hz, he⟩ := List.map_eq_cons_iff.1 he
    obtain rfl := List.map_eq_nil_iff.1 he
    obtain ⟨l, a, r, rfl, hl, -, hr⟩ := exists_of_colourStrands_eq_cup hy
    obtain rfl := List.map_eq_nil_iff.1 hl
    obtain rfl := List.map_eq_nil_iff.1 hr
    obtain ⟨l, b, r, rfl, hl, -, hr⟩ := exists_of_colourStrands_eq_cap hz
    obtain rfl := List.map_eq_nil_iff.1 hl
    obtain rfl := List.map_eq_nil_iff.1 hr
    intro y₁ h₁ a₁ ha₁ y₂ h₂ a₂ ha₂ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      simp [Slice.tgt, Generator.tgt] at ha₁ ha₂
    rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl <;> rfl
  have hq : IsPath [] ((x :: v).map (Slice.colourStrands (Coupon := NoCoupon Bool) fun _ => true) ++
      o.map (Slice.colourStrands fun _ => false)) [] :=
    (IsPath.colourStrands (fun _ => true) e.1).append (IsPath.colourStrands (fun _ => false) po)
  have key := ho.of_plainIsotopic (by simpa using (e.append (.refl po)).symm) (fun _ : Bool => ())
    _ hq (by
      rw [recolour, List.map_append]
      exact congrArg₂ (· ++ ·) (recolour_colourStrands _ _) (recolour_colourStrands _ o))
  obtain ⟨hsrc, -⟩ := e.1
  obtain ⟨l, g, r⟩ := x
  obtain ⟨rfl, hsrc⟩ := List.append_eq_nil_iff.1 hsrc
  obtain ⟨hg, rfl⟩ := List.append_eq_nil_iff.1 hsrc
  cases g with
  | coupon box => exact nomatch box
  | crossing a b o => simp [Generator.src] at hg
  | cap a => simp [Generator.src] at hg
  | cup a =>
    have := key _ (List.mem_append_left _ List.mem_cons_self) (true, a.2)
      (by simp [Slice.tgt, Slice.colourStrands, Generator.colourStrands, Generator.tgt, Prod.map])
      _ (List.mem_append_right _ List.mem_cons_self) (false, false)
      (by simp [Slice.tgt, Slice.colourStrands, Generator.colourStrands, Generator.tgt, Prod.map])
      rfl
    simp at this

/-! ### Coloured lines -/

/-- The line of a short-circuit closure with the colour `c p` at the place `p`. -/
def shortCircuitColours : (ℕ → Bool) → ℕ → List (TangleEnd Bool)
  | c, 0 => [(c 0, false)]
  | c, k + 1 => (c 0, false) :: (c 1, true) :: shortCircuitColours (fun p => c (p + 2)) k

theorem map_shortCircuitColours : ∀ (c : ℕ → Bool) (k : ℕ),
    (shortCircuitColours c k).map (Prod.map (fun _ => ()) _root_.id) = shortCircuitLine k
  | _, 0 => rfl
  | c, k + 1 => by
    simp [shortCircuitColours, shortCircuitLine, map_shortCircuitColours (fun p => c (p + 2)) k]

@[simp]
theorem length_shortCircuitColours : ∀ (c : ℕ → Bool) (k : ℕ),
    (shortCircuitColours c k).length = 2 * k + 1
  | _, 0 => rfl
  | c, k + 1 => by
    simp [shortCircuitColours, length_shortCircuitColours (fun p => c (p + 2)) k]
    omega

theorem getElem?_shortCircuitColours : ∀ (c : ℕ → Bool) (k p : ℕ), p < 2 * k + 1 →
    (shortCircuitColours c k)[p]? = some (c p, decide (Odd p))
  | c, 0, p, h => by
    obtain rfl : p = 0 := by omega
    simp [shortCircuitColours]
  | c, k + 1, 0, h => by simp [shortCircuitColours]
  | c, k + 1, 1, h => by simp [shortCircuitColours]
  | c, k + 1, p + 2, h => by
    simp [shortCircuitColours, getElem?_shortCircuitColours (fun p => c (p + 2)) k p (by omega),
      Nat.odd_add]

/-- The minima lift when each of them has one colour. -/
theorem exists_lift_shortCircuitBottom : ∀ (c : ℕ → Bool) (k : ℕ),
    (∀ j < k, c (2 * j) = c (2 * j + 1)) →
    ∃ q : List (Slice Bool (NoCoupon Bool)),
      IsPath [(c (2 * k), false)] q (shortCircuitColours c k) ∧
      recolour (fun _ => ()) q = shortCircuitBottom k
  | c, 0, _ => ⟨[], rfl, rfl⟩
  | c, k + 1, h => by
    obtain ⟨q, hq, e⟩ := exists_lift_shortCircuitBottom (fun p => c (p + 2)) k fun j hj => by
      simpa [mul_add, add_right_comm] using h (j + 1) (by omega)
    refine ⟨⟨[], .cup (c 0, false), [(c (2 * (k + 1)), false)]⟩ ::
      q.map (Slice.whisker · [(c 0, false), (c 1, true)] []), ⟨rfl, ?_⟩, ?_⟩
    · simpa [shortCircuitColours, Slice.tgt, Generator.tgt, TangleEnd.flip, mul_add,
        ← h 0 (by omega)] using hq.whisker [(c 0, false), (c 1, true)] []
    · simp [recolour, shortCircuitBottom, ← e, Slice.colourStrands, Generator.colourStrands,
        Slice.whisker, Function.comp_def]

/-- The maxima lift when each of them has one colour. -/
theorem exists_lift_shortCircuitTop : ∀ (c : ℕ → Bool) (k : ℕ),
    (∀ j < k, c (2 * j + 1) = c (2 * j + 2)) →
    ∃ q : List (Slice Bool (NoCoupon Bool)), IsPath (shortCircuitColours c k) q [(c 0, false)] ∧
      recolour (fun _ => ()) q = shortCircuitTop k
  | c, 0, _ => ⟨[], rfl, rfl⟩
  | c, k + 1, h => by
    obtain ⟨q, hq, e⟩ := exists_lift_shortCircuitTop (fun p => c (p + 2)) k fun j hj => by
      simpa [mul_add, add_right_comm] using h (j + 1) (by omega)
    refine ⟨q.map (Slice.whisker · [(c 0, false), (c 1, true)] []) ++
      [⟨[(c 0, false)], .cap (c 1, true), []⟩],
      IsPath.append (t := [(c 0, false), (c 1, true), (c 2, false)]) ?_ ?_, ?_⟩
    · simpa [shortCircuitColours] using hq.whisker [(c 0, false), (c 1, true)] []
    · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip,
        show c 2 = c 1 from (h 0 (by omega)).symm]
    · simp [recolour, shortCircuitTop, ← e, Slice.colourStrands, Generator.colourStrands,
        Slice.whisker, Function.comp_def]

section

variable {κ κ' : Type*} (f : κ → κ')

theorem map_swapAt : ∀ (s : List (TangleEnd κ)) (i : ℕ),
    (swapAt s i).map (Prod.map f _root_.id) = swapAt (s.map (Prod.map f _root_.id)) i
  | [], i => by cases i <;> rfl
  | [_], 0 => rfl
  | _ :: _ :: _, 0 => rfl
  | a :: r, i + 1 => by simp [swapAt, map_swapAt r i]

theorem map_crossingAt : ∀ (s : List (TangleEnd κ)) (i : ℕ) (o : Bool),
    (crossingAt (Coupon := NoCoupon κ) s i o).map
        (Slice.colourStrands (Coupon := NoCoupon κ') f) =
      crossingAt (s.map (Prod.map f _root_.id)) i o
  | [], i, o => by cases i <;> rfl
  | [_], 0, o => rfl
  | a :: b :: r, 0, o => rfl
  | a :: r, i + 1, o => by
    simp [crossingAt, ← map_crossingAt r i o, Slice.colourStrands, Slice.whisker,
      Function.comp_def]

theorem map_braidEnds {n : ℕ} (s : List (TangleEnd κ)) : ∀ w : BraidWord n,
    (braidEnds s w).map (Prod.map f _root_.id) = braidEnds (s.map (Prod.map f _root_.id)) w
  | [] => rfl
  | l :: w => by simp [braidEnds, map_swapAt, map_braidEnds s w]

theorem map_braidSlices {n : ℕ} (s : List (TangleEnd κ)) : ∀ w : BraidWord n,
    (braidSlices (Coupon := NoCoupon κ) s w).map
        (Slice.colourStrands (Coupon := NoCoupon κ') f) =
      braidSlices (s.map (Prod.map f _root_.id)) w
  | [] => rfl
  | l :: w => by simp [braidSlices, map_crossingAt, map_braidSlices s w, map_braidEnds]

end

/-- In a connected short-circuit shape every colouring that is constant at each minimum and each
maximum, and equal at the two free places, is constant. -/
theorem colour_eq_of_colourConnected {k : ℕ} {x : BraidWord (2 * k + 1)}
    (hc : ColourConnected (closeLong (shortCircuitWord x)))
    (hx : braidEnds (shortCircuitLine k) x = shortCircuitLine k) (c c' : ℕ → Bool)
    (hmove : ∀ p : Fin (2 * k + 1),
      c' (BraidGroup.toPerm (BraidGroup.ofWord x) p : ℕ) = c (p : ℕ))
    (hbottom : ∀ j < k, c (2 * j) = c (2 * j + 1))
    (htop : ∀ j < k, c' (2 * j + 1) = c' (2 * j + 2)) (hfree : c' 0 = c (2 * k))
    (p : Fin (2 * k + 1)) : c (p : ℕ) = c (2 * k) := by
  let π := BraidGroup.toPerm (BraidGroup.ofWord x)
  have hends : braidEnds (shortCircuitColours c k) x = shortCircuitColours c' k := by
    refine List.ext_getElem? fun m => ?_
    by_cases hm : m < 2 * k + 1
    · obtain ⟨y, hy⟩ := π.surjective ⟨m, hm⟩
      have h₁ := getElem?_braidEnds (shortCircuitColours c k) (length_shortCircuitColours c k) x y
      have h₂ := getElem?_braidEnds (shortCircuitLine k) (length_shortCircuitLine k) x y
      rw [getElem?_shortCircuitColours _ _ _ y.2] at h₁
      rw [hx, getElem?_shortCircuitLine k _ (π y).2, getElem?_shortCircuitLine k _ y.2] at h₂
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h₂
      rw [show m = (π y : ℕ) by rw [hy], getElem?_shortCircuitColours _ _ _ (π y).2, hmove y, h₁,
          h₂]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  obtain ⟨q₁, hq₁, e₁⟩ := exists_lift_shortCircuitBottom c k hbottom
  obtain ⟨q₃, hq₃, e₃⟩ := exists_lift_shortCircuitTop c' k htop
  have hq₂ : IsPath (shortCircuitColours c k) (braidSlices (Coupon := NoCoupon Bool)
      (shortCircuitColours c k) x)
      (shortCircuitColours c' k) := hends ▸ isPath_braidSlices _ x
  set z := c (2 * k)
  rw [hfree] at hq₃
  let q : List (Slice Bool (NoCoupon Bool)) := ⟨[], .cup (z, true), []⟩ ::
    ((q₁ ++ (braidSlices (shortCircuitColours c k) x ++ q₃)).map (Slice.whisker · [(z, true)] []) ++
      [⟨[], .cap (z, true), []⟩])
  have hq : IsPath [] q [] := by
    refine ⟨rfl, IsPath.append (t := [(z, true), (z, false)]) ?_ ?_⟩
    · simpa [Slice.tgt, Generator.tgt, TangleEnd.flip] using
        (hq₁.append (hq₂.append hq₃)).whisker [(z, true)] []
    · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]
  have he : recolour (fun _ => ()) q = closeLong (shortCircuitWord x) := by
    have e₂ := map_braidSlices (fun _ : Bool => ()) (shortCircuitColours c k) x
    rw [map_shortCircuitColours] at e₂
    simp [q, recolour, closeLong, shortCircuitWord, ← e₁, ← e₂, ← e₃, Slice.colourStrands,
      Generator.colourStrands, Slice.whisker, Function.comp_def]
  obtain ⟨y, hy, hty⟩ : ∃ y ∈ q, y.tgt = (z, true) :: shortCircuitColours c k := by
    have h := hq₁.whisker [(z, true)] []
    have h' : IsPath [] (⟨[], .cup (z, true), []⟩ :: q₁.map (Slice.whisker · [(z, true)] []))
        ((z, true) :: shortCircuitColours c k) := by
      refine ⟨rfl, ?_⟩
      simpa [Slice.tgt, Generator.tgt, TangleEnd.flip] using h
    rcases h'.eq_or_exists_tgt with e | ⟨y, hy, e⟩
    · simp at e
    · refine ⟨y, ?_, e⟩
      simp only [q, List.mem_cons, List.mem_append, List.map_append] at hy ⊢
      tauto
  have hp : (c (p : ℕ), decide (Odd (p : ℕ))) ∈ shortCircuitColours c k :=
    List.mem_of_getElem? (getElem?_shortCircuitColours c k p p.2)
  exact hc (fun _ => ()) q hq he y hy _ (hty ▸ List.mem_cons_of_mem _ hp) y hy _
    (hty ▸ List.mem_cons_self) rfl

/-! ### The relabelling of the pairs -/

/-- The permutations of the minima and of the maxima that straighten a permutation of the places
with one orbit round the short-circuit closure. -/
theorem exists_straightening {k : ℕ} (A : Equiv.Perm (Fin (k + 1))) (B : Equiv.Perm (Fin k))
    (hconn : ∀ S : Fin (k + 1) → Bool,
      (∀ y, A y = 0 → S y = S (Fin.last k)) →
      (∀ y i, A y = Fin.succ i → S y = S (B⁻¹ i).castSucc) → ∀ y, S y = S (Fin.last k)) :
    ∃ σ τ : Equiv.Perm (Fin k), (∀ i, τ (B (σ i)) = i) ∧
      ∀ y : Fin (k + 1), (∀ i, A (Fin.lastCases (Fin.last k) (fun j => (σ j).castSucc) y) =
        Fin.succ i → (τ i).succ = y) ∧
        (A (Fin.lastCases (Fin.last k) (fun j => (σ j).castSucc) y) = 0 → y = 0) := by
  classical
  let g : Fin (k + 1) → Fin (k + 1) := fun y =>
    Fin.cases (Fin.last k) (fun i => (B⁻¹ i).castSucc) (A y)
  have g_inj : Function.Injective g := by
    intro y y' h
    apply A.injective
    simp only [g] at h
    induction hy : A y using Fin.cases with
    | zero =>
      induction hy' : A y' using Fin.cases with
      | zero => rfl
      | succ i' => simp [hy, hy', Fin.ext_iff] at h; omega
    | succ i =>
      induction hy' : A y' using Fin.cases with
      | zero => simp [hy, hy', Fin.ext_iff] at h; omega
      | succ i' => simpa [hy, hy'] using h
  let G : Equiv.Perm (Fin (k + 1)) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 g_inj)
  have hG : ∀ y, G y = Fin.cases (Fin.last k) (fun i => (B⁻¹ i).castSucc) (A y) := fun _ => rfl
  have hsame : ∀ y, G.SameCycle (Fin.last k) y := fun y => by
    have h := hconn (fun y => decide (G.SameCycle (Fin.last k) y)) (fun y hy => ?_)
      (fun y i hy => ?_) y
    · simpa [Equiv.Perm.SameCycle.refl] using h
    · have : G y = Fin.last k := by simp [hG, hy]
      simp [Equiv.Perm.SameCycle.refl, ← Equiv.Perm.sameCycle_apply_right (y := y), this]
    · have : G y = (B⁻¹ i).castSucc := by simp [hG, hy]
      simp [← Equiv.Perm.sameCycle_apply_right (y := y), this]
  let q : Fin (k + 1) → Fin (k + 1) := fun i => G^[(i : ℕ)] (Fin.last k)
  have hper : Fin.last k ∈ Function.periodicPts G :=
    G.injective.mem_periodicPts (Fin.last k)
  set m := Function.minimalPeriod G (Fin.last k)
  have hm : k + 1 ≤ m := by
    refine le_of_eq_of_le (Fintype.card_fin (k + 1)).symm ?_
    refine le_of_le_of_eq (Fintype.card_le_of_surjective
      (fun i : Fin m => G^[(i : ℕ)] (Fin.last k)) fun y => ?_) (Fintype.card_fin m)
    obtain ⟨i, hi⟩ := (hsame y).exists_nat_pow_eq
    refine ⟨⟨i % m, Nat.mod_lt _ (Function.minimalPeriod_pos_of_mem_periodicPts hper)⟩, ?_⟩
    rw [← hi, Equiv.Perm.coe_pow]
    exact Function.iterate_mod_minimalPeriod_eq
  have q_inj : Function.Injective q := fun i j h => Fin.ext
    (Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 (lt_of_lt_of_le i.2 hm))
      (Set.mem_Iio.2 (lt_of_lt_of_le j.2 hm)) h)
  have q_next : ∀ i : Fin k, G (q i.castSucc) = q i.succ := fun i => by
    simp [q, Function.iterate_succ_apply']
  have q_zero : q 0 = Fin.last k := rfl
  have q_ne : ∀ j : Fin k, q (Fin.rev j.castSucc) ≠ Fin.last k := fun j h => by
    have := congrArg Fin.val (q_inj (h.trans q_zero.symm))
    simp at this
    omega
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective
    (fun j => (q (Fin.rev j.castSucc)).castPred (q_ne j))
    (Finite.injective_iff_bijective.1 fun i j h => by
      simpa using q_inj (Fin.castPred_inj.1 h))
  have hσ : ∀ y, Fin.lastCases (Fin.last k) (fun j => (σ j).castSucc) y = q y.rev := fun y => by
    induction y using Fin.lastCases with
    | last => simp [q_zero]
    | cast j => simp [σ]
  have g_succ : ∀ j : Fin k, G (q (Fin.succ j).rev) = q (Fin.rev j.castSucc) := fun j => by
    rw [Fin.rev_succ, q_next, Fin.rev_castSucc]
  have g_zero : G (q (Fin.rev 0)) = Fin.last k := by
    obtain ⟨y, hy⟩ := G.surjective (Fin.last k)
    obtain ⟨i, rfl⟩ := (Finite.injective_iff_bijective.1 q_inj).2 y
    induction i using Fin.lastCases with
    | last => simpa using hy
    | cast i =>
      rw [q_next] at hy
      exact absurd (q_inj (hy.trans q_zero.symm)) (Fin.succ_ne_zero i)
  refine ⟨σ, (B * σ)⁻¹, fun i => by simp [mul_inv_rev], fun y => ⟨fun i hi => ?_, fun hy => ?_⟩⟩
  · rw [hσ] at hi
    induction y using Fin.cases with
    | zero =>
      have := g_zero
      rw [hG, hi, Fin.cases_succ] at this
      exact absurd this (Fin.castSucc_lt_last _).ne
    | succ j =>
      have := g_succ j
      rw [hG, hi, Fin.cases_succ, ← hσ, Fin.lastCases_castSucc, Fin.castSucc_inj] at this
      rw [show i = B (σ j) from Equiv.Perm.inv_eq_iff_eq.1 this]
      simp [mul_inv_rev]
  · rw [hσ] at hy
    induction y using Fin.cases with
    | zero => rfl
    | succ j =>
      have := g_succ j
      rw [hG, hy, Fin.cases_zero, ← hσ, Fin.lastCases_castSucc] at this
      exact absurd this.symm (Fin.castSucc_lt_last _).ne

/-- A connected short-circuit shape becomes one of a pure braid when its pairs are permuted. -/
theorem exists_pure_of_colourConnected {k : ℕ} {x : BraidWord (2 * k + 1)}
    (hc : ColourConnected (closeLong (shortCircuitWord x)))
    (hx : braidEnds (shortCircuitLine k) x = shortCircuitLine k) :
    ∃ T B : BraidWord (2 * k + 1), TopFree k T ∧ BottomFree k B ∧
      BraidGroup.ofWord (T ++ (x ++ B)) ∈ BraidGroup.pureBraidGroup (2 * k + 1) := by
  let π := BraidGroup.toPerm (BraidGroup.ofWord x)
  have par : ∀ p, Odd (π p : ℕ) ↔ Odd (p : ℕ) := fun p => by
    have h := getElem?_braidEnds (shortCircuitLine k) (length_shortCircuitLine k) x p
    rw [hx, getElem?_shortCircuitLine k _ (π p).2, getElem?_shortCircuitLine k _ p.2] at h
    simpa using h
  have hA : ∀ y : Fin (k + 1), ∃ z : Fin (k + 1), (π ⟨2 * y, by omega⟩ : ℕ) = 2 * z := fun y => by
    obtain ⟨z, hz⟩ : Even (π ⟨2 * y, by omega⟩ : ℕ) :=
      Nat.not_odd_iff_even.1 fun h => Nat.not_odd_iff_even.2 (even_two_mul _) ((par _).1 h)
    exact ⟨⟨z, by have := (π ⟨2 * y, by omega⟩).2; omega⟩, by simp; omega⟩
  have hB : ∀ i : Fin k, ∃ j : Fin k, (π ⟨2 * i + 1, by omega⟩ : ℕ) = 2 * j + 1 := fun i => by
    obtain ⟨z, hz⟩ : Odd (π ⟨2 * i + 1, by omega⟩ : ℕ) := (par _).2 (odd_two_mul_add_one _)
    exact ⟨⟨z, by have := (π ⟨2 * i + 1, by omega⟩).2; omega⟩, by simp; omega⟩
  choose a ha using hA
  choose b hb using hB
  let A : Equiv.Perm (Fin (k + 1)) := Equiv.ofBijective a (Finite.injective_iff_bijective.1
    fun y y' h => by
      have := π.injective (Fin.ext (by rw [ha, ha, h]) :
        π ⟨2 * y, by omega⟩ = π ⟨2 * y', by omega⟩)
      exact Fin.ext (by simpa using this))
  let B : Equiv.Perm (Fin k) := Equiv.ofBijective b (Finite.injective_iff_bijective.1
    fun y y' h => by
      have := π.injective (Fin.ext (by rw [hb, hb, h]) :
        π ⟨2 * y + 1, by omega⟩ = π ⟨2 * y' + 1, by omega⟩)
      exact Fin.ext (by simpa using this))
  have hAπ : ∀ (y : Fin (k + 1)) (p : Fin (2 * k + 1)), (p : ℕ) = 2 * y →
      (BraidGroup.toPerm (BraidGroup.ofWord x) p : ℕ) = 2 * (A y : ℕ) :=
    fun y p hp => by rw [show p = ⟨2 * y, by omega⟩ from Fin.ext hp]; exact ha y
  have hBπ : ∀ (i : Fin k) (p : Fin (2 * k + 1)), (p : ℕ) = 2 * i + 1 →
      (BraidGroup.toPerm (BraidGroup.ofWord x) p : ℕ) = 2 * (B i : ℕ) + 1 :=
    fun i p hp => by rw [show p = ⟨2 * i + 1, by omega⟩ from Fin.ext hp]; exact hb i
  obtain ⟨σ, τ, hup, hdown⟩ := exists_straightening A B fun S h0 hsucc y => by
    -- the colouring of the places by `S`
    let c : ℕ → Bool := fun p => if h : p / 2 < k + 1 then S ⟨p / 2, h⟩ else true
    let c' : ℕ → Bool := fun p => if h : p < 2 * k + 1 then c (π⁻¹ ⟨p, h⟩ : ℕ) else true
    have hmove : ∀ p : Fin (2 * k + 1),
        c' (BraidGroup.toPerm (BraidGroup.ofWord x) p : ℕ) = c (p : ℕ) := fun p => by
      simp only [c']
      rw [dif_pos (BraidGroup.toPerm (BraidGroup.ofWord x) p).2]
      exact congrArg (fun q : Fin (2 * k + 1) => c (q : ℕ)) (π.symm_apply_apply p)
    have hc₀ : ∀ (p : ℕ) (y : Fin (k + 1)), p / 2 = y → c p = S y := fun p y h => by
      simp only [c]
      rw [dif_pos (by omega)]
      exact congrArg S (Fin.ext h)
    have hlast : c (2 * k) = S (Fin.last k) := hc₀ _ _ (by simp)
    have := colour_eq_of_colourConnected hc hx c c' hmove
      (fun j hj => by
        rw [hc₀ (2 * j) ⟨j, by omega⟩ (by simp),
          hc₀ (2 * j + 1) ⟨j, by omega⟩ (by simp; omega)])
      (fun j hj => by
        obtain ⟨z, hz⟩ := A.surjective (Fin.succ ⟨j, hj⟩)
        have e₁ := hmove ⟨2 * (B⁻¹ ⟨j, hj⟩ : Fin k) + 1, by omega⟩
        have e₂ := hmove ⟨2 * z, by omega⟩
        rw [hBπ (B⁻¹ ⟨j, hj⟩) _ rfl] at e₁
        rw [hAπ z _ rfl, hz] at e₂
        simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, Fin.val_succ] at e₁ e₂
        rw [e₁, show 2 * j + 2 = 2 * (j + 1) by ring, e₂,
          hc₀ (2 * z) z (by simp), hsucc z _ hz,
          hc₀ _ (B⁻¹ ⟨j, hj⟩).castSucc (by simp; omega)])
      (by
        obtain ⟨z, hz⟩ := A.surjective 0
        have e := hmove ⟨2 * z, by omega⟩
        rw [hAπ z _ rfl, hz, Fin.val_zero, mul_zero] at e
        rw [e, hlast, hc₀ (2 * z) z (by simp), h0 z hz])
      ⟨2 * y, by omega⟩
    rwa [hc₀ (2 * y) y (by simp), hlast] at this
  obtain ⟨T, hT, mT⟩ := exists_topFree τ
  obtain ⟨U, hU, mU⟩ := exists_bottomFree σ
  refine ⟨T, U, hT, hU, MonoidHom.mem_ker.2 (Equiv.ext fun p => Fin.ext ?_)⟩
  simp only [BraidGroup.ofWord_append, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  rcases Nat.even_or_odd' (p : ℕ) with ⟨i, hi | hi⟩
  · -- downward places
    set y : Fin (k + 1) := ⟨i, by omega⟩ with hy
    have e₁ : (BraidGroup.toPerm (BraidGroup.ofWord U) p : ℕ) =
        2 * (Fin.lastCases (Fin.last k) (fun j => (σ j).castSucc) y : Fin (k + 1)) := by
      induction hy' : y using Fin.lastCases with
      | last =>
        have hik : i = k := by simpa [hy, Fin.ext_iff] using hy'
        rw [mU.1 p (Or.inr (by omega))]
        simp
        omega
      | cast j =>
        have hij : i = j := by simpa [hy, Fin.ext_iff] using hy'
        simpa using mU.2 j 0 p (by simp; omega)
    have e₂ := hAπ _ _ e₁
    obtain ⟨h₁, h₂⟩ := hdown y
    induction hA' : A (Fin.lastCases (Fin.last k) (fun j => (σ j).castSucc) y) using Fin.cases with
    | zero =>
      rw [hA', Fin.val_zero, mul_zero] at e₂
      rw [mT.1 _ (Or.inl (by omega)), e₂]
      have := congrArg Fin.val (h₂ hA')
      simp [hy] at this
      omega
    | succ j =>
      rw [hA', Fin.val_succ] at e₂
      rw [mT.2 j 1 _ (by simp; omega)]
      have := congrArg Fin.val (h₁ j hA')
      simp [hy] at this
      simp
      omega
  · -- upward places
    have e₁ := mU.2 ⟨i, by omega⟩ 1 p (by simp; omega)
    have e₂ := hBπ (σ ⟨i, by omega⟩) _ (by simpa using e₁)
    rw [mT.2 (B (σ ⟨i, by omega⟩)) 0 _ (by simp; omega), hup]
    simp
    omega

/-- Permuting the pairs of a short-circuit shape does not change its word up to isotopy. -/
theorem plainIsotopic_closeLong_free {k : ℕ} {x T B : BraidWord (2 * k + 1)}
    (hx : braidEnds (shortCircuitLine k) x = shortCircuitLine k) (hT : TopFree k T)
    (hB : BottomFree k B) :
    PlainIsotopic [] [] (closeLong (shortCircuitWord x))
      (closeLong (shortCircuitWord (T ++ (x ++ B)))) := by
  refine plainIsotopic_closeLong (PlainIsotopic.symm ?_)
  simp only [shortCircuitWord, braidSlices_append, braidEnds_append, hB.1, hx, List.append_assoc]
  have p := (isPath_braidSlices (Coupon := NoCoupon Unit) (shortCircuitLine k) x).trans_eq hx
  have h₁ := (PlainIsotopic.refl ((isPath_shortCircuitBottom k).append
    (((isPath_braidSlices (Coupon := NoCoupon Unit) _ B).trans_eq hB.1).append p))).append hT.2
  have h₂ := hB.2.append ((PlainIsotopic.refl p).append (.refl (isPath_shortCircuitTop k)))
  simp only [List.append_assoc] at h₁ h₂
  exact h₁.trans h₂

/-- **The short-circuit normal form of a change.** A change of a connected word by a pure braid
box of depth `n` is a change of a pure braid of depth `n` under the short-circuit closure. -/
theorem GammaChange.exists_shortCircuit {n : ℕ} {v v' : Word} (h : GammaChange n v v')
    (hc : ColourConnected v) (hne : v ≠ []) :
    ∃ (k : ℕ) (w w' : BraidWord (2 * k + 1)),
      BraidGroup.ofWord w ∈ BraidGroup.pureBraidGroup (2 * k + 1) ∧
      BraidGroup.ofWord w' ∈ BraidGroup.pureBraidGroup (2 * k + 1) ∧
      BraidGroup.ofWord w * (BraidGroup.ofWord w')⁻¹ ∈ BraidGroup.pureGamma n (2 * k + 1) ∧
      PlainIsotopic [] [] v (closeLong (shortCircuitWord w)) ∧
      PlainIsotopic [] [] v' (closeLong (shortCircuitWord w')) := by
  obtain ⟨k, x, x', hx, hx', hg, i, i'⟩ := h.exists_shape (not_plainIsotopic_nil hc hne)
  obtain ⟨T, B, hT, hB, hp⟩ := exists_pure_of_colourConnected (hc.of_plainIsotopic i) hx
  have hgw : BraidGroup.ofWord (T ++ (x ++ B)) * (BraidGroup.ofWord (T ++ (x' ++ B)))⁻¹ ∈
      BraidGroup.pureGamma n (2 * k + 1) := by
    simpa [mul_assoc] using
      (pureGamma_normal n (2 * k + 1)).conj_mem _ hg (BraidGroup.ofWord T)
  refine ⟨k, T ++ (x ++ B), T ++ (x' ++ B), hp, ?_, hgw,
    i.trans (plainIsotopic_closeLong_free hx hT hB),
    i'.trans (plainIsotopic_closeLong_free hx' hT hB)⟩
  have := mul_mem (inv_mem (pureGamma_le_pure n (2 * k + 1) hgw)) hp
  simpa [mul_assoc] using this

end Canon.SlicedTangle
