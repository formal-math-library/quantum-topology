/-
From the list of an instance to the system of orbit counting, and from the orbits to the answer.
-/
import Canon.Lemmas.NormalSurfaces.Counting.Bridge
import Canon.Lemmas.NormalSurfaces.Counting.ComponentList
import Canon.Lemmas.NormalSurfaces.Counting.InputSystemPolyTime
import Canon.Lemmas.NormalSurfaces.OrbitCount.Tally

/-!
# The two ends of the counting program

The list that writes a gluing and a coordinate vector is turned, in polynomial time, into the
universe, the pairings and the weights from which orbit counting starts; the entries left by
orbit counting are turned, in polynomial time, into the integers of the answer.  Pairings are
tuples here, weights differences of two numbers, and an integer is its absolute value and sign.

## Main results

* `NormalSurfaces.programInput_inputList`, `NormalSurfaces.polyTime_programInput`.
* `NormalSurfaces.answerNumbers_map`, `NormalSurfaces.polyTime_answerNumbers`.
* `NormalSurfaces.answerIntegers_injective`: the integers determine the answer.
-/

namespace NormalSurfaces

open Complexity Complexity.PCode NormalSurface OrbitCount

/-- The universe, the pairings and the weights of the instance that a list writes. -/
def programInput (L : List ℕ) :
    ℕ × List (ℕ × ℕ × ℕ × Bool × Bool) × List (ℕ × ℕ × ℕ) :=
  let n := min (L.head?.getD 0) L.length
  let c := paddedList n (readInput L).1
  let xs := extendList n (readInput L).2
  (xs.sum, (systemTuples c xs).filter (fun e => decide (0 < e.2.2.1)), weightTuples c xs)

/-- The integers that write an answer. -/
def answerIntegers (r : ℕ × List ((ℤ × Bool) × ℕ)) : List ℤ :=
  (r.1 : ℤ) :: r.2.flatMap fun e => [e.1.1, if e.1.2 then 1 else 0, (e.2 : ℤ)]

/-- An integer by its absolute value and its sign. -/
def absSign (z : ℤ) : ℕ × Bool := (z.natAbs, decide (z < 0))

/-- The absolute values and signs of the answer, from finished orbits with coded weights. -/
def answerNumbers (found : List (ℕ × (ℕ × Bool) × Bool)) : List (ℕ × Bool) :=
  ((found.map Prod.fst).sum, false) :: (componentTypes found).flatMap fun e =>
    [e.1.1, ((bif e.1.2 then 1 else 0), false), (e.2, false)]

/-- An integer is determined by its absolute value and its sign. -/
theorem absSign_injective : Function.Injective absSign := fun a b h => by
  simp only [absSign, Prod.mk.injEq, decide_eq_decide] at h
  omega

/-- The integers determine the answer. -/
theorem answerIntegers_injective : Function.Injective answerIntegers := by
  have key : ∀ l l' : List ((ℤ × Bool) × ℕ),
      (l.flatMap fun e => [e.1.1, if e.1.2 then 1 else 0, (e.2 : ℤ)]) =
        (l'.flatMap fun e => [e.1.1, if e.1.2 then 1 else 0, (e.2 : ℤ)]) → l = l' := by
    intro l
    induction l with
    | nil => intro l' h; cases l' with | nil => rfl | cons e l' => simp at h
    | cons e l ih =>
      intro l' h
      cases l' with
      | nil => simp at h
      | cons e' l' =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq,
          Nat.cast_inj] at h
        obtain ⟨⟨z, o⟩, m⟩ := e
        obtain ⟨⟨z', o'⟩, m'⟩ := e'
        obtain ⟨rfl, ho, rfl, h⟩ := h
        rw [ih l' h]
        cases o <;> cases o' <;> simp_all
  rintro ⟨r, l⟩ ⟨r', l'⟩ h
  simp only [answerIntegers, List.cons.injEq, Nat.cast_inj] at h
  rw [h.1, key l l' h.2]

/-- **The instance that the list of a gluing with coordinates writes.** -/
theorem programInput_inputList {n : ℕ} (G : PartialGluing n) (x : Fin n × Fin 7 → ℕ) :
    (programInput (inputList G x)).1 = total (extendCoordinates x) ∧
      (programInput (inputList G x)).2.1 = (properPairings G (extendCoordinates x)).map
        (fun p : Pairing => (p.low, p.high, p.width, p.rev, p.odd)) ∧
      blockWeights (extendCoordinates x) (fun q => eulerWeight G (leastEdges G) q.1 q.2) =
        (programInput (inputList G x)).2.2.map fun e => (e.1, (e.2.1 : ℤ) - e.2.2) := by
  have hread := readInput_cons G ((List.finRange n).flatMap fun t => List.ofFn fun k => x (t, k))
  have hn : min ((inputList G x).head?.getD 0) (inputList G x).length = n := by
    have h : ((List.finRange n).flatMap fun t => List.ofFn fun k => x (t, k)).length = 7 * n := by
      simp [List.length_flatMap, mul_comm]
    simp only [inputList, List.cons_append, List.head?_cons, Option.getD_some, List.length_cons,
      List.length_append, h]
    omega
  have hext : extendList n ((List.finRange n).flatMap fun t => List.ofFn fun k => x (t, k)) =
      NormalSurface.coordinateList (extendCoordinates x) :=
    extendList_eq x _ (extendCoordinates_castLE x) fun t k hk => by
      simp [extendCoordinates, not_lt.2 hk]
  unfold programInput
  simp only [hn]
  rw [show readInput (inputList G x) = _ from hread]
  simp only [hext]
  refine ⟨?_, ?_, map_blockWeights G _⟩
  · rw [coordinateList_eq_map_blocks]
    rfl
  · change (systemTuples (gluingList G) _).filter _ = _
    rw [← map_systemPairings, properPairings, List.filter_map]
    rfl

/-- **The set-up is computed in polynomial time.** -/
theorem polyTime_programInput : PolyTime programInput := by
  have hn : PolyTime fun L : List ℕ => List.replicate (min (L.head?.getD 0) L.length) () :=
    PolyTime.unaryMin ((polyTime_id.head?).getD (polyTime_const 0)) polyTime_id.length
  have hc := polyTime_paddedList (PolyTime.of_unary hn) hn polyTime_readInput.fst
  have hxs := polyTime_extendList hn polyTime_readInput.snd
  have hle : ∀ L : List ℕ, (paddedList (min (L.head?.getD 0) L.length) (readInput L).1).headI ≤
      (paddedList (min (L.head?.getD 0) L.length) (readInput L).1).length :=
    fun L => headI_le_length_paddedList _ _
  refine (polyTime_listSum hxs).prodMk (PolyTime.prodMk ?_ (polyTime_weightTuples hc hxs hle))
  exact PolyTime.filter (p := fun (_ : List ℕ) (e : ℕ × ℕ × ℕ × Bool × Bool) =>
      decide (0 < e.2.2.1))
    (PolyTime.natLT (polyTime_const 0)
      (PolyTime.snd' (α := List ℕ) (β := ℕ × ℕ × ℕ × Bool × Bool)).snd.snd.fst)
    (polyTime_systemTuples hc hxs hle)

variable {κ μ : Type*} [DecidableEq κ] [DecidableEq μ]

/-- Renaming the values injectively renames the multiplicities. -/
theorem multiplicity_map_of_injective {φ : κ → μ} (hφ : Function.Injective φ) (O : List (κ × ℕ))
    (v : κ) : multiplicity (O.map fun e => (φ e.1, e.2)) (φ v) = multiplicity O v := by
  induction O with
  | nil => rfl
  | cons e O ih =>
    rw [List.map_cons, multiplicity_cons, multiplicity_cons, ih]
    simp only [hφ.eq_iff]

/-- Renaming the values injectively commutes with collecting. -/
theorem collect_map_of_injective {φ : κ → μ} (hφ : Function.Injective φ) (O : List (κ × ℕ)) :
    collect (O.map fun e => (φ e.1, e.2)) = (collect O).map fun e => (φ e.1, e.2) := by
  have h : ((O.map fun e => (φ e.1, e.2)).filter fun e => decide (0 < e.2)).map Prod.fst =
      ((O.filter fun e => decide (0 < e.2)).map Prod.fst).map φ := by
    rw [List.filter_map, List.map_map, List.map_map]
    rfl
  rw [collect, h, List.dedup_map_of_injective hφ, collect, List.map_map, List.map_map]
  exact List.map_congr_left fun k _ => by
    simp only [Function.comp_apply, multiplicity_map_of_injective hφ]

/-- **The coded orbits give the absolute values and signs of the answer.** -/
theorem answerNumbers_map (found : List (ℕ × ℤ × Bool)) :
    answerNumbers (found.map fun e => (e.1, absSign e.2.1, e.2.2)) =
      (answerIntegers ((found.map Prod.fst).sum, componentTypes found)).map absSign := by
  have hinj : Function.Injective fun k : ℤ × Bool => (absSign k.1, k.2) := fun a b h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (absSign_injective h.1) h.2
  have htypes : componentTypes (found.map fun e => (e.1, absSign e.2.1, e.2.2)) =
      (componentTypes found).map fun e => ((absSign e.1.1, e.1.2), e.2) := by
    rw [componentTypes, List.map_map, componentTypes, ← collect_map_of_injective hinj,
      List.map_map]
    rfl
  rw [answerNumbers, htypes, answerIntegers, List.map_cons, List.map_flatMap, List.flatMap_map,
    List.map_map]
  simp only [List.map_cons, List.map_nil]
  refine congrArg₂ _ (Prod.ext rfl ?_) ?_
  · change false = decide (((found.map Prod.fst).sum : ℤ) < 0)
    exact (decide_eq_false (Int.natCast_nonneg _).not_gt).symm
  refine List.flatMap_congr fun e _ => ?_
  cases e.1.2 <;> simp [absSign]

/-- A type of a component as one number. -/
def answerKey (k : (ℕ × Bool) × Bool) : ℕ :=
  4 * k.1.1 + 2 * (bif k.1.2 then 1 else 0) + (bif k.2 then 1 else 0)

/-- The type that a number writes. -/
def keyAnswer (m : ℕ) : (ℕ × Bool) × Bool :=
  ((m / 4, decide (m / 2 % 2 = 1)), decide (m % 2 = 1))

/-- The number determines the type. -/
theorem keyAnswer_answerKey (k : (ℕ × Bool) × Bool) : keyAnswer (answerKey k) = k := by
  obtain ⟨⟨a, s⟩, o⟩ := k
  cases s <;> cases o <;> simp [keyAnswer, answerKey] <;> omega

/-- The number of a type is computed in polynomial time. -/
theorem polyTime_answerKey : PolyTime answerKey := by
  unfold answerKey
  fun_prop

/-- The type that a number writes is computed in polynomial time. -/
theorem polyTime_keyAnswer : PolyTime keyAnswer := by
  unfold keyAnswer
  fun_prop

/-- The multiplicity of a number is computed in polynomial time. -/
theorem polyTime_multiplicity {γ : Type} [PCode γ] {O : γ → List (ℕ × ℕ)} {v : γ → ℕ}
    (hO : PolyTime O) (hv : PolyTime v) : PolyTime fun a => multiplicity (O a) (v a) :=
  polyTime_listSum (PolyTime.map (g := fun (_ : γ) (e : ℕ × ℕ) => e.2) (by fun_prop)
    (PolyTime.filter (p := fun a (e : ℕ × ℕ) => decide (e.1 = v a)) (by fun_prop) hO))

/-- Collecting numbers is computed in polynomial time. -/
theorem polyTime_collect {γ : Type} [PCode γ] {O : γ → List (ℕ × ℕ)} (hO : PolyTime O) :
    PolyTime fun a => collect (O a) :=
  PolyTime.map (g := fun a v => (v, multiplicity (O a) v))
    (PolyTime.snd'.prodMk (polyTime_multiplicity (hO.comp PolyTime.fst') PolyTime.snd'))
    (polyTime_dedup (PolyTime.map (g := fun (_ : γ) (e : ℕ × ℕ) => e.1) (by fun_prop)
      (PolyTime.filter (p := fun (_ : γ) (e : ℕ × ℕ) => decide (0 < e.2)) (by fun_prop) hO)))

/-- **The answer is computed in polynomial time from the coded orbits.** -/
theorem polyTime_answerNumbers : PolyTime answerNumbers := by
  have hkey : PolyTime fun e : ℕ × (ℕ × Bool) × Bool => (answerKey (e.2.1, !e.2.2), e.1) :=
    (polyTime_answerKey.comp (PolyTime.snd'.fst.prodMk PolyTime.snd'.snd.bnot)).prodMk
      PolyTime.fst'
  have hO : PolyTime fun found : List (ℕ × (ℕ × Bool) × Bool) =>
      collect (found.map fun e => (answerKey (e.2.1, !e.2.2), e.1)) :=
    polyTime_collect (PolyTime.map
      (g := fun (_ : List (ℕ × (ℕ × Bool) × Bool)) (e : ℕ × (ℕ × Bool) × Bool) =>
        (answerKey (e.2.1, !e.2.2), e.1)) (hkey.comp PolyTime.snd') polyTime_id)
  have hentry : PolyTime fun e : ℕ × ℕ =>
      [(keyAnswer e.1).1, ((bif (keyAnswer e.1).2 then 1 else 0), false), (e.2, false)] := by
    have hk : PolyTime fun e : ℕ × ℕ => keyAnswer e.1 := polyTime_keyAnswer.comp PolyTime.fst'
    exact hk.fst.cons (((PolyTime.bif hk.snd (polyTime_const 1) (polyTime_const 0)).prodMk
      (polyTime_const false)).cons
        ((PolyTime.snd'.prodMk (polyTime_const false)).cons (polyTime_const [])))
  have hsum : PolyTime fun found : List (ℕ × (ℕ × Bool) × Bool) => (found.map Prod.fst).sum :=
    polyTime_listSum (PolyTime.map
      (g := fun (_ : List (ℕ × (ℕ × Bool) × Bool)) (e : ℕ × (ℕ × Bool) × Bool) => e.1)
      (by fun_prop) polyTime_id)
  refine ((hsum.prodMk (polyTime_const false)).cons (PolyTime.flatMap
    (g := fun (_ : List (ℕ × (ℕ × Bool) × Bool)) (e : ℕ × ℕ) =>
      [(keyAnswer e.1).1, ((bif (keyAnswer e.1).2 then 1 else 0), false), (e.2, false)])
    (hentry.comp PolyTime.snd') hO)).congr fun found => ?_
  rw [answerNumbers, componentTypes]
  have hmap : found.map (fun e => (answerKey (e.2.1, !e.2.2), e.1)) =
      (found.map fun e => ((e.2.1, !e.2.2), e.1)).map fun e => (answerKey e.1, e.2) := by
    rw [List.map_map]
    rfl
  rw [hmap, collect_map_of_injective (Function.LeftInverse.injective keyAnswer_answerKey),
    List.flatMap_map]
  simp only [keyAnswer_answerKey]

end NormalSurfaces
