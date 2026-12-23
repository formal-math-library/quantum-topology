import Canon.Other.Proofs.LinkHomology.Spectrum.Realization
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.UnitInterval

/-!
# Coordinates of the times of a chain in the enlarged cube

The time at a vertex counts for the coordinates that vanish there. The products give each
coordinate of the top vertex a number, and the time at the added object is kept apart. With all
times strictly inside these numbers determine the chain, and every admissible choice of them
comes from a chain.
-/

noncomputable section

namespace Canon.LinkHomology

open scoped unitInterval
open Set

namespace CubePlus

variable {n : ℕ}

/-- The share of one time in a coordinate: the time of a vertex counts for the coordinates that
are zero there. -/
def coordFactor (a : CubePlus n) (i : Fin n) (t : ℝ) : ℝ :=
  match a with
  | some v => if v i then 1 else t
  | none => 1

/-- The share of one time in the time of the added object. -/
def starFactor (a : CubePlus n) (t : ℝ) : ℝ :=
  match a with
  | some _ => 1
  | none => t

/-- The product of the times at the vertices where a coordinate is zero. -/
def coord {m : ℕ} (c : Fin m → CubePlus n) (t : Fin m → I) (i : Fin n) : ℝ :=
  ∏ l, coordFactor (c l) i (t l)

/-- The time at the added object, one if it does not occur. -/
def starTime {m : ℕ} (c : Fin m → CubePlus n) (t : Fin m → I) : ℝ :=
  ∏ l, starFactor (c l) (t l)

/-- The time one contributes the factor one to a coordinate. -/
theorem coordFactor_one (a : CubePlus n) (i : Fin n) : coordFactor a i 1 = 1 := by
  rcases a with - | v <;> simp [coordFactor]

/-- The time one contributes the factor one to the star time. -/
theorem starFactor_one (a : CubePlus n) : starFactor a 1 = 1 := by
  rcases a with - | v <;> simp [starFactor]

/-- Dropping a time one keeps the coordinates. -/
theorem coord_succAbove {m : ℕ} (c : Fin (m + 1) → CubePlus n) (t : Fin (m + 1) → I)
    (l : Fin (m + 1)) (h : t l = 1) (i : Fin n) :
    coord (c ∘ l.succAbove) (t ∘ l.succAbove) i = coord c t i := by
  rw [coord, coord, Fin.prod_univ_succAbove _ l, h, Set.Icc.coe_one, coordFactor_one, one_mul]
  rfl

/-- Dropping a time one keeps the star time. -/
theorem starTime_succAbove {m : ℕ} (c : Fin (m + 1) → CubePlus n) (t : Fin (m + 1) → I)
    (l : Fin (m + 1)) (h : t l = 1) :
    starTime (c ∘ l.succAbove) (t ∘ l.succAbove) = starTime c t := by
  rw [starTime, starTime, Fin.prod_univ_succAbove _ l, h, Set.Icc.coe_one, starFactor_one, one_mul]
  rfl

/-- The coordinates of a chain with a new top object. -/
theorem coord_cons {m : ℕ} (a : CubePlus n) (c : Fin m → CubePlus n) (s : I) (t : Fin m → I)
    (i : Fin n) :
    coord (Fin.cons a c : Fin (m + 1) → CubePlus n) (Fin.cons s t) i =
      coordFactor a i s * coord c t i := by
  rw [coord, Fin.prod_univ_succ]
  rfl

/-- The star time of a chain with a new top object. -/
theorem starTime_cons {m : ℕ} (a : CubePlus n) (c : Fin m → CubePlus n) (s : I) (t : Fin m → I) :
    starTime (Fin.cons a c : Fin (m + 1) → CubePlus n) (Fin.cons s t) =
      starFactor a s * starTime c t := by
  rw [starTime, Fin.prod_univ_succ]
  rfl

/-- The coordinates of a chain with a new bottom object. -/
theorem coord_snoc {m : ℕ} (a : CubePlus n) (c : Fin m → CubePlus n) (s : I) (t : Fin m → I)
    (i : Fin n) :
    coord (Fin.snoc c a : Fin (m + 1) → CubePlus n) (Fin.snoc t s) i =
      coord c t i * coordFactor a i s := by
  simp [coord, Fin.prod_univ_castSucc]

/-- The star time of a chain with a new bottom object. -/
theorem starTime_snoc {m : ℕ} (a : CubePlus n) (c : Fin m → CubePlus n) (s : I) (t : Fin m → I) :
    starTime (Fin.snoc c a : Fin (m + 1) → CubePlus n) (Fin.snoc t s) =
      starTime c t * starFactor a s := by
  simp [starTime, Fin.prod_univ_castSucc]

/-- A factor of a coordinate lies in the unit interval. -/
theorem coordFactor_mem (a : CubePlus n) (i : Fin n) (t : I) :
    coordFactor a i t ∈ Icc (0 : ℝ) 1 := by
  rcases a with - | v <;> simp only [coordFactor] <;> try split_ifs
  all_goals first | exact ⟨zero_le_one, le_rfl⟩ | exact t.2

/-- A coordinate lies in the unit interval. -/
theorem coord_mem {m : ℕ} (c : Fin m → CubePlus n) (t : Fin m → I) (i : Fin n) :
    coord c t i ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (coordFactor_mem _ _ _).1,
    Finset.prod_le_one (fun _ _ => (coordFactor_mem _ _ _).1) fun _ _ => (coordFactor_mem _ _ _).2⟩

/-- A factor of the star time lies in the unit interval. -/
theorem starFactor_mem (a : CubePlus n) (t : I) : starFactor a t ∈ Icc (0 : ℝ) 1 := by
  rcases a with - | v
  exacts [t.2, ⟨zero_le_one, le_rfl⟩]

/-- The star time lies in the unit interval. -/
theorem starTime_mem {m : ℕ} (c : Fin m → CubePlus n) (t : Fin m → I) :
    starTime c t ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (starFactor_mem _ _).1,
    Finset.prod_le_one (fun _ _ => (starFactor_mem _ _).1) fun _ _ => (starFactor_mem _ _).2⟩

/-- A positive time gives a positive factor. -/
theorem coordFactor_pos (a : CubePlus n) (i : Fin n) {t : ℝ} (h : 0 < t) :
    0 < coordFactor a i t := by
  rcases a with - | v <;> simp only [coordFactor] <;> try split_ifs
  all_goals first | exact one_pos | exact h

/-- A later object of a chain below a vertex keeps only coordinates of the earlier ones. -/
theorem bit_of_le {v w : CubeVertex n} (h : vertex v ≤ vertex w) {i : Fin n} (hi : v i = true) :
    w i = true :=
  le_antisymm le_top (hi ▸ vertex_le_vertex.1 h i)

/-- The added object is last in a chain. -/
theorem eq_zero_of_star {m : ℕ} {c : Fin (m + 1) → CubePlus n}
    (hc : ∀ i j, i < j → c j < c i) (h : c 0 = star) : m = 0 := by
  by_contra hm
  exact not_lt_star (h ▸ hc 0 (Fin.last m) (Nat.pos_of_ne_zero hm))

/-- A coordinate splits off the factor of the top object. -/
theorem coord_head {m : ℕ} (c : Fin (m + 1) → CubePlus n) (t : Fin (m + 1) → I) (i : Fin n) :
    coord c t i = coordFactor (c 0) i (t 0) * coord (Fin.tail c) (Fin.tail t) i := by
  rw [coord, Fin.prod_univ_succ]
  rfl

/-- The star time splits off the factor of the top object. -/
theorem starTime_head {m : ℕ} (c : Fin (m + 1) → CubePlus n) (t : Fin (m + 1) → I) :
    starTime c t = starFactor (c 0) (t 0) * starTime (Fin.tail c) (Fin.tail t) := by
  rw [starTime, Fin.prod_univ_succ]
  rfl

/-- A smaller vertex misses a coordinate of the larger. -/
theorem exists_bit_of_lt {u v : CubeVertex n} (h : v < u) : ∃ i, u i = true ∧ v i = false := by
  obtain ⟨-, i, hi⟩ := Pi.lt_def.1 h
  exact ⟨i, by revert hi; cases u i <;> cases v i <;> simp⟩

/-- A chain that begins at a vertex has a coordinate less than one. -/
theorem exists_coord_lt_one {m : ℕ} {u v : CubeVertex n} {c : Fin (m + 1) → CubePlus n}
    (hc : ∀ i, c i < vertex u) (hv : c 0 = vertex v) {t : Fin (m + 1) → I}
    (ht : (t 0 : ℝ) < 1) : ∃ i, u i = true ∧ coord c t i < 1 := by
  obtain ⟨i, hu, hi⟩ := exists_bit_of_lt (vertex_lt_vertex.1 (hv ▸ hc 0 : vertex v < vertex u))
  refine ⟨i, hu, ?_⟩
  rw [coord_head, hv]
  simp only [coordFactor, vertex, hi, Bool.false_eq_true, if_false]
  exact (mul_le_of_le_one_right (t 0).2.1 (coord_mem _ _ i).2).trans_lt ht

/-- Below a vertex only the star keeps the coordinates it lacks. -/
theorem coordFactor_tail {m : ℕ} {v : CubeVertex n} {c : Fin (m + 1) → CubePlus n}
    (hd : ∀ i j, i < j → c j < c i) (hv : c 0 = vertex v) (l : Fin m) {i : Fin n}
    (hi : v i = false) (x : ℝ) :
    coordFactor (Fin.tail c l) i x = (Fin.tail c l).elim 1 fun _ => x := by
  rcases hl : Fin.tail c l with - | w
  · rfl
  · have hle := (hd 0 l.succ (Fin.succ_pos l)).le
    rw [hv, show c l.succ = some w from hl] at hle
    have : w i = false := by
      by_contra hw
      exact Bool.false_ne_true (hi.symm.trans (bit_of_le hle (Bool.of_not_eq_false hw)))
    simp [coordFactor, this]

/-- The coordinates that are zero at the first vertex of a chain are equal and least. -/
theorem coord_off {m : ℕ} {v : CubeVertex n} {c : Fin (m + 1) → CubePlus n}
    (hd : ∀ i j, i < j → c j < c i) (hv : c 0 = vertex v) {t : Fin (m + 1) → I}
    (ht : ∀ i, (0 : ℝ) < t i ∧ (t i : ℝ) < 1) {i j : Fin n} (hj : v j = false) :
    (v i = false → coord c t i = coord c t j) ∧ (v i = true → coord c t j < coord c t i) := by
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · rw [coord_head, coord_head c t j, hv, coord, coord]
    congr 1
    · simp [coordFactor, vertex, hi, hj]
    · exact Finset.prod_congr rfl fun l _ => by
        rw [coordFactor_tail hd hv l hi, coordFactor_tail hd hv l hj]
  · rw [coord_head, coord_head c t i, hv]
    simp only [coordFactor, vertex, hi, hj, Bool.false_eq_true, if_false, if_true, one_mul]
    have hpos : 0 < coord (Fin.tail c) (Fin.tail t) j :=
      Finset.prod_pos fun l _ => coordFactor_pos _ _ (ht l.succ).1
    have hle : coord (Fin.tail c) (Fin.tail t) j ≤ coord (Fin.tail c) (Fin.tail t) i := by
      refine Finset.prod_le_prod (fun l _ => (coordFactor_mem _ _ _).1) fun l _ => ?_
      rw [coordFactor_tail hd hv l hj]
      rcases Fin.tail c l with - | w
      · rfl
      · simp only [coordFactor, Option.elim]
        split_ifs
        exacts [(Fin.tail t l).2.2, le_rfl]
    exact (mul_lt_of_lt_one_left hpos (ht 0).2).trans_le hle

/-- Where every time lies strictly inside, a chain is determined by its coordinates and the time
of the added object. -/
theorem chain_ext : ∀ {m m' : ℕ} {u : CubeVertex n} {c : Fin m → CubePlus n}
    {c' : Fin m' → CubePlus n}, (∀ i, c i < vertex u) → (∀ i j, i < j → c j < c i) →
    (∀ i, c' i < vertex u) → (∀ i j, i < j → c' j < c' i) →
    ∀ {t : Fin m → I} {t' : Fin m' → I}, (∀ i, (0 : ℝ) < t i ∧ (t i : ℝ) < 1) →
    (∀ i, (0 : ℝ) < t' i ∧ (t' i : ℝ) < 1) →
    (∀ i, u i = true → coord c t i = coord c' t' i) → starTime c t = starTime c' t' →
    ∃ e : m = m', (∀ l, c' (l.cast e) = c l) ∧ ∀ l, t' (l.cast e) = t l := by
  intro m
  induction m with
  | zero =>
    intro m' u c c' _ _ hc' hd' t t' _ ht' hcoord hstar
    rcases m' with - | m'
    · exact ⟨rfl, fun l => l.elim0, fun l => l.elim0⟩
    exfalso
    rcases hv : c' 0 with - | v
    · obtain rfl := eq_zero_of_star hd' hv
      rw [starTime_head c' t', hv] at hstar
      simp [starFactor, starTime] at hstar
      linarith [(ht' 0).2]
    · obtain ⟨i, hu, hi⟩ := exists_coord_lt_one hc' hv (ht' 0).2
      exact hi.ne ((hcoord i hu).symm.trans (by simp [coord]))
  | succ m ih =>
    intro m' u c c' hc hd hc' hd' t t' ht ht' hcoord hstar
    rcases hv : c 0 with - | v
    · obtain rfl := eq_zero_of_star hd hv
      have hone : ∀ i, coord c t i = 1 := fun i => by simp [coord, hv, coordFactor]
      rcases m' with - | m'
      · exfalso
        rw [starTime_head, hv] at hstar
        simp [starFactor, starTime] at hstar
        exact (ht 0).2.ne (by rw [hstar]; rfl)
      rcases hv' : c' 0 with - | v'
      · obtain rfl := eq_zero_of_star hd' hv'
        refine ⟨rfl, fun l => ?_, fun l => ?_⟩ <;>
          rw [Fin.fin_one_eq_zero l, Fin.cast_eq_self]
        · rw [hv, hv']
        · rw [starTime_head, starTime_head c' t', hv, hv'] at hstar
          simp [starFactor, starTime] at hstar
          exact Subtype.ext hstar.symm
      · obtain ⟨i, hu, hi⟩ := exists_coord_lt_one hc' hv' (ht' 0).2
        exact absurd ((hcoord i hu).symm.trans (hone i)) hi.ne
    have hlt : v < u := vertex_lt_vertex.1 (by simpa only [hv, vertex] using hc 0)
    obtain ⟨j, huj, hvj⟩ := exists_bit_of_lt hlt
    rcases m' with - | m'
    · obtain ⟨i, hu, hi⟩ := exists_coord_lt_one hc hv (ht 0).2
      exact absurd ((hcoord i hu).trans (by simp [coord])) hi.ne
    rcases hv' : c' 0 with - | v'
    · obtain rfl := eq_zero_of_star hd' hv'
      obtain ⟨i, hu, hi⟩ := exists_coord_lt_one hc hv (ht 0).2
      exact absurd ((hcoord i hu).trans (by simp [coord, hv', coordFactor])) hi.ne
    have hlt' : v' < u := vertex_lt_vertex.1 (by simpa only [hv', vertex] using hc' 0)
    obtain ⟨j', huj', hvj'⟩ := exists_bit_of_lt hlt'
    have hle : ∀ {m : ℕ} {c : Fin (m + 1) → CubePlus n} {v : CubeVertex n} {t : Fin (m + 1) → I}
        {j : Fin n}, (∀ i j, i < j → c j < c i) → c 0 = vertex v →
        (∀ i, (0 : ℝ) < t i ∧ (t i : ℝ) < 1) → v j = false → ∀ i,
        coord c t j ≤ coord c t i ∧ (v i = false ↔ coord c t i = coord c t j) := by
      intro m c v t j hd hv ht hj i
      have h := coord_off (i := i) hd hv ht hj
      rcases hi : v i with - | -
      · simp [h.1 hi]
      · exact ⟨(h.2 hi).le, by simp [(h.2 hi).ne']⟩
    have hmin : coord c t j = coord c t j' := le_antisymm (hle hd hv ht hvj j').1 (by
      rw [hcoord j huj, hcoord j' huj']; exact (hle hd' hv' ht' hvj' j).1)
    have hveq : v = v' := by
      funext i
      by_cases hui : u i = true
      · refine Bool.eq_iff_iff.2 ?_
        rw [← not_iff_not, Bool.not_eq_true, Bool.not_eq_true, (hle hd hv ht hvj i).2,
          (hle hd' hv' ht' hvj' i).2, hcoord i hui, hmin, hcoord j' huj']
      · have h := hlt.le i
        have h' := hlt'.le i
        revert h h' hui
        cases u i <;> cases v i <;> cases v' i <;> simp
    subst hveq
    obtain ⟨e, hec, het⟩ := ih (u := v) (c := Fin.tail c) (c' := Fin.tail c')
      (fun l => by simpa only [hv, vertex, Fin.tail] using hd 0 l.succ (Fin.succ_pos l))
      (fun i j h => hd _ _ (Fin.succ_lt_succ_iff.2 h))
      (fun l => by simpa only [hv', vertex, Fin.tail] using hd' 0 l.succ (Fin.succ_pos l))
      (fun i j h => hd' _ _ (Fin.succ_lt_succ_iff.2 h))
      (t := Fin.tail t) (t' := Fin.tail t') (fun _ => ht _) (fun _ => ht' _)
      (fun i hi => by
        have := hcoord i (bit_of_le (vertex_le_vertex.2 hlt.le) hi)
        rw [coord_head, coord_head c' t' i, hv, hv'] at this
        simpa [coordFactor, hi] using this)
      (by rw [starTime_head, starTime_head c' t', hv, hv'] at hstar
          simpa [starFactor] using hstar)
    subst e
    refine ⟨rfl, fun l => Fin.cases (by rw [Fin.cast_eq_self, hv, hv'])
        (fun l => by simpa [Fin.tail] using hec l) l,
      fun l => Fin.cases ?_ (fun l => by simpa [Fin.tail] using het l) l⟩
    have htail : coord (Fin.tail c) (Fin.tail t) j = coord (Fin.tail c') (Fin.tail t') j :=
      Finset.prod_congr rfl fun l _ => by
        rw [show Fin.tail c' l = Fin.tail c l by simpa [Fin.tail] using hec l,
          show Fin.tail t' l = Fin.tail t l by simpa [Fin.tail] using het l]
    have := hcoord j huj
    rw [coord_head, coord_head c' t' j, hv, hv', ← htail] at this
    simp only [coordFactor, hvj, Bool.false_eq_true, if_false] at this
    have hpos : 0 < coord (Fin.tail c) (Fin.tail t) j :=
      Finset.prod_pos fun l _ => coordFactor_pos _ _ (ht l.succ).1
    simpa using Subtype.ext (mul_right_cancel₀ hpos.ne' this).symm

/-- The coordinates kept by the objects of a chain up to a given one are those of the rest. -/
theorem prod_drop {M : Type} [CommMonoid M] {m : ℕ} (l : Fin m) (f : Fin m → M)
    (h : ∀ j, j ≤ l → f j = 1) :
    ∏ j : Fin (m - (l + 1)), f ⟨l + 1 + j, by omega⟩ = ∏ j, f j := by
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.Ioi l))
    fun j _ hj => h j (le_of_not_gt fun hlt => hj (Finset.mem_Ioi.2 hlt))]
  refine Finset.prod_bij' (fun j _ => ⟨l + 1 + j, by omega⟩)
    (fun j hj => ⟨j - (l + 1), by
      have := Finset.mem_Ioi.1 hj; simp only [Fin.lt_def] at this; omega⟩)
    (fun j _ => Finset.mem_Ioi.2 (by simp only [Fin.lt_def]; omega)) (fun _ _ => Finset.mem_univ _)
    (fun j _ => by ext; simp) (fun j hj => ?_) (fun j _ => rfl)
  have := Finset.mem_Ioi.1 hj
  ext
  simp only [Fin.lt_def] at this
  show (l : ℕ) + 1 + ((j : ℕ) - (l + 1)) = j
  omega

/-- Coordinates and a time of the added object come from a chain: a time less than one at the
added object asks for a coordinate one. -/
theorem exists_chain : ∀ {u : CubeVertex n} (w : Fin n → I) (τ : I),
    ((τ : ℝ) < 1 → ∃ i, u i = true ∧ w i = 1) →
    ∃ (m : ℕ) (c : Fin m → CubePlus n) (t : Fin m → I),
      (∀ i, c i < vertex u) ∧ (∀ i j, i < j → c j < c i) ∧
      (∀ i, u i = true → coord c t i = w i) ∧ starTime c t = τ := by
  intro u w τ hτ
  classical
  -- the chain for the coordinates alone, with times less than one
  have key : ∀ N (w : Fin n → I), (Finset.univ.filter fun i => u i = true ∧ w i ≠ 1).card = N →
      ∃ (m : ℕ) (c : Fin m → CubePlus n) (t : Fin m → I),
      (∀ i, c i < vertex u) ∧ (∀ i j, i < j → c j < c i) ∧
      (∀ i, u i = true → coord c t i = w i) ∧ starTime c t = 1 ∧
      ∀ l, ∃ v, c l = vertex v ∧ (t l : ℝ) < 1 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro w hN
      set S := Finset.univ.filter fun i => u i = true ∧ w i ≠ 1 with hS
      rcases S.eq_empty_or_nonempty with hS0 | hne
      · refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i hi => ?_,
          by simp [starTime], fun l => l.elim0⟩
        have : i ∉ S := by simp [hS0]
        simp only [hS, Finset.mem_filter, Finset.mem_univ, hi, true_and, not_not] at this
        simp [coord, this]
      obtain ⟨j, hj, hmax⟩ := S.exists_max_image w hne
      obtain ⟨huj, hwj⟩ := (Finset.mem_filter.1 hj).2
      let M : ℝ := w j
      let w' : Fin n → I := fun i => if h : (w i : ℝ) < M then ⟨w i / M,
        div_nonneg (w i).2.1 (w j).2.1, div_le_one_of_le₀ h.le (w j).2.1⟩ else 1
      have hcard : (Finset.univ.filter fun i => u i = true ∧ w' i ≠ 1).card < N := by
        refine hN ▸ Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i hi => ?_).2
          ⟨j, hj, by simp [w', M]⟩)
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        refine ⟨hi.1, fun h => hi.2 ?_⟩
        simp only [w']
        rw [dif_neg]
        rw [h]
        exact not_lt.2 (w j).2.2
      obtain ⟨m, c, t, hc, hd, hcoord, hstar, hvert⟩ := ih _ hcard w' rfl
      let v : CubeVertex n := fun i => u i && decide (w i = 1)
      have hvu : v < u := by
        refine lt_of_le_of_ne (fun i => by simp only [v]; cases u i <;> simp) fun h => hwj ?_
        simpa [v, huj] using congrFun h j
      have hlast : ∀ l, vertex v < c l := by
        intro l
        obtain ⟨x, hx, ht1⟩ := hvert l
        have hxu := (vertex_lt_vertex.1 (hx ▸ hc l : vertex x < vertex u)).le
        rw [hx, vertex_lt_vertex]
        have hge : ∀ i, u i = true → ¬ (w i : ℝ) < M → x i = true := by
          intro i hi hiM
          by_contra hxi
          rw [Bool.not_eq_true] at hxi
          have h1 := hcoord i hi
          simp only [w', hiM, dite_false, Set.Icc.coe_one] at h1
          have : coord c t i ≤ t l := by
            rw [coord, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l), hx]
            simp only [coordFactor, vertex, hxi, Bool.false_eq_true, if_false]
            exact mul_le_of_le_one_right (t l).2.1 (Finset.prod_le_one
              (fun _ _ => (coordFactor_mem _ _ _).1) fun _ _ => (coordFactor_mem _ _ _).2)
          exact ht1.not_ge (h1 ▸ this)
        refine lt_of_le_of_ne (fun i => ?_) fun h => ?_
        · rcases hi : v i with - | -
          · exact Bool.false_le _
          simp only [v, Bool.and_eq_true, decide_eq_true_eq] at hi
          rw [hge i hi.1 (by rw [hi.2]; exact not_lt.2 (w j).2.2)]
        · have := hge j huj (lt_irrefl _)
          rw [← h] at this
          simp [v, huj, hwj] at this
      refine ⟨m + 1, Fin.snoc c (vertex v), Fin.snoc t (w j),
        Fin.lastCases (by simpa using vertex_lt_vertex.2 hvu) (fun l => by simpa using hc l),
        fun a b hab => ?_, fun i hi => ?_, ?_, fun l => ?_⟩
      · cases b using Fin.lastCases with
        | last =>
          cases a using Fin.lastCases with
          | last => exact absurd hab (lt_irrefl _)
          | cast a => simpa using hlast a
        | cast b =>
          cases a using Fin.lastCases with
          | last => exact absurd hab (not_lt.2 (Fin.le_last _))
          | cast a => simpa using hd a b (Fin.castSucc_lt_castSucc_iff.1 hab)
      · rw [coord_snoc, hcoord i hi]
        simp only [coordFactor, vertex, v, w', hi, Bool.true_and, decide_eq_true_eq]
        by_cases h1 : w i = 1
        · simp only [h1, Set.Icc.coe_one, if_true, mul_one]
          rw [dif_neg (not_lt.2 (w j).2.2)]
          rfl
        · rw [if_neg h1]
          split_ifs with hlt
          · rcases (w j).2.1.eq_or_lt with h0 | h0
            · exact absurd hlt (not_lt.2 (h0.symm.trans_le (w i).2.1))
            · exact div_mul_cancel₀ _ h0.ne'
          · rw [Set.Icc.coe_one, one_mul]
            exact congrArg Subtype.val (le_antisymm (not_lt.1 hlt) (hmax i (by simp [hS, hi, h1])))
      · rw [starTime_snoc, hstar]
        simp [starFactor, vertex]
      · cases l using Fin.lastCases with
        | last => exact ⟨v, by simp, by
            simpa using lt_of_le_of_ne (w j).2.2 fun h => hwj (Subtype.ext h)⟩
        | cast l => simpa using hvert l
  obtain ⟨m, c, t, hc, hd, hcoord, hstar, hvert⟩ := key _ w rfl
  by_cases h1 : τ = 1
  · exact ⟨m, c, t, hc, hd, hcoord, by rw [hstar, h1]; rfl⟩
  obtain ⟨i, hui, hwi⟩ := hτ (lt_of_le_of_ne τ.2.2 fun h => h1 (Subtype.ext h))
  have hstar_lt : ∀ v : CubeVertex n, v i = true → (star : CubePlus n) < vertex v := fun v hv =>
    lt_of_le_of_ne (.inr ⟨rfl, fun w hw => by
      obtain rfl : v = w := Option.some.inj hw
      intro h
      rw [h] at hv
      exact Bool.false_ne_true hv⟩) fun h => nomatch h
  have hlow : ∀ l, (star : CubePlus n) < c l := fun l => by
    obtain ⟨v, hv, ht1⟩ := hvert l
    rw [hv]
    refine hstar_lt v (by_contra fun hvi => ?_)
    rw [Bool.not_eq_true] at hvi
    have hle : coord c t i ≤ t l := by
      rw [coord, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l), hv]
      simp only [coordFactor, vertex, hvi, Bool.false_eq_true, if_false]
      exact mul_le_of_le_one_right (t l).2.1 (Finset.prod_le_one
        (fun _ _ => (coordFactor_mem _ _ _).1) fun _ _ => (coordFactor_mem _ _ _).2)
    rw [hcoord i hui, hwi] at hle
    exact ht1.not_ge hle
  refine ⟨m + 1, Fin.snoc c star, Fin.snoc t τ,
    Fin.lastCases (by simpa using hstar_lt u hui) (fun l => by simpa using hc l),
    fun a b hab => ?_, fun j hj => ?_, by rw [starTime_snoc, hstar]; simp [starFactor, star]⟩
  · cases b using Fin.lastCases with
    | last =>
      cases a using Fin.lastCases with
      | last => exact absurd hab (lt_irrefl _)
      | cast a => simpa using hlow a
    | cast b =>
      cases a using Fin.lastCases with
      | last => exact absurd hab (not_lt.2 (Fin.le_last _))
      | cast a => simpa using hd a b (Fin.castSucc_lt_castSucc_iff.1 hab)
  · rw [coord_snoc, hcoord j hj]
    simp [coordFactor, star]

end CubePlus

end Canon.LinkHomology

end
