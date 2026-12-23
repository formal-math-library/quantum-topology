/-
The computable search for the coordinates of an octagonal almost normal sphere.
-/
import Canon.Lemmas.NormalSurface.Gluing.CoordinateSearch

/-!
# The search for a sphere

An algorithm decides from the list of a gluing whether some indecomposable solution of the
matching equations is compatible, has one octagon and has Euler characteristic two: such a
solution has its entries below the bound on indecomposable solutions, and that it is
indecomposable is checked against the smaller lists.

## Main definitions and results

* `TetrahedralGluing.coordinateWeight_eq`: the weight of coordinates from the lists.
* `NormalSurface.sphereSearch`: the search; `NormalSurface.computable_sphereSearch`.
* `TetrahedralGluing.sphereSearch_iff`: what it decides.
-/

namespace NormalSurface

/-- The arcs of all faces around all corners, added up. -/
def arcTotalList (c l : List ℕ) : ℕ :=
  sumBelow c.headI fun t => sumBelow 4 fun a => sumBelow 4 fun b => arcListSum l t a b

/-- Twice the Euler characteristic is four: the numbers of points, arcs and pieces compared
without subtraction. -/
def isEulerTwoList (c l : List ℕ) : Bool :=
  2 * (doubleWeightList c l / 2) + 2 * (sumBelow (10 * c.headI) fun i => l.getD i 0) ==
    arcTotalList c l + 4

/-- A list is neither zero nor the given one, lies below it and solves the matching equations. -/
def isSmallerSolution (c l y : List ℕ) : Bool :=
  isMatchingList c y && ((allBelow (10 * c.headI) fun i => decide (y.getD i 0 ≤ l.getD i 0)) &&
    (!decide (y = l) && !(allBelow (10 * c.headI) fun i => y.getD i 0 == 0)))

/-- The lists among which the search is made. -/
def sphereBox (c : List ℕ) : List (List ℕ) :=
  boxList (10 * c.headI) (solutionBound 1 (16 * c.headI))

/-- The test of one list. -/
def isSphereList (c l : List ℕ) : Bool :=
  isMatchingList c l && (isOctagonalList c l && (isEulerTwoList c l &&
    ((sphereBox c).foldr (fun y s => !isSmallerSolution c l y && s) true)))

/-- Whether there is a list of coordinates of a sphere. -/
def sphereSearch (c : List ℕ) : Bool :=
  (sphereBox c).foldr (fun l s => isSphereList c l || s) false

theorem foldr_or_eq_true {α : Type*} (p : α → Bool) (L : List α) :
    L.foldr (fun a s => p a || s) false = true ↔ ∃ a ∈ L, p a = true := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

theorem foldr_and_eq_true {α : Type*} (p : α → Bool) (L : List α) :
    L.foldr (fun a s => p a && s) true = true ↔ ∀ a ∈ L, p a = true := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

theorem primrec_isEulerTwoList : Primrec₂ isEulerTwoList := by
  have hb : Primrec fun q : (((List ℕ × List ℕ) × ℕ) × ℕ) × ℕ =>
      arcListSum q.1.1.1.2 q.1.1.2 q.1.2 q.2 :=
    primrec_arcListSum (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hB := primrec_sumBelow (α := ((List ℕ × List ℕ) × ℕ) × ℕ)
    (f := fun q b => arcListSum q.1.1.2 q.1.2 q.2 b) (Primrec.const 4) hb.to₂
  have hA := primrec_sumBelow (α := (List ℕ × List ℕ) × ℕ)
    (f := fun q a => sumBelow 4 fun b => arcListSum q.1.2 q.2 a b) (Primrec.const 4) hB.to₂
  have htot : Primrec fun q : List ℕ × List ℕ => arcTotalList q.1 q.2 :=
    primrec_sumBelow (Primrec.list_headI.comp Primrec.fst) hA.to₂
  have hsum : Primrec fun q : List ℕ × List ℕ =>
      sumBelow (10 * q.1.headI) fun i => q.2.getD i 0 :=
    primrec_sumBelow (Primrec.nat_mul.comp (Primrec.const 10) (Primrec.list_headI.comp Primrec.fst))
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  exact (Primrec.beq.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_div.comp primrec_doubleWeightList (Primrec.const 2)))
    (Primrec.nat_mul.comp (Primrec.const 2) hsum))
    (Primrec.nat_add.comp htot (Primrec.const 4))).to₂

theorem computable_sphereSearch : Computable sphereSearch := by
  have hbound := primrec_solutionBound 1
  have hbox : Primrec sphereBox :=
    primrec_boxList.comp (Primrec.nat_mul.comp (Primrec.const 10) Primrec.list_headI)
      (hbound.comp (Primrec.nat_mul.comp (Primrec.const 16) Primrec.list_headI))
  have hN : Primrec fun q : ((List ℕ × List ℕ) × List ℕ) => 10 * q.1.1.headI :=
    Primrec.nat_mul.comp (Primrec.const 10)
      (Primrec.list_headI.comp (Primrec.fst.comp Primrec.fst))
  have hget : Primrec fun q : (((List ℕ × List ℕ) × List ℕ) × ℕ) => q.1.2.getD q.2 0 :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hget' : Primrec fun q : (((List ℕ × List ℕ) × List ℕ) × ℕ) => q.1.1.2.getD q.2 0 :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hsmall : Primrec fun q : ((List ℕ × List ℕ) × List ℕ) =>
      isSmallerSolution q.1.1 q.1.2 q.2 :=
    Primrec.and.comp (primrec_isMatchingList.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.and.comp (primrec_allBelow hN (Primrec.nat_le.comp hget hget').decide.to₂)
        (Primrec.and.comp
          (Primrec.not.comp (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).decide)
          (Primrec.not.comp
            (primrec_allBelow hN (Primrec.beq.comp hget (Primrec.const 0)).to₂))))
  have hmin : Primrec fun q : List ℕ × List ℕ =>
      (sphereBox q.1).foldr (fun y s => !isSmallerSolution q.1 q.2 y && s) true :=
    Primrec.list_foldr (hbox.comp Primrec.fst) (Primrec.const true)
      (Primrec.and.comp (Primrec.not.comp (hsmall.comp
        (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))))
        (Primrec.snd.comp Primrec.snd)).to₂
  have htest : Primrec₂ isSphereList :=
    (Primrec.and.comp primrec_isMatchingList (Primrec.and.comp primrec_isOctagonalList
      (Primrec.and.comp primrec_isEulerTwoList hmin))).to₂
  exact (Primrec.list_foldr hbox (Primrec.const false)
    (Primrec.or.comp (htest.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).to_comp

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {n : ℕ} (g : TetrahedralGluing (Fin n))

/-- The weight of coordinates from the lists. -/
theorem coordinateWeight_eq {x : Fin n × Fin 10 → ℕ} (hx : SolvesAll g.matchingEquations x) :
    g.coordinateWeight x = doubleWeightList g.numberList (coordinateList x) / 2 := by
  unfold coordinateWeight
  let := Fintype.ofFinite g.EdgeClass
  rw [(g.sum_edgeCount_eq_list ((g.solvesAll_matchingEquations_iff x).1 hx)
    (fun C => (g.exists_edgeClass C).choose) fun C => (g.exists_edgeClass C).choose_spec).1]

theorem sumBelow_coordinateList (x : Fin n × Fin 10 → ℕ) :
    (sumBelow (10 * n) fun i => (coordinateList x).getD i 0) = ∑ p, x p := by
  rw [sumBelow_eq_univ, Fintype.sum_prod_type, show ∑ t, ∑ k, x (t, k) =
    ∑ q : Fin n × Fin 10, x q from (Fintype.sum_prod_type x).symm]
  refine Fintype.sum_bijective (fun i : Fin (10 * n) =>
    ((⟨i.val / 10, by omega⟩ : Fin n), (⟨i.val % 10, Nat.mod_lt _ (by norm_num)⟩ : Fin 10)))
    ⟨fun i j h => ?_, fun q => ?_⟩ _ _ fun i => ?_
  · simp only [Prod.mk.injEq, Fin.ext_iff] at h
    exact Fin.ext (by omega)
  · exact ⟨⟨10 * q.1.val + q.2.val, by omega⟩, by
      simp only [Prod.ext_iff, Fin.ext_iff]
      omega⟩
  · rw [← coordAt_coordinateList x, coordAt, Nat.div_add_mod]

/-- The test for Euler characteristic two is correct. -/
theorem isEulerTwoList_iff {x : Fin n × Fin 10 → ℕ} (hx : SolvesAll g.matchingEquations x) :
    isEulerTwoList g.numberList (coordinateList x) = true ↔ g.HasEulerCharacteristic x 2 := by
  have harc : arcTotalList g.numberList (coordinateList x) =
      ∑ t, ∑ a, ∑ b, arcSum x (t, a) b := by
    simp only [arcTotalList, headI_numberList, sumBelow_eq_univ]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => arcListSum_eq x (t, a) b
  rw [isEulerTwoList, beq_iff_eq, harc, headI_numberList, sumBelow_coordinateList,
    HasEulerCharacteristic, g.coordinateWeight_eq hx, eulerTwice]
  constructor <;> intro h
  · have h' := congrArg (fun k : ℕ => (k : ℤ)) h
    push_cast at h' ⊢
    linarith
  · push_cast at h
    zify
    linarith

theorem getD_coordinateList_le_iff (y x : Fin n × Fin 10 → ℕ) :
    (∀ i < 10 * n, (coordinateList y).getD i 0 ≤ (coordinateList x).getD i 0) ↔ y ≤ x := by
  constructor
  · intro h p
    have := h (10 * p.1.val + p.2.val) (by omega)
    rwa [← coordAt, ← coordAt, coordAt_coordinateList, coordAt_coordinateList] at this
  · intro h i hi
    have hy := coordAt_coordinateList y ⟨i / 10, by omega⟩ ⟨i % 10, Nat.mod_lt _ (by norm_num)⟩
    have hx := coordAt_coordinateList x ⟨i / 10, by omega⟩ ⟨i % 10, Nat.mod_lt _ (by norm_num)⟩
    simp only [coordAt, Nat.div_add_mod] at hy hx
    rw [hy, hx]
    exact h _

theorem getD_coordinateList_eq_zero_iff (y : Fin n × Fin 10 → ℕ) :
    (∀ i < 10 * n, (coordinateList y).getD i 0 = 0) ↔ y = 0 := by
  constructor
  · intro h
    funext p
    have := h (10 * p.1.val + p.2.val) (by omega)
    rwa [← coordAt, coordAt_coordinateList] at this
  · rintro rfl i hi
    have hy := coordAt_coordinateList (0 : Fin n × Fin 10 → ℕ) ⟨i / 10, by omega⟩
      ⟨i % 10, Nat.mod_lt _ (by norm_num)⟩
    simp only [coordAt, Nat.div_add_mod] at hy
    exact hy

/-- **What the search decides.** -/
theorem sphereSearch_iff :
    sphereSearch g.numberList = true ↔ ∃ x : Fin n × Fin 10 → ℕ,
      IsIndecomposableSolution g.matchingEquations x ∧ IsCompatible x ∧
        ∑ t, (x (t, 7) + x (t, 8) + x (t, 9)) = 1 ∧ g.HasEulerCharacteristic x 2 := by
  have hle : ∀ x : Fin n × Fin 10 → ℕ, coordinateList x ∈ sphereBox g.numberList ↔
      ∀ p, x p ≤ solutionBound 1 (16 * n) := by
    intro x
    rw [sphereBox, headI_numberList, mem_boxList, length_coordinateList, eq_self, true_and]
    simp only [coordinateList, List.mem_flatMap, List.mem_ofFn]
    exact ⟨fun h p => h _ ⟨p.1, List.mem_finRange _, p.2, rfl⟩,
      fun h v ⟨t, _, k, hk⟩ => hk ▸ h (t, k)⟩
  have hinj : ∀ {x y : Fin n × Fin 10 → ℕ}, coordinateList x = coordinateList y → x = y :=
    fun {x y} h => funext fun p => by
      rw [← coordAt_coordinateList x p.1 p.2, ← coordAt_coordinateList y p.1 p.2, h]
  have hsmall : ∀ x y : Fin n × Fin 10 → ℕ,
      isSmallerSolution g.numberList (coordinateList x) (coordinateList y) = true ↔
        SolvesAll g.matchingEquations y ∧ y ≤ x ∧ y ≠ x ∧ y ≠ 0 := by
    intro x y
    simp only [isSmallerSolution, headI_numberList, Bool.and_eq_true, g.isMatchingList_iff,
      allBelow_iff, decide_eq_true_eq, Bool.not_eq_true',
      getD_coordinateList_le_iff, ← Bool.not_eq_true, beq_iff_eq, getD_coordinateList_eq_zero_iff]
    exact and_congr_right' (and_congr_right' (and_congr_left'
      ⟨fun h e => h (congrArg _ e), fun h e => h (hinj e)⟩))
  simp only [sphereSearch, foldr_or_eq_true, isSphereList, Bool.and_eq_true, foldr_and_eq_true,
    Bool.not_eq_true']
  constructor
  · rintro ⟨l, hl, h1, h2, h3, h4⟩
    have hlen : l.length = 10 * n := by
      rw [sphereBox, headI_numberList, mem_boxList] at hl
      exact hl.1
    obtain ⟨x, rfl⟩ := exists_coordinateList_eq hlen
    rw [g.isMatchingList_iff] at h1
    rw [g.isOctagonalList_iff] at h2
    rw [g.isEulerTwoList_iff h1] at h3
    refine ⟨x, ⟨?_, h1, fun y hy hyx => ?_⟩, h2.2, h2.1, h3⟩
    · rintro rfl
      simp at h2
    · by_contra hne
      push Not at hne
      have := h4 _ ((hle y).2 fun p => (hyx p).trans ((hle x).1 hl p))
      rw [← Bool.not_eq_true, hsmall] at this
      exact this ⟨hy, hyx, hne.2, hne.1⟩
  · rintro ⟨x, hx, hc, hoct, heul⟩
    have hbound : ∀ p, x p ≤ solutionBound 1 (16 * n) := fun p =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)).trans
        (g.sum_le_of_indecomposable hx)
    refine ⟨coordinateList x, (hle x).2 hbound, (g.isMatchingList_iff x).2 hx.2.1,
      (g.isOctagonalList_iff x).2 ⟨hoct, hc⟩, (g.isEulerTwoList_iff hx.2.1).2 heul, fun l hl => ?_⟩
    have hlen : l.length = 10 * n := by
      rw [sphereBox, headI_numberList, mem_boxList] at hl
      exact hl.1
    obtain ⟨y, rfl⟩ := exists_coordinateList_eq hlen
    rw [← Bool.not_eq_true, hsmall]
    rintro ⟨hy, hyx, hne, hne0⟩
    exact (hx.2.2 y hy hyx).elim hne0 hne

end TetrahedralGluing
