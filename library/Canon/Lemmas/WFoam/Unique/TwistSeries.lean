import Canon.Lemmas.WFoam.Translate.CompatibleEquations
import Canon.Lemmas.WFoam.Translate.Vertex
import Canon.Lemmas.WFoam.Unique.Additive
import Canon.Lemmas.WFoam.Unique.TwistChord

/-!
# A series with the hexagon equation is the exponential of half a chord

Let `P` be a series on three strands with no term of degree one. If two series on two strands
satisfy the hexagon equation with `P`, as the exponentials of plus and minus half a chord do,
are inverse to each other with one turned over and differ in degree one by a chord, then they
are these exponentials: their difference in the lowest degree is additive in each strand, so it
vanishes but for a wheel with two spokes, and this wheel breaks the equation in degree three.

## Main definitions

* `WFoamB.StrandWords.IsHexagonSeries`: the hexagon equation.

## Main results

* `WFoamB.StrandWords.eq_exp_chord_of_isHexagonSeries`.
-/

open GradedCompletion (component exp)
open FreeAlgebra (gradedPart)
open KV KV.Ass

namespace WFoamB

namespace StrandWords

attribute [local instance] LieRing.ofAssociativeRing

open ArrowAlgebra (Series cable placeHom)

variable {K : Type*} [Field K] {n : ℕ}

/-- The hexagon equation of a series on two strands with a series on three. -/
def IsHexagonSeries (P : Series K 3) (E : Series K 2) : Prop :=
  P * ArrowAlgebra.cableSeries K (![0, 1, 1] : Fin 3 → Fin 2) E *
      ArrowAlgebra.placeSeries K (![1, 2, 0] : Fin 3 → Fin 3) (by decide) P =
    ArrowAlgebra.placeSeries K (![0, 1] : Fin 2 → Fin 3) (by decide) E *
        ArrowAlgebra.placeSeries K (![1, 0, 2] : Fin 3 → Fin 3) (by decide) P *
      ArrowAlgebra.placeSeries K (![0, 2] : Fin 2 → Fin 3) (by decide) E

/-- The difference in degree `d` of two products of series with constant term one that agree
below degree `d`. -/
theorem component_mul_sub_mul {F F' G G' : Series K n} {d : ℕ} (hd : d ≠ 0)
    (hF : ∀ j < d, component (ArrowAlgebra.degreePart K n) j F =
      component (ArrowAlgebra.degreePart K n) j F')
    (hG : ∀ j < d, component (ArrowAlgebra.degreePart K n) j G =
      component (ArrowAlgebra.degreePart K n) j G')
    (hF0 : component (ArrowAlgebra.degreePart K n) 0 F' = 1)
    (hG0 : component (ArrowAlgebra.degreePart K n) 0 G' = 1) :
    component (ArrowAlgebra.degreePart K n) d (F * G) -
        component (ArrowAlgebra.degreePart K n) d (F' * G') =
      (component (ArrowAlgebra.degreePart K n) d F -
          component (ArrowAlgebra.degreePart K n) d F') +
        (component (ArrowAlgebra.degreePart K n) d G -
          component (ArrowAlgebra.degreePart K n) d G') := by
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_subset (s₁ := ({(d, 0), (0, d)} : Finset (ℕ × ℕ))) (by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp) (fun p hp hp' => by
      simp only [Finset.mem_antidiagonal] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, not_or] at hp'
      rw [hF p.1 (by omega), hG p.2 (by omega), sub_self]),
    Finset.sum_pair (by simp [Prod.ext_iff, hd])]
  simp only [hG 0 (Nat.pos_of_ne_zero hd), hF 0 (Nat.pos_of_ne_zero hd), hF0, hG0, mul_one,
    one_mul]

/-- A series with no term of degree one times one whose terms vanish below degree two, in
degree three. -/
theorem component_three_mul {F G : Series K n}
    (hF : component (ArrowAlgebra.degreePart K n) 0 F = 0)
    (hF1 : component (ArrowAlgebra.degreePart K n) 1 F = 0) :
    component (ArrowAlgebra.degreePart K n) 3 (F * G) =
      component (ArrowAlgebra.degreePart K n) 3 F * component (ArrowAlgebra.degreePart K n) 0 G +
        component (ArrowAlgebra.degreePart K n) 2 F *
          component (ArrowAlgebra.degreePart K n) 1 G := by
  rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp only [Nat.reduceAdd, hF, hF1, zero_mul, zero_add]
  rw [add_comm]

/-- A series times one whose terms vanish below degree two, in degree three. -/
theorem component_three_mul' {F G : Series K n}
    (hG : component (ArrowAlgebra.degreePart K n) 0 G = 0)
    (hG1 : component (ArrowAlgebra.degreePart K n) 1 G = 0) :
    component (ArrowAlgebra.degreePart K n) 3 (F * G) =
      component (ArrowAlgebra.degreePart K n) 0 F * component (ArrowAlgebra.degreePart K n) 3 G +
        component (ArrowAlgebra.degreePart K n) 1 F *
          component (ArrowAlgebra.degreePart K n) 2 G := by
  rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp only [Nat.reduceAdd, hG, hG1, mul_zero, add_zero]

/-- A product of two series, each concentrated in one degree. -/
theorem component_mul_of_concentrated {F G : Series K n} {a b : ArrowAlgebra K n} {p q : ℕ}
    (hF : ∀ d, component (ArrowAlgebra.degreePart K n) d F = if d = p then a else 0)
    (hG : ∀ d, component (ArrowAlgebra.degreePart K n) d G = if d = q then b else 0) (d : ℕ) :
    component (ArrowAlgebra.degreePart K n) d (F * G) = if d = p + q then a * b else 0 := by
  rw [GradedCompletion.component_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single (p, q)]
    · rw [hF, hG, if_pos rfl, if_pos rfl]
    · intro x _ hx
      rw [hF, hG]
      split_ifs with h1 h2
      · exact absurd (Prod.ext h1 h2) hx
      all_goals simp
    · intro hx
      exact absurd (Finset.mem_antidiagonal.2 h.symm) hx
  · refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [hF, hG]
    split_ifs with h1 h2
    · omega
    all_goals simp

variable [CharZero K]

/-- The components of the wheel series of a product of two generators. -/
theorem component_wheelSum_gen_mul_gen (i j : Fin n) (d : ℕ) :
    component (ArrowAlgebra.degreePart K n) d
        (ArrowAlgebra.wheelsOfTr (tr.mk (Ass.gen i * Ass.gen j : Ass K (Fin n)))) =
      if d = 2 then wheelClass K [i, j] else 0 := by
  have h := Ass.component_lift_gen_of_mem (SetLike.mul_mem_graded
    (FreeAlgebra.ι_mem_gradedPart_one (K := K) i) (FreeAlgebra.ι_mem_gradedPart_one j)) d
  rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply] at h
  rw [component_wheelSum, h]
  split_ifs
  · rw [← wheelMap_basis (K := K) [i, j], FreeAlgebra.basisFreeMonoid_apply]
    simp [FreeMonoid.lift_apply]
  · exact map_zero _

/-- The components of the wheel series of a chord acting on a product of two generators. -/
theorem component_wheelSum_tupleDer_infBraid (i j : Fin n) {k l : Fin n} (hkl : k ≠ l) (d : ℕ) :
    component (ArrowAlgebra.degreePart K n) d
        (ArrowAlgebra.wheelsOfTr (tr.mk (tupleDer (infBraid K n k l) (Ass.gen i * Ass.gen j)))) =
      if d = 3 then ⁅(chordArrows K k l : ArrowAlgebra K n), wheelClass K [i, j]⁆ else 0 := by
  have hl : ∀ m, infBraid K n k l m ∈ lie K (Fin n) := fun m =>
    (mem_tder_iff.1 (infBraid_mem_tder hkl) m).1
  rw [← lie_treeSeries_wheelSum hl, treeSeries_infBraid hkl, Ring.lie_def, map_sub,
    component_mul_of_concentrated (fun e => GradedCompletion.component_ofHomogeneous _ e _)
      (component_wheelSum_gen_mul_gen i j),
    component_mul_of_concentrated (component_wheelSum_gen_mul_gen i j)
      (fun e => GradedCompletion.component_ofHomogeneous _ e _)]
  split_ifs
  · rw [Ring.lie_def]
  · rw [sub_zero]

/-- The wheel with two spokes, placed, does not commute with the chords. -/
theorem eq_zero_of_smul_wheel_lie (c : K)
    (h : c • (⁅wheelClass K ([0, 1] : List (Fin 3)),
        (chordArrows K (0 : Fin 3) 2 : ArrowAlgebra K 3)⁆ +
      ⁅(chordArrows K (0 : Fin 3) 1 : ArrowAlgebra K 3), wheelClass K [0, 2]⁆) = 0) : c = 0 := by
  set f : Ass K (Fin 3) := tupleDer (infBraid K 3 0 1) (Ass.gen 0 * Ass.gen 2) -
    tupleDer (infBraid K 3 0 2) (Ass.gen 0 * Ass.gen 1) with hf
  have h0 : ArrowAlgebra.wheelsOfTr (tr.mk (c • f)) = (0 : Series K 3) := by
    refine GradedCompletion.ext fun d => ?_
    rw [map_zero, map_smul, map_smul, map_smul, hf, map_sub, map_sub, map_sub,
      component_wheelSum_tupleDer_infBraid 0 2 (show (0 : Fin 3) ≠ 1 by decide),
      component_wheelSum_tupleDer_infBraid 0 1 (show (0 : Fin 3) ≠ 2 by decide)]
    split_ifs
    · refine Eq.trans (congrArg (c • ·) ?_) h
      rw [← lie_skew (wheelClass K ([0, 1] : List (Fin 3))), add_comm, sub_eq_add_neg]
    · rw [sub_zero, smul_zero]
  have h2 := (ArrowAlgebra.wheelSum_mk_eq_zero_iff _).1 h0 [0, 1, 2] (by decide)
  simpa [hf, tupleDer_mul, tupleDer_gen, infBraid, Finset.sum_range_succ, List.rotate,
    mul_sub, sub_mul, mul_assoc, coeff_gen_mul, coeff_gen] using h2

/-- A class in degree one of the symmetric form that has no part when a strand is deleted is a
multiple of the chord. -/
theorem exists_eq_smul_chord {X : ArrowAlgebra K 2}
    (hX : X ∈ ArrowAlgebra.degreePart K 2 1)
    (hs : X ∈ LinearMap.range (placeHom K ![(0 : Fin 2)] (by decide)).toLinearMap ⊔
      LinearMap.range (placeHom K ![(1 : Fin 2)] (by decide)).toLinearMap ⊔
        Submodule.span K {(chordArrows K (0 : Fin 2) 1 : ArrowAlgebra K 2)})
    (h₀ : cable K (![0] : Fin 1 → Fin 2) X = 0) (h₁ : cable K (![1] : Fin 1 → Fin 2) X = 0) :
    ∃ c : K, X = c • (chordArrows K (0 : Fin 2) 1 : ArrowAlgebra K 2) := by
  rw [Submodule.mem_sup] at hs
  obtain ⟨y, hy, z, hz, rfl⟩ := hs
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  set t := (chordArrows K (0 : Fin 2) 1 : ArrowAlgebra K 2) with ht
  have i0 : Function.Injective (![(0 : Fin 2)] : Fin 1 → Fin 2) := by decide
  have i1 : Function.Injective (![(1 : Fin 2)] : Fin 1 → Fin 2) := by decide
  set a' := ArrowAlgebra.degreeProj K 1 1 a
  set b' := ArrowAlgebra.degreeProj K 1 1 b
  have e : (placeHom K ![(0 : Fin 2)] (by decide)).toLinearMap a +
      (placeHom K ![(1 : Fin 2)] (by decide)).toLinearMap b + c • t =
      placeHom K ![(0 : Fin 2)] (by decide) a' + placeHom K ![(1 : Fin 2)] (by decide) b' +
        c • t := by
    have e := ArrowAlgebra.degreeProj_of_mem hX 1
    rw [if_pos rfl] at e
    rw [map_add, map_add, map_smul,
      ArrowAlgebra.degreeProj_of_mem (chordArrows K (0 : Fin 2) 1).2, if_pos rfl,
      degreeProj_map (placeHom K ![(0 : Fin 2)] i0).toLinearMap
        fun d y hy => ArrowAlgebra.placeHom_mem_degreePart _ i0 d y hy,
      degreeProj_map (placeHom K ![(1 : Fin 2)] i1).toLinearMap
        fun d y hy => ArrowAlgebra.placeHom_mem_degreePart _ i1 d y hy] at e
    exact e.symm
  rw [e] at hX h₀ h₁ ⊢
  have hdel : ∀ i : Fin 2, cable K (![i] : Fin 1 → Fin 2) t = 0 := by
    intro i
    rw [ht]
    change cable K _ (ArrowAlgebra.of K _ + ArrowAlgebra.of K _) = 0
    rw [map_add, ArrowAlgebra.cable_of _ _ (d := 1) (by decide),
      ArrowAlgebra.cable_of _ _ (d := 1) (by decide)]
    fin_cases i <;>
      (simp only [ArrowAlgebra.liftSum]
       rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero] <;> intro L hL <;>
        exact absurd (Finset.mem_filter.1 hL).2 (by revert L; decide))
  rw [map_add, map_add, map_smul, hdel, smul_zero, add_zero, cable_placeHom_eq_cable _ _
      (fun r => r) (by decide), ArrowAlgebra.cable_id, cable_placeHom_of_forall_ne _ _ (by decide),
    cable_empty_of_mem_degreePart _ le_rfl (degreeProj_mem 1 b), map_zero, add_zero] at h₀
  rw [map_add, map_add, map_smul, hdel, smul_zero, add_zero,
    cable_placeHom_of_forall_ne _ _ (by decide),
    cable_empty_of_mem_degreePart _ le_rfl (degreeProj_mem 1 a), map_zero, zero_add,
    cable_placeHom_eq_cable _ _ (fun r => r) (by decide), ArrowAlgebra.cable_id] at h₁
  exact ⟨c, by rw [h₀, h₁, map_zero, map_zero, add_zero, zero_add]⟩

omit [CharZero K] in
/-- The lowest difference of two solutions of the hexagon equation is additive in the right
strand. -/
theorem IsHexagonSeries.cable_sub_eq {P : Series K 3}
    (hP0 : component (ArrowAlgebra.degreePart K 3) 0 P = 1) {F B : Series K 2}
    (hB : component (ArrowAlgebra.degreePart K 2) 0 B = 1) (hF' : IsHexagonSeries P F)
    (hB' : IsHexagonSeries P B) {e : ℕ} (he : 0 < e) (hlt : ∀ j < e,
      component (ArrowAlgebra.degreePart K 2) j F = component (ArrowAlgebra.degreePart K 2) j B) :
    cable K (![0, 1, 1] : Fin 3 → Fin 2) (component (ArrowAlgebra.degreePart K 2) e F -
        component (ArrowAlgebra.degreePart K 2) e B) =
      placeHom K ![0, 1] (by decide) (component (ArrowAlgebra.degreePart K 2) e F -
        component (ArrowAlgebra.degreePart K 2) e B) +
      placeHom K ![0, 2] (by decide) (component (ArrowAlgebra.degreePart K 2) e F -
        component (ArrowAlgebra.degreePart K 2) e B) := by
  have h := congrArg₂ (fun x y => component (ArrowAlgebra.degreePart K 3) e x -
    component (ArrowAlgebra.degreePart K 3) e y) hF' hB'
  have hP : ∀ j < e, component (ArrowAlgebra.degreePart K 3) j P =
      component (ArrowAlgebra.degreePart K 3) j P := fun _ _ => rfl
  have hc : ∀ j < e, component (ArrowAlgebra.degreePart K 3) j
      (P * ArrowAlgebra.cableSeries K (![0, 1, 1] : Fin 3 → Fin 2) F) =
      component (ArrowAlgebra.degreePart K 3) j
      (P * ArrowAlgebra.cableSeries K (![0, 1, 1] : Fin 3 → Fin 2) B) := fun j hj => by
    simp only [GradedCompletion.component_mul, ArrowAlgebra.component_cableSeries]
    exact Finset.sum_congr rfl fun p hp => by
      rw [hlt p.2 (by have := Finset.mem_antidiagonal.1 hp; omega)]
  have hc' : ∀ j < e, component (ArrowAlgebra.degreePart K 3) j
      (ArrowAlgebra.placeSeries K (![0, 1] : Fin 2 → Fin 3) (by decide) F *
        ArrowAlgebra.placeSeries K (![1, 0, 2] : Fin 3 → Fin 3) (by decide) P) =
      component (ArrowAlgebra.degreePart K 3) j
      (ArrowAlgebra.placeSeries K (![0, 1] : Fin 2 → Fin 3) (by decide) B *
        ArrowAlgebra.placeSeries K (![1, 0, 2] : Fin 3 → Fin 3) (by decide) P) := fun j hj => by
    simp only [GradedCompletion.component_mul, ArrowAlgebra.component_placeSeries]
    exact Finset.sum_congr rfl fun p hp => by
      rw [hlt p.1 (by have := Finset.mem_antidiagonal.1 hp; omega)]
  have hcF : ∀ j < e, component (ArrowAlgebra.degreePart K 3) j
      (ArrowAlgebra.cableSeries K (![0, 1, 1] : Fin 3 → Fin 2) F) =
      component (ArrowAlgebra.degreePart K 3) j
        (ArrowAlgebra.cableSeries K (![0, 1, 1] : Fin 3 → Fin 2) B) := fun j hj => by
    rw [ArrowAlgebra.component_cableSeries, ArrowAlgebra.component_cableSeries, hlt j hj]
  have hpF : ∀ (f : Fin 2 → Fin 3) (hf : Function.Injective f), ∀ j < e,
      component (ArrowAlgebra.degreePart K 3) j (ArrowAlgebra.placeSeries K f hf F) =
      component (ArrowAlgebra.degreePart K 3) j (ArrowAlgebra.placeSeries K f hf B) :=
    fun f hf j hj => by
      rw [ArrowAlgebra.component_placeSeries, ArrowAlgebra.component_placeSeries, hlt j hj]
  have one : ∀ (f : Fin 3 → Fin 3) (hf : Function.Injective f),
      component (ArrowAlgebra.degreePart K 3) 0 (ArrowAlgebra.placeSeries K f hf P) = 1 :=
    fun f hf => by rw [ArrowAlgebra.component_placeSeries, hP0, map_one]
  have oneB : ∀ (f : Fin 2 → Fin 3) (hf : Function.Injective f),
      component (ArrowAlgebra.degreePart K 3) 0 (ArrowAlgebra.placeSeries K f hf B) = 1 :=
    fun f hf => by rw [ArrowAlgebra.component_placeSeries, hB, map_one]
  have oneC : component (ArrowAlgebra.degreePart K 3) 0
      (ArrowAlgebra.cableSeries K (![0, 1, 1] : Fin 3 → Fin 2) B) = 1 := by
    rw [ArrowAlgebra.component_cableSeries, hB, map_one]
  rw [component_mul_sub_mul he.ne' hc (fun _ _ => rfl)
      (by rw [GradedCompletion.component_zero_mul, hP0, oneC, one_mul]) (one _ _),
    component_mul_sub_mul he.ne' hP hcF hP0 oneC,
    component_mul_sub_mul he.ne' hc' (hpF _ _)
      (by rw [GradedCompletion.component_zero_mul, oneB, one, one_mul]) (oneB _ _),
    component_mul_sub_mul he.ne' (hpF _ _) (fun _ _ => rfl) (oneB _ _) (one _ _)] at h
  simp only [ArrowAlgebra.component_cableSeries, ArrowAlgebra.component_placeSeries, sub_self,
    add_zero, zero_add, ← map_sub] at h
  exact h

/-- Two solutions of the hexagon equation that agree below degree two and differ there by a
wheel with two spokes agree in degree two. -/
theorem eq_zero_of_isHexagonSeries_of_sub_eq_smul_wheelClass {P : Series K 3}
    (hP0 : component (ArrowAlgebra.degreePart K 3) 0 P = 1)
    (hP1 : component (ArrowAlgebra.degreePart K 3) 1 P = 0) {E A : Series K 2}
    (hE : IsHexagonSeries P E) (hA : IsHexagonSeries P A)
    (hA0 : component (ArrowAlgebra.degreePart K 2) 0 A = 1) (hlt : ∀ j < 2,
      component (ArrowAlgebra.degreePart K 2) j E = component (ArrowAlgebra.degreePart K 2) j A)
    {r c : K} (hr : r ≠ 0)
    (hA1 : component (ArrowAlgebra.degreePart K 2) 1 A =
      r • (chordArrows K (0 : Fin 2) 1 : ArrowAlgebra K 2))
    (hc : component (ArrowAlgebra.degreePart K 2) 2 E -
        component (ArrowAlgebra.degreePart K 2) 2 A =
      c • wheelClass K [0, 1]) : c = 0 := by
  set t := (chordArrows K (0 : Fin 2) 1 : ArrowAlgebra K 2) with ht
  set X := component (ArrowAlgebra.degreePart K 2) 2 E - component (ArrowAlgebra.degreePart K 2) 2 A
  have hE0 : component (ArrowAlgebra.degreePart K 2) 0 E = 1 := (hlt 0 two_pos).trans hA0
  refine eq_zero_of_smul_wheel_lie c ?_
  have hD0 : ∀ j < 2, component (ArrowAlgebra.degreePart K 2) j (E - A) = 0 := fun j hj => by
    rw [map_sub, hlt j hj, sub_self]
  have hD2 : component (ArrowAlgebra.degreePart K 2) 2 (E - A) = X := by rw [map_sub]
  set Y := component (ArrowAlgebra.degreePart K 2) 3 (E - A)
  have hE1 : component (ArrowAlgebra.degreePart K 2) 1 E = r • t :=
    (hlt 1 Nat.one_lt_two).trans hA1
  have h3 : cable K (![0, 1, 1] : Fin 3 → Fin 2) Y -
      placeHom K ![0, 1] (by decide) Y - placeHom K ![0, 2] (by decide) Y =
      r • (placeHom K ![0, 1] (by decide) X * placeHom K ![0, 2] (by decide) t +
        placeHom K ![0, 1] (by decide) t * placeHom K ![0, 2] (by decide) X) := by
    have hh : P * ArrowAlgebra.cableSeries K (![0, 1, 1] : Fin 3 → Fin 2) (E - A) *
        ArrowAlgebra.placeSeries K (![1, 2, 0] : Fin 3 → Fin 3) (by decide) P =
        ArrowAlgebra.placeSeries K (![0, 1] : Fin 2 → Fin 3) (by decide) (E - A) *
            (ArrowAlgebra.placeSeries K (![1, 0, 2] : Fin 3 → Fin 3) (by decide) P *
              ArrowAlgebra.placeSeries K (![0, 2] : Fin 2 → Fin 3) (by decide) E) +
          ArrowAlgebra.placeSeries K (![0, 1] : Fin 2 → Fin 3) (by decide) A *
            ArrowAlgebra.placeSeries K (![1, 0, 2] : Fin 3 → Fin 3) (by decide) P *
            ArrowAlgebra.placeSeries K (![0, 2] : Fin 2 → Fin 3) (by decide) (E - A) := by
      have hgen : ∀ a₁ a₂ b₁ b₂ M : Series K 3, a₁ * M * b₁ - a₂ * M * b₂ =
          (a₁ - a₂) * (M * b₁) + a₂ * M * (b₁ - b₂) := fun _ _ _ _ _ => by
          simp only [sub_mul, mul_sub, mul_assoc]
          abel
      rw [map_sub, mul_sub, sub_mul, hE, hA, map_sub, map_sub]
      exact hgen _ _ _ _ _
    have h := congrArg (component (ArrowAlgebra.degreePart K 3) 3) hh
    have z : ∀ j < 2, component (ArrowAlgebra.degreePart K 3) j
        (P * ArrowAlgebra.cableSeries K (![0, 1, 1] : Fin 3 → Fin 2) (E - A)) = 0 := fun j hj => by
      rw [GradedCompletion.component_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [ArrowAlgebra.component_cableSeries,
        hD0 p.2 (by have := Finset.mem_antidiagonal.1 hp; omega), map_zero, mul_zero]
    rw [map_add, component_three_mul (z 0 (by omega)) (z 1 (by omega)),
      component_three_mul' (F := P) (by rw [ArrowAlgebra.component_cableSeries,
        hD0 0 (by omega), map_zero]) (by rw [ArrowAlgebra.component_cableSeries,
        hD0 1 (by omega), map_zero]),
      component_three_mul (by rw [ArrowAlgebra.component_placeSeries, hD0 0 (by omega), map_zero])
        (by rw [ArrowAlgebra.component_placeSeries, hD0 1 (by omega), map_zero]),
      component_three_mul' (by rw [ArrowAlgebra.component_placeSeries, hD0 0 (by omega), map_zero])
        (by rw [ArrowAlgebra.component_placeSeries, hD0 1 (by omega), map_zero]),
      component_one_mul (by rw [ArrowAlgebra.component_placeSeries, hP0, map_one])
        (by rw [ArrowAlgebra.component_placeSeries, hE0, map_one]),
      component_one_mul (by rw [ArrowAlgebra.component_placeSeries, hA0, map_one])
        (by rw [ArrowAlgebra.component_placeSeries, hP0, map_one]),
      GradedCompletion.component_zero_mul, GradedCompletion.component_zero_mul] at h
    simp only [ArrowAlgebra.component_placeSeries, ArrowAlgebra.component_cableSeries, hP0, hP1,
      hE0, hA0, hA1, hE1, hD2, map_one, map_zero, map_smul, mul_one, one_mul, zero_mul,
      mul_zero, add_zero, zero_add, smul_mul_assoc, mul_smul_comm] at h
    rw [h, smul_add]
    abel
  -- exchange the two copies
  set τ : Fin 3 → Fin 3 := ![0, 2, 1] with hτ
  have c01 : ∀ Z : ArrowAlgebra K 2, cable K τ (placeHom K ![0, 1] (by decide) Z) =
      placeHom K ![0, 2] (by decide) Z := fun Z => by
    rw [ArrowAlgebra.cable_placeHom _ (h' := (![0, 2] : Fin 2 → Fin 3)) (by decide) _
      (fun r => r) (by decide) (by decide), ArrowAlgebra.cable_id]
  have c02 : ∀ Z : ArrowAlgebra K 2, cable K τ (placeHom K ![0, 2] (by decide) Z) =
      placeHom K ![0, 1] (by decide) Z := fun Z => by
    rw [ArrowAlgebra.cable_placeHom _ (h' := (![0, 1] : Fin 2 → Fin 3)) (by decide) _
      (fun r => r) (by decide) (by decide), ArrowAlgebra.cable_id]
  have h3' := congrArg (cable K τ) h3
  simp only [map_sub, map_smul, map_add, map_mul, c01, c02] at h3'
  rw [ArrowAlgebra.cable_cable, show (![0, 1, 1] : Fin 3 → Fin 2) ∘ τ = ![0, 1, 1] by decide,
    sub_right_comm, h3] at h3'
  have hfin := (smul_right_injective (ArrowAlgebra K 3) hr) h3'
  have hw : ∀ (f : Fin 2 → Fin 3) (hf : Function.Injective f),
      placeHom K f hf X = c • wheelClass K [f 0, f 1] := fun f hf => by
    rw [hc, map_smul, placeHom_wheelClass]
    rfl
  rw [hw, hw, ht, placeHom_chordArrows, placeHom_chordArrows] at hfin
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_mul_assoc, mul_smul_comm] at hfin
  rw [Ring.lie_def, Ring.lie_def, smul_add, smul_sub, smul_sub]
  rw [← sub_eq_zero] at hfin
  rw [← hfin]
  abel

/-- **The uniqueness of the twist.** -/
theorem eq_exp_chord_of_isHexagonSeries {P : Series K 3}
    (hP0 : component (ArrowAlgebra.degreePart K 3) 0 P = 1)
    (hP1 : component (ArrowAlgebra.degreePart K 3) 1 P = 0)
    (hpos : IsHexagonSeries P (exp ((1 / 2 : K) • GradedCompletion.ofHomogeneous
      (ArrowAlgebra.degreePart K 2) 1 (chordArrows K 0 1))))
    (hneg : IsHexagonSeries P (exp (-(1 / 2 : K) • GradedCompletion.ofHomogeneous
      (ArrowAlgebra.degreePart K 2) 1 (chordArrows K 0 1))))
    {E E' : Series K 2} (hE0 : component (ArrowAlgebra.degreePart K 2) 0 E = 1)
    (hE0' : component (ArrowAlgebra.degreePart K 2) 0 E' = 1)
    (hE : IsHexagonSeries P E) (hE' : IsHexagonSeries P E')
    (hinv : E * ArrowAlgebra.placeSeries K (![1, 0] : Fin 2 → Fin 2) (by decide) E' = 1)
    (hform : component (ArrowAlgebra.degreePart K 2) 1 E ∈
      LinearMap.range (placeHom K ![(0 : Fin 2)] (by decide)).toLinearMap ⊔
        LinearMap.range (placeHom K ![(1 : Fin 2)] (by decide)).toLinearMap ⊔
          Submodule.span K {(chordArrows K (0 : Fin 2) 1 : ArrowAlgebra K 2)})
    (hdiff : component (ArrowAlgebra.degreePart K 2) 1 E -
        component (ArrowAlgebra.degreePart K 2) 1 E' = chordArrows K (0 : Fin 2) 1) :
    E = exp ((1 / 2 : K) • GradedCompletion.ofHomogeneous
        (ArrowAlgebra.degreePart K 2) 1 (chordArrows K 0 1)) ∧
      E' = exp (-(1 / 2 : K) • GradedCompletion.ofHomogeneous
        (ArrowAlgebra.degreePart K 2) 1 (chordArrows K 0 1)) := by
  set T := GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 2) 1
    (chordArrows K (0 : Fin 2) 1)
    with hT
  set A := exp ((1 / 2 : K) • T) with hA
  set A' := exp (-(1 / 2 : K) • T) with hA'
  set t := (chordArrows K (0 : Fin 2) 1 : ArrowAlgebra K 2) with ht
  have hA0 : component (ArrowAlgebra.degreePart K 2) 0 A = 1 :=
    GradedCompletion.component_zero_exp _
  have hA0' : component (ArrowAlgebra.degreePart K 2) 0 A' = 1 :=
    GradedCompletion.component_zero_exp _
  have hA1 : component (ArrowAlgebra.degreePart K 2) 1 A = (1 / 2 : K) • t := by
    rw [hA, component_one_exp, map_smul, hT, GradedCompletion.component_ofHomogeneous, if_pos rfl]
  have hA1' : component (ArrowAlgebra.degreePart K 2) 1 A' = -(1 / 2 : K) • t := by
    rw [hA', component_one_exp, map_smul, hT, GradedCompletion.component_ofHomogeneous, if_pos rfl]
  have hswt : placeHom K (![1, 0] : Fin 2 → Fin 2) (by decide) t = t := by
    rw [ht]
    change placeHom K _ _ (ArrowAlgebra.of K _ + ArrowAlgebra.of K _) = _
    rw [map_add, ArrowAlgebra.placeHom_of, ArrowAlgebra.placeHom_of,
      show (StrandDiagram.arrow (0 : Fin 2) 1).reword (collect ![1, 0]) = StrandDiagram.arrow 1 0
        by decide,
      show (StrandDiagram.arrow (1 : Fin 2) 0).reword (collect ![1, 0]) = StrandDiagram.arrow 0 1
        by decide, add_comm]
    rfl
  have hAinv : A * ArrowAlgebra.placeSeries K (![1, 0] : Fin 2 → Fin 2) (by decide) A' = 1 := by
    have e : ArrowAlgebra.placeSeries K (![1, 0] : Fin 2 → Fin 2) (by decide) A' = A' := by
      rw [hA']
      refine (GradedCompletion.map_exp _ _ _).trans (congrArg exp ?_)
      refine GradedCompletion.ext fun d => ?_
      rw [GradedCompletion.component_map, map_smul, map_smul, hT,
        GradedCompletion.component_ofHomogeneous]
      split_ifs
      · rw [hswt]
      · rw [map_zero]
    have hT0 : component (ArrowAlgebra.degreePart K 2) 0 T = 0 := by
      rw [hT, GradedCompletion.component_ofHomogeneous, if_neg Nat.zero_ne_one]
    rw [e, hA, hA', ← GradedCompletion.exp_add (by rw [map_smul, hT0, smul_zero])
      (by rw [map_smul, hT0, smul_zero]) ((Commute.refl T).smul_left _ |>.smul_right _),
      ← add_smul, add_neg_cancel, zero_smul, GradedCompletion.exp_zero]
  suffices key : ∀ d, component (ArrowAlgebra.degreePart K 2) d E =
      component (ArrowAlgebra.degreePart K 2) d A ∧ component (ArrowAlgebra.degreePart K 2) d E' =
        component (ArrowAlgebra.degreePart K 2) d A' from
    ⟨GradedCompletion.ext fun d => (key d).1, GradedCompletion.ext fun d => (key d).2⟩
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨hE0.trans hA0.symm, hE0'.trans hA0'.symm⟩
    set X := component (ArrowAlgebra.degreePart K 2) d E -
      component (ArrowAlgebra.degreePart K 2) d A with hX
    set X' := component (ArrowAlgebra.degreePart K 2) d E' -
      component (ArrowAlgebra.degreePart K 2) d A' with hX'
    have h₁ : cable K (![0, 1, 1] : Fin 3 → Fin 2) X =
        placeHom K ![0, 1] (by decide) X + placeHom K ![0, 2] (by decide) X :=
      hE.cable_sub_eq hP0 hA0 hpos hd fun j hj => (ih j hj).1
    have h₁' : cable K (![0, 1, 1] : Fin 3 → Fin 2) X' =
        placeHom K ![0, 1] (by decide) X' + placeHom K ![0, 2] (by decide) X' :=
      hE'.cable_sub_eq hP0 hA0' hneg hd fun j hj => (ih j hj).2
    have hsw : X = -placeHom K (![1, 0] : Fin 2 → Fin 2) (by decide) X' := by
      have h := congrArg₂ (fun x y => component (ArrowAlgebra.degreePart K 2) d x -
        component (ArrowAlgebra.degreePart K 2) d y) hinv hAinv
      rw [component_mul_sub_mul hd.ne' (fun j hj => (ih j hj).1) (fun j hj => by
          rw [ArrowAlgebra.component_placeSeries, ArrowAlgebra.component_placeSeries, (ih j hj).2])
          hA0 (by rw [ArrowAlgebra.component_placeSeries, hA0', map_one]), sub_self,
        ArrowAlgebra.component_placeSeries, ArrowAlgebra.component_placeSeries,
        ← map_sub (placeHom K _ _)] at h
      exact eq_neg_of_add_eq_zero_left h
    have h₀ : cable K (![0, 0, 1] : Fin 3 → Fin 2) X =
        placeHom K ![0, 2] (by decide) X + placeHom K ![1, 2] (by decide) X := by
      rw [hsw, map_neg, map_neg, map_neg, ArrowAlgebra.cable_placeHom _
          (h' := (![2, 0, 1] : Fin 3 → Fin 3)) (by decide) _ ![0, 1, 1] (by decide) (by decide),
        h₁', map_add, ArrowAlgebra.placeHom_placeHom, ArrowAlgebra.placeHom_placeHom,
        ArrowAlgebra.placeHom_placeHom, ArrowAlgebra.placeHom_placeHom, neg_add]
      congr 2
    have hmem : X ∈ ArrowAlgebra.degreePart K 2 d :=
      Submodule.sub_mem _ (GradedCompletion.component_mem _ _) (GradedCompletion.component_mem _ _)
    suffices hz : X = 0 by
      refine ⟨sub_eq_zero.1 hz, sub_eq_zero.1 ?_⟩
      have e := congrArg (placeHom K (![1, 0] : Fin 2 → Fin 2) (by decide)) hsw
      rw [hz, map_zero, map_neg, ArrowAlgebra.placeHom_placeHom, eq_comm, neg_eq_zero] at e
      have hid : ∀ (g : Fin 2 → Fin 2) (hg : Function.Injective g), g = (fun r => r) →
          placeHom K g hg X' = X' := fun g hg hge => by
        subst hge
        exact ArrowAlgebra.placeHom_id hg X'
      rwa [hid _ _ (by decide)] at e
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · obtain rfl : d = 1 := by omega
      obtain ⟨k₀, k₁⟩ := cable_single_eq_zero_of_additive h₀ h₁
      obtain ⟨c, hc⟩ := exists_eq_smul_chord hmem (by
        refine Submodule.sub_mem _ hform ?_
        rw [hA1]
        exact Submodule.smul_mem _ _
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
        k₀ k₁
      have he : X' = X := by
        rw [hX, hX', hA1, hA1', show component (ArrowAlgebra.degreePart K 2) 1 E' =
          component (ArrowAlgebra.degreePart K 2) 1 E - t by rw [← hdiff]; abel]
        module
      rw [he, hc, map_smul, hswt, ← hc] at hsw
      have e2 : (2 : K) • X = 0 := by rw [two_smul]; nth_rw 1 [hsw]; exact neg_add_cancel X
      exact (smul_eq_zero.1 e2).resolve_left two_ne_zero
    rcases Nat.lt_or_ge d 3 with hd3 | hd3
    swap
    · exact eq_zero_of_additive h₀ h₁ hd3 hmem
    obtain rfl : d = 2 := by omega
    obtain ⟨c, hc⟩ := exists_eq_smul_wheelClass_of_additive h₀ h₁ hmem
    rw [hc, eq_zero_of_isHexagonSeries_of_sub_eq_smul_wheelClass hP0 hP1 hE hpos hA0 (ih · ·|>.1)
      (by norm_num : (1 / 2 : K) ≠ 0) hA1 hc, zero_smul]

end StrandWords

end WFoamB
