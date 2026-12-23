/-
The local degree of a labelling of the triangle.
-/
import Canon.Lemmas.Triangulation.UniversalChains.ConvexTuples
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The local degree of a labelling of the triangle

Points of the triangle carry one of three labels and an indicator, and the winding count of a
chain of triples sums the orientations of their labels over the triples that the indicator
selects.  If the count sees small triples only near an interior point and is blind to boundaries
of small quadruples, it depends only on the boundary of a small chain, and a small cycle away from
the point is a multiple of the boundary of the triangle up to small chains away from it.  So if
some small chain with boundary away from the point counts one, so does the fine subdivided
triangle, up to sign.

* `TupleComplex.labelSign`: the orientation of three labels.
* `TupleComplex.windingCount`: the count of a chain of triples.
* `TupleComplex.exists_windingCount_sd_iterate`: the count of the subdivided triangle is `±1`.
-/

noncomputable section

open Finsupp SingularSubdivision
open scoped Classical

namespace TupleComplex

/-- The orientation of three labels, zero unless they are distinct. -/
def labelSign (a b c : Fin 3) : ℤ :=
  (((b : ℕ) : ℤ) - a) * (((c : ℕ) : ℤ) - a) * (((c : ℕ) : ℤ) - b) / 2

/-- Equal labels have no orientation. -/
theorem labelSign_eq_zero : ∀ a b c : Fin 3,
    ¬Function.Injective ![a, b, c] → labelSign a b c = 0 := by
  decide

/-- The orientations around four labels cancel. -/
theorem labelSign_sum : ∀ a b c d : Fin 3,
    labelSign b c d - labelSign a c d + labelSign a b d - labelSign a b c = 0 := by
  decide

/-- The orientation of a permutation of the labels is its sign. -/
theorem labelSign_perm : ∀ σ : Equiv.Perm (Fin 3),
    labelSign (σ 0) (σ 1) (σ 2) = Equiv.Perm.sign σ := by
  decide

section Algebra

variable {V : Type*}

/-- The count of a chain of triples: the orientations of the labels of those that start in `O`. -/
def windingCount (pick : V → Fin 3) (O : Set V) : Chain V 3 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun w =>
    if w 0 ∈ O then labelSign (pick (w 0)) (pick (w 1)) (pick (w 2)) else 0

/-- The count of one triple. -/
theorem windingCount_single (pick : V → Fin 3) (O : Set V) (w : Fin 3 → V) :
    windingCount pick O (single w 1) =
      if w 0 ∈ O then labelSign (pick (w 0)) (pick (w 1)) (pick (w 2)) else 0 := by
  simp [windingCount]

/-- A linear function vanishes on a chain whose tuples it kills. -/
theorem apply_eq_zero_of_support {k : ℕ} {A : Type*} [AddCommGroup A] (φ : Chain V k →ₗ[ℤ] A)
    {c : Chain V k} (h : ∀ w ∈ c.support, φ (single w 1) = 0) : φ c = 0 := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun w hw => ?_
  rw [show (single w (c w) : Chain V k) = c w • single w 1 by simp, map_smul, h w hw, smul_zero]

/-- The count ignores the boundary of a quadruple that the indicator does not cut. -/
theorem windingCount_bdry_single (pick : V → Fin 3) (O : Set V) (w : Fin 4 → V)
    (hw : (∃ i : Fin 4, Function.Injective (pick ∘ w ∘ i.succAbove)) →
      (∀ i, w i ∈ O) ∨ ∀ i, w i ∉ O) :
    windingCount pick O (bdry V 3 (single w 1)) = 0 := by
  simp only [bdry_single, map_sum, map_smul, windingCount_single, Function.comp_apply]
  have hval : ∀ i : Fin 4, ¬Function.Injective (pick ∘ w ∘ i.succAbove) →
      labelSign (pick (w (i.succAbove 0))) (pick (w (i.succAbove 1)))
        (pick (w (i.succAbove 2))) = 0 := fun i hi => by
    refine labelSign_eq_zero _ _ _ fun h => hi ?_
    convert h using 1
    funext j
    fin_cases j <;> rfl
  by_cases hex : ∃ i : Fin 4, Function.Injective (pick ∘ w ∘ i.succAbove)
  · rcases hw hex with hall | hnone
    · simp only [hall, if_true]
      have := labelSign_sum (pick (w 0)) (pick (w 1)) (pick (w 2)) (pick (w 3))
      simp [Fin.sum_univ_four, Fin.succAbove]
      linarith
    · simp [hnone]
  · push Not at hex
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hval i (hex i)]
    simp

/-- A property of tuples that linear images keep on single tuples holds on the image. -/
theorem forall_support_apply {k l : ℕ} (φ : Chain V k →ₗ[ℤ] Chain V l)
    {P : (Fin l → V) → Prop} {c : Chain V k}
    (h : ∀ v ∈ c.support, ∀ w ∈ (φ (single v 1)).support, P w) : ∀ w ∈ (φ c).support, P w := by
  intro w hw
  obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.1 (support_apply_subset φ c hw)
  exact h v hv w hwv

/-- A property of the tuples of two chains holds for their sum. -/
theorem forall_support_add {k : ℕ} {P : (Fin k → V) → Prop} {c d : Chain V k}
    (hc : ∀ w ∈ c.support, P w) (hd : ∀ w ∈ d.support, P w) : ∀ w ∈ (c + d).support, P w :=
  fun w hw => (Finset.mem_union.1 (support_add hw)).elim (hc w) (hd w)

/-- A property of the tuples of two chains holds for their difference. -/
theorem forall_support_sub {k : ℕ} {P : (Fin k → V) → Prop} {c d : Chain V k}
    (hc : ∀ w ∈ c.support, P w) (hd : ∀ w ∈ d.support, P w) : ∀ w ∈ (c - d).support, P w :=
  fun w hw => (Finset.mem_union.1 (support_sub hw)).elim (hc w) (hd w)

end Algebra

/-- The boundary of a pair. -/
theorem bdry_pair {V : Type*} (a b : V) :
    bdry V 1 (single ![a, b] 1) = single ![b] 1 - single ![a] 1 := by
  rw [bdry_single, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, ← sub_eq_add_neg]
  congr 2
  all_goals funext j
  all_goals fin_cases j
  all_goals rfl

/-- The boundary of a triple. -/
theorem bdry_triple {V : Type*} (a b c : V) :
    bdry V 2 (single ![a, b, c] 1) =
      single ![b, c] 1 - single ![a, c] 1 + single ![a, b] 1 := by
  rw [bdry_single, Fin.sum_univ_three]
  have e0 : (![a, b, c] : Fin 3 → V) ∘ (0 : Fin 3).succAbove = ![b, c] := by
    funext j; fin_cases j <;> rfl
  have e1 : (![a, b, c] : Fin 3 → V) ∘ (1 : Fin 3).succAbove = ![a, c] := by
    funext j; fin_cases j <;> rfl
  have e2 : (![a, b, c] : Fin 3 → V) ∘ (2 : Fin 3).succAbove = ![a, b] := by
    funext j; fin_cases j <;> rfl
  rw [e0, e1, e2]
  simp [sub_eq_add_neg]

/-- A cycle of pairs of three vertices is a multiple of the boundary of the triangle up to
triples that miss a vertex. -/
theorem exists_bdry_vertices {E : Chain (Fin 3) 2} (hE : bdry (Fin 3) 1 E = 0) :
    ∃ (m : ℤ) (G : Chain (Fin 3) 3), E = m • bdry (Fin 3) 2 (single id 1) + bdry (Fin 3) 2 G ∧
      ∀ w ∈ G.support, ∃ i, ∀ a, w a ≠ i := by
  -- every pair is one of the three sides up to such a triple
  let R : Chain (Fin 3) 2 →ₗ[ℤ] Chain (Fin 3) 2 := Finsupp.linearCombination ℤ fun w =>
    if w 1 = w 0 + 1 then single w 1
    else if w 0 = w 1 then 0 else -single ![w 1, w 0] 1
  let K : Chain (Fin 3) 2 →ₗ[ℤ] Chain (Fin 3) 3 := Finsupp.linearCombination ℤ fun w =>
    if w 1 = w 0 + 1 then 0
    else if w 0 = w 1 then single ![w 0, w 0, w 0] 1
    else single ![w 1, w 0, w 1] 1 + single ![w 1, w 1, w 1] 1
  have hdecomp : LinearMap.id = R + bdry (Fin 3) 2 ∘ₗ K := hom_ext fun w => by
    have hw : w = ![w 0, w 1] := by funext j; fin_cases j <;> rfl
    simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, R, K,
      linearCombination_single, one_smul]
    split_ifs with h1 h2
    · simp
    · rw [bdry_triple]
      conv_lhs => rw [hw, ← h2]
      abel
    · rw [map_add, bdry_triple, bdry_triple]
      conv_lhs => rw [hw]
      abel
  set n : Fin 3 → ℤ := fun i => R E ![i, i + 1]
  have hR : ∀ w ∈ (R E).support, w 1 = w 0 + 1 := by
    refine forall_support_apply R fun v _ w hw => ?_
    simp only [R, linearCombination_single, one_smul] at hw
    split_ifs at hw with h1 h2
    · rw [Finset.mem_singleton.1 (support_single_subset hw)]
      exact h1
    · simp at hw
    · rw [Finsupp.support_neg] at hw
      rw [Finset.mem_singleton.1 (support_single_subset hw)]
      have key : ∀ a b : Fin 3, b ≠ a + 1 → a ≠ b → a = b + 1 := by decide
      exact key _ _ h1 h2
  have hsum : R E = ∑ i, n i • single ![i, i + 1] (1 : ℤ) := by
    ext w
    simp only [Finset.sum_apply', Finsupp.smul_apply, single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    by_cases hw : w 1 = w 0 + 1
    · rw [Finset.sum_eq_single (w 0) (fun i _ hi => if_neg fun e => hi (by rw [← e]; rfl))
        (fun h => absurd (Finset.mem_univ _) h)]
      have e : ![w 0, w 0 + 1] = w := by
        funext j; fin_cases j <;> simp [← hw]
      rw [if_pos e]
      simp only [n, e]
    · rw [Finset.sum_eq_zero fun i _ => if_neg fun e => hw (by rw [← e]; rfl)]
      exact not_not.1 fun h => hw (hR w (Finsupp.mem_support_iff.2 h))
  have hcyc : bdry (Fin 3) 1 (R E) = 0 := by
    have h := congrArg (bdry (Fin 3) 1) (LinearMap.congr_fun hdecomp E)
    rw [LinearMap.id_apply, hE, LinearMap.add_apply, LinearMap.comp_apply, map_add, bdry_bdry,
      add_zero] at h
    exact h.symm
  have heq : n 1 = n 0 ∧ n 2 = n 0 := by
    rw [hsum, map_sum] at hcyc
    simp only [map_smul, bdry_pair, Fin.sum_univ_three] at hcyc
    have h1 := congrArg (fun c : Chain (Fin 3) 1 => c ![1]) hcyc
    have h0 := congrArg (fun c : Chain (Fin 3) 1 => c ![0]) hcyc
    simp +decide at h1 h0
    constructor <;> linarith
  refine ⟨n 0, K E + n 0 • (single ![2, 0, 2] 1 + single ![2, 2, 2] 1), ?_, ?_⟩
  · have hid : (id : Fin 3 → Fin 3) = ![0, 1, 2] := by funext j; fin_cases j <;> rfl
    conv_lhs => rw [← LinearMap.id_apply (R := ℤ) E, hdecomp]
    rw [LinearMap.add_apply, LinearMap.comp_apply, hsum, Fin.sum_univ_three, heq.1, heq.2, map_add,
      map_smul, map_add, hid, bdry_triple, bdry_triple, bdry_triple]
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl]
    module
  · have hmiss : ∀ a b : Fin 3, ∃ i, a ≠ i ∧ b ≠ i := by decide
    have htri : ∀ a b : Fin 3, ∀ w ∈ (single ![a, b, a] (1 : ℤ)).support, ∃ i, ∀ j, w j ≠ i :=
      fun a b w hw => by
        obtain ⟨i, hai, hbi⟩ := hmiss a b
        rw [Finset.mem_singleton.1 (support_single_subset hw)]
        exact ⟨i, fun j => by fin_cases j <;> simpa⟩
    refine forall_support_add (forall_support_apply K fun v _ w hw => ?_) fun w hw =>
      forall_support_add (htri 2 0) (htri 2 2) w (Finsupp.support_smul hw)
    simp only [K, linearCombination_single, one_smul] at hw
    split_ifs at hw
    · simp at hw
    · exact htri (v 0) (v 0) w hw
    · exact forall_support_add (htri (v 1) (v 0)) (htri (v 1) (v 1)) w hw

/-- Points of the triangle are within distance one. -/
theorem dist_splx_le_one (p q : Splx 2) : dist p q ≤ 1 :=
  (dist_le_iff zero_le_one).2 fun l => abs_le.2
    ⟨by linarith [stdSimplex.zero_le p l, stdSimplex.le_one q l],
      by linarith [stdSimplex.zero_le q l, stdSimplex.le_one p l]⟩

/-- A property given by a family of sets closed under barycentres passes to subdivisions. -/
theorem forall_support_sd_iterate {ι : Type*} (S : ι → Set (Splx 2))
    (hS : ∀ j k v, (∀ i, v i ∈ S j) → bary k v ∈ S j) {k : ℕ} {c : Chain (Splx 2) k}
    (hc : ∀ w ∈ c.support, ∃ j, ∀ i, w i ∈ S j) (m : ℕ) :
    ∀ w ∈ ((sd bary k)^[m] c).support, ∃ j, ∀ i, w i ∈ S j := by
  rw [← Module.End.pow_apply]
  refine forall_support_apply _ fun v hv w hw => ?_
  obtain ⟨j, hj⟩ := hc v hv
  rw [Module.End.pow_apply] at hw
  exact ⟨j, (entriesIn_single hj 1).sd_iterate (hS j) m w hw⟩

/-- A part of the triangle beyond a line parallel to a side, inside a ball, is closed under
barycentres. -/
theorem bary_mem_halfBall (i : Fin 3) (a : ℝ) (p : Splx 2) {r : ℝ} (hr : 0 ≤ r) (k : ℕ)
    (v : Fin (k + 1) → Splx 2) (hv : ∀ j, v j i ≤ a ∧ dist (v j) p ≤ r) :
    bary k v i ≤ a ∧ dist (bary k v) p ≤ r := by
  refine ⟨?_, dist_affine_le v _ p hr fun j => (hv j).2⟩
  rw [bary, affine_apply]
  calc ∑ j, (stdSimplex.barycenter : Splx k) j * v j i
      ≤ ∑ j, (stdSimplex.barycenter : Splx k) j * a :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j).1 (stdSimplex.zero_le _ j)
    _ = a := by rw [← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]

/-- The count of a small cycle vanishes. -/
theorem windingCount_eq_zero_of_cycle (pick : Splx 2 → Fin 3) (O : Set (Splx 2)) {η δ : ℝ}
    (hδ : 0 < δ) (hδη : 2 * δ < η)
    (h2 : ∀ w : Fin 4 → Splx 2, (∀ i j, dist (w i) (w j) < η) →
      (∃ i : Fin 4, Function.Injective (pick ∘ w ∘ i.succAbove)) →
        (∀ i, w i ∈ O) ∨ ∀ i, w i ∉ O)
    {c : Chain (Splx 2) 3} (hc : ChainMeshLE c δ) (hcyc : bdry (Splx 2) 2 c = 0) :
    windingCount pick O c = 0 := by
  have hkill : ∀ H : Chain (Splx 2) 4, ChainMeshLE H (2 * δ) →
      windingCount pick O (bdry (Splx 2) 3 H) = 0 := fun H hH =>
    apply_eq_zero_of_support (windingCount pick O ∘ₗ bdry (Splx 2) 3) fun w hw =>
      windingCount_bdry_single pick O w (h2 w fun i j => (hH w hw i j).trans_lt hδη)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (by linarith : (0 : ℝ) < 2 * δ) (shrink_lt_one 3)
  obtain ⟨H, hH, hHm⟩ := exists_bdry_eq_sub_sd_iterate (ctr := fun k v => bary k v) c hcyc
    (fun v => MeshLE v (2 * δ)) (fun w hw => ⟨{p | dist p (w 0) ≤ δ}, fun i => hc w hw i 0,
      fun k v hv => dist_affine_le v _ _ hδ.le hv, fun v hv i j => by
        linarith [dist_triangle_right (v i) (v j) (w 0), show dist (v i) (w 0) ≤ δ from hv i,
          show dist (v j) (w 0) ≤ δ from hv j]⟩) M
  have hcone : bdry (Splx 2) 3 (cone stdSimplex.barycenter 3 c) = c := by
    rw [bdry_cone, hcyc, map_zero, sub_zero]
  have hG : ChainMeshLE ((sd bary 4)^[M] (cone stdSimplex.barycenter 3 c)) (2 * δ) :=
    fun w hw => ((ChainMeshLE.subdiv_iterate zero_le_one
      (fun w _ i j => dist_splx_le_one (w i) (w j)) M) w hw).mono (by rw [mul_one]; exact hM.le)
  have e : c = bdry (Splx 2) 3 H +
      bdry (Splx 2) 3 ((sd bary 4)^[M] (cone stdSimplex.barycenter 3 c)) := by
    rw [hH, bdry_sd_iterate, hcone]
    abel
  rw [e, map_add, hkill H hHm, hkill _ hG, add_zero]

/-- A point away from `u₀` lies beyond a parallel to a side. -/
theorem exists_le_of_le_dist {u₀ x : Splx 2} {r : ℝ} (hr : 0 < r) (h : r ≤ dist x u₀) :
    ∃ i, x i ≤ u₀ i - r / 2 := by
  by_contra! hx
  have hs := Fin.sum_univ_three (fun i => x i)
  have hu := Fin.sum_univ_three (fun i => u₀ i)
  rw [stdSimplex.sum_eq_one] at hs hu
  refine h.not_gt ?_
  rw [Subtype.dist_eq, dist_pi_lt_iff hr]
  intro l
  rw [Real.dist_eq, abs_lt]
  change -r < x l - u₀ l ∧ x l - u₀ l < r
  fin_cases l <;> constructor <;> simp <;> linarith [hx 0, hx 1, hx 2]

/-- **A small cycle of pairs away from an interior point is a multiple of the boundary of the
triangle** up to triples in the half planes beyond lines separating the point from the sides. -/
theorem exists_bdry_halfPlanes {u₀ : Splx 2} {ε r : ℝ} (hr : 0 < r) (hεu : ∀ i, ε ≤
    u₀ i) (hεr : 4 * ε ≤ r)
    {z : Chain (Splx 2) 2} (hz : bdry (Splx 2) 1 z = 0) (hzm : ChainMeshLE z ε)
    (hzr : ∀ w ∈ z.support, ∀ i, r ≤ dist (w i) u₀) :
    ∃ (m : ℤ) (G : Chain (Splx 2) 3),
      z = m • bdry (Splx 2) 2 (single (fun i => (stdSimplex.vertex i : Splx 2)) 1) +
        bdry (Splx 2) 2 G ∧
      ∀ w ∈ G.support, ∃ i, ∀ a, w a i ≤ u₀ i - ε := by
  have hfar : ∀ x : Splx 2, ∃ i : Fin 3, r ≤ dist x u₀ → x i ≤ u₀ i - r / 2 := fun x => by
    by_cases h : r ≤ dist x u₀
    · exact (exists_le_of_le_dist hr h).imp fun i hi _ => hi
    · exact ⟨0, fun h' => absurd h' h⟩
  choose ℓ hℓ using hfar
  let vx : Fin 3 → Splx 2 := fun i => stdSimplex.vertex i
  have hvx : ∀ {i j : Fin 3}, j ≠ i → vx j i ≤ u₀ i - ε := fun {i j} hij => by
    have h : vx j i = 0 := by simp [vx, Ne.symm hij]
    linarith [hεu i]
  let q : Splx 2 → Fin 3 := fun x => ℓ x + 1
  have hq : ∀ x, q x ≠ ℓ x := fun x => by
    have key : ∀ i : Fin 3, i + 1 ≠ i := by decide
    exact key _
  have hthird : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j := by decide
  choose third hthird₁ hthird₂ using hthird
  let k : (Fin 2 → Splx 2) → Fin 3 := fun w => third (ℓ (w 0)) (ℓ (w 1))
  -- the pairs are pairs of vertices up to such triples
  let g : Chain (Splx 2) 2 →ₗ[ℤ] Chain (Splx 2) 3 := Finsupp.linearCombination ℤ fun w =>
    single ![vx (q (w 0)), w 0, w 1] 1 - single ![vx (q (w 0)), vx (k w), w 1] 1 -
      single ![vx (k w), vx (q (w 1)), w 1] 1
  let e : Chain (Splx 2) 2 →ₗ[ℤ] Chain (Fin 3) 2 := Finsupp.linearCombination ℤ fun w =>
    single ![q (w 0), k w] 1 + single ![k w, q (w 1)] 1
  let P : Chain (Splx 2) 1 →ₗ[ℤ] Chain (Splx 2) 2 := Finsupp.linearCombination ℤ fun v =>
    single ![vx (q (v 0)), v 0] 1
  have hdecomp : LinearMap.id = bdry (Splx 2) 2 ∘ₗ g + map vx 2 ∘ₗ e + P ∘ₗ bdry (Splx 2) 1 :=
    hom_ext fun w => by
      have hw : w = ![w 0, w 1] := by funext j; fin_cases j <;> rfl
      have hvec : ∀ a b, vx ∘ ![a, b] = ![vx a, vx b] := fun a b => by
        funext j; fin_cases j <;> rfl
      simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, g, e,
        linearCombination_single, one_smul, map_sub, map_add, bdry_triple, map_single, hvec]
      conv_lhs => rw [hw]
      conv_rhs => arg 2; arg 2; rw [hw]
      simp only [bdry_pair, map_sub, P, linearCombination_single, one_smul, Matrix.cons_val_zero]
      abel
  have he : bdry (Fin 3) 1 ∘ₗ e = map q 1 ∘ₗ bdry (Splx 2) 1 := hom_ext fun w => by
    have hw : w = ![w 0, w 1] := by funext j; fin_cases j <;> rfl
    have hvec : ∀ a, q ∘ ![a] = ![q a] := fun a => by funext j; fin_cases j; rfl
    simp only [LinearMap.comp_apply, e, linearCombination_single, one_smul, map_add, bdry_pair]
    conv_rhs => rw [hw, bdry_pair, map_sub, map_single, map_single, hvec, hvec]
    abel
  have hE : bdry (Fin 3) 1 (e z) = 0 := by
    have h := LinearMap.congr_fun he z
    simpa [hz] using h
  obtain ⟨m, G₀, hEG, hG₀⟩ := exists_bdry_vertices hE
  refine ⟨m, g z + map vx 3 G₀, ?_, ?_⟩
  · conv_lhs => rw [← LinearMap.id_apply (R := ℤ) z, hdecomp]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hz, map_zero, add_zero, hEG, map_add,
      map_smul, map_bdry, map_single, Function.comp_id]
    show _ = m • bdry (Splx 2) 2 (single vx 1) + _
    abel
  · refine forall_support_add (forall_support_apply g fun v hv w hw => ?_) fun w hw => ?_
    · have h0 : v 0 (ℓ (v 0)) ≤ u₀ (ℓ (v 0)) - ε := by
        linarith [hℓ _ (hzr v hv 0), (dist_nonneg (x := v 0) (y := v 0)).trans (hzm v hv 0 0)]
      have h1 : v 1 (ℓ (v 0)) ≤ u₀ (ℓ (v 0)) - ε := by
        have hd := (abs_le.1 ((dist_le_iff ((dist_nonneg (x := v 0) (y := v 0)).trans
          (hzm v hv 0 0))).1 (hzm v hv 0 1) (ℓ (v 0)))).1
        linarith [hℓ _ (hzr v hv 0)]
      have h1' : v 1 (ℓ (v 1)) ≤ u₀ (ℓ (v 1)) - ε := by
        linarith [hℓ _ (hzr v hv 1), (dist_nonneg (x := v 0) (y := v 0)).trans (hzm v hv 0 0)]
      have htri : ∀ (i : Fin 3) (a b c : Splx 2), a i ≤ u₀ i - ε → b i ≤ u₀ i - ε →
          c i ≤ u₀ i - ε → ∀ w ∈ (single ![a, b, c] (1 : ℤ)).support,
            ∃ i, ∀ j, w j i ≤ u₀ i - ε := fun i a b c ha hb hc w hw => by
        rw [Finset.mem_singleton.1 (support_single_subset hw)]
        exact ⟨i, fun j => by fin_cases j <;> assumption⟩
      simp only [g, linearCombination_single, one_smul] at hw
      exact forall_support_sub (forall_support_sub (htri _ _ _ _ (hvx (hq _)) h0 h1)
        (htri _ _ _ _ (hvx (hq _)) (hvx (hthird₁ _ _)) h1))
        (htri _ _ _ _ (hvx (hthird₂ _ _)) (hvx (hq _)) h1') w hw
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
      obtain ⟨i, hi⟩ := hG₀ u hu
      exact ⟨i, fun a => hvx (hi a)⟩

/-- **The count of the fine subdivided triangle is `±1`** if the count sees small triples only
near the interior point `u₀`, is not cut by small quadruples, and some small chain with boundary
away from `u₀` counts one. -/
theorem exists_windingCount_sd_iterate {u₀ : Splx 2} (hu₀ : ∀ i, 0 < u₀ i)
    (pick : Splx 2 → Fin 3) (O : Set (Splx 2))
    (h1 : ∀ r > 0, ∃ η > 0, ∀ w : Fin 3 → Splx 2, (∀ i j, dist (w i) (w j) < η) →
      Function.Injective (pick ∘ w) → w 0 ∈ O → ∀ i, w i ∈ Metric.ball u₀ r)
    (h2 : ∃ η > 0, ∀ w : Fin 4 → Splx 2, (∀ i j, dist (w i) (w j) < η) →
      (∃ i : Fin 4, Function.Injective (pick ∘ w ∘ i.succAbove)) →
        (∀ i, w i ∈ O) ∨ ∀ i, w i ∉ O)
    (h3 : ∃ r > 0, ∀ η > 0, ∃ c : Chain (Splx 2) 3,
      (∀ w ∈ c.support, ∀ i j, dist (w i) (w j) < η) ∧
        (∀ w ∈ (bdry (Splx 2) 2 c).support, ∀ i, w i ∉ Metric.ball u₀ r) ∧
        windingCount pick O c = 1) :
    ∃ N₀ : ℕ, ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ ∀ N ≥ N₀, windingCount pick O
      ((sd bary 3)^[N] (single (fun i => (stdSimplex.vertex i : Splx 2)) 1)) = k := by
  obtain ⟨r, hr, h3⟩ := h3
  obtain ⟨η₂, hη₂, h2⟩ := h2
  set ε := min (r / 4) (min (u₀ 0) (min (u₀ 1) (u₀ 2))) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (lt_min (hu₀ 0) (lt_min (hu₀ 1) (hu₀ 2)))
  have hεr : 4 * ε ≤ r := by linarith [min_le_left (r / 4) (min (u₀ 0) (min (u₀ 1) (u₀ 2)))]
  have hεu : ∀ i, ε ≤ u₀ i := fun i => by
    fin_cases i
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨η₁, hη₁, h1⟩ := h1 ε hε
  set δ := min η₁ (min η₂ ε) / 8 with hδdef
  have hδ : 0 < δ := by have := lt_min hη₁ (lt_min hη₂ hε); positivity
  have hδ₁ : 8 * δ ≤ η₁ := by linarith [min_le_left η₁ (min η₂ ε)]
  have hδ₂ : 8 * δ ≤ η₂ := by
    linarith [min_le_right η₁ (min η₂ ε), min_le_left η₂ ε]
  have hδε : 8 * δ ≤ ε := by
    linarith [min_le_right η₁ (min η₂ ε), min_le_right η₂ ε]
  -- small triples beyond the lines are not counted
  have hoff : ∀ G : Chain (Splx 2) 3, ChainMeshLE G (2 * δ) →
      (∀ w ∈ G.support, ∃ i, ∀ a, w a i ≤ u₀ i - ε) → windingCount pick O G = 0 :=
    fun G hG hGi => apply_eq_zero_of_support _ fun w hw => by
      rw [windingCount_single]
      split_ifs with hO
      swap; · rfl
      refine labelSign_eq_zero _ _ _ fun hinj => ?_
      have hinj' : Function.Injective (pick ∘ w) := by
        convert hinj using 1
        funext j; fin_cases j <;> rfl
      have hball := h1 w (fun i j => (hG w hw i j).trans_lt (by linarith)) hinj' hO 0
      obtain ⟨i, hi⟩ := hGi w hw
      have hd := (abs_le.1 ((dist_le_iff hε.le).1 (Metric.mem_ball.1 hball).le i)).1
      have hlt : dist (w 0) u₀ < ε := Metric.mem_ball.1 hball
      rw [Subtype.dist_eq, dist_pi_lt_iff hε] at hlt
      have := (abs_lt.1 (hlt i)).1
      change -ε < w 0 i - u₀ i at this
      linarith [hi 0]
  obtain ⟨c, hcm, hcb, hc1⟩ := h3 δ hδ
  have hcm' : ChainMeshLE c δ := fun w hw i j => (hcm w hw i j).le
  set z := bdry (Splx 2) 2 c
  have hzm : ChainMeshLE z δ := forall_support_apply _ fun v hv w hw => by
    rw [bdry_single] at hw
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (support_finsetSum hw)
    rw [Finset.mem_singleton.1 (support_single_subset (support_smul hi))]
    exact (hcm' v hv).comp _
  have hz : bdry (Splx 2) 1 z = 0 := bdry_bdry c
  obtain ⟨m, G, hzG, hG⟩ := exists_bdry_halfPlanes hr hεu hεr hz
    (fun w hw => (hzm w hw).mono (by linarith))
    (fun w hw i => not_lt.1 fun h => hcb w hw i (Metric.mem_ball.2 h))
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hδ (shrink_lt_one 2)
  have key : ∀ N ≥ N₀, 1 = m * windingCount pick O
      ((sd bary 3)^[N] (single (fun i => (stdSimplex.vertex i : Splx 2)) 1)) := fun N hN => by
    have hmesh : ∀ c : Chain (Splx 2) 3, ChainMeshLE ((sd bary 3)^[N] c) δ := fun c w hw =>
      ((ChainMeshLE.subdiv_iterate zero_le_one
        (fun w _ i j => dist_splx_le_one (w i) (w j)) N) w hw).mono
        (by rw [mul_one]; exact (pow_le_pow_of_le_one (shrink_nonneg 2) (shrink_lt_one 2).le
          hN).trans hN₀.le)
    obtain ⟨H, hH, hHp⟩ := exists_bdry_eq_sub_sd_iterate (ctr := fun k v => bary k v) z hz
      (fun v => MeshLE v (2 * δ) ∧ ∃ i, ∀ a, v a i ≤ u₀ i - ε) (fun w hw => by
        obtain ⟨i, hi⟩ : ∃ i : Fin 3, ∀ a, w a i ≤ u₀ i - ε := by
          obtain ⟨i, hi⟩ := exists_le_of_le_dist hr
            (not_lt.1 fun h => hcb w hw 0 (Metric.mem_ball.2 h) : r ≤ dist (w 0) u₀)
          exact ⟨i, fun a => by
            have := (abs_le.1 ((dist_le_iff hδ.le).1 (hzm w hw 0 a) i)).1
            linarith⟩
        exact ⟨{p | p i ≤ u₀ i - ε ∧ dist p (w 0) ≤ δ}, fun a => ⟨hi a, hzm w hw a 0⟩,
          fun k v hv => bary_mem_halfBall i _ _ hδ.le k v hv, fun v hv =>
            ⟨fun a b => by
              linarith [dist_triangle_right (v a) (v b) (w 0), (hv a).2, (hv b).2],
            i, fun a => (hv a).1⟩⟩) N
    have hGN : ∀ w ∈ ((sd bary 3)^[N] G).support, ∃ i, ∀ a, w a i ≤ u₀ i - ε :=
      forall_support_sd_iterate (fun i => {p : Splx 2 | p i ≤ u₀ i - ε}) (fun i k v hv =>
        (bary_mem_halfBall i _ u₀ zero_le_one k v fun j => ⟨hv j, dist_splx_le_one _ _⟩).1) hG N
    set Δ := (sd bary 3)^[N] (single (fun i => (stdSimplex.vertex i : Splx 2)) 1)
    set GN := (sd bary 3)^[N] G
    have hcyc : bdry (Splx 2) 2 (c - H - GN - m • Δ) = 0 := by
      simp only [map_sub, map_smul, Δ, GN, bdry_sd_iterate]
      rw [hH]
      have hlin : ∀ x : Chain (Splx 2) 2,
          (sd bary 2)^[N] x = ((sd bary 2) ^ N : Module.End ℤ (Chain (Splx 2) 2)) x := fun x =>
        (Module.End.pow_apply _ N x).symm
      conv_lhs => arg 1; arg 1; arg 2; arg 2; rw [hzG]
      simp only [hlin, map_add, map_smul]
      abel
    have hsmall : ChainMeshLE (c - H - GN - m • Δ) (2 * δ) :=
      forall_support_sub (forall_support_sub (forall_support_sub
        (fun w hw => (hcm' w hw).mono (by linarith)) fun w hw => (hHp w hw).1)
          fun w hw => (hmesh G w hw).mono (by linarith))
        fun w hw => ((hmesh _) w (Finsupp.support_smul hw)).mono (by linarith)
    have h0 := windingCount_eq_zero_of_cycle pick O (η := η₂) (δ := 2 * δ) (by linarith)
      (by linarith) h2 hsmall hcyc
    rw [map_sub, map_sub, map_sub, map_smul, hc1, hoff H (fun w hw => (hHp w hw).1)
      (fun w hw => (hHp w hw).2), hoff GN (fun w hw => (hmesh G w hw).mono (by linarith)) hGN,
      sub_zero, sub_zero, smul_eq_mul, sub_eq_zero] at h0
    exact h0
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (key N₀ le_rfl).symm with hm | hm
  · refine ⟨N₀, 1, Or.inl rfl, fun N hN => ?_⟩
    have := key N hN
    rw [hm, one_mul] at this
    exact this.symm
  · refine ⟨N₀, -1, Or.inr rfl, fun N hN => ?_⟩
    have := key N hN
    rw [hm] at this
    linarith

end TupleComplex
