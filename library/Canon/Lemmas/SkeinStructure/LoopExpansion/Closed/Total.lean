/-
The chains of marked struts between the legs of a marked graph.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Struts
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Summing over the numbers of struts

The values with `N` marked struts are added with the weights `1 / (2 ^ N N!)`. Following a leg
through the struts up to the next leg of the graph gives a geometric series in the matrix `A D`,
so the two legs are joined by the entries of a solution of `B = A + A D B`.

## Main definitions

* `SkeinStructure.LoopExpansion.totalValue`: the weighted sum.

## Main results

* `SkeinStructure.LoopExpansion.totalValue_step`: following a leg by one strut.
* `SkeinStructure.LoopExpansion.totalValue_chain`: following a leg through all struts.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.GaussianParts

namespace SkeinStructure.LoopExpansion

variable {k : Type*} [Field k] {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
  [DecidableEq L] {ι : Type*} [Fintype ι] {ℓ : ℕ} {A : Matrix ι ι k}
  {D : Matrix ι ι (PowerSeries k)} {G : Diagram V L} {c : L → ι}
  {f : HalfEdge V L → PowerSeries k}

/-- The value with struts is additive in each mark of the graph. -/
theorem strutValue_update_add (N : ℕ) (h : HalfEdge V L) (s t : PowerSeries k) (d : ℕ) :
    strutValue ℓ A D N G c (Function.update f h (s + t)) d =
      strutValue ℓ A D N G c (Function.update f h s) d +
        strutValue ℓ A D N G c (Function.update f h t) d := by
  classical
  have e : ∀ (ξ : Fin N → ι × ι) r, strutMarks D ξ (Function.update f h r) =
      Function.update (strutMarks D ξ f) (keptHalf (Fin N) h) r := fun ξ r => by
    funext x
    obtain ⟨y, rfl⟩ | ⟨u, b, rfl⟩ := keptHalf_or_end x
    · simp [strutMarks_keptHalf, Function.update_apply, (keptHalf_injective _).eq_iff]
    · rw [Function.update_of_ne]
      · rfl
      · rcases h with v | l <;> simp [keptHalf]
  simp only [strutValue, e, pairValue_update_add, Finset.sum_add_distrib]

/-- A scalar in a mark of the graph multiplies the value with struts. -/
theorem strutValue_update_smul (N : ℕ) (h : HalfEdge V L) (r : k) (s : PowerSeries k) (d : ℕ) :
    strutValue ℓ A D N G c (Function.update f h (r • s)) d =
      r • strutValue ℓ A D N G c (Function.update f h s) d := by
  classical
  have e : ∀ (ξ : Fin N → ι × ι) r, strutMarks D ξ (Function.update f h r) =
      Function.update (strutMarks D ξ f) (keptHalf (Fin N) h) r := fun ξ r => by
    funext x
    obtain ⟨y, rfl⟩ | ⟨u, b, rfl⟩ := keptHalf_or_end x
    · simp [strutMarks_keptHalf, Function.update_apply, (keptHalf_injective _).eq_iff]
    · rw [Function.update_of_ne]
      · rfl
      · rcases h with v | l <;> simp [keptHalf]
  simp only [strutValue, e, pairValue_update_smul, Finset.smul_sum]

/-- Below the number of struts and the orders of the marks there is no value. -/
theorem strutValue_eq_zero_of_dvd (hD0 : ∀ i j, PowerSeries.X ∣ D i j) (N : ℕ)
    {o : HalfEdge V L → ℕ} (ho : ∀ x, PowerSeries.X ^ o x ∣ f x) {d : ℕ}
    (hd : d < ∑ x, o x + N) : strutValue ℓ A D N G c f d = 0 := by
  refine Finset.sum_eq_zero fun ξ _ => pairValue_eq_zero_of_dvd
    (o := Sum.elim (fun v => o (Sum.inl v))
      (Sum.elim (fun l => o (Sum.inr l)) fun x => bif x.2 then 0 else 1)) (fun x => ?_) ?_
  · rcases x with v | l | ⟨u, e⟩
    · exact ho (Sum.inl v)
    · exact ho (Sum.inr l)
    · cases e
      · simpa [strutMarks] using hD0 (ξ u).1 (ξ u).2
      · simp [strutMarks]
  · refine hd.trans_eq ?_
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, add_assoc]

/-- The weight `1 / (2 ^ N N!)` of `N` struts. -/
def strutWeight (k : Type*) [Field k] (N : ℕ) : k :=
  ((2 ^ N * N.factorial : ℕ) : k)⁻¹

variable (ℓ A D)

/-- The values with marked struts, weighted and summed up to the degree of the marks. -/
def totalValue (G : Diagram V L) (c : L → ι) (f : HalfEdge V L → PowerSeries k) (d : ℕ) :
    OpenSpace k :=
  ∑ N ∈ Finset.range (d + 1), strutWeight k N • strutValue ℓ A D N G c f d

variable {ℓ A D}

/-- Below the orders of the marks there is no value. -/
theorem totalValue_eq_zero_of_dvd (hD0 : ∀ i j, PowerSeries.X ∣ D i j) {o : HalfEdge V L → ℕ}
    (ho : ∀ x, PowerSeries.X ^ o x ∣ f x) {d : ℕ} (hd : d < ∑ x, o x) :
    totalValue ℓ A D G c f d = 0 :=
  Finset.sum_eq_zero fun N _ => by
    rw [strutValue_eq_zero_of_dvd hD0 N ho (hd.trans_le (Nat.le_add_right _ _)), smul_zero]

/-- The value is linear in the mark of one half-edge, here a multiple of the series `p`. -/
def markLinear (ℓ : ℕ) (A : Matrix ι ι k) (D : Matrix ι ι (PowerSeries k)) (G : Diagram V L)
    (c : L → ι) (f : HalfEdge V L → PowerSeries k) (h : HalfEdge V L) (p : PowerSeries k)
    (d : ℕ) : PowerSeries k →ₗ[k] OpenSpace k where
  toFun s := totalValue ℓ A D G c (Function.update f h (p * s)) d
  map_add' s t := by
    simp only [totalValue, mul_add, strutValue_update_add, smul_add, Finset.sum_add_distrib]
  map_smul' r s := by
    simp only [totalValue, mul_smul_comm, strutValue_update_smul, Finset.smul_sum, smul_comm r,
      RingHom.id_apply]

/-- A mark of high order kills the value. -/
theorem markLinear_eq_zero_of_dvd (hD0 : ∀ i j, PowerSeries.X ∣ D i j) (h : HalfEdge V L)
    (p : PowerSeries k) {s : PowerSeries k} {m d : ℕ} (hs : PowerSeries.X ^ m ∣ s) (hm : d < m) :
    markLinear ℓ A D G c f h p d s = 0 := by
  classical
  refine totalValue_eq_zero_of_dvd hD0 (o := Pi.single h m) (fun x => ?_) ?_
  · by_cases hx : x = h
    · subst hx
      rw [Pi.single_eq_same, Function.update_self]
      exact dvd_mul_of_dvd_right hs p
    · simp [hx]
  · rw [Finset.sum_pi_single', if_pos (Finset.mem_univ _)]
    exact hm

/-- The mark of one half of an edge may be moved to the other half. -/
theorem totalValue_mergeMark (h : HalfEdge V L) (d : ℕ) :
    totalValue ℓ A D G c (mergeMark G f h) d = totalValue ℓ A D G c f d := by
  classical
  refine Finset.sum_congr rfl fun N _ => congrArg (_ • ·) (Finset.sum_congr rfl fun ξ _ => ?_)
  have e : strutMarks D ξ (mergeMark G f h) =
      mergeMark (addStruts G (Fin N)) (strutMarks D ξ f) (keptHalf (Fin N) h) := by
    obtain ⟨h0, h1, h2⟩ := mergeMark_values h G f
    obtain ⟨k0, k1, k2⟩ := mergeMark_values (keptHalf (Fin N) h) (addStruts G (Fin N))
      (strutMarks D ξ f)
    funext x
    obtain ⟨y, rfl⟩ | ⟨u, b, rfl⟩ := keptHalf_or_end x
    · rw [strutMarks_keptHalf]
      by_cases hy : y = h
      · rw [hy, h0, k0, addStruts_keptHalf, strutMarks_keptHalf, strutMarks_keptHalf]
      by_cases hy' : y = G.pair h
      · rw [hy', h1, ← addStruts_keptHalf, k1]
      rw [h2 y hy hy', k2 _ ((keptHalf_injective _).ne hy)
        (by rw [addStruts_keptHalf]; exact (keptHalf_injective _).ne hy'), strutMarks_keptHalf]
    · rw [k2 _ ?_ ?_]
      · rfl
      · rcases h with v | l <;> simp [keptHalf]
      · rw [addStruts_keptHalf]
        rcases G.pair h with v | l <;> simp [keptHalf]
  rw [e, pairValue, pairValue]
  exact Finset.sum_congr rfl fun p _ => by rw [closedValue_flip]

variable [CharZero k]

/-- **Following a leg by one strut**, with all numbers of struts added. -/
theorem totalValue_step (hA : A.IsSymm) (hD : ∀ i j, PowerSeries.rescale (-1) (D i j) = D j i)
    (hD0 : ∀ i j, PowerSeries.X ∣ D i j) {a : L} {q : V × Fin 3}
    (hq : G.pair (Sum.inr a) = Sum.inl q) (hfa : f (Sum.inr a) = 1) (d : ℕ) :
    totalValue ℓ A D G c f d = ∑ b ∈ Finset.univ.erase a, A (c a) (c b) •
        totalValue ℓ A D (gluePairGraph G a b) (fun l => c l.1) (gluedMarks G f a b) d +
      ∑ i, ∑ j, A (c a) i • totalValue ℓ A D G (Function.update c a j)
        (Function.update f (Sum.inl q) (f (Sum.inl q) * D i j)) d := by
  classical
  have hw : ∀ N : ℕ, strutWeight k (N + 1) * (2 * ((N + 1 : ℕ) : k)) = strutWeight k N :=
    fun N => by
    rw [strutWeight, strutWeight, pow_succ, Nat.factorial_succ]
    push_cast
    field_simp
  have hlast : ∀ i j, strutValue ℓ A D d G (Function.update c a j)
      (Function.update f (Sum.inl q) (f (Sum.inl q) * D i j)) d = 0 := fun i j =>
    strutValue_eq_zero_of_dvd hD0 d (o := Pi.single (Sum.inl q) 1) (fun x => by
      by_cases hx : x = Sum.inl q
      · subst hx
        rw [Pi.single_eq_same, Function.update_self, pow_one]
        exact dvd_mul_of_dvd_right (hD0 i j) _
      · simp [hx]) (by rw [Finset.sum_pi_single', if_pos (Finset.mem_univ _)]; omega)
  have hsucc : ∀ N, strutWeight k (N + 1) • strutValue ℓ A D (N + 1) G c f d =
      ∑ b ∈ Finset.univ.erase a, A (c a) (c b) • strutWeight k (N + 1) •
          strutValue ℓ A D (N + 1) (gluePairGraph G a b) (fun l => c l.1) (gluedMarks G f a b) d +
        ∑ i, ∑ j, A (c a) i • strutWeight k N • strutValue ℓ A D N G (Function.update c a j)
          (Function.update f (Sum.inl q) (f (Sum.inl q) * D i j)) d := fun N => by
    rw [strutValue_succ_step hA hD hq hfa, smul_add, smul_smul, hw, Finset.smul_sum,
      Finset.smul_sum]
    simp only [Finset.smul_sum, smul_comm (strutWeight k (N + 1)) (A (c a) _),
      smul_comm (strutWeight k N) (A (c a) _)]
  rw [totalValue, Finset.sum_range_succ', strutValue_zero_step hA hq hfa,
    Finset.sum_congr rfl fun N _ => hsucc N, Finset.sum_add_distrib, Finset.smul_sum,
    Finset.sum_comm, add_right_comm, ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ => ?_) ?_
  · rw [smul_comm, ← Finset.smul_sum, ← smul_add, totalValue, Finset.sum_range_succ']
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum, totalValue, Finset.sum_range_succ, hlast, smul_zero, add_zero]

omit [Fintype V] [Fintype L] [CharZero k] in
/-- The marks of the glued graph after the mark at the vertex of the glued leg is multiplied. -/
theorem gluedMarks_update {a b : L} {q : V × Fin 3} (hq : G.pair (Sum.inr a) = Sum.inl q)
    (hab : a ≠ b) (s : PowerSeries k) :
    gluedMarks G (Function.update f (Sum.inl q) (f (Sum.inl q) * s)) a b =
      Function.update (gluedMarks G f a b) (Sum.inl q) (gluedMarks G f a b (Sum.inl q) * s) := by
  have hpb : G.pair (Sum.inr b) ≠ Sum.inl q := fun e =>
    hab (Sum.inr_injective (G.pair_injective (hq.trans e.symm)))
  funext h
  by_cases hh : h = Sum.inl q
  · subst hh
    rw [Function.update_self, gluedMarks, gluedMarks, hq,
      show glueIncl (Equiv.swap a b) (Sum.inl q) = Sum.inl q from rfl, if_pos rfl, if_pos rfl,
      Function.update_self, Function.update_of_ne Sum.inr_ne_inl, Function.update_of_ne hpb]
    ring
  · have hincl : glueIncl (Equiv.swap a b) h ≠ Sum.inl q := by
      rcases h with v | l
      · exact fun e => hh (congrArg Sum.inl (Sum.inl_injective e))
      · exact Sum.inr_ne_inl
    rw [Function.update_of_ne hh, gluedMarks, gluedMarks, hq, if_neg hincl, if_neg hincl,
      Function.update_of_ne hincl]

/-- **Following a leg through all struts.** For a solution of `B = A + A D B` the chain from
the leg `a` ends at another leg `b`, and the new edge is multiplied by the entry of `B`. -/
theorem totalValue_chain (hA : A.IsSymm) (hD : ∀ i j, PowerSeries.rescale (-1) (D i j) = D j i)
    (hD0 : ∀ i j, PowerSeries.X ∣ D i j) {B : Matrix ι ι (PowerSeries k)}
    (hB : ∀ i l, B i l = PowerSeries.C (A i l) + ∑ j, ∑ j', A i j • (D j j' * B j' l))
    {a : L} {q : V × Fin 3} (hq : G.pair (Sum.inr a) = Sum.inl q) (hfa : f (Sum.inr a) = 1)
    (d : ℕ) :
    totalValue ℓ A D G c f d = ∑ b ∈ Finset.univ.erase a,
      totalValue ℓ A D (gluePairGraph G a b) (fun l => c l.1)
        (gluedMarks G (Function.update f (Sum.inl q) (f (Sum.inl q) * B (c a) (c b))) a b) d := by
  classical
  let R : ι → PowerSeries k →ₗ[k] OpenSpace k := fun j =>
    markLinear ℓ A D G (Function.update c a j) f (Sum.inl q) (f (Sum.inl q)) d
  let T : (b : L) → PowerSeries k →ₗ[k] OpenSpace k := fun b =>
    markLinear ℓ A D (gluePairGraph G a b) (fun l => c l.1) (gluedMarks G f a b) (Sum.inl q)
      (gluedMarks G f a b (Sum.inl q)) d
  have hT : ∀ b, a ≠ b → ∀ s, T b s = totalValue ℓ A D (gluePairGraph G a b) (fun l => c l.1)
      (gluedMarks G (Function.update f (Sum.inl q) (f (Sum.inl q) * s)) a b) d := fun b hab s => by
    rw [gluedMarks_update hq hab]
    rfl
  let Δ : ι → PowerSeries k → OpenSpace k := fun j s =>
    R j s - ∑ b ∈ Finset.univ.erase a, T b (s * B j (c b))
  have hrec : ∀ i s, R i s = ∑ b ∈ Finset.univ.erase a, A i (c b) • T b s +
      ∑ j, ∑ j', A i j • R j' (s * D j j') := fun i s => by
    have h := totalValue_step (G := G) (c := Function.update c a i)
      (f := Function.update f (Sum.inl q) (f (Sum.inl q) * s)) (ℓ := ℓ) hA hD hD0 hq
      ((Function.update_of_ne Sum.inr_ne_inl _ _).trans hfa) d
    simp only [Function.update_self, Function.update_idem, mul_assoc] at h
    refine h.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun b hb => ?_) rfl)
    have hba : b ≠ a := Finset.ne_of_mem_erase hb
    rw [Function.update_of_ne hba, hT b hba.symm]
    refine congrArg (fun c' => A i (c b) • totalValue ℓ A D _ c' _ d) (funext fun l => ?_)
    exact Function.update_of_ne (fun e => hba (by simpa [e] using l.2)) _ _
  have hΔ : ∀ i s, Δ i s = ∑ j, ∑ j', A i j • Δ j' (s * D j j') := fun i s => by
    have hb : ∀ b, T b (s * B i (c b)) = A i (c b) • T b s +
        ∑ j, ∑ j', A i j • T b (s * D j j' * B j' (c b)) := fun b => by
      simp only [hB i (c b), mul_add, Finset.mul_sum, map_add, map_sum, mul_smul_comm, map_smul,
        ← mul_assoc]
      refine congrArg (· + _) ?_
      rw [mul_comm s, ← PowerSeries.smul_eq_C_mul, map_smul]
    simp only [Δ, hrec i s, hb, Finset.sum_add_distrib, smul_sub, Finset.sum_sub_distrib,
      Finset.smul_sum]
    rw [Finset.sum_comm (s := Finset.univ.erase a)]
    simp only [Finset.sum_comm (s := Finset.univ.erase a)]
    abel
  have hzero : ∀ m i (s : PowerSeries k) p, d + 1 ≤ p + m → PowerSeries.X ^ p ∣ s → Δ i s = 0 := by
    intro m
    induction m with
    | zero =>
      intro i s p hp hs
      simp only [Δ, R, T]
      rw [markLinear_eq_zero_of_dvd hD0 _ _ hs (by omega), Finset.sum_eq_zero, sub_zero]
      exact fun b _ => markLinear_eq_zero_of_dvd hD0 _ _ (hs.mul_right _) (by omega)
    | succ m ih =>
      intro i s p hp hs
      rw [hΔ]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
      rw [ih j' _ (p + 1) (by omega) (pow_succ (PowerSeries.X : PowerSeries k) p ▸
        mul_dvd_mul hs (hD0 j j')), smul_zero]
  have h := sub_eq_zero.1 (hzero (d + 1) (c a) 1 0 (by omega) (one_dvd _))
  simp only [one_mul] at h
  refine Eq.trans ?_ (h.trans (Finset.sum_congr rfl fun b hb =>
    hT b (Finset.ne_of_mem_erase hb).symm _))
  change _ = totalValue ℓ A D G (Function.update c a (c a))
    (Function.update f (Sum.inl q) (f (Sum.inl q) * 1)) d
  rw [mul_one, Function.update_eq_self, Function.update_eq_self]

end SkeinStructure.LoopExpansion

end
