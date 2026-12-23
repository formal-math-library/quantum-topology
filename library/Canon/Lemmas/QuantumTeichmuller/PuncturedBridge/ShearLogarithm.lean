/-
Logarithms of shear parameters that are balanced at every vertex.
-/
import Canon.Lemmas.FareySet.Pleating.CuspPotential
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.Vertices

/-!
# Balanced logarithms of shear parameters

Let the product of the shear parameters of the edges round every vertex of a punctured surface be
`1`, each edge taken as often as it has ends at the vertex, and let the product of all parameters
be `1`.  Then the parameters have logarithms whose sums round the vertices vanish: the sums of any
logarithms are `2 π i` times integers with an even total, and the integral weights of the edges
have all families of integers with an even total as their sums at the vertices.  The multiples of
balanced logarithms give a curve of parameters with potentials.

## Main results

* `Equiv.Perm.exists_apply_eq_add`: a function is a difference along a permutation when its sums
  over the cycles vanish.
* `FareySet.IdealTriangulation.IsPatternUnder.exists_sum_ends_eq`: the sums at the vertices.
* `FareySet.IdealTriangulation.IsPatternUnder.exists_balanced_log`: balanced logarithms.
* `FareySet.IdealTriangulation.IsPatternUnder.exists_isCuspPotential_exp`: their potentials.
-/

open Function

/-- A function whose sums over the cycles of a permutation vanish is a difference along it. -/
theorem Equiv.Perm.exists_apply_eq_add {α : Type*} [Finite α] (σ : Equiv.Perm α) (f : α → ℂ)
    (h : ∀ c, ∑ i ∈ Finset.range (minimalPeriod σ c), f (σ^[i] c) = 0) :
    ∃ φ : α → ℂ, ∀ c, φ (σ c) = φ c + f c := by
  refine ⟨fun c => (∑ j ∈ Finset.range (minimalPeriod σ c), j * f (σ^[j] c)) / minimalPeriod σ c,
    fun c => ?_⟩
  have hmem : c ∈ periodicPts σ := σ.injective.mem_periodicPts c
  have hpos : (minimalPeriod σ c : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (minimalPeriod_pos_of_mem_periodicPts hmem).ne'
  have h1 := h (σ c)
  simp only [minimalPeriod_apply hmem] at h1 ⊢
  have h2 := Finset.sum_range_succ (fun j : ℕ => (j : ℂ) * f (σ^[j] c)) (minimalPeriod σ c)
  rw [Finset.sum_range_succ'] at h2
  simp only [iterate_minimalPeriod, iterate_succ_apply, Nat.cast_add, Nat.cast_one, add_mul,
    one_mul, Finset.sum_add_distrib, h1, Nat.cast_zero, zero_mul, add_zero] at h2
  rw [h2, add_div, mul_div_cancel_left₀ _ hpos]

namespace FareySet

namespace IdealTriangulation

open Surface (CornerGlued)
open Surface.IdealRealization
open Developing (IsBase rank rank_lt parent_spec nonempty_baseFace)

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι]

/-- **Integral weights with given sums at the vertices.**  Let the cusps be sorted into vertices
and let `K w e` be the number of ends of the edge `e` at the vertex `w`.  Every family of integers
with an even total is the family of sums at the vertices of an integral weight on the edges. -/
theorem exists_sum_ends_eq (T : IdealTriangulation G p cusp ι) {V : Type*} [Fintype V]
    [DecidableEq V] {vtx : C → V} (hsur : Surjective vtx) {K : V → ι → ℤ}
    (hK : ∀ (w : V) (a b : C) (e : ι), T.label s(a, b) = some e →
      K w e = (if vtx a = w then 1 else 0) + (if vtx b = w then 1 else 0))
    {m : V → ℤ} (hm : Even (∑ w, m w)) : ∃ k : ι → ℤ, ∀ w, ∑ e, K w e * k e = m w := by
  classical
  let R := LinearMap.range (Matrix.mulVecLin (Matrix.of K))
  let δ : C → V → ℤ := fun a => Pi.single (vtx a) 1
  have hedge : ∀ {a b : C}, T.IsEdge s(a, b) → δ a + δ b ∈ R := fun {a b} h => by
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h
    refine ⟨Pi.single e 1, funext fun w => ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.of_apply,
      hK w a b e he, Pi.add_apply, δ, Pi.single_apply, eq_comm (a := w)]
  have hcorner : ∀ {a b c : C}, IsCorner T.label a b c → (2 : ℤ) • δ a ∈ R := fun {a b c} h => by
    have h1 := hedge h.2.1
    have h2 := hedge h.2.2.1
    have h3 := hedge h.2.2.2
    have := R.add_mem (R.sub_mem h1 h2) h3
    convert this using 1
    rw [two_smul]
    abel
  have htwo : ∀ a : C, (2 : ℤ) • δ a ∈ R := fun a => by
    obtain ⟨a, b, c, h, rfl | rfl | rfl⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
      T.exists_crosses T.exists_three a
    exacts [hcorner h, hcorner h.rotate, hcorner h.rotate.rotate]
  have hsub : ∀ {a b : C}, T.IsEdge s(a, b) → δ a - δ b ∈ R := fun {a b} h => by
    have := R.sub_mem (hedge h) (htwo b)
    convert this using 1
    rw [two_smul]
    abel
  obtain ⟨B⟩ := nonempty_baseFace T
  have hconn : ∀ c : C, δ c - δ B.1.1 ∈ R := fun c => by
    induction hn : rank B c using Nat.strong_induction_on generalizing c with
    | _ n ih =>
      by_cases hc : IsBase B c
      · rcases hc with rfl | rfl | rfl
        · rw [sub_self]
          exact R.zero_mem
        · exact hsub (T.isEdge_comm.1 B.2.2.1)
        · exact hsub B.2.2.2.2
      · have hs := parent_spec B hc
        have hr := (rank_lt B hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2).1
        have := R.add_mem (hsub (T.isEdge_comm.1 hs.2.1)) (ih _ (hn ▸ hr) _ rfl)
        rwa [sub_add_sub_cancel] at this
  choose c hc using hsur
  obtain ⟨N, hN⟩ := hm
  have hmem : m ∈ R := by
    have e : m = ∑ w, m w • (δ (c w) - δ B.1.1) + N • (2 : ℤ) • δ B.1.1 := by
      rw [smul_smul, mul_two, ← hN, Finset.sum_smul, ← Finset.sum_add_distrib]
      simp only [← smul_add, sub_add_cancel, δ, hc]
      exact (pi_eq_sum_univ' m).trans (Finset.sum_congr rfl fun w _ => by
        ext v
        simp [Pi.single_apply, eq_comm])
    rw [e]
    exact R.add_mem (R.sum_mem fun w _ => R.smul_mem _ (hconn _)) (R.smul_mem _ (htwo _))
  obtain ⟨k, hk⟩ := hmem
  exact ⟨k, fun w => congrFun hk w⟩

/-- **Balanced logarithms.**  When the product of the parameters, and their product round each
vertex, is `1`, the parameters have logarithms whose sums at the vertices vanish. -/
theorem exists_balanced_log (T : IdealTriangulation G p cusp ι) {V : Type*} [Fintype V]
    [DecidableEq V] {vtx : C → V} (hsur : Surjective vtx) {K : V → ι → ℤ}
    (hK : ∀ (w : V) (a b : C) (e : ι), T.label s(a, b) = some e →
      K w e = (if vtx a = w then 1 else 0) + (if vtx b = w then 1 else 0))
    {x : ι → ℂ} (hx : ∀ e, x e ≠ 0) (hprod : ∏ e, x e = 1)
    (hvert : ∀ w, ∏ e, x e ^ K w e = 1) :
    ∃ u : ι → ℂ, (∀ e, Complex.exp (u e) = x e) ∧ ∀ w, ∑ e, K w e * u e = 0 := by
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∑ e, Complex.log (x e) = N * (2 * Real.pi * Complex.I) := by
    rw [← Complex.exp_eq_one_iff, Complex.exp_sum]
    simpa only [Complex.exp_log (hx _)] using hprod
  have hvert' : ∀ w, ∃ m : ℤ, ∑ e, K w e * Complex.log (x e) = m * (2 * Real.pi * Complex.I) :=
    fun w => by
      rw [← Complex.exp_eq_one_iff, Complex.exp_sum]
      simpa only [Complex.exp_int_mul, Complex.exp_log (hx _)] using hvert w
  choose m hm using hvert'
  have hK2 : ∀ e, ∑ w, K w e = 2 := fun e => by
    obtain ⟨s, hs⟩ := T.exists_label_eq e
    induction s using Sym2.ind with
    | _ a b =>
      simp only [hK _ a b e hs, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rfl
  have hsum : ∑ w, m w = N + N := by
    have e1 : ∑ w, ∑ e, K w e * Complex.log (x e) = 2 * ∑ e, Complex.log (x e) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_mul, ← Int.cast_sum, hK2, Int.cast_ofNat]
    simp only [hm, hN] at e1
    rw [← Finset.sum_mul, ← Int.cast_sum] at e1
    have : ((∑ w, m w : ℤ) : ℂ) = ((N + N : ℤ) : ℂ) := by
      refine mul_right_cancel₀ h2 ?_
      push_cast at e1 ⊢
      linear_combination e1
    exact_mod_cast this
  obtain ⟨k, hk⟩ := T.exists_sum_ends_eq hsur hK ⟨N, hsum⟩
  refine ⟨fun e => Complex.log (x e) - k e * (2 * Real.pi * Complex.I), fun e => ?_, fun w => ?_⟩
  · rw [Complex.exp_sub, Complex.exp_log (hx e), Complex.exp_int_mul_two_pi_mul_I, div_one]
  · have e2 : ∑ e, (K w e : ℂ) * (k e * (2 * Real.pi * Complex.I)) =
        m w * (2 * Real.pi * Complex.I) := by
      rw [← hk w, Int.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => by
        push_cast
        ring
    simp only [mul_sub, Finset.sum_sub_distrib, hm, e2, sub_self]

variable {n : ℕ} {T : IdealTriangulation G p cusp ι} {T₀ : Surface.IdealTriangulation S (Fin n) ι}
  {π : C × C × C → Fin n × Fin 3} {vtx : C → Quot (CornerGlued T₀.side)}

open scoped Classical in
/-- **The potentials of balanced logarithms.** -/
theorem IsPatternUnder.exists_isCuspPotential_exp (h : T.IsPatternUnder T₀ π)
    (hvtx : ∀ v x y, IsCorner T.label v x y → vtx v = Quot.mk _ (π (v, x, y)))
    {K : Quot (CornerGlued T₀.side) → ι → ℤ}
    (hK : ∀ (w) (a b : C) (e : ι), T.label s(a, b) = some e →
      K w e = (if vtx a = w then 1 else 0) + (if vtx b = w then 1 else 0))
    {u : ι → ℂ} (hu : ∀ w, ∑ e, K w e * u e = 0) :
    ∃ φ : C → C → C → ℂ, ∀ t : ℂ, Developing.IsCuspPotential T (fun e => Complex.exp (t * u e))
      fun v a b => Complex.exp (t * φ v a b) := by
  have := T.isFareyAction
  set σ := cornerPerm T₀.side_le_two h.not_isBoundarySide
  have hKs : ∀ (w) (f : Fin n) (j : Fin 3), K w (T₀.side f j) =
      (if Quot.mk (CornerGlued T₀.side) (f, j) = w then 1 else 0) +
        (if Quot.mk (CornerGlued T₀.side) (f, j + 1) = w then 1 else 0) := by
    intro w f j
    obtain ⟨v, a, b, hc, hq⟩ := h.surjective (f, j)
    have hl := h.label_eq v a b hc
    rw [hq] at hl
    rw [hK w v a _ hl, hvtx v a b hc, hvtx a b v hc.rotate, h.map_rotate v a b hc, hq]
  have hcycle : ∀ c, ∑ i ∈ Finset.range (minimalPeriod σ c), u (T₀.side (σ^[i] c).1 (σ^[i] c).2) =
      0 := fun c => by
    have h1 := Surface.prod_range_cornerPerm_eq T₀.side_le_two h.not_isBoundarySide c
      fun q => Multiplicative.ofAdd (u (T₀.side q.1 q.2))
    have h2 := Surface.sum_corners_eq_sum_ends T₀.side_le_two h.not_isBoundarySide
      T₀.side_surjective (hKs (Quot.mk _ c)) u
    rw [← ofAdd_sum, ← ofAdd_sum, Multiplicative.ofAdd.apply_eq_iff_eq] at h1
    rw [h1, h2]
    simpa only [zsmul_eq_mul] using hu (Quot.mk _ c)
  obtain ⟨φ, hφ⟩ := σ.exists_apply_eq_add (fun c => u (T₀.side (σ c).1 (σ c).2)) fun c => by
    have := hcycle (σ c)
    rw [minimalPeriod_apply (σ.injective.mem_periodicPts c)] at this
    simpa only [← iterate_succ_apply, iterate_succ_apply'] using this
  refine ⟨fun v a b => φ (π (v, a, b)), fun t => ⟨fun v a b _ => Complex.exp_ne_zero _,
    fun g v a b hc => ?_, fun v a b c i hc hc' hi => ?_⟩⟩
  · beta_reduce
    rw [(h.map_eq_iff _ _ _ _ _ _ hc (isCorner_smul T.label_smul g hc)).2 ⟨g, rfl⟩]
  · have hl := h.label_eq v b c hc'
    rw [hi, Option.some_inj] at hl
    beta_reduce
    rw [← Complex.exp_add, ← h.map_next hc hc', hφ, h.map_next hc hc', ← hl, mul_add, add_comm]

end IdealTriangulation

end FareySet
