import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.LaurentSeries

/-!
# The commutator of a function and a projection of Laurent series

Let `Λ` be a complement of a coordinate subspace of the vectors of Laurent series, and let a Laurent
series `f` keep `Λ`.  The commutator of `f` and the projection to `Λ` has finite rank, and its
kernel, restricted to the diagonal, is the derivative of `f`.  With enough covectors `Λ'` that are
orthogonal to `Λ` for the residue pairing, this writes the derivative of `f` times the identity as a
finite sum of products of vectors of `Λ` and covectors of `Λ'`.

See more: Tate, *Residues of differentials on curves*.

## Main results

* `SatakeTheory.CoarseFunctor.finsum_coeff_commutator`: the commutator on the diagonal.
* `SatakeTheory.CoarseFunctor.exists_sum_vecMulVec_eq_derivative`: the resolution of the derivative.
-/

open Matrix LaurentSeries Function

namespace SatakeTheory.CoarseFunctor

variable {R : Type*} [CommRing R]

theorem hasFiniteSupport_coeff_mul (x y : R⸨X⸩) (c : ℤ) :
    HasFiniteSupport fun b : ℤ => x.coeff (c + 1 + b) * y.coeff (-b - 1) := by
  refine (Set.finite_Icc (x.order - c - 1) (-y.order - 1)).subset fun b hb => ?_
  rw [mem_support] at hb
  constructor
  · by_contra h
    exact hb (by rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_mul])
  · by_contra h
    exact hb (by rw [HahnSeries.coeff_eq_zero_of_lt_order (x := y) (by omega), mul_zero])

/-- The coefficients of a product of Laurent series as sums over all integers. -/
theorem coeff_mul_eq_finsum (x y : R⸨X⸩) (c : ℤ) :
    (x * y).coeff c = ∑ᶠ b : ℤ, x.coeff (c + 1 + b) * y.coeff (-b - 1) := by
  classical
  rw [HahnSeries.coeff_mul, finsum_eq_sum_of_support_subset (s := (Finset.antidiagonal
    x.isPWO_support y.isPWO_support c).image fun ij => ij.1 - c - 1)]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun ij hij => ?_
      have := (Finset.mem_antidiagonal.1 hij).2.2
      congr 2 <;> omega
    · intro a ha b hb hab
      have ha' := (Finset.mem_antidiagonal.1 ha).2.2
      have hb' := (Finset.mem_antidiagonal.1 hb).2.2
      exact Prod.ext (by simp at hab; omega) (by simp at hab; omega)
  · intro b hb
    rw [mem_support] at hb
    rw [Finset.coe_image]
    refine ⟨(c + 1 + b, -b - 1), ?_, by simp; ring⟩
    rw [Finset.mem_coe, Finset.mem_antidiagonal]
    exact ⟨fun h => hb (by rw [h, zero_mul]), fun h => hb (by rw [h, mul_zero]), by ring⟩

theorem coeff_mul_eq_zero_of_lt {x y : R⸨X⸩} {A B c : ℤ} (hx : ∀ m < A, x.coeff m = 0)
    (hy : ∀ m < B, y.coeff m = 0) (hc : c < A + B) : (x * y).coeff c = 0 := by
  rw [coeff_mul_eq_finsum, finsum_eq_zero_of_forall_eq_zero]
  intro b
  by_cases hb : c + 1 + b < A
  · rw [hx _ hb, zero_mul]
  · rw [hy _ (by omega), mul_zero]

theorem hasFiniteSupport_shift_sub {q : ℤ → R} {Q : R} {A B : ℤ} (hB : ∀ b, B ≤ b → q b = 0)
    (hA : ∀ b < A, q b = Q) (p : ℤ) : HasFiniteSupport fun b => q (b + p) - q b := by
  refine (Set.finite_Icc (A - |p|) (B + |p|)).subset fun b hb => ?_
  rw [mem_support] at hb
  have h1 := neg_abs_le p
  have h2 := le_abs_self p
  constructor
  · by_contra h
    exact hb (by rw [hA _ (by omega), hA _ (by omega), sub_self])
  · by_contra h
    exact hb (by rw [hB _ (by omega), hB _ (by omega), sub_self])

/-- A telescoping sum over all integers. -/
theorem finsum_shift_sub {q : ℤ → R} {Q : R} {A B : ℤ} (hB : ∀ b, B ≤ b → q b = 0)
    (hA : ∀ b < A, q b = Q) (p : ℤ) : ∑ᶠ b, (q (b + p) - q b) = -(p : R) * Q := by
  have h1 : ∑ᶠ b, (q (b + 1) - q b) = -Q := by
    let s := min A B - 1
    let N := (B - s).toNat
    have hs : s + (N : ℤ) = B := by omega
    have hinj : Injective fun k : ℕ => s + (k : ℤ) := fun a b h => by simpa using h
    rw [finsum_eq_sum_of_support_subset (s := (Finset.range N).image fun k : ℕ => s + (k : ℤ))]
    · rw [Finset.sum_image hinj.injOn]
      have := Finset.sum_range_sub (fun k : ℕ => q (s + k)) N
      simp only [Nat.cast_succ, ← add_assoc, hs] at this
      rw [this, hB B le_rfl, Nat.cast_zero, add_zero, hA s (by omega), zero_sub]
    · intro b hb
      rw [mem_support] at hb
      have h1 : s ≤ b := by
        by_contra h
        exact hb (by rw [hA _ (by omega), hA _ (by omega), sub_self])
      have h2 : b < B := by
        by_contra h
        exact hb (by rw [hB _ (by omega), hB _ (by omega), sub_self])
      rw [Finset.coe_image]
      exact ⟨(b - s).toNat, by simp; omega, by simp; omega⟩
  have step (p : ℤ) : ∑ᶠ b, (q (b + (p + 1)) - q b) = ∑ᶠ b, (q (b + p) - q b) - Q := by
    have h2 : ∑ᶠ b, (q (b + p + 1) - q (b + p)) = -Q := by
      rw [← h1]
      exact finsum_comp_equiv (Equiv.addRight p) (f := fun b => q (b + 1) - q b)
    rw [sub_eq_add_neg, ← h2, ← finsum_add_distrib (hasFiniteSupport_shift_sub hB hA p)]
    · exact finsum_congr fun b => by rw [← add_assoc]; ring
    · exact (hasFiniteSupport_shift_sub hB hA 1).comp_of_injective
        (Equiv.addRight p).injective
  induction p using Int.induction_on with
  | zero => simp
  | succ p ih => rw [step, ih]; push_cast; ring
  | pred p ih =>
    have := step (-p - 1)
    rw [sub_add_cancel, ih] at this
    rw [eq_sub_iff_add_eq] at this
    rw [← this]; push_cast; ring

section Projection

variable {n : Type*} [DecidableEq n] {J : n → Set ℤ} {M : ℤ}
  {π : (n → R⸨X⸩) →ₗ[R] (n → R⸨X⸩)}

/-- **The commutator on the diagonal.** `π` is a projection along the coordinate subspace of the
series with exponents in `J`. -/
theorem finsum_coeff_commutator (hJ : ∀ i m, M ≤ m → m ∈ J i) (hJ' : ∀ i, ∀ m ∈ J i, -M ≤ m)
    (hπ : ∀ w i, ∀ m ∉ J i, (π w i).coeff m = (w i).coeff m)
    (hπ₀ : ∀ w : n → R⸨X⸩, (∀ i, ∀ m ∉ J i, (w i).coeff m = 0) → π w = 0)
    (f : R⸨X⸩) (c : ℤ) (a j : n) :
    ∑ᶠ b : ℤ, ((π (f • Pi.single j (HahnSeries.single b 1)) -
      f • π (Pi.single j (HahnSeries.single b 1))) a).coeff (c + 1 + b) =
      -((c + 1 : ℤ) : R) * f.coeff (c + 1) * if a = j then 1 else 0 := by
  have hM : 0 ≤ M := by have := hJ' a M (hJ a M le_rfl); omega
  let E : ℤ → n → R⸨X⸩ := fun b => Pi.single j (HahnSeries.single b 1)
  have hE (b : ℤ) (i : n) (m : ℤ) : (E b i).coeff m = if i = j ∧ m = b then 1 else 0 := by
    by_cases h : i = j
    · subst h; simp [E, HahnSeries.coeff_single]
    · simp [E, h]
  let u : R⸨X⸩ → ℤ → R := fun f b => ((π (f • E b) - f • π (E b)) a).coeff (c + 1 + b)
  change ∑ᶠ b, u f b = _
  let q : ℤ → ℤ → R := fun p b => (π (E b) a).coeff (c + 1 - p + b)
  have hπE (b : ℤ) (hb : M ≤ b) : π (E b) = 0 := by
    refine hπ₀ _ fun i m hm => ?_
    rw [hE, if_neg]
    rintro ⟨-, rfl⟩
    exact hm (hJ _ _ hb)
  have hπE' (b m : ℤ) (hm : m < -M) :
      (π (E b) a).coeff m = if a = j ∧ m = b then 1 else 0 := by
    rw [hπ _ _ _ fun h => by have := hJ' _ _ h; omega, hE]
  have hq (p b : ℤ) (hb : M ≤ b) : q p b = 0 := by simp [q, hπE b hb]
  have hq' (p b : ℤ) (hb : b < -M - c - 1 + p) :
      q p b = if a = j ∧ p = c + 1 then 1 else 0 := by
    simp only [q]
    rw [hπE' _ _ (by omega)]
    exact if_congr (and_congr_right fun _ => by omega) rfl rfl
  have hadd (f g : R⸨X⸩) (b : ℤ) : u (f + g) b = u f b + u g b := by
    simp only [u, add_smul, map_add, Pi.sub_apply, Pi.add_apply, HahnSeries.coeff_sub,
      HahnSeries.coeff_add]
    ring
  have hsingle (p : ℤ) (r : R) (b : ℤ) :
      u (HahnSeries.single p r) b = r * (q p (b + p) - q p b) := by
    have h1 : (HahnSeries.single p r : R⸨X⸩) • E b = r • E (b + p) := by
      funext i
      ext m
      rw [Pi.smul_apply, Pi.smul_apply, HahnSeries.coeff_smul, smul_eq_mul,
        HahnSeries.coeff_single_mul, hE, hE, smul_eq_mul]
      exact congrArg _ (if_congr (and_congr_right fun _ => by omega) rfl rfl)
    have h2 : q p (b + p) = (π (E (b + p)) a).coeff (c + 1 + b) := by
      simp only [q]
      congr 1
      ring
    have h3 : q p b = (π (E b) a).coeff (c + 1 + b - p) := by
      simp only [q]
      congr 1
      ring
    simp only [u]
    rw [h1, map_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, HahnSeries.coeff_sub,
      HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul, HahnSeries.coeff_single_mul, mul_sub, h2, h3]
  have hzero (f : R⸨X⸩) (P : ℤ) (hP : c + 2 + 2 * M ≤ P) (hf : ∀ m < P, f.coeff m = 0) (b : ℤ) :
      u f b = 0 := by
    have hfE (i : n) (m : ℤ) : ((f • E b) i).coeff m = if i = j then f.coeff (m - b) else 0 := by
      by_cases h : i = j
      · subst h
        simp [E, HahnSeries.coeff_mul_single]
      · simp [E, h]
    have h1 : (π (f • E b) a).coeff (c + 1 + b) = 0 := by
      by_cases hb : M ≤ P + b
      · rw [hπ₀, Pi.zero_apply, HahnSeries.coeff_zero]
        intro i m hm
        rw [hfE]
        split_ifs
        · refine hf _ ?_
          by_contra h
          exact hm (hJ _ _ (by omega))
        · rfl
      · rw [hπ _ _ _ fun h => by have := hJ' _ _ h; omega, hfE]
        split_ifs
        · exact hf _ (by omega)
        · rfl
    have h2 : ((f • π (E b)) a).coeff (c + 1 + b) = 0 := by
      by_cases hb : M ≤ b
      · rw [hπE b hb, smul_zero, Pi.zero_apply, HahnSeries.coeff_zero]
      · refine coeff_mul_eq_zero_of_lt (B := min b (-M)) hf (fun m hm => ?_) (by omega)
        rw [hπE' _ _ (by omega), if_neg (by omega)]
    simp only [u]
    rw [Pi.sub_apply, HahnSeries.coeff_sub, h1, h2, sub_zero]
  let P := max f.order (c + 2 + 2 * M)
  let g : R⸨X⸩ := ∑ p ∈ Finset.Ico f.order P, HahnSeries.single p (f.coeff p)
  have hfg (b : ℤ) : u f b = ∑ p ∈ Finset.Ico f.order P, f.coeff p * (q p (b + p) - q p b) := by
    have h1 : u f b = u (f - g) b + u g b := by rw [← hadd, sub_add_cancel]
    rw [h1, hzero (f - g) P (le_max_right _ _), zero_add]
    · refine (map_sum (AddMonoidHom.mk' (fun f => u f b) fun f g => hadd f g b) _ _).trans ?_
      exact Finset.sum_congr rfl fun p _ => hsingle p _ b
    · intro m hm
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum, sub_eq_zero]
      by_cases h : m ∈ Finset.Ico f.order P
      · rw [Finset.sum_eq_single_of_mem m h fun b _ hb => HahnSeries.coeff_single_of_ne hb.symm,
          HahnSeries.coeff_single_same]
      · rw [Finset.sum_eq_zero fun b hb => HahnSeries.coeff_single_of_ne (a := b) (b := m)
          (by rintro rfl; exact h hb)]
        exact HahnSeries.coeff_eq_zero_of_lt_order (by simp at h; omega)
  have hsum (p : ℤ) : ∑ᶠ b, f.coeff p * (q p (b + p) - q p b) =
      f.coeff p * (-(p : R) * if a = j ∧ p = c + 1 then 1 else 0) := by
    rw [← mul_finsum' _ _ (hasFiniteSupport_shift_sub (hq p) (hq' p) p),
      finsum_shift_sub (hq p) (hq' p) p]
  rw [finsum_congr hfg, finsum_sum_comm _ _ fun p _ =>
    (hasFiniteSupport_shift_sub (hq p) (hq' p) p).subset fun b hb h =>
      hb (mul_eq_zero_of_right _ h), Finset.sum_congr rfl fun p _ => hsum p]
  by_cases h : c + 1 ∈ Finset.Ico f.order P
  · rw [Finset.sum_eq_single_of_mem (c + 1) h fun p _ hp => by rw [if_neg fun h => hp h.2]; simp]
    simp only [and_true]
    ring
  · rw [Finset.sum_eq_zero fun p hp => by
      rw [if_neg (by rintro ⟨-, rfl⟩; exact h hp), mul_zero, mul_zero],
      HahnSeries.coeff_eq_zero_of_lt_order (by simp at h; omega), mul_zero, zero_mul]

end Projection

/-- **Resolution of the derivative.** `Λ` represents all classes modulo the coordinate subspace of
the series with exponents in `J`, and `Λ'` all classes modulo its orthogonal, and the two are
orthogonal for the residue pairing. If `f` keeps `Λ`, the derivative of `f` times the identity is a
finite sum of products of vectors of `Λ` and covectors of `Λ'`. -/
theorem exists_sum_vecMulVec_eq_derivative {n : Type*} [Fintype n] [DecidableEq n]
    {J : n → Set ℤ} {M : ℤ}
    (hJ : ∀ i m, M ≤ m → m ∈ J i) (hJ' : ∀ i, ∀ m ∈ J i, -M ≤ m)
    {Λ Λ' : Submodule R (n → R⸨X⸩)}
    (hΛ : ∀ w : n → R⸨X⸩, ∃ v ∈ Λ, ∀ i, ∀ m ∉ J i, (v i).coeff m = (w i).coeff m)
    (hΛ' : ∀ w : n → R⸨X⸩, ∃ ψ ∈ Λ', ∀ i, ∀ m ∈ J i,
      (ψ i).coeff (-m - 1) = (w i).coeff (-m - 1))
    (hres : ∀ v ∈ Λ, ∀ ψ ∈ Λ', (v ⬝ᵥ ψ).coeff (-1) = 0)
    {f : R⸨X⸩} (hf : ∀ v ∈ Λ, f • v ∈ Λ) :
    ∃ (m : ℕ) (v ψ : Fin m → n → R⸨X⸩), (∀ a, v a ∈ Λ) ∧ (∀ a, ψ a ∈ Λ') ∧
      ∑ a, vecMulVec (v a) (ψ a) = derivative R f • (1 : Matrix n n R⸨X⸩) := by
  classical
  let L : Submodule R (n → R⸨X⸩) :=
    { carrier := {w | ∀ i, ∀ m ∉ J i, (w i).coeff m = 0}
      add_mem' := fun {v w} hv hw i m hm => by
        rw [Pi.add_apply, HahnSeries.coeff_add, hv i m hm, hw i m hm, add_zero]
      zero_mem' := fun i m _ => by simp
      smul_mem' := fun r w hw i m hm => by
        rw [Pi.smul_apply, HahnSeries.coeff_smul, hw i m hm, smul_zero] }
  have hpair (w ψ : n → R⸨X⸩) : (w ⬝ᵥ ψ).coeff (-1) =
      ∑ i, ∑ᶠ b : ℤ, (w i).coeff b * (ψ i).coeff (-b - 1) := by
    rw [dotProduct, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_mul_eq_finsum]
    simp only [neg_add_cancel, zero_add]
  -- the covectors
  have hcov (i : n) (m : ℤ) : ∃ ψ ∈ Λ', ∀ w ∈ L, (w ⬝ᵥ ψ).coeff (-1) = (w i).coeff m := by
    by_cases hm : m ∈ J i
    · obtain ⟨ψ, hψ, h⟩ := hΛ' (Pi.single i (HahnSeries.single (-m - 1) 1))
      refine ⟨ψ, hψ, fun w hw => ?_⟩
      have h0 (j : n) (b : ℤ) : (w j).coeff b * (ψ j).coeff (-b - 1) =
          if j = i ∧ b = m then (w i).coeff m else 0 := by
        by_cases hb : b ∈ J j
        · rw [h j b hb]
          by_cases hj : j = i
          · subst hj
            by_cases hbm : b = m
            · subst hbm; simp
            · rw [Pi.single_eq_same, HahnSeries.coeff_single_of_ne (by omega), mul_zero,
                if_neg fun h => hbm h.2]
          · rw [Pi.single_eq_of_ne hj, HahnSeries.coeff_zero, mul_zero, if_neg fun h => hj h.1]
        · rw [hw j b hb, zero_mul, if_neg]
          rintro ⟨rfl, rfl⟩
          exact hb hm
      rw [hpair, Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hj => by
        simp [h0, hj], finsum_eq_single _ m fun b hb => by simp [h0, hb], h0, if_pos ⟨rfl, rfl⟩]
    · exact ⟨0, zero_mem _, fun w hw => by rw [hw i m hm]; simp⟩
  choose ψ hψ hψL using hcov
  have hcompl : IsCompl Λ L := by
    refine ⟨Submodule.disjoint_def.2 fun v hv hvL => ?_, codisjoint_iff.2 ?_⟩
    · ext i m
      rw [← hψL i m v hvL, hres v hv _ (hψ i m)]
      simp
    · refine eq_top_iff.2 fun w _ => ?_
      obtain ⟨v, hv, h⟩ := hΛ w
      refine Submodule.mem_sup.2 ⟨v, hv, w - v, fun i m hm => ?_, add_sub_cancel _ _⟩
      rw [Pi.sub_apply, HahnSeries.coeff_sub, h i m hm, sub_self]
  let π := Λ.projection L hcompl
  have hπΛ (w : n → R⸨X⸩) : π w ∈ Λ := Submodule.projection_apply_mem hcompl w
  have hπL (w : n → R⸨X⸩) : w - π w ∈ L := Submodule.sub_projection_mem hcompl w
  have hπ (w i) (m : ℤ) (hm : m ∉ J i) : (π w i).coeff m = (w i).coeff m := by
    have := hπL w i m hm
    rw [Pi.sub_apply, HahnSeries.coeff_sub, sub_eq_zero] at this
    exact this.symm
  have hπ₀ (w : n → R⸨X⸩) (hw : w ∈ L) : π w = 0 :=
    Submodule.projection_apply_of_mem_right hcompl hw
  have hπ₁ (w : n → R⸨X⸩) (hw : w ∈ Λ) : π w = w :=
    Submodule.projection_apply_of_mem_left hcompl hw
  let E : n → ℤ → n → R⸨X⸩ := fun i m => Pi.single i (HahnSeries.single m 1)
  have hE (i j : n) (l m : ℤ) : (E i l j).coeff m = if j = i ∧ m = l then 1 else 0 := by
    by_cases h : j = i
    · subst h; simp [E, HahnSeries.coeff_single]
    · simp [E, h]
  have hfr (r : R) (w : n → R⸨X⸩) : f • r • w = r • f • w := by
    funext i
    simp only [Pi.smul_apply, ← HahnSeries.C_mul_eq_smul, smul_eq_mul]
    exact mul_left_comm _ _ _
  let T : Finset (n × ℤ) :=
    (Finset.univ ×ˢ Finset.Ico (-M) (M - f.order)).filter fun p => p.2 ∈ J p.1
  -- the commutator of `f` and the projection has finite rank
  have hrank (x : n → R⸨X⸩) : ∑ p ∈ T, (x ⬝ᵥ ψ p.1 p.2).coeff (-1) • π (f • E p.1 p.2) =
      π (f • x) - f • π x := by
    let u := x - π x
    let u' : n → R⸨X⸩ := ∑ p ∈ T, (u p.1).coeff p.2 • E p.1 p.2
    have hu (i : n) (m : ℤ) : (x ⬝ᵥ ψ i m).coeff (-1) = (u i).coeff m := by
      rw [← hψL i m u (hπL x), sub_dotProduct, HahnSeries.coeff_sub, hres _ (hπΛ x) _ (hψ i m),
        sub_zero]
    have hu' (i : n) (m : ℤ) (hm : m < M - f.order) : (u' i).coeff m = (u i).coeff m := by
      have h1 : (u' i).coeff m = ∑ p ∈ T, if p = (i, m) then (u i).coeff m else 0 := by
        simp only [u']
        rw [Finset.sum_apply, HahnSeries.coeff_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Pi.smul_apply, HahnSeries.coeff_smul, smul_eq_mul, hE]
        split_ifs with h h' h'
        · rw [mul_one, h.1, h.2]
        · exact absurd (Prod.ext h.1.symm h.2.symm) h'
        · exact absurd (h' ▸ ⟨rfl, rfl⟩) h
        · rw [mul_zero]
      rw [h1, Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · refine (hπL x i m fun hmJ => h ?_).symm
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        exact ⟨⟨hJ' i m hmJ, hm⟩, hmJ⟩
    have h1 : π (f • u - f • u') = 0 := by
      refine hπ₀ _ fun i m hm => ?_
      rw [← smul_sub]
      refine coeff_mul_eq_zero_of_lt (A := f.order) (B := M - f.order)
        (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm) (fun m hm => ?_) ?_
      · rw [Pi.sub_apply, HahnSeries.coeff_sub, hu' i m hm, sub_self]
      · by_contra h
        exact hm (hJ i m (by omega))
    have h2 : π (f • u') = ∑ p ∈ T, (x ⬝ᵥ ψ p.1 p.2).coeff (-1) • π (f • E p.1 p.2) := by
      simp only [u']
      rw [Finset.smul_sum, map_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [hfr, map_smul, hu]
    rw [map_sub, sub_eq_zero] at h1
    rw [← h2, ← h1, smul_sub, map_sub, hπ₁ _ (hf _ (hπΛ x))]
  have key : ∑ p ∈ T, vecMulVec (π (f • E p.1 p.2)) (ψ p.1 p.2) =
      -(derivative R f • (1 : Matrix n n R⸨X⸩)) := by
    ext a j c
    have h1 (b : ℤ) : ∑ p ∈ T, (π (f • E p.1 p.2) a).coeff (c + 1 + b) *
        (ψ p.1 p.2 j).coeff (-b - 1) =
          ((π (f • E j b) - f • π (E j b)) a).coeff (c + 1 + b) := by
      rw [← hrank, Finset.sum_apply, HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Pi.smul_apply, HahnSeries.coeff_smul, smul_eq_mul, mul_comm]
      congr 1
      rw [single_dotProduct, HahnSeries.coeff_single_mul, one_mul]
      congr 1
      ring
    rw [Matrix.sum_apply, HahnSeries.coeff_sum, Finset.sum_congr rfl fun p _ =>
      (congrArg (fun z : R⸨X⸩ => z.coeff c) (vecMulVec_apply _ _ a j)).trans
        (coeff_mul_eq_finsum _ _ c), ← finsum_sum_comm _ _ fun p _ =>
        hasFiniteSupport_coeff_mul _ _ c, finsum_congr h1,
      finsum_coeff_commutator hJ hJ' hπ hπ₀, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply,
      HahnSeries.coeff_neg, smul_eq_mul]
    split_ifs
    · simp
      ring
    · simp
  refine ⟨T.card, fun a => -π (f • E (T.equivFin.symm a).1.1 (T.equivFin.symm a).1.2),
    fun a => ψ (T.equivFin.symm a).1.1 (T.equivFin.symm a).1.2, fun a => neg_mem (hπΛ _),
    fun a => hψ _ _, ?_⟩
  rw [← neg_eq_iff_eq_neg] at key
  rw [← key, ← Finset.sum_coe_sort T, ← T.equivFin.symm.sum_comp, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => neg_vecMulVec _ _

end SatakeTheory.CoarseFunctor
