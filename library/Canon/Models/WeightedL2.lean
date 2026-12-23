import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries

noncomputable section

open scoped InnerProductSpace

namespace WeightedL2

/-- The Hilbert space `ℓ²(ℕ)` of square-summable complex sequences. -/
abbrev L2N : Type := lp (fun _ : ℕ => ℂ) 2

/-- A finitely supported sequence lies in `ℓ²`. -/
theorem memℓp_trunc (s : Finset ℕ) (g : ℕ → ℂ) :
    Memℓp (fun n => if n ∈ s then g n else 0) 2 := by
  refine memℓp_gen (summable_of_ne_finset_zero (s := s) fun n hn => ?_)
  rw [if_neg hn, norm_zero, Real.zero_rpow (by norm_num)]

/-- The truncation of `g` to the finite set `s`, as a vector of `ℓ²(ℕ)`. -/
def trunc (s : Finset ℕ) (g : ℕ → ℂ) : L2N := ⟨_, memℓp_trunc s g⟩

/-- The coordinates of a truncation. -/
theorem trunc_apply (s : Finset ℕ) (g : ℕ → ℂ) (n : ℕ) :
    trunc s g n = if n ∈ s then g n else 0 := rfl

/-- The inner product with a truncation is a finite sum. -/
theorem inner_trunc (f : L2N) (s : Finset ℕ) (g : ℕ → ℂ) :
    ⟪f, trunc s g⟫_ℂ = ∑ n ∈ s, starRingEnd ℂ (f n) * g n := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := s) fun n hn => by
    rw [trunc_apply, if_neg hn, inner_zero_right]]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [trunc_apply, if_pos hn, RCLike.inner_apply, mul_comm]

/-- The squared norm of a truncation is a finite sum of squares. -/
theorem norm_trunc_sq (s : Finset ℕ) (g : ℕ → ℂ) :
    ‖trunc s g‖ ^ 2 = ∑ n ∈ s, ‖g n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (trunc s g)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [h, tsum_eq_sum (s := s) fun n hn => by rw [trunc_apply, if_neg hn, norm_zero, sq,
    mul_zero]]
  exact Finset.sum_congr rfl fun n hn => by rw [trunc_apply, if_pos hn]

/-- A nonnegative real with `x ≤ C √x` is at most `C²`. -/
theorem le_sq_of_le_mul_sqrt {x C : ℝ} (hx : 0 ≤ x) (h : x ≤ C * √x) : x ≤ C ^ 2 := by
  rcases hx.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact sq_nonneg C
  have hs : 0 < √x := Real.sqrt_pos.mpr hpos
  have h1 : √x ≤ C := by
    have : √x * √x ≤ C * √x := by rwa [Real.mul_self_sqrt hx]
    exact le_of_mul_le_mul_right this hs
  calc x = √x ^ 2 := (Real.sq_sqrt hx).symm
    _ ≤ C ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg x) h1 2

/-- The maximal-domain estimate: if `‖⟪f, c·w⟫‖ ≤ C ‖w‖` for the truncations
`w = trunc s (c̄ f)`, then `c f` is square-summable. -/
theorem memℓp_mul_of_bound (f : L2N) (c : ℕ → ℂ) (C : ℝ)
    (hb : ∀ s : Finset ℕ, ‖⟪f, trunc s (fun n => c n * (starRingEnd ℂ (c n) * f n))⟫_ℂ‖ ≤
      C * ‖trunc s (fun n => starRingEnd ℂ (c n) * f n)‖) :
    Memℓp (fun n => c n * f n) 2 := by
  refine memℓp_gen' (C := C ^ 2) fun s => ?_
  have hterm (n : ℕ) : starRingEnd ℂ (f n) * (c n * (starRingEnd ℂ (c n) * f n)) =
      ((‖c n * f n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_mul]
    ring
  have hx : ‖⟪f, trunc s (fun n => c n * (starRingEnd ℂ (c n) * f n))⟫_ℂ‖ =
      ∑ n ∈ s, ‖c n * f n‖ ^ 2 := by
    rw [inner_trunc]
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, Complex.norm_of_nonneg
      (Finset.sum_nonneg fun n _ => sq_nonneg _)]
  have hn : ‖trunc s (fun n => starRingEnd ℂ (c n) * f n)‖ = √(∑ n ∈ s, ‖c n * f n‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (trunc s _)), norm_trunc_sq]
    refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have := hb s
  rw [hx, hn] at this
  exact le_sq_of_le_mul_sqrt (Finset.sum_nonneg fun n _ => sq_nonneg _) this

/-- The polynomial weight `n ↦ (n + 1)^k`. -/
def weight (k : ℕ) (n : ℕ) : ℂ := ((n + 1 : ℕ) : ℂ) ^ k

/-- The norm of the weight: `‖(n + 1)^k‖ = (n + 1)^k`. -/
theorem norm_weight (k n : ℕ) : ‖weight k n‖ = ((n + 1 : ℕ) : ℝ) ^ k := by
  rw [weight, norm_pow, Complex.norm_natCast]

/-- The rapidly decreasing sequences: `v ∈ ℓ²` with `(n + 1)^k v_n` square-summable for all
`k`. -/
def rapid : Submodule ℂ L2N where
  carrier := {v | ∀ k, Memℓp (fun n => weight k n * v n) 2}
  zero_mem' k := by
    simp only [lp.coeFn_zero, Pi.zero_apply, mul_zero]
    exact zero_memℓp
  add_mem' {v w} hv hw k := by
    simp only [lp.coeFn_add, Pi.add_apply, mul_add]
    exact (hv k).add (hw k)
  smul_mem' c v hv k := by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
    exact (hv k).const_smul c

/-- A sequence with all weighted sequences square-summable is itself square-summable. -/
theorem memℓp_of_weights {f : ℕ → ℂ} (h : ∀ k, Memℓp (fun n => weight k n * f n) 2) :
    Memℓp f 2 := by
  simpa only [weight, pow_zero, one_mul] using h 0

/-- A truncation is rapidly decreasing. -/
theorem trunc_mem_rapid (s : Finset ℕ) (g : ℕ → ℂ) : trunc s g ∈ rapid := fun k => by
  refine (memℓp_trunc s fun n => weight k n * g n).mono' fun n => ?_
  simp only [trunc_apply]
  split_ifs <;> simp

/-- A basis vector `a e_i` of `ℓ²(ℕ)` is rapidly decreasing. -/
theorem single_mem_rapid (i : ℕ) (a : ℂ) : lp.single 2 i a ∈ rapid := by
  have h : lp.single 2 i a = trunc {i} (fun _ => a) := by
    refine lp.ext (funext fun n => ?_)
    rw [lp.coeFn_single, trunc_apply]
    by_cases hn : n = i
    · subst hn
      simp
    · simp [hn]
  rw [h]
  exact trunc_mem_rapid _ _

/-- `S` is dense in `ℓ²(ℕ)`: the partial sums `∑_{i<n} f_i e_i` lie in `S` and converge to `f`. -/
theorem dense_rapid : Dense (rapid : Set L2N) := fun f => by
  have hs := (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top f).tendsto_sum_nat
  refine mem_closure_of_tendsto hs (Filter.Eventually.of_forall fun s => ?_)
  exact rapid.sum_mem fun i _ => single_mem_rapid i (f i)

/-- The polynomially bounded sequences `|a_n| ≤ C (n + 1)^k`, a `*`-subalgebra of `ℕ → ℂ`. -/
def polyBounded : StarSubalgebra ℂ (ℕ → ℂ) where
  carrier := {a | ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖a n‖ ≤ C * ((n + 1 : ℕ) : ℝ) ^ k}
  mul_mem' := by
    rintro a b ⟨k, C, hC, ha⟩ ⟨j, D, hD, hb⟩
    refine ⟨k + j, C * D, mul_nonneg hC hD, fun n => ?_⟩
    rw [Pi.mul_apply, norm_mul, pow_add]
    calc ‖a n‖ * ‖b n‖ ≤ (C * ((n + 1 : ℕ) : ℝ) ^ k) * (D * ((n + 1 : ℕ) : ℝ) ^ j) :=
          mul_le_mul (ha n) (hb n) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  one_mem' := ⟨0, 1, zero_le_one, fun n => by simp⟩
  add_mem' := by
    rintro a b ⟨k, C, hC, ha⟩ ⟨j, D, hD, hb⟩
    refine ⟨max k j, C + D, add_nonneg hC hD, fun n => ?_⟩
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hk := pow_le_pow_right₀ h1 (le_max_left k j)
    have hj := pow_le_pow_right₀ h1 (le_max_right k j)
    calc ‖(a + b) n‖ ≤ ‖a n‖ + ‖b n‖ := norm_add_le _ _
      _ ≤ C * ((n + 1 : ℕ) : ℝ) ^ max k j + D * ((n + 1 : ℕ) : ℝ) ^ max k j :=
          add_le_add ((ha n).trans (mul_le_mul_of_nonneg_left hk hC))
            ((hb n).trans (mul_le_mul_of_nonneg_left hj hD))
      _ = _ := by ring
  zero_mem' := ⟨0, 0, le_rfl, fun n => by simp⟩
  algebraMap_mem' r := ⟨0, ‖r‖, norm_nonneg r, fun n => by simp⟩
  star_mem' := by
    rintro a ⟨k, C, hC, ha⟩
    exact ⟨k, C, hC, fun n => by rw [Pi.star_apply, norm_star]; exact ha n⟩

/-- The `*`-algebra `A` of polynomially bounded sequences. -/
abbrev PolyAlg : Type := polyBounded

/-- The weight `(n + 1)^k` as an element of `A`. -/
def weightElem (k : ℕ) : PolyAlg :=
  ⟨weight k, k, 1, zero_le_one, fun n => by rw [norm_weight, one_mul]⟩

/-- Multiplying a rapidly decreasing sequence by a polynomially bounded one stays rapidly
decreasing. -/
theorem memℓp_weight_mul (a : PolyAlg) (v : rapid) (k : ℕ) :
    Memℓp (fun n => weight k n * ((a : ℕ → ℂ) n * (v : L2N) n)) 2 := by
  obtain ⟨j, C, hC, ha⟩ := a.2
  refine ((v.2 (k + j)).const_smul (C : ℂ)).mono' fun n => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_weight,
    norm_weight, Complex.norm_real, Real.norm_of_nonneg hC, pow_add]
  calc ((n + 1 : ℕ) : ℝ) ^ k * (‖(a : ℕ → ℂ) n‖ * ‖(v : L2N) n‖) ≤
        ((n + 1 : ℕ) : ℝ) ^ k * ((C * ((n + 1 : ℕ) : ℝ) ^ j) * ‖(v : L2N) n‖) := by
        gcongr
        exact ha n
    _ = _ := by ring

/-- The action of `a ∈ A` on `S` by pointwise multiplication. -/
def mulRapid (a : PolyAlg) : Module.End ℂ rapid where
  toFun v := ⟨⟨fun n => (a : ℕ → ℂ) n * (v : L2N) n,
    memℓp_of_weights (memℓp_weight_mul a v)⟩, memℓp_weight_mul a v⟩
  map_add' _ _ := Subtype.ext (lp.ext (funext fun _ => mul_add _ _ _))
  map_smul' c _ := Subtype.ext (lp.ext (funext fun _ => mul_left_comm _ c _))

/-- The coordinates of `a · v`. -/
theorem mulRapid_apply (a : PolyAlg) (v : rapid) (n : ℕ) :
    ((mulRapid a v : rapid) : L2N) n = (a : ℕ → ℂ) n * (v : L2N) n := rfl

/-- The diagonal representation `A → End S`. -/
def diagRep : PolyAlg →ₐ[ℂ] Module.End ℂ rapid where
  toFun := mulRapid
  map_one' := LinearMap.ext fun _ => Subtype.ext (lp.ext (funext fun _ => one_mul _))
  map_mul' _ _ := LinearMap.ext fun _ => Subtype.ext (lp.ext (funext fun _ => mul_assoc _ _ _))
  map_zero' := LinearMap.ext fun _ => Subtype.ext (lp.ext (funext fun _ => zero_mul _))
  map_add' _ _ := LinearMap.ext fun _ => Subtype.ext (lp.ext (funext fun _ => add_mul _ _ _))
  commutes' _ := LinearMap.ext fun _ => Subtype.ext (lp.ext (funext fun _ => rfl))

/-- The diagonal action is `*`-compatible: `⟪a v, w⟫ = ⟪v, a* w⟫`. -/
theorem diagRep_star (a : PolyAlg) (v w : rapid) :
    ⟪((diagRep a v : rapid) : L2N), (w : L2N)⟫_ℂ =
      ⟪(v : L2N), ((diagRep (star a) w : rapid) : L2N)⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  change ⟪(a : ℕ → ℂ) n * (v : L2N) n, (w : L2N) n⟫_ℂ =
    ⟪(v : L2N) n, star ((a : ℕ → ℂ) n) * (w : L2N) n⟫_ℂ
  simp only [RCLike.inner_apply, map_mul, RCLike.star_def]
  ring

/-- `a` acting on a truncation is the truncation of `a g`. -/
theorem diagRep_trunc (a : PolyAlg) (s : Finset ℕ) (g : ℕ → ℂ) :
    ((diagRep a ⟨trunc s g, trunc_mem_rapid s g⟩ : rapid) : L2N) =
      trunc s (fun n => (a : ℕ → ℂ) n * g n) := by
  refine lp.ext (funext fun n => ?_)
  change (a : ℕ → ℂ) n * trunc s g n = trunc s (fun n => (a : ℕ → ℂ) n * g n) n
  simp only [trunc_apply]
  split_ifs <;> simp

/-- Maximality of `S`: if `w ↦ ⟪f, a w⟫` is continuous on `S` for every `a ∈ A`, then `f` is
rapidly decreasing. -/
theorem mem_rapid_of_continuous (f : L2N)
    (h : ∀ a : PolyAlg, Continuous fun w : rapid => ⟪f, ((diagRep a w : rapid) : L2N)⟫_ℂ) :
    f ∈ rapid := fun k => by
  let L : rapid →L[ℂ] ℂ :=
    ⟨(innerₛₗ ℂ f).comp (rapid.subtype ∘ₗ (diagRep (weightElem k) : Module.End ℂ rapid)),
      h (weightElem k)⟩
  refine memℓp_mul_of_bound f (weight k) ‖L‖ fun s => ?_
  have e := L.le_opNorm ⟨trunc s (fun n => starRingEnd ℂ (weight k n) * f n),
    trunc_mem_rapid _ _⟩
  have hL : L ⟨trunc s (fun n => starRingEnd ℂ (weight k n) * f n), trunc_mem_rapid _ _⟩ =
      ⟪f, trunc s (fun n => weight k n * (starRingEnd ℂ (weight k n) * f n))⟫_ℂ := by
    change ⟪f, ((diagRep (weightElem k) ⟨_, trunc_mem_rapid _ _⟩ : rapid) : L2N)⟫_ℂ = _
    rw [diagRep_trunc]
    rfl
  rw [hL] at e
  exact e

/-- The swap `2m ↔ 2m + 1` of `ℕ`. -/
def swap (n : ℕ) : ℕ := if n % 2 = 0 then n + 1 else n - 1

/-- The swap is an involution. -/
theorem swap_swap (n : ℕ) : swap (swap n) = n := by
  unfold swap
  split_ifs <;> omega

/-- The swap as a permutation of `ℕ`. -/
def swapPerm : Equiv.Perm ℕ := Function.Involutive.toPerm swap swap_swap

/-- The swap moves `n + 1` by at most a factor two. -/
theorem swap_succ_le (n : ℕ) : swap n + 1 ≤ 2 * (n + 1) := by
  unfold swap
  split_ifs <;> omega

/-- Composition with the swap preserves `ℓ²`. -/
theorem memℓp_comp_swap {f : ℕ → ℂ} (hf : Memℓp f 2) : Memℓp (fun n => f (swap n)) 2 := by
  rw [memℓp_gen_iff (by norm_num)] at hf ⊢
  exact (swapPerm.summable_iff (f := fun n => ‖f n‖ ^ (2 : ENNReal).toReal)).mpr hf

/-- The permutation `v ↦ v ∘ swap` of `ℓ²(ℕ)`, a linear isometry equivalence. -/
def swapIso : L2N ≃ₗᵢ[ℂ] L2N where
  toFun v := ⟨fun n => v (swap n), memℓp_comp_swap v.2⟩
  invFun v := ⟨fun n => v (swap n), memℓp_comp_swap v.2⟩
  left_inv v := lp.ext (funext fun n => by simp only [swap_swap])
  right_inv v := lp.ext (funext fun n => by simp only [swap_swap])
  map_add' _ _ := lp.ext (funext fun _ => rfl)
  map_smul' _ _ := lp.ext (funext fun _ => rfl)
  norm_map' v := by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have h : ‖(⟨fun n => v (swap n), memℓp_comp_swap v.2⟩ : L2N)‖ ^ (2 : ENNReal).toReal =
        ‖v‖ ^ (2 : ENNReal).toReal := by
      rw [lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2]
      exact swapPerm.tsum_eq (fun n => ‖v n‖ ^ (2 : ENNReal).toReal)
    exact Real.rpow_left_injOn h2.ne' (norm_nonneg _) (norm_nonneg _) h

/-- The coordinates of `swapIso v`. -/
theorem swapIso_apply (v : L2N) (n : ℕ) : swapIso v n = v (swap n) := rfl

/-- The unitary operator `U` of the swap. -/
def swapUnitary : unitary (L2N →L[ℂ] L2N) := Unitary.linearIsometryEquiv.symm swapIso

/-- `U` acts by `v ↦ v ∘ swap`. -/
theorem swapUnitary_apply (v : L2N) :
    (swapUnitary : L2N →L[ℂ] L2N) v = swapIso v := rfl

/-- `U² = 1`. -/
theorem swapUnitary_mul_self : swapUnitary * swapUnitary = 1 := by
  refine Subtype.ext (ContinuousLinearMap.ext fun v => lp.ext (funext fun n => ?_))
  change v (swap (swap n)) = v n
  rw [swap_swap]

/-- The hom of `ℤ/2` sending the generator to an involution `u`. -/
def involHom {M : Type} [Monoid M] (u : M) (hu : u * u = 1) : Multiplicative (ZMod 2) →* M where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else u
  map_one' := if_pos rfl
  map_mul' g h := by
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rw [toAdd_mul]
    rcases h2 (Multiplicative.toAdd g) with hg | hg <;>
      rcases h2 (Multiplicative.toAdd h) with hh | hh <;>
      simp [hg, hh, hu, show (1 + 1 : ZMod 2) = 0 from rfl]

/-- The value of `involHom`: `1` at `0`, `u` at the generator. -/
theorem involHom_apply {M : Type} [Monoid M] (u : M) (hu : u * u = 1)
    (g : Multiplicative (ZMod 2)) :
    involHom u hu g = if Multiplicative.toAdd g = 0 then 1 else u := rfl

/-- The value of `involHom` is `1` or `u`. -/
theorem involHom_cases {M : Type} [Monoid M] (u : M) (hu : u * u = 1)
    (g : Multiplicative (ZMod 2)) :
    involHom u hu g = 1 ∨ involHom u hu g = u := by
  unfold involHom
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Composition with the swap preserves polynomial bounds. -/
theorem comp_swap_mem {a : ℕ → ℂ} (ha : a ∈ polyBounded) : (fun n => a (swap n)) ∈ polyBounded := by
  obtain ⟨k, C, hC, ha⟩ := ha
  refine ⟨k, C * 2 ^ k, by positivity, fun n => ?_⟩
  have h : ((swap n + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast swap_succ_le n
  calc ‖a (swap n)‖ ≤ C * ((swap n + 1 : ℕ) : ℝ) ^ k := ha _
    _ ≤ C * (2 * ((n + 1 : ℕ) : ℝ)) ^ k := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- The `*`-automorphism `a ↦ a ∘ swap` of `A`. -/
def swapAut : PolyAlg ≃⋆ₐ[ℂ] PolyAlg where
  toFun a := ⟨fun n => (a : ℕ → ℂ) (swap n), comp_swap_mem a.2⟩
  invFun a := ⟨fun n => (a : ℕ → ℂ) (swap n), comp_swap_mem a.2⟩
  left_inv a := Subtype.ext (funext fun n => by simp only [swap_swap])
  right_inv a := Subtype.ext (funext fun n => by simp only [swap_swap])
  map_mul' _ _ := Subtype.ext (funext fun _ => rfl)
  map_add' _ _ := Subtype.ext (funext fun _ => rfl)
  map_star' _ := Subtype.ext (funext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ => rfl)

/-- The coordinates of `swapAut a`. -/
theorem swapAut_apply (a : PolyAlg) (n : ℕ) :
    ((swapAut a : PolyAlg) : ℕ → ℂ) n = (a : ℕ → ℂ) (swap n) := rfl

/-- `swapAut` is an involution. -/
theorem swapAut_mul_self : swapAut * swapAut = 1 := by
  refine StarAlgEquiv.ext fun a => Subtype.ext (funext fun n => ?_)
  change (a : ℕ → ℂ) (swap (swap n)) = (a : ℕ → ℂ) n
  rw [swap_swap]

/-- The action of `ℤ/2` on `A` through the swap. -/
def swapAct : Multiplicative (ZMod 2) →* (PolyAlg ≃⋆ₐ[ℂ] PolyAlg) :=
  involHom swapAut swapAut_mul_self

/-- The unitary action of `ℤ/2` on `ℓ²(ℕ)` through the swap. -/
def swapRep : Multiplicative (ZMod 2) →* unitary (L2N →L[ℂ] L2N) :=
  involHom swapUnitary swapUnitary_mul_self

/-- The swap preserves `S`. -/
theorem swapIso_mem_rapid {v : L2N} (hv : v ∈ rapid) : swapIso v ∈ rapid := fun k => by
  refine ((memℓp_comp_swap (hv k)).const_smul ((2 : ℂ) ^ k)).mono' fun n => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_mul, norm_weight, norm_weight,
    norm_pow, Complex.norm_ofNat, swapIso_apply, ← mul_assoc, ← mul_pow]
  have h : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((swap n + 1 : ℕ) : ℝ) := by
    have := swap_succ_le (swap n)
    rw [swap_swap] at this
    exact_mod_cast this
  gcongr

/-- Each `U_g` preserves `S`. -/
theorem swapRep_mem (g : Multiplicative (ZMod 2)) (v : L2N) (hv : v ∈ rapid) :
    ((swapRep g : unitary (L2N →L[ℂ] L2N)) : L2N →L[ℂ] L2N) v ∈ rapid := by
  rcases involHom_cases swapUnitary swapUnitary_mul_self g with h | h <;>
    rw [swapRep, h]
  · exact hv
  · exact swapIso_mem_rapid hv

/-- The unitary action intertwines the action on `A`:
`U_g (a v) = (g · a)(U_g v)`. -/
theorem swapRep_intertwine (g : Multiplicative (ZMod 2)) (a : PolyAlg) (v : rapid)
    (hv : ((swapRep g : unitary (L2N →L[ℂ] L2N)) : L2N →L[ℂ] L2N) v ∈ rapid) :
    ((swapRep g : unitary (L2N →L[ℂ] L2N)) : L2N →L[ℂ] L2N) ((diagRep a v : rapid) : L2N) =
      ((diagRep (swapAct g a) ⟨_, hv⟩ : rapid) : L2N) := by
  refine lp.ext (funext fun n => ?_)
  change ((swapRep g : unitary (L2N →L[ℂ] L2N)) : L2N →L[ℂ] L2N) ((diagRep a v : rapid) : L2N) n =
    ((swapAct g a : PolyAlg) : ℕ → ℂ) n *
      ((swapRep g : unitary (L2N →L[ℂ] L2N)) : L2N →L[ℂ] L2N) (v : L2N) n
  by_cases hg : Multiplicative.toAdd g = 0
  · have e1 : swapRep g = 1 := by rw [swapRep, involHom_apply, if_pos hg]
    have e2 : swapAct g = 1 := by rw [swapAct, involHom_apply, if_pos hg]
    rw [e1, e2]
    rfl
  · have e1 : swapRep g = swapUnitary := by rw [swapRep, involHom_apply, if_neg hg]
    have e2 : swapAct g = swapAut := by rw [swapAct, involHom_apply, if_neg hg]
    rw [e1, e2]
    rfl

/-- `S` is the common domain of `A`: `f ∈ ℓ²` is rapidly decreasing iff `a f ∈ ℓ²` for every
polynomially bounded `a`. -/
theorem mem_rapid_iff (f : L2N) :
    f ∈ rapid ↔ ∀ a : PolyAlg, Memℓp (fun n => (a : ℕ → ℂ) n * f n) 2 :=
  ⟨fun hf a => memℓp_of_weights (memℓp_weight_mul a ⟨f, hf⟩), fun h k => h (weightElem k)⟩

/-- The basis vector `e_n` of `ℓ²(ℕ)`, as a truncation; it lies in `S`. -/
def basisRapid (n : ℕ) : rapid := ⟨trunc {n} (fun _ => 1), trunc_mem_rapid _ _⟩

/-- The norm of a truncation to one point. -/
theorem norm_trunc_singleton (n : ℕ) (g : ℕ → ℂ) : ‖trunc {n} g‖ = ‖g n‖ := by
  have h := norm_trunc_sq {n} g
  rw [Finset.sum_singleton] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- The weight `n + 1` is an unbounded operator on `S`: for every `C` some `v ∈ S` has
`‖(n + 1) v‖ > C ‖v‖`. -/
theorem diagRep_weight_unbounded (C : ℝ) :
    ∃ v : rapid, C * ‖(v : L2N)‖ < ‖((diagRep (weightElem 1) v : rapid) : L2N)‖ := by
  refine ⟨basisRapid ⌈C⌉₊, ?_⟩
  change C * ‖trunc {⌈C⌉₊} (fun _ => 1)‖ <
    ‖((diagRep (weightElem 1) ⟨trunc {⌈C⌉₊} (fun _ => 1), trunc_mem_rapid _ _⟩ : rapid) : L2N)‖
  rw [diagRep_trunc, norm_trunc_singleton, norm_trunc_singleton, norm_one, mul_one, mul_one]
  change C < ‖weight 1 ⌈C⌉₊‖
  rw [norm_weight, pow_one, Nat.cast_succ]
  linarith [Nat.le_ceil C]

/-- `S` is a proper subspace of `ℓ²(ℕ)`: `(n + 1)⁻¹` is square-summable, but not rapidly
decreasing. -/
theorem rapid_ne_top : rapid ≠ ⊤ := by
  intro h
  have hs : Summable fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
    simpa only [Nat.cast_add, Nat.cast_one] using this
  have hf : Memℓp (fun n : ℕ => (((n + 1 : ℕ) : ℂ))⁻¹) 2 := by
    refine memℓp_gen ?_
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_inv, Complex.norm_natCast,
      inv_pow] using hs
  have hm : (⟨_, hf⟩ : L2N) ∈ rapid := h ▸ Submodule.mem_top
  have h1 := hm 1
  have e : (fun n => weight 1 n * ((⟨_, hf⟩ : L2N) : ℕ → ℂ) n) = fun _ => (1 : ℂ) := by
    funext n
    change weight 1 n * (((n + 1 : ℕ) : ℂ))⁻¹ = 1
    rw [weight, pow_one, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
  rw [e, memℓp_gen_iff (by norm_num)] at h1
  have ht := h1.tendsto_atTop_zero
  simp only [norm_one, Real.one_rpow] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

/-- The action of `ℤ/2` on `A` is not trivial: the generator moves the weight `n + 1`. -/
theorem swapAct_ne_one : swapAct (Multiplicative.ofAdd 1) ≠ 1 := by
  intro h
  have h0 := congrArg (fun α : PolyAlg ≃⋆ₐ[ℂ] PolyAlg => ((α (weightElem 1) : PolyAlg) : ℕ → ℂ) 0) h
  rw [swapAct, involHom_apply, if_neg (by decide)] at h0
  change weight 1 (swap 0) = weight 1 0 at h0
  norm_num [weight, swap] at h0

end WeightedL2
