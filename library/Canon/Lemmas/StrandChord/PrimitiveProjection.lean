/-
The projection of chord diagrams on strands onto primitive elements.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Polynomial.Pochhammer
import Canon.Lemmas.StrandChord.CabledComul
import Canon.Lemmas.StrandChord.Comul

/-!
# The projection onto primitive elements

On the chord diagrams with at most `n` chords the convolution powers `id ^ m` of the identity
depend polynomially on `m`: they are `∑ k ≤ n, m.choose k • J ^ k` with `J = id - 1`.  The
coefficient of `m` in this polynomial, `π = ∑ k ≤ n, c k • J ^ k` (the first Eulerian
idempotent), has primitive values in degree `n`, fixes the primitive elements of degree `n ≥ 1`
and commutes with cabling.

## Main results

* `StrandChord.ChordAlgebra.primitivePart`: such a linear map, the first Eulerian idempotent.
-/

open scoped TensorProduct
open WithConv Polynomial Finset

namespace StrandChord

namespace ChordAlgebra

noncomputable section

/-- The binomial coefficient `m.choose k` as a polynomial in `m`. -/
def choosePoly (k : ℕ) : ℚ[X] := C (k.factorial : ℚ)⁻¹ * descPochhammer ℚ k

/-- The coefficient of `m` in `m.choose k`. -/
def linearCoeff (k : ℕ) : ℚ := (choosePoly k).coeff 1

/-- The binomial polynomial takes the binomial coefficients as values. -/
theorem eval_choosePoly (m k : ℕ) : (choosePoly k).eval (m : ℚ) = (m.choose k : ℚ) := by
  rw [choosePoly, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero), one_mul]

/-- The binomial polynomial of `0` is `1`. -/
theorem choosePoly_zero : choosePoly 0 = 1 := by simp [choosePoly]

/-- The binomial polynomials of positive index vanish at `0`. -/
theorem coeff_zero_choosePoly {k : ℕ} (hk : k ≠ 0) : (choosePoly k).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, ← Nat.cast_zero, eval_choosePoly,
    Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk), Nat.cast_zero]

/-- The coefficient of `m` in `m.choose 0` vanishes. -/
theorem linearCoeff_zero : linearCoeff 0 = 0 := by simp [linearCoeff, choosePoly_zero, coeff_one]

/-- The coefficient of `m` in `m.choose 1` is `1`. -/
theorem linearCoeff_one : linearCoeff 1 = 1 := by simp [linearCoeff, choosePoly]

/-- The coefficient of `m` in a product of two binomial polynomials. -/
theorem coeff_one_choosePoly_mul (i j : ℕ) :
    (choosePoly i * choosePoly j).coeff 1 =
      (if j = 0 then linearCoeff i else 0) + if i = 0 then linearCoeff j else 0 := by
  rcases eq_or_ne i 0 with rfl | hi
  · rcases eq_or_ne j 0 with rfl | hj
    · simp [choosePoly_zero, linearCoeff_zero, coeff_one]
    · simp [choosePoly_zero, linearCoeff, if_neg hj]
  · rcases eq_or_ne j 0 with rfl | hj
    · simp [choosePoly_zero, linearCoeff, if_neg hi]
    · rw [if_neg hi, if_neg hj, coeff_mul, add_zero]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rcases Nat.eq_zero_or_pos p.1 with h | h
      · rw [h, coeff_zero_choosePoly hi, zero_mul]
      · rw [show p.2 = 0 by omega, coeff_zero_choosePoly hj, mul_zero]

/-- A family of polynomials whose values at all natural numbers give vanishing combinations
gives vanishing combinations with its linear coefficients. -/
theorem sum_coeff_one_smul_eq_zero {M : Type*} [AddCommGroup M] [Module ℚ M] {σ : Type*}
    (s : Finset σ) (q : σ → ℚ[X]) (v : σ → M)
    (h : ∀ m : ℕ, ∑ a ∈ s, (q a).eval (m : ℚ) • v a = 0) :
    ∑ a ∈ s, (q a).coeff 1 • v a = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℚ]
  intro φ
  have hp : ∑ a ∈ s, C (φ (v a)) * q a = 0 := by
    refine eq_zero_of_infinite_isRoot _ (Set.Infinite.mono ?_
      (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))))
    rintro _ ⟨m, rfl⟩
    have h1 := congrArg φ (h m)
    rw [map_sum, map_zero] at h1
    show (∑ a ∈ s, C (φ (v a)) * q a).eval (m : ℚ) = 0
    rw [eval_finsetSum, ← h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [eval_mul, eval_C, map_smul, smul_eq_mul, mul_comm]
  have h2 := congrArg (fun p : ℚ[X] => p.coeff 1) hp
  simp only [finsetSum_coeff, coeff_C_mul, coeff_zero] at h2
  rw [map_sum, ← h2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

variable (R : Type*) [CommRing R] [Algebra ℚ R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The map `id - 1` in the convolution algebra. -/
def idSubOne (ι : Type*) [DecidableEq ι] :
    WithConv (ChordAlgebra R ι →ₗ[R] ChordAlgebra R ι) :=
  toConv LinearMap.id - 1

/-- The first Eulerian idempotent below a degree. -/
def primitivePart (ι : Type*) [DecidableEq ι] (n : ℕ) :
    ChordAlgebra R ι →ₗ[R] ChordAlgebra R ι :=
  ∑ k ∈ range (n + 1), algebraMap ℚ R (linearCoeff k) • (idSubOne R ι ^ k).ofConv

variable {R}

omit [Algebra ℚ R] in
/-- The map `id - 1` on a diagram. -/
theorem idSubOne_apply_of (D : Diagram ι) :
    idSubOne R ι (of R ι D) = if D.degree = 0 then 0 else of R ι D := by
  show of R ι D - algebraMap R (ChordAlgebra R ι) (counit R ι (of R ι D)) = _
  rw [counit_of]
  split_ifs with h
  · rw [Diagram.eq_one_of_degree_eq_zero h, map_one, map_one, sub_self]
  · rw [map_zero, sub_zero]

omit [Algebra ℚ R] in
/-- The powers of `id - 1` on a diagram, as sums over the parts of its chords. -/
theorem idSubOne_pow_succ_apply_of (k : ℕ) (D : Diagram ι) :
    (idSubOne R ι ^ (k + 1)) (of R ι D) =
      ∑ C ∈ D.chords.powerset, (idSubOne R ι ^ k) (of R ι (Diagram.ofRaw C)) *
        idSubOne R ι (of R ι (Diagram.ofRaw (D.chords \ C))) := by
  rw [pow_succ, LinearMap.convMul_apply]
  show LinearMap.mul' R _ (TensorProduct.map _ _ (comul R ι (of R ι D))) = _
  rw [comul_of, map_sum, map_sum]
  exact Finset.sum_congr rfl fun C _ => by rw [TensorProduct.map_tmul, LinearMap.mul'_apply]

omit [Algebra ℚ R] in
/-- A power of `id - 1` kills the diagrams with fewer chords. -/
theorem idSubOne_pow_apply_of_lt {k : ℕ} {D : Diagram ι} (h : D.degree < k) :
    (idSubOne R ι ^ k) (of R ι D) = 0 := by
  induction k generalizing D with
  | zero => omega
  | succ k ih =>
    rw [idSubOne_pow_succ_apply_of]
    refine Finset.sum_eq_zero fun C hC => ?_
    have hC' := Finset.mem_powerset.mp hC
    rcases eq_or_ne C D.chords with rfl | hne
    · rw [Finset.sdiff_self, idSubOne_apply_of, if_pos, mul_zero]
      rw [Diagram.degree_ofRaw (D.isValid_chords.subset (Finset.empty_subset _))]
      rfl
    · rw [ih, zero_mul]
      rw [Diagram.degree_ofRaw (D.isValid_chords.subset hC')]
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hC', hne⟩)
      have hD : D.chords.card = D.degree := rfl
      omega

omit [Algebra ℚ R] in
/-- The powers of `id - 1` respect the degree. -/
theorem idSubOne_pow_mem_degreePart (k : ℕ) {n : ℕ} {x : ChordAlgebra R ι}
    (hx : x ∈ degreePart R ι n) : (idSubOne R ι ^ k) x ∈ degreePart R ι n := by
  suffices h : ∀ D : Diagram ι, (idSubOne R ι ^ k) (of R ι D) ∈ degreePart R ι D.degree by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨D, hD, rfl⟩ := hx
      exact hD ▸ h D
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  intro D
  induction k generalizing D with
  | zero =>
    rw [pow_zero, LinearMap.convOne_apply]
    show algebraMap R (ChordAlgebra R ι) (counit R ι (of R ι D)) ∈ _
    rw [counit_of]
    split_ifs with h
    · rw [map_one, h]
      exact SetLike.GradedOne.one_mem
    · rw [map_zero]
      exact zero_mem _
  | succ k ih =>
    rw [idSubOne_pow_succ_apply_of]
    refine sum_mem fun C hC => ?_
    have hC' := Finset.mem_powerset.mp hC
    have h1 := ih (Diagram.ofRaw C)
    rw [Diagram.degree_ofRaw (D.isValid_chords.subset hC')] at h1
    have h2 : idSubOne R ι (of R ι (Diagram.ofRaw (D.chords \ C))) ∈
        degreePart R ι (D.chords \ C).card := by
      rw [idSubOne_apply_of]
      split_ifs
      · exact zero_mem _
      · have h := of_mem_degreePart R ι (Diagram.ofRaw (D.chords \ C))
        rwa [Diagram.degree_ofRaw (D.isValid_chords.subset Finset.sdiff_subset)] at h
    have h3 := SetLike.mul_mem_graded h1 h2
    rwa [Finset.card_sdiff_of_subset hC',
      Nat.add_sub_cancel' (Finset.card_le_card hC')] at h3

omit [Algebra ℚ R] in
/-- The powers of the identity are binomial combinations of powers of `id - 1`. -/
theorem id_pow_apply_of {n : ℕ} (m : ℕ) {D : Diagram ι} (h : D.degree ≤ n) :
    (toConv LinearMap.id ^ m : WithConv (ChordAlgebra R ι →ₗ[R] ChordAlgebra R ι)) (of R ι D) =
      ∑ k ∈ range (n + 1), m.choose k • (idSubOne R ι ^ k) (of R ι D) := by
  have h1 : (toConv LinearMap.id : WithConv (ChordAlgebra R ι →ₗ[R] ChordAlgebra R ι)) =
      idSubOne R ι + 1 := (sub_add_cancel _ _).symm
  rw [h1, (Commute.one_right (idSubOne R ι)).add_pow]
  simp only [one_pow, mul_one]
  have h2 : ∀ k, idSubOne R ι ^ k * (m.choose k : WithConv _) = m.choose k • idSubOne R ι ^ k :=
    fun k => by rw [nsmul_eq_mul, (Nat.cast_commute _ _).eq]
  simp only [h2, WithConv.ofConv_sum, LinearMap.sum_apply, WithConv.ofConv_smul,
    LinearMap.smul_apply]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr
    (show min (n + 1) (m + 1) ≤ m + 1 from min_le_right _ _)),
    ← Finset.sum_subset (Finset.range_subset_range.mpr
    (show min (n + 1) (m + 1) ≤ n + 1 from min_le_left _ _))]
  · intro k hk hk'
    rw [Finset.mem_range] at hk hk'
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul]
  · intro k hk hk'
    rw [Finset.mem_range] at hk hk'
    rw [idSubOne_pow_apply_of_lt (by omega), smul_zero]

omit [Algebra ℚ R] in
/-- The powers of the identity are maps of coalgebras, as the coproduct is cocommutative. -/
theorem comul_id_pow (m : ℕ) (x : ChordAlgebra R ι) :
    comul R ι ((toConv LinearMap.id ^ m :
        WithConv (ChordAlgebra R ι →ₗ[R] ChordAlgebra R ι)) x) =
      TensorProduct.map
        (toConv LinearMap.id ^ m : WithConv (ChordAlgebra R ι →ₗ[R] ChordAlgebra R ι)).ofConv
        (toConv LinearMap.id ^ m : WithConv (ChordAlgebra R ι →ₗ[R] ChordAlgebra R ι)).ofConv
        (comul R ι x) := by
  let Δ : ChordAlgebra R ι →ₐ[R] ChordAlgebra R ι ⊗[R] ChordAlgebra R ι :=
    AlgHom.ofLinearMap (comul R ι) (comul_one R ι) (comul_mul R)
  let lift' : (ChordAlgebra R ι →ₐ[R] ChordAlgebra R ι ⊗[R] ChordAlgebra R ι) →
      WithConv (ChordAlgebra R ι →ₗ[R] ChordAlgebra R ι) →*
        WithConv (ChordAlgebra R ι →ₗ[R] ChordAlgebra R ι ⊗[R] ChordAlgebra R ι) := fun h =>
    { toFun := fun f => toConv (h.toLinearMap.comp f.ofConv)
      map_one' := by
        ext y
        simp [LinearMap.convOne_def]
      map_mul' := fun f g => by
        rw [LinearMap.algHom_comp_convMul_distrib, toConv_ofConv] }
  let L : ChordAlgebra R ι →ₐ[R] ChordAlgebra R ι ⊗[R] ChordAlgebra R ι :=
    Algebra.TensorProduct.includeLeft
  let G : ChordAlgebra R ι →ₐ[R] ChordAlgebra R ι ⊗[R] ChordAlgebra R ι :=
    Algebra.TensorProduct.includeRight
  have key : ∀ f g : WithConv (ChordAlgebra R ι →ₗ[R] ChordAlgebra R ι),
      (lift' L f * lift' G g).ofConv = (TensorProduct.map f.ofConv g.ofConv).comp (comul R ι) := by
    intro f g
    show (LinearMap.mul' R _).comp ((TensorProduct.map _ _).comp (comul R ι)) = _
    rw [← LinearMap.comp_assoc]
    congr 1
    refine TensorProduct.ext' fun y z => ?_
    simp [lift', L, G]
  have key' : ∀ f g : WithConv (ChordAlgebra R ι →ₗ[R] ChordAlgebra R ι),
      Commute (lift' L f) (lift' G g) := by
    intro f g
    refine WithConv.ext ?_
    rw [key]
    show _ = (LinearMap.mul' R _).comp ((TensorProduct.map _ _).comp (comul R ι))
    conv_rhs => rw [← LinearMap.comp_assoc, ← comm_comp_comul R ι, ← LinearMap.comp_assoc]
    congr 1
    refine TensorProduct.ext' fun y z => ?_
    simp [lift', L, G]
  have hid : lift' Δ (toConv LinearMap.id) =
      lift' L (toConv LinearMap.id) * lift' G (toConv LinearMap.id) := by
    refine WithConv.ext ?_
    rw [key]
    simp [lift', Δ, TensorProduct.map_id]
  have hm : lift' Δ (toConv LinearMap.id ^ m) =
      lift' L (toConv LinearMap.id ^ m) * lift' G (toConv LinearMap.id ^ m) := by
    simp only [map_pow, hid, (key' _ _).mul_pow]
  have := congrArg (fun F => F.ofConv x) hm
  rw [key] at this
  exact this

/-- The projection respects the degree. -/
theorem primitivePart_mem_degreePart (n : ℕ) {x : ChordAlgebra R ι} (hx : x ∈ degreePart R ι n) :
    primitivePart R ι n x ∈ degreePart R ι n := by
  rw [primitivePart, LinearMap.sum_apply]
  exact sum_mem fun k _ => Submodule.smul_mem _ _ (idSubOne_pow_mem_degreePart k hx)

/-- The values of the projection in degree `n` are primitive. -/
theorem comul_primitivePart (n : ℕ) {x : ChordAlgebra R ι} (hx : x ∈ degreePart R ι n) :
    comul R ι (primitivePart R ι n x) =
      primitivePart R ι n x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] primitivePart R ι n x := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, hx, hy, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  | smul r x _ hx =>
    simp only [map_smul, hx, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    obtain rfl : D.degree = n := hD
    let _ : Module ℚ (ChordAlgebra R ι ⊗[R] ChordAlgebra R ι) :=
      Module.compHom _ (algebraMap ℚ R)
    have hsmul : ∀ (q : ℚ) (v : ChordAlgebra R ι ⊗[R] ChordAlgebra R ι),
        q • v = algebraMap ℚ R q • v := fun q v => rfl
    let J : ℕ → ChordAlgebra R ι →ₗ[R] ChordAlgebra R ι := fun k => (idSubOne R ι ^ k).ofConv
    let s := range (D.degree + 1)
    let v : ℕ ⊕ ℕ × ℕ → ChordAlgebra R ι ⊗[R] ChordAlgebra R ι := Sum.elim
      (fun k => comul R ι (J k (of R ι D)))
      (fun p => -TensorProduct.map (J p.1) (J p.2) (comul R ι (of R ι D)))
    let q : ℕ ⊕ ℕ × ℕ → ℚ[X] :=
      Sum.elim choosePoly fun p => choosePoly p.1 * choosePoly p.2
    have main := sum_coeff_one_smul_eq_zero (s.disjSum (s ×ˢ s)) q v fun m => by
      have hm := comul_id_pow (R := R) m (of R ι D)
      rw [id_pow_apply_of m le_rfl, map_sum, comul_of, map_sum] at hm
      simp only [map_nsmul] at hm
      rw [Finset.sum_disjSum]
      simp only [v, q, Sum.elim_inl, Sum.elim_inr, eval_mul, eval_choosePoly, hsmul, smul_neg,
        Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero, map_mul, map_natCast]
      rw [Finset.sum_product]
      simp only [Nat.cast_smul_eq_nsmul, mul_smul]
      rw [hm]
      simp only [comul_of, map_sum, TensorProduct.map_tmul]
      rw [Finset.sum_congr rfl fun C hC => by
        rw [id_pow_apply_of m (show (Diagram.ofRaw C).degree ≤ D.degree by
            rw [Diagram.degree_ofRaw (D.isValid_chords.subset (Finset.mem_powerset.mp hC))]
            exact Finset.card_le_card (Finset.mem_powerset.mp hC)),
          id_pow_apply_of m (show (Diagram.ofRaw (D.chords \ C)).degree ≤ D.degree by
            rw [Diagram.degree_ofRaw (D.isValid_chords.subset Finset.sdiff_subset)]
            exact Finset.card_le_card Finset.sdiff_subset)]]
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, Finset.smul_sum, J]
      conv_rhs => rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun C _ => ?_
      first | rfl | (simp only [← TensorProduct.smul_tmul']; done) |
        (rw [smul_comm])
    rw [Finset.sum_disjSum] at main
    simp only [v, q, Sum.elim_inl, Sum.elim_inr, smul_neg, Finset.sum_neg_distrib,
      ← sub_eq_add_neg, sub_eq_zero, hsmul, coeff_one_choosePoly_mul, map_add, add_smul,
      Finset.sum_add_distrib] at main
    have hJ0 : ∀ y, J 0 y = algebraMap R (ChordAlgebra R ι) (counit R ι y) := fun y => by
      simp only [J, pow_zero]
      exact LinearMap.convOne_apply y
    have hl : ∀ f : ChordAlgebra R ι →ₗ[R] ChordAlgebra R ι,
        TensorProduct.map f (J 0) (comul R ι (of R ι D)) = f (of R ι D) ⊗ₜ[R] 1 := by
      intro f
      rw [comul_of, map_sum, Finset.sum_eq_single D.chords]
      · rw [TensorProduct.map_tmul, hJ0, counit_of_ofRaw R Finset.sdiff_subset,
          if_pos (Finset.sdiff_self _), map_one, Diagram.ofRaw_chords]
      · intro C hC hne
        rw [TensorProduct.map_tmul, hJ0, counit_of_ofRaw R Finset.sdiff_subset, if_neg fun h =>
          hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hC)
            (Finset.sdiff_eq_empty_iff_subset.mp h)), map_zero, TensorProduct.tmul_zero]
      · exact fun h => absurd (Finset.mem_powerset.mpr subset_rfl) h
    have hr : ∀ f : ChordAlgebra R ι →ₗ[R] ChordAlgebra R ι,
        TensorProduct.map (J 0) f (comul R ι (of R ι D)) = 1 ⊗ₜ[R] f (of R ι D) := by
      intro f
      rw [comul_of, map_sum, Finset.sum_eq_single ∅]
      · rw [TensorProduct.map_tmul, hJ0, counit_of_ofRaw R (Finset.empty_subset D.chords),
          if_pos rfl, map_one, Finset.sdiff_empty, Diagram.ofRaw_chords]
      · intro C hC hne
        rw [TensorProduct.map_tmul, hJ0, counit_of_ofRaw R (Finset.mem_powerset.mp hC),
          if_neg hne, map_zero, TensorProduct.zero_tmul]
      · exact fun h => absurd (Finset.empty_mem_powerset _) h
    have h0 : 0 ∈ s := Finset.mem_range.mpr (Nat.succ_pos _)
    rw [show primitivePart R ι D.degree (of R ι D) =
        ∑ k ∈ s, algebraMap ℚ R (linearCoeff k) • J k (of R ι D) by
      simp only [primitivePart, LinearMap.sum_apply, LinearMap.smul_apply]; rfl]
    simp only [map_sum, map_smul]
    rw [show linearCoeff = fun k => (choosePoly k).coeff 1 from rfl] at main ⊢
    rw [main, TensorProduct.sum_tmul, TensorProduct.tmul_sum, Finset.sum_product,
      Finset.sum_product]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single_of_mem 0 h0 fun j _ hj => by simp [hj], if_pos rfl, hl,
        TensorProduct.smul_tmul']
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single_of_mem 0 h0 fun i _ hi => by simp [hi], if_pos rfl, hr,
        TensorProduct.tmul_smul]

/-- The projection fixes the primitive elements of positive degree. -/
theorem primitivePart_of_primitive {n : ℕ} (hn : 1 ≤ n) {x : ChordAlgebra R ι}
    (hx : x ∈ degreePart R ι n) (hp : comul R ι x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x) :
    primitivePart R ι n x = x := by
  have h0 : counit R ι x = 0 := by
    clear hp
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨D, hD, rfl⟩ := hx
      rw [counit_of, if_neg (by rw [show D.degree = n from hD]; omega)]
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, hx, smul_zero]
  have h1 : idSubOne R ι x = x := by
    show x - algebraMap R (ChordAlgebra R ι) (counit R ι x) = x
    rw [h0, map_zero, sub_zero]
  have h2 : idSubOne R ι (1 : ChordAlgebra R ι) = 0 := by
    rw [← map_one (of R ι), idSubOne_apply_of, if_pos Diagram.degree_one]
  have h3 : ∀ k, (idSubOne R ι ^ (k + 2)) x = 0 := by
    intro k
    rw [pow_succ, LinearMap.convMul_apply]
    show LinearMap.mul' R _ (TensorProduct.map _ _ (comul R ι x)) = 0
    have h4 : (idSubOne R ι ^ (k + 1)) (1 : ChordAlgebra R ι) = 0 := by
      rw [← map_one (of R ι)]
      exact idSubOne_pow_apply_of_lt (by rw [Diagram.degree_one]; omega)
    rw [hp, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, map_add,
      LinearMap.mul'_apply, LinearMap.mul'_apply]
    rw [h2, h4, mul_zero, zero_mul, add_zero]
  rw [primitivePart, LinearMap.sum_apply,
    Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · rw [LinearMap.smul_apply, linearCoeff_one, map_one, one_smul, pow_one]
    exact h1
  · intro k _ hk
    rcases k with _ | _ | k
    · simp [linearCoeff_zero]
    · omega
    · rw [LinearMap.smul_apply, h3, smul_zero]

/-- The projection commutes with cabling. -/
theorem primitivePart_pull [Fintype κ] (f : κ → Option ι) (n : ℕ) (x : ChordAlgebra R ι) :
    primitivePart R κ n (pull R f x) = pull R f (primitivePart R ι n x) := by
  have hcounit : ∀ y : ChordAlgebra R ι, counit R κ (pull R f y) = counit R ι y := by
    intro y
    have h : (counit R κ).toLinearMap.comp (pull R f).toLinearMap =
        (counit R ι).toLinearMap := by
      refine LinearMap.ext_on_range (span_range_of R) fun D => ?_
      show counit R κ (pull R f (of R ι D)) = counit R ι (of R ι D)
      rcases Nat.eq_zero_or_pos D.degree with hD | hD
      · rw [Diagram.eq_one_of_degree_eq_zero hD, map_one, map_one, map_one, map_one]
      · rw [counit_of R D, if_neg (by omega)]
        have hm := pull_mem_degreePart R f _ _ (of_mem_degreePart R ι D)
        generalize pull R f (of R ι D) = z at hm ⊢
        induction hm using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨E, hE, rfl⟩ := hz
          rw [counit_of, if_neg (by rw [show E.degree = D.degree from hE]; omega)]
        | zero => exact map_zero _
        | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
        | smul r a _ ha => rw [map_smul, ha, smul_zero]
    exact LinearMap.congr_fun h y
  have hJ : ∀ y, idSubOne R κ (pull R f y) = pull R f (idSubOne R ι y) := fun y => by
    show pull R f y - algebraMap R _ (counit R κ (pull R f y)) =
      pull R f (y - algebraMap R _ (counit R ι y))
    rw [hcounit, map_sub, AlgHom.commutes]
  have hpow : ∀ k y, (idSubOne R κ ^ k) (pull R f y) = pull R f ((idSubOne R ι ^ k) y) := by
    intro k
    induction k with
    | zero =>
      intro y
      rw [pow_zero, pow_zero, LinearMap.convOne_apply, LinearMap.convOne_apply,
        AlgHom.commutes]
      exact congrArg _ (hcounit y)
    | succ k ih =>
      intro y
      rw [pow_succ, pow_succ, LinearMap.convMul_apply, LinearMap.convMul_apply]
      show LinearMap.mul' R _ (TensorProduct.map _ _ (comul R κ (pull R f y))) =
        pull R f (LinearMap.mul' R _ (TensorProduct.map _ _ (comul R ι y)))
      rw [comul_pull]
      generalize comul R ι y = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [ih, hJ]
      | add a b ha hb => simp only [map_add, ha, hb]
  simp only [primitivePart, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hpow]

end

end ChordAlgebra

end StrandChord
