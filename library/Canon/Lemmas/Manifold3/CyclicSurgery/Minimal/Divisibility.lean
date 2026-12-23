/-
The discriminants of the traces of two commuting elements at a point of regular traces, when
one of them normally generates with quotient cyclic modulo the centre and the group has
abelianisation of rank at most one.
-/
import Canon.Lemmas.Manifold3.CyclicSurgery.Minimal.Integral
import Canon.Lemmas.RingTheory.ValuationExtension
import Mathlib.Algebra.CharZero.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# A cyclic quotient bounds the order of vanishing of a trace discriminant

Let `a` and `b` be commuting elements of a group `G` such that the quotient of `G` by the
normal closure of `a` is cyclic modulo the centre of `G`, let any two elements of `G` satisfy a
relation `x ^ m * y ^ n` modulo the commutator subgroup with `m` or `n` non-zero, and let `ρ` be
a representation in `SL₂(K)` with all
traces in a discrete valuation ring `O` of residue characteristic zero, not all commutator
traces equal to `2`.

* `Manifold3.CyclicSurgery.eq_zero_of_conj_invariant`: such a group has no non-zero conjugation
  invariant additive function on its commutator subgroup with values in a field of
  characteristic zero.
* `Manifold3.CyclicSurgery.eq_one_of_mem_commutator`: a representation over a discrete valuation
  ring with commutative, unipotent up to sign, non-scalar residual image is trivial on the
  commutator subgroup.
* `Manifold3.CyclicSurgery.exists_mul_eq_of_isCyclic`: `(tr ρ a)² - 4` divides `(tr ρ b)² - 4`
  in `O`, so it vanishes to no higher order.
-/

namespace Manifold3.CyclicSurgery

open Matrix IsLocalRing

variable {G : Type*} [Group G]

/-- Numerals of a valuation subring are the numerals of its field. -/
theorem coe_ofNat {K : Type*} [Field K] (O : ValuationSubring K) (n : ℕ) [n.AtLeastTwo] :
    ((OfNat.ofNat n : O) : K) = OfNat.ofNat n :=
  map_ofNat O.subtype n

/-- Of two commuting matrices of determinant one over a local ring, either the first is scalar
in the residue field, or its trace discriminant divides that of the second. -/
theorem residual_central_or_exists_mul_eq {R : Type*} [CommRing R] [IsLocalRing R]
    (A B : SpecialLinearGroup (Fin 2) R) (h : Commute A B) :
    (∀ M, Commute (SpecialLinearGroup.map (residue R) A) M) ∨
      ∃ k : R, k * (A.1.trace ^ 2 - 4) = B.1.trace ^ 2 - 4 := by
  have hm : A.1 * B.1 = B.1 * A.1 := congrArg Subtype.val h.eq
  have e00 := congrFun (congrFun hm 0) 0
  have e01 := congrFun (congrFun hm 0) 1
  have e10 := congrFun (congrFun hm 1) 0
  simp only [mul_apply, Fin.sum_univ_two] at e00 e01 e10
  have hA := A.2
  have hB := B.2
  rw [det_fin_two] at hA hB
  rw [trace_fin_two, trace_fin_two]
  by_cases hq : IsUnit (A.1 0 1)
  · obtain ⟨u, hu⟩ := hq.exists_left_inv
    refine Or.inr ⟨(u * B.1 0 1) ^ 2, ?_⟩
    have h1 : u * B.1 0 1 * A.1 1 0 = B.1 1 0 := by
      linear_combination -u * e00 + B.1 1 0 * hu
    have h2 : u * B.1 0 1 * (A.1 0 0 - A.1 1 1) = B.1 0 0 - B.1 1 1 := by
      linear_combination u * e01 + (B.1 0 0 - B.1 1 1) * hu
    linear_combination ((u * B.1 0 1) * (A.1 0 0 - A.1 1 1) + (B.1 0 0 - B.1 1 1)) * h2 +
      4 * (u * B.1 0 1) * A.1 0 1 * h1 + 4 * B.1 0 1 * B.1 1 0 * hu +
      4 * (u * B.1 0 1) ^ 2 * hA - 4 * hB
  by_cases hr : IsUnit (A.1 1 0)
  · obtain ⟨u, hu⟩ := hr.exists_left_inv
    refine Or.inr ⟨(u * B.1 1 0) ^ 2, ?_⟩
    have h1 : u * B.1 1 0 * A.1 0 1 = B.1 0 1 := by
      linear_combination u * e00 + B.1 0 1 * hu
    have h2 : u * B.1 1 0 * (A.1 0 0 - A.1 1 1) = B.1 0 0 - B.1 1 1 := by
      linear_combination -u * e10 + (B.1 0 0 - B.1 1 1) * hu
    linear_combination ((u * B.1 1 0) * (A.1 0 0 - A.1 1 1) + (B.1 0 0 - B.1 1 1)) * h2 +
      4 * (u * B.1 1 0) * A.1 1 0 * h1 + 4 * B.1 1 0 * B.1 0 1 * hu +
      4 * (u * B.1 1 0) ^ 2 * hA - 4 * hB
  by_cases hd : IsUnit (A.1 0 0 - A.1 1 1)
  · obtain ⟨u, hu⟩ := hd.exists_left_inv
    refine Or.inr ⟨(u * (B.1 0 0 - B.1 1 1)) ^ 2, ?_⟩
    have h1 : u * (B.1 0 0 - B.1 1 1) * A.1 0 1 = B.1 0 1 := by
      linear_combination -u * e01 + B.1 0 1 * hu
    have h2 : u * (B.1 0 0 - B.1 1 1) * A.1 1 0 = B.1 1 0 := by
      linear_combination u * e10 + B.1 1 0 * hu
    linear_combination
      (B.1 0 0 - B.1 1 1) ^ 2 * (u * (A.1 0 0 - A.1 1 1) + 1) * hu +
      4 * (u * (B.1 0 0 - B.1 1 1)) * A.1 0 1 * h2 + 4 * B.1 1 0 * h1 +
      4 * (u * (B.1 0 0 - B.1 1 1)) ^ 2 * hA - 4 * hB
  refine Or.inl ?_
  have z : ∀ x : R, ¬IsUnit x → residue R x = 0 := fun x hx => by
    rw [residue_eq_zero_iff]; exact hx
  have zd : residue R (A.1 1 1) = residue R (A.1 0 0) := by
    have := z _ hd
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  refine fun M => Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, Fin.sum_univ_two, z _ hq, z _ hr, zd, mul_comm]

/-- A homomorphism that sends `a` to a central element has commutative image when the quotient
by the normal closure of `a` is cyclic modulo the centre. -/
theorem commute_of_isCyclic {H : Type*} [Group H] (f : G →* H) (a : G)
    [IsCyclic (G ⧸ (Subgroup.normalClosure {a} ⊔ Subgroup.center G))]
    (hc : ∀ M, Commute (f a) M) (g g' : G) : Commute (f g) (f g') := by
  set N := Subgroup.normalClosure ({a} : Set G)
  have hN : N ≤ (Subgroup.center H).comap f :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2
      (Subgroup.mem_center_iff.2 fun M => (hc M).symm.eq))
  have hM : ∀ x ∈ N ⊔ Subgroup.center G, ∀ g, Commute (f x) (f g) := by
    intro x hx g
    have hle : N ⊔ Subgroup.center G ≤ (Subgroup.centralizer {f g}).comap f := sup_le
      (fun y hy => Subgroup.mem_centralizer_singleton_iff.2
        (Subgroup.mem_center_iff.1 (hN hy) _).symm)
      fun z hz => Subgroup.mem_centralizer_singleton_iff.2
        ((show Commute g z from Subgroup.mem_center_iff.1 hz g).map f).symm.eq
    exact Subgroup.mem_centralizer_singleton_iff.1 (hle hx)
  obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := G ⧸ (N ⊔ Subgroup.center G))
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
  have hdec : ∀ x : G, ∃ (i : ℤ) (y : G), y ∈ N ⊔ Subgroup.center G ∧ x = g₀ ^ i * y := by
    intro x
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hq x)
    refine ⟨i, (g₀ ^ i)⁻¹ * x, ?_, by group⟩
    rw [← QuotientGroup.eq]
    exact hi
  obtain ⟨i, y, hy, rfl⟩ := hdec g
  obtain ⟨j, y', hy', rfl⟩ := hdec g'
  simp only [map_mul, map_zpow]
  refine (((Commute.refl (f g₀)).zpow_zpow i j).mul_right ?_).mul_left ?_
  · simpa using (hM y' hy' (g₀ ^ i)).symm
  · simpa using hM y hy (g₀ ^ j * y')

/-- On the commutator subgroup of a group with abelianisation of rank at most one, every additive
function to a field of characteristic zero that is invariant under conjugation vanishes. -/
theorem eq_zero_of_conj_invariant {F : Type*} [Field F] [CharZero F] (φ : G → F)
    (hadd : ∀ x ∈ commutator G, ∀ y ∈ commutator G, φ (x * y) = φ x + φ y)
    (hconj : ∀ g, ∀ x ∈ commutator G, φ (g * x * g⁻¹) = φ x)
    (hrank : ∀ x y : G, ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ x ^ m * y ^ n ∈ commutator G)
    {z : G} (hz : z ∈ commutator G) : φ z = 0 := by
  have hmem : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ commutator G := fun x y => by
    rw [← commutatorElement_def, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  have hone : φ 1 = 0 := by
    have := hadd 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    linear_combination -this
  have hinv : ∀ x ∈ commutator G, φ x⁻¹ = -φ x := fun x hx => by
    have := hadd x hx x⁻¹ (inv_mem hx)
    rw [mul_inv_cancel, hone] at this
    linear_combination -this
  let c : G → G →* Multiplicative F := fun y =>
    MonoidHom.mk' (fun x => .ofAdd (φ (x * y * x⁻¹ * y⁻¹))) fun x x' => by
      rw [← ofAdd_add]
      congr 1
      rw [show x * x' * y * (x * x')⁻¹ * y⁻¹ =
          x * (x' * y * x'⁻¹ * y⁻¹) * x⁻¹ * (x * y * x⁻¹ * y⁻¹) by group,
        hadd _ (Subgroup.Normal.conj_mem inferInstance _ (hmem x' y) x) _ (hmem x y),
        hconj x _ (hmem x' y), add_comm]
  have hker : ∀ y, ∀ x ∈ commutator G, c y x = 1 := fun y x hx => by
    have hx' : y * x⁻¹ * y⁻¹ ∈ commutator G :=
      Subgroup.Normal.conj_mem inferInstance _ (inv_mem hx) y
    change Multiplicative.ofAdd (φ _) = 1
    rw [ofAdd_eq_one, show x * y * x⁻¹ * y⁻¹ = x * (y * x⁻¹ * y⁻¹) by group,
      hadd x hx _ hx', hconj y _ (inv_mem hx), hinv x hx, add_neg_cancel]
  have hself : ∀ y, c y y = 1 := fun y => by simp [c, hone]
  have hswap : ∀ x y, (c x y).toAdd = -(c y x).toAdd := fun x y => by
    change φ _ = -φ _
    rw [← hinv _ (hmem x y)]
    exact congrArg φ (by group)
  have hzero : ∀ x y, (c y x).toAdd = 0 := fun x y => by
    obtain ⟨m, n, hmn, hxy⟩ := hrank x y
    rcases hmn with hm | hn
    · have := congrArg Multiplicative.toAdd (hker y _ hxy)
      rw [map_mul, map_zpow, map_zpow, hself, _root_.one_zpow, mul_one, toAdd_zpow,
        toAdd_one, zsmul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 hm)
    · have := congrArg Multiplicative.toAdd (hker x _ hxy)
      rw [map_mul, map_zpow, map_zpow, hself, _root_.one_zpow, one_mul, toAdd_zpow,
        toAdd_one, zsmul_eq_mul] at this
      rw [hswap, (mul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 hn), neg_zero]
  rw [commutator_eq_closure] at hz hadd hinv
  induction hz using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨x, y, rfl⟩ := hz
    rw [commutatorElement_def]
    exact hzero x y
  | one => exact hone
  | mul x y hx hy ihx ihy => rw [hadd x hx y hy, ihx, ihy, add_zero]
  | inv x hx ih => rw [hinv x hx, ih, neg_zero]

/-- A representation over a discrete valuation ring of residue characteristic zero with
commutative residual image that contains a matrix of trace `±2` with lower left entry `1` is
trivial on the commutator subgroup, if the abelianisation has rank at most one. -/
theorem eq_one_of_mem_commutator {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CharZero (ResidueField R)]
    (τ : G →* SpecialLinearGroup (Fin 2) R) {k : G} (hk : (τ k).1 1 0 = 1)
    (ht : residue R (τ k).1.trace ^ 2 = 4)
    (hcomm : ∀ g g', Commute (SpecialLinearGroup.map (residue R) (τ g))
      (SpecialLinearGroup.map (residue R) (τ g')))
    (hrank : ∀ x y : G, ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ x ^ m * y ^ n ∈ commutator G)
    {x : G} (hx : x ∈ commutator G) : τ x = 1 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hres : ∀ e : R, residue R e = 0 ↔ ϖ ∣ e := fun e => by
    rw [residue_eq_zero_iff, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
      Ideal.mem_span_singleton]
  let Φ := (residue R).mapMatrix (m := Fin 2)
  -- the residual matrices are combinations of the identity and one nilpotent matrix
  set d : ResidueField R := (residue R ((τ k).1 0 0) - residue R ((τ k).1 1 1)) / 2 with hd
  set N : Matrix (Fin 2) (Fin 2) (ResidueField R) := !![d, residue R ((τ k).1 0 1); 1, -d]
  have hN : N * N = 0 := by
    have hdet := congrArg (residue R) (τ k).2
    rw [det_fin_two, hk, mul_one, map_sub, map_mul, map_one] at hdet
    rw [trace_fin_two, map_add] at ht
    have hdd : d * d + residue R ((τ k).1 0 1) = 0 := by
      rw [hd]
      field_simp
      linear_combination ht - 4 * hdet
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [N, mul_apply, Fin.sum_univ_two]
    · linear_combination hdd
    · ring
    · linear_combination hdd
  have hF : ∀ g, ∃ α β : ResidueField R, α * α = 1 ∧
      Φ (τ g).1 = α • 1 + β • N ∧ Φ (τ g⁻¹).1 = α • 1 - β • N := by
    intro g
    have e := congrArg Subtype.val (hcomm k g).eq
    have e00 := congrFun (congrFun e 0) 0
    have e10 := congrFun (congrFun e 1) 0
    simp [mul_apply, Fin.sum_univ_two, hk] at e00 e10
    refine ⟨residue R ((τ g).1 0 0) - residue R ((τ g).1 1 0) * d,
      residue R ((τ g).1 1 0), ?_⟩
    set α := residue R ((τ g).1 0 0) - residue R ((τ g).1 1 0) * d with hα
    set β := residue R ((τ g).1 1 0) with hβ
    have hg : Φ (τ g).1 = α • 1 + β • N := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [Φ, N, hα, hβ]
      · linear_combination -e00
      · rw [hd]
        field_simp
        linear_combination -2 * e10
    have hαα : α * α = 1 := by
      have hdet : (Φ (τ g).1).det = 1 := by
        rw [← RingHom.map_det, (τ g).2, map_one]
      have h00 := congrFun (congrFun hN 0) 0
      simp [N, mul_apply, Fin.sum_univ_two] at h00
      rw [hg, det_fin_two] at hdet
      simp [N] at hdet
      linear_combination hdet + β * β * h00
    refine ⟨hαα, hg, ?_⟩
    have hl : (α • 1 - β • N) * Φ (τ g).1 = 1 := by
      simp [hg, mul_add, sub_mul, hN, smul_smul, smul_sub, hαα, mul_comm β α]
    have hr : Φ (τ g).1 * Φ (τ g⁻¹).1 = 1 := by
      rw [← map_mul, ← SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one,
        SpecialLinearGroup.coe_one, map_one]
    exact (left_inv_eq_right_inv hl hr).symm
  -- induction on the order of triviality
  have hind : ∀ n : ℕ, ∀ x ∈ commutator G, ∀ i j, ϖ ^ (n + 1) ∣ ((τ x).1 - 1) i j := by
    intro n
    induction n with
    | zero =>
      intro x hx i j
      have hle : commutator G ≤ ((SpecialLinearGroup.map (residue R)).comp τ).ker := by
        rw [commutator_def, Subgroup.commutator_le]
        exact fun g _ g' _ => MonoidHom.mem_ker.2 (by
          rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
          exact hcomm g g')
      have h1 : Φ ((τ x).1 - 1) = 0 := by
        rw [map_sub, map_one, sub_eq_zero]
        have hker := MonoidHom.mem_ker.1 (hle hx)
        exact congrArg Subtype.val hker
      rw [zero_add, pow_one, ← hres]
      exact congrFun (congrFun h1 i) j
    | succ n ih =>
      set a := ϖ ^ (n + 1) with ha
      have ha0 : a ≠ 0 := pow_ne_zero _ hϖ.ne_zero
      have hcancel : ∀ A B : Matrix (Fin 2) (Fin 2) R, a • A = a • B → A = B :=
        fun A B h => Matrix.ext fun i j => mul_left_cancel₀ ha0 (congrFun (congrFun h i) j)
      have hex : ∀ x ∈ commutator G, ∃ Q : Matrix (Fin 2) (Fin 2) R, (τ x).1 = 1 + a • Q := by
        intro x hx
        choose Q hQ using ih x hx
        refine ⟨Matrix.of Q, ?_⟩
        rw [← sub_eq_iff_eq_add']
        exact Matrix.ext hQ
      choose! Q hQ using hex
      let V := fun x => Φ (Q x)
      have hVadd : ∀ x ∈ commutator G, ∀ y ∈ commutator G, V (x * y) = V x + V y := by
        intro x hx y hy
        have : Q (x * y) = Q x + Q y + a • (Q x * Q y) := hcancel _ _ (add_left_cancel
          (a := (1 : Matrix (Fin 2) (Fin 2) R)) (by
            rw [← hQ _ (mul_mem hx hy), map_mul, SpecialLinearGroup.coe_mul, hQ x hx, hQ y hy]
            simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
              smul_add, smul_smul]
            abel))
        have hz : Φ (a • (Q x * Q y)) = 0 := Matrix.ext fun i j => by
          simpa [Φ] using Or.inl (show residue R a = 0 from
            (hres a).2 (dvd_pow_self _ n.succ_ne_zero))
        simp only [V, this, map_add, hz, add_zero]
      have hVconj : ∀ g, ∀ x ∈ commutator G, ∃ α β : ResidueField R, α * α = 1 ∧
          V (g * x * g⁻¹) = (α • 1 + β • N) * V x * (α • 1 - β • N) := by
        intro g x hx
        obtain ⟨α, β, hαα, h1, h2⟩ := hF g
        have : Q (g * x * g⁻¹) = (τ g).1 * Q x * (τ g⁻¹).1 := hcancel _ _ (add_left_cancel
          (a := (1 : Matrix (Fin 2) (Fin 2) R)) (by
            rw [← hQ _ (Subgroup.Normal.conj_mem inferInstance _ hx g), map_mul, map_mul,
              SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, hQ x hx, mul_add, add_mul,
              mul_one, mul_smul_comm, smul_mul_assoc, ← SpecialLinearGroup.coe_mul (τ g),
              ← map_mul, mul_inv_cancel, map_one, SpecialLinearGroup.coe_one]))
        exact ⟨α, β, hαα, by simp only [V, this, map_mul, h1, h2]⟩
      have hNA : ∀ A, N * (N * A) = 0 := fun A => by rw [← mul_assoc, hN, zero_mul]
      have hsplit : ∀ g, ∀ x ∈ commutator G, ∃ s t : ResidueField R, V (g * x * g⁻¹) =
          V x + s • (N * V x - V x * N) + t • (N * V x * N) := by
        intro g x hx
        obtain ⟨α, β, hαα, h⟩ := hVconj g x hx
        refine ⟨α * β, -(β * β), h.trans ?_⟩
        simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
          smul_sub, smul_add, hαα, one_smul, neg_smul, mul_comm β α]
        abel
      -- three invariant additive maps vanish in turn
      have hE : ∀ x ∈ commutator G, N * V x * N = 0 := by
        intro x hx
        refine Matrix.ext fun i j => eq_zero_of_conj_invariant
          (fun x => (N * V x * N) i j) (fun y hy z hz => ?_) (fun g y hy => ?_) hrank hx
        · simp [hVadd y hy z hz, mul_add, add_mul]
        · obtain ⟨s, t, h⟩ := hsplit g y hy
          simp only [h]
          simp [mul_add, add_mul, mul_sub, mul_assoc, hN, hNA]
      have hD : ∀ x ∈ commutator G, N * V x - V x * N = 0 := by
        intro x hx
        refine Matrix.ext fun i j => eq_zero_of_conj_invariant
          (fun x => (N * V x - V x * N) i j) (fun y hy z hz => ?_) (fun g y hy => ?_) hrank hx
        · simp [hVadd y hy z hz, mul_add, add_mul]
          abel
        · obtain ⟨s, t, h⟩ := hsplit g y hy
          have he : N * (V y * N) = 0 := by rw [← mul_assoc, hE y hy]
          simp only [h]
          simp [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, hN, hNA, he]
      intro x hx i j
      have h0 : V x i j = 0 := eq_zero_of_conj_invariant (fun x => V x i j)
        (fun y hy z hz => by simp [hVadd y hy z hz])
        (fun g y hy => by
          obtain ⟨s, t, h⟩ := hsplit g y hy
          simp [h, hE y hy, hD y hy]) hrank hx
      have h1 : ((τ x).1 - 1) i j = a * Q x i j := by simp [hQ x hx]
      rw [h1, pow_succ, ← ha]
      exact mul_dvd_mul_left _ ((hres _).1 h0)
  refine Subtype.ext (Matrix.ext fun i j => sub_eq_zero.1 (by_contra fun h => ?_))
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h hϖ
  have := hind n x hx i j
  rw [Matrix.sub_apply] at this
  rw [SpecialLinearGroup.coe_one] at hu
  rw [hu, Units.dvd_mul_left, pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit] at this
  omega

/-- If natural numbers are invertible in a local subring, its residue field has characteristic
zero. -/
theorem charZero_residueField {K : Type*} [Field K] [CharZero K] (O : ValuationSubring K)
    (hO : ∀ n : ℕ, n ≠ 0 → (n : K)⁻¹ ∈ O) : CharZero (ResidueField O) := by
  refine charZero_of_inj_zero fun n hn => by_contra fun hn0 => ?_
  have hu : IsUnit (n : O) := by
    refine IsUnit.of_mul_eq_one ⟨_, hO n hn0⟩ (Subtype.ext ?_)
    push_cast
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn0)
  have := hu.map (residue O)
  rw [map_natCast, hn] at this
  exact not_isUnit_zero this

/-- The divisibility for an integral form with a lower left entry `1`, all of whose residual
traces square to `4` or which has a diagonal matrix whose residual trace does not. -/
theorem exists_mul_eq_of_scaled {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CharZero (ResidueField R)] (a b : G) (hab : Commute a b)
    [IsCyclic (G ⧸ (Subgroup.normalClosure {a} ⊔ Subgroup.center G))]
    (hrank : ∀ x y : G, ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ x ^ m * y ^ n ∈ commutator G)
    (τ : G →* SpecialLinearGroup (Fin 2) R)
    (hirr : ∃ g h, (τ (g * h * g⁻¹ * h⁻¹)).1.trace ≠ 2) (hk : ∃ k, (τ k).1 1 0 = 1)
    (hcase : (∀ g, residue R (τ g).1.trace ^ 2 = 4) ∨
      ∃ g, (τ g).1 0 1 = 0 ∧ (τ g).1 1 0 = 0 ∧ residue R (τ g).1.trace ^ 2 ≠ 4) :
    ∃ c : R, c * ((τ a).1.trace ^ 2 - 4) = (τ b).1.trace ^ 2 - 4 := by
  rcases residual_central_or_exists_mul_eq (τ a) (τ b) (hab.map τ) with hc | h
  swap
  · exact h
  exfalso
  set f := (SpecialLinearGroup.map (residue R)).comp τ
  have hcomm : ∀ g g', Commute (f g) (f g') := commute_of_isCyclic f a hc
  obtain ⟨k, hk⟩ := hk
  rcases hcase with hA | ⟨g, h01, h10, hg⟩
  · obtain ⟨g, h, hgh⟩ := hirr
    apply hgh
    rw [eq_one_of_mem_commutator τ hk (hA k) hcomm hrank (x := g * h * g⁻¹ * h⁻¹) (by
        rw [← commutatorElement_def, commutator_def]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)),
      SpecialLinearGroup.coe_one, trace_one, Fintype.card_fin, Nat.cast_ofNat]
  · have e := congrFun (congrFun (congrArg Subtype.val (hcomm k g).eq) 1) 0
    simp [f, mul_apply, Fin.sum_univ_two, h10, hk] at e
    have hd := (τ g).2
    rw [det_fin_two, h01, zero_mul, sub_zero] at hd
    have hd' := congrArg (residue R) hd
    rw [map_mul, map_one] at hd'
    apply hg
    rw [trace_fin_two, map_add, e] at *
    linear_combination 4 * hd'

/-- If the trace discriminant of `σ g` is the square of a unit and `2` is a unit, then `σ` is
conjugate to a representation in which the matrix of `g` is diagonal. -/
theorem exists_diagonal_conj {R : Type*} [CommRing R] [IsLocalRing R] (h2 : IsUnit (2 : R))
    (σ : G →* SpecialLinearGroup (Fin 2) R) (g : G) (w : R)
    (hw : w * w = (σ g).1.trace ^ 2 - 4) (hwu : IsUnit w) :
    ∃ σ' : G →* SpecialLinearGroup (Fin 2) R, (∀ k, (σ' k).1.trace = (σ k).1.trace) ∧
      (σ' g).1 0 1 = 0 ∧ (σ' g).1 1 0 = 0 := by
  obtain ⟨w, hw, hwu, hwd⟩ : ∃ w : R, w * w = (σ g).1.trace ^ 2 - 4 ∧ IsUnit w ∧
      IsUnit (w + ((σ g).1 0 0 - (σ g).1 1 1)) := by
    set d := (σ g).1 0 0 - (σ g).1 1 1
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a := w + d) (b := w - d)
        (by rw [show w + d + (w - d) = 2 * w by ring]; exact h2.mul hwu) with h | h
    · exact ⟨w, hw, hwu, h⟩
    · exact ⟨-w, by rw [neg_mul_neg, hw], hwu.neg, by
        rw [show -w + d = -(w - d) by ring]; exact h.neg⟩
  let P : Matrix (Fin 2) (Fin 2) R :=
    !![w + ((σ g).1 0 0 - (σ g).1 1 1), -(2 * (σ g).1 0 1);
      2 * (σ g).1 1 0, w + ((σ g).1 0 0 - (σ g).1 1 1)]
  have hgdet := (σ g).2
  rw [det_fin_two] at hgdet
  rw [trace_fin_two] at hw
  have hP : IsUnit P.det := by
    have : P.det = 2 * w * (w + ((σ g).1 0 0 - (σ g).1 1 1)) := by
      simp [P, det_fin_two]
      linear_combination -hw - 4 * hgdet
    rw [this]
    exact (h2.mul hwu).mul hwd
  obtain ⟨σ', hσ', hσ'tr⟩ := exists_conj σ P hP
  have hdiag : (2 : R) • (σ' g).1 =
      !![(σ g).1 0 0 + (σ g).1 1 1 + w, 0; 0, (σ g).1 0 0 + (σ g).1 1 1 - w] := by
    have hmul : (2 : R) • ((σ g).1 * P) =
        P * !![(σ g).1 0 0 + (σ g).1 1 1 + w, 0; 0, (σ g).1 0 0 + (σ g).1 1 1 - w] := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [P, mul_apply, Fin.sum_univ_two] <;>
        [linear_combination -hw - 4 * hgdet; ring; ring; linear_combination hw + 4 * hgdet]
    rw [hσ', mul_assoc, ← mul_smul_comm, hmul, ← mul_assoc, nonsing_inv_mul P hP, one_mul]
  refine ⟨σ', hσ'tr, ?_, ?_⟩
  · have := congrFun (congrFun hdiag 0) 1
    simp at this
    exact h2.mul_right_eq_zero.1 this
  · have := congrFun (congrFun hdiag 1) 0
    simp at this
    exact h2.mul_right_eq_zero.1 this

/-- Divisibility in an extension of a valuation ring descends. -/
theorem exists_mul_eq_of_map_mul_eq {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (O : ValuationSubring K) (O' : ValuationSubring L) (hmem : ∀ x, x ∈ O ↔ φ x ∈ O')
    (ι : O →+* O') (hι : ∀ x, (ι x : L) = φ x) (x y : O) (c : O') (hc : c * ι x = ι y) :
    ∃ q ∈ O, q * (x : K) = y := by
  have hcL : (c : L) * φ x = φ y := by
    rw [← hι, ← hι]
    exact congrArg Subtype.val hc
  by_cases hx : (x : K) = 0
  · refine ⟨0, O.zero_mem, ?_⟩
    rw [hx, map_zero, mul_zero] at hcL
    rw [zero_mul, φ.injective (hcL.symm.trans (map_zero φ).symm)]
  · refine ⟨y / x, ?_, div_mul_cancel₀ _ hx⟩
    rw [hmem, map_div₀, ← hcL, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hx)]
    exact c.2

/-- **A cyclic quotient bounds the order of vanishing.** If `a` and `b` commute, the quotient of
`G` by the normal closure of `a` is cyclic modulo the centre, the abelianisation of `G` has rank
at most one, and `ρ` has traces in a discrete valuation
ring `O` of residue characteristic zero and some commutator trace different from `2`, then
`(tr ρ a)² - 4` divides `(tr ρ b)² - 4` in `O`. -/
theorem exists_mul_eq_of_isCyclic {K : Type*} [Field K] [CharZero K] (O : ValuationSubring K)
    [IsDiscreteValuationRing O] (hO : ∀ n : ℕ, n ≠ 0 → (n : K)⁻¹ ∈ O)
    (ρ : G →* SpecialLinearGroup (Fin 2) K) (htr : ∀ k, (ρ k).1.trace ∈ O)
    (hirr : ∃ g h, (ρ (g * h * g⁻¹ * h⁻¹)).1.trace ≠ 2) (a b : G) (hab : Commute a b)
    [IsCyclic (G ⧸ (Subgroup.normalClosure {a} ⊔ Subgroup.center G))]
    (hrank : ∀ x y : G, ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ x ^ m * y ^ n ∈ commutator G) :
    ∃ q ∈ O, q * ((ρ a).1.trace ^ 2 - 4) = (ρ b).1.trace ^ 2 - 4 := by
  obtain ⟨τ, hτ⟩ := exists_integral_form O ρ htr hirr
  have hτirr : ∃ g h, (τ (g * h * g⁻¹ * h⁻¹)).1.trace ≠ 2 := by
    obtain ⟨g, h, hgh⟩ := hirr
    exact ⟨g, h, fun he => hgh (by rw [← hτ, he]; exact coe_ofNat O 2)⟩
  have := charZero_residueField O hO
  by_cases hA : ∀ g, residue O (τ g).1.trace ^ 2 = 4
  · obtain ⟨τ', htr', -, hk⟩ := exists_scaled_form O τ (exists_apply_one_zero_ne_zero τ hτirr)
    obtain ⟨c, hc⟩ := exists_mul_eq_of_scaled a b hab hrank τ'
      (hτirr.imp fun g hg => hg.imp fun h hgh => by rwa [htr']) hk
      (Or.inl fun g => by rw [htr']; exact hA g)
    rw [htr', htr'] at hc
    refine ⟨c, c.2, ?_⟩
    rw [← hτ, ← hτ]
    exact congrArg Subtype.val hc
  push Not at hA
  obtain ⟨g, hg⟩ := hA
  -- adjoin a square root of the discriminant of `g`
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_eq_mul_self
    (algebraMap K (AlgebraicClosure K) (((τ g).1.trace : K) ^ 2 - 4))
  let L := IntermediateField.adjoin K ({w₀} : Set (AlgebraicClosure K))
  have hfin : FiniteDimensional K L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral w₀)
  have hi : (algebraMap K L).Finite := RingHom.finite_algebraMap.2 hfin
  obtain ⟨O', hO', hcomap⟩ :=
    ValuationSubring.exists_isDiscreteValuationRing_comap_eq (algebraMap K L) hi O
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hmem : ∀ x : K, x ∈ O ↔ algebraMap K L x ∈ O' := fun x => by
    rw [← hcomap]; exact ValuationSubring.mem_comap
  have hO'n : ∀ n : ℕ, n ≠ 0 → (n : L)⁻¹ ∈ O' := fun n hn => by
    have := (hmem _).1 (hO n hn)
    rwa [map_inv₀, map_natCast] at this
  have := charZero_residueField O' hO'n
  let ι : O →+* O' := ((algebraMap K L).comp O.subtype).codRestrict O' fun x => (hmem _).1 x.2
  have hloc : IsLocalHom ι := by
    refine ⟨fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := hx.exists_right_inv
    have hy' : algebraMap K L x * (y : L) = 1 := congrArg Subtype.val hy
    have hx0 : (x : K) ≠ 0 := fun h => by simp [h] at hy'
    have hyx : (y : L) = algebraMap K L (x : K)⁻¹ := by
      rw [map_inv₀]; exact eq_inv_of_mul_eq_one_right hy'
    exact IsUnit.of_mul_eq_one ⟨_, (hmem _).2 (hyx ▸ y.2)⟩ (Subtype.ext (mul_inv_cancel₀ hx0))
  let σ : G →* SpecialLinearGroup (Fin 2) O' := (SpecialLinearGroup.map ι).comp τ
  have hσtr : ∀ k, (σ k).1.trace = ι (τ k).1.trace := fun k => by
    simp [σ, trace_fin_two]
  obtain ⟨w, hw⟩ : ∃ w : O', w * w = (σ g).1.trace ^ 2 - 4 := by
    set v : L := ⟨w₀, IntermediateField.mem_adjoin_simple_self K w₀⟩
    have hv : v * v = (((σ g).1.trace ^ 2 - 4 : O') : L) := by
      rw [hσtr, ← map_ofNat ι 4, ← map_pow, ← map_sub]
      apply Subtype.ext
      change w₀ * w₀ = algebraMap K (AlgebraicClosure K) (((τ g).1.trace ^ 2 - 4 : O) : K)
      rw [← hw₀]
      congr 1
    refine ⟨⟨v, ?_⟩, Subtype.ext hv⟩
    rcases O'.mem_or_inv_mem v with h | h
    · exact h
    · by_cases hv0 : v = 0
      · rw [hv0]; exact O'.zero_mem
      · have := O'.mul_mem _ _ ((σ g).1.trace ^ 2 - 4).2 h
        rwa [← hv, mul_assoc, mul_inv_cancel₀ hv0, mul_one] at this
  have hgu : residue O' (σ g).1.trace ^ 2 ≠ 4 := by
    intro h
    apply hg
    have h4 : ¬IsUnit ((σ g).1.trace ^ 2 - 4) := by
      rw [← mem_nonunits_iff, ← mem_maximalIdeal, ← residue_eq_zero_iff, map_sub, map_pow, h,
        map_ofNat, sub_self]
    rw [← sub_eq_zero, ← map_ofNat (residue O) 4, ← map_pow, ← map_sub, residue_eq_zero_iff,
      mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    apply h4
    have := hu.map ι
    rwa [map_sub, map_pow, map_ofNat, ← hσtr] at this
  have hwu : IsUnit w := isUnit_of_mul_isUnit_left (x := w) (y := w) (by
    rw [hw]
    by_contra h
    apply hgu
    rw [← sub_eq_zero, ← map_ofNat (residue O') 4, ← map_pow, ← map_sub, residue_eq_zero_iff]
    exact h)
  have h2 : IsUnit (2 : O') := IsUnit.of_mul_eq_one ⟨_, hO'n 2 two_ne_zero⟩
    (Subtype.ext (by push_cast; rw [coe_ofNat]; norm_num))
  obtain ⟨σ', hσ'tr, hzero⟩ := exists_diagonal_conj h2 σ g w hw hwu
  have hσirr : ∃ x y, (σ' (x * y * x⁻¹ * y⁻¹)).1.trace ≠ 2 := by
    obtain ⟨x, y, hxy⟩ := hτirr
    refine ⟨x, y, fun he => hxy (Subtype.ext ?_)⟩
    rw [hσ'tr, hσtr, ← map_ofNat ι 2] at he
    exact congrArg Subtype.val
      (Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val he)) :
        (τ (x * y * x⁻¹ * y⁻¹)).1.trace = 2)
  obtain ⟨τ', htr', hkeep, hk⟩ := exists_scaled_form O' σ' (exists_apply_one_zero_ne_zero σ' hσirr)
  obtain ⟨c, hc⟩ := exists_mul_eq_of_scaled a b hab hrank τ'
    (hσirr.imp fun x hx => hx.imp fun y hxy => by rwa [htr']) hk (Or.inr ⟨g, by
    rw [hkeep g hzero.2 hzero.1]
    exact ⟨hzero.1, hzero.2, by rw [hσ'tr]; exact hgu⟩⟩)
  rw [htr', htr', hσ'tr, hσ'tr, hσtr, hσtr] at hc
  rw [← map_ofNat ι 4, ← map_pow, ← map_pow, ← map_sub, ← map_sub] at hc
  obtain ⟨q, hq, hqeq⟩ :=
    exists_mul_eq_of_map_mul_eq (algebraMap K L) O O' hmem ι (fun _ => rfl) _ _ c hc
  refine ⟨q, hq, ?_⟩
  push_cast at hqeq
  rwa [hτ, hτ, coe_ofNat] at hqeq

end Manifold3.CyclicSurgery
