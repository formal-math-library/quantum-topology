/-
Independence of the monomials in elements with the bracket of the torus.
-/
import Canon.Lemmas.SkeinStructure.Independence.HankelShift
import Canon.Lemmas.SkeinStructure.Independence.SeparatedRows

/-!
# Independence of monomials

Let operators `P x`, `x ∈ ℤ²`, have the bracket `[P x, P y] = (s ^ D - s ^ (-D)) P (x + y)`, let
`P (1, 0)` send `e μ` to the sum of the `e ν` with a box more and let `P (0, 1)` multiply `e μ` by
`α + β ∑ q ^ content`, the `e μ` independent.  Then the monomials of different multisets of
non-zero vectors are independent.  The Hankel shift moves a relation into the positive quadrant,
where the operators are row operators on separated rows: there the part which lengthens each of
`L` rows gives the symmetrisation of the top part of the relation.

## Main results

* `SkeinStructure.IsFockAction.linearIndependent_monomial`: independence.
* `SkeinStructure.IsFockAction.linearIndependent_sorted`: independence of the ordered monomials.
-/

noncomputable section

namespace SkeinStructure

open EllipticHall

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {L : ℕ}
  (s q : Kˣ) {P : ℤ × ℤ → Module.End K V} {e : YoungDiagram → V} {α β : K}

/-- The hypotheses on operators with the bracket of the torus acting on a family of vectors indexed
by diagrams: the sum over the added boxes, and the sum of the powers of the contents. -/
structure IsFockAction (P : ℤ × ℤ → Module.End K V) (e : YoungDiagram → V) (α β : K) : Prop where
  /-- The parameter `s` has infinite order. -/
  s_order : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1
  /-- The parameter `q` has infinite order. -/
  q_order : ∀ n : ℤ, n ≠ 0 → (q ^ n : Kˣ) ≠ 1
  /-- The content sum is not constant. -/
  coeff_ne_zero : β ≠ 0
  /-- The bracket. -/
  bracket : ∀ x y, P x * P y - P y * P x = qDiff s (det x y) • P (x + y)
  /-- The vectors are independent. -/
  independent : LinearIndependent K e
  /-- The longitude adds a box. -/
  apply_longitude : ∀ μ : YoungDiagram, P (1, 0) (e μ) = ∑ ν ∈ μ.upperCovers, e ν
  /-- The meridian multiplies by the content sum. -/
  apply_meridian : ∀ μ : YoungDiagram, P (0, 1) (e μ) =
    (α + β * ∑ a ∈ μ.cells, ((q ^ ((a.2 : ℤ) - a.1) : Kˣ) : K)) • e μ

/-- The value `q ^ (c - i)` of a box in column `c` of row `i`. -/
def boxValue (i : Fin L) (c : ℕ) : K :=
  ((q ^ ((c : ℤ) - i) : Kˣ) : K)

/-- The value of a box further to the right. -/
theorem boxValue_add (i : Fin L) (c m : ℕ) :
    boxValue q i (c + m) = boxValue q i c * (q : K) ^ m := by
  rw [boxValue, boxValue, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
    ← zpow_add]
  push_cast
  ring_nf

variable {s q}

/-- The vectors of the first quadrant act as row operators. -/
theorem IsFockAction.exists_isRowOp (h : IsFockAction s q P e α β) (m n : ℕ) :
    ∃ κ : K, κ ≠ 0 ∧ IsRowOp e (P (((m + 1 : ℕ) : ℤ), ((n + 1 : ℕ) : ℤ))) (m + 1)
      (fun (i : Fin L) c => κ * boxValue q i c ^ (n + 1)) := by
  have hA := isRowOp_cover (e := e) (L := L) (P (1, 0)) h.apply_longitude
  have hB := isRowOp_content (e := e) (L := L) (P (0, 1)) q α β h.apply_meridian
  have hd1 := qDiff_ne_zero s h.s_order one_ne_zero
  have hq : ∀ k : ℕ, 0 < k → (q : K) ^ k ≠ 1 := fun k hk he =>
    h.q_order k (by omega) (Units.ext (by simpa using he))
  induction m with
  | zero =>
    induction n with
    | zero =>
      refine ⟨(qDiff s 1)⁻¹ * -β, mul_ne_zero (inv_ne_zero hd1) (neg_ne_zero.2 h.coeff_ne_zero), ?_⟩
      have hc := (hA.commutator hB (c := fun i c => -β * boxValue q i c) fun i c => by
        simp only [boxValue, Finset.sum_range_succ]
        ring).smul (qDiff s 1)⁻¹
          (b := fun i c => (qDiff s 1)⁻¹ * -β * boxValue q i c ^ (0 + 1)) fun i c => by ring
      convert hc using 1
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
          sub_sub_sub_cancel_right,
        h.bracket, smul_smul, show det (1, 0) (0, 1) = 1 from rfl, inv_mul_cancel₀ hd1, one_smul]
      rfl
    | succ n ih =>
      obtain ⟨κ, hκ, hC⟩ := ih
      refine ⟨(qDiff s 1)⁻¹ * -(κ * β), mul_ne_zero (inv_ne_zero hd1)
        (neg_ne_zero.2 (mul_ne_zero hκ h.coeff_ne_zero)), ?_⟩
      have hc := (hC.commutator hB (c := fun i c => -(κ * β) * boxValue q i c ^ (n + 1 + 1))
        fun i c => by
          simp only [boxValue, add_zero, Finset.sum_range_succ, pow_succ]
          ring).smul (qDiff s 1)⁻¹
            (b := fun i c => (qDiff s 1)⁻¹ * -(κ * β) * boxValue q i c ^ (n + 1 + 1)) fun i c => by
            ring
      convert hc using 1
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
          sub_sub_sub_cancel_right,
        h.bracket, smul_smul]
      rw [show det (((0 + 1 : ℕ) : ℤ), ((n + 1 : ℕ) : ℤ)) (0, 1) = 1 by simp [det],
        inv_mul_cancel₀ hd1, one_smul]
      congr 1
  | succ m ih =>
    obtain ⟨κ, hκ, hC⟩ := ih
    have hd := qDiff_ne_zero s h.s_order (show (((n + 1 : ℕ) : ℤ)) ≠ 0 by omega)
    refine ⟨(qDiff s ((n + 1 : ℕ) : ℤ))⁻¹ * (κ * (1 - (q : K) ^ (n + 1))), mul_ne_zero
      (inv_ne_zero hd) (mul_ne_zero hκ (sub_ne_zero.2 (hq _ n.succ_pos).symm)), ?_⟩
    have hc := (hA.commutator hC
      (c := fun i c => κ * (1 - (q : K) ^ (n + 1)) * boxValue q i c ^ (n + 1)) fun i c => by
        rw [boxValue_add, mul_pow, pow_one]
        ring).smul (qDiff s ((n + 1 : ℕ) : ℤ))⁻¹
          (b := fun i c => (qDiff s ((n + 1 : ℕ) : ℤ))⁻¹ * (κ * (1 - (q : K) ^ (n + 1))) *
            boxValue q i c ^ (n + 1)) fun i c => by ring
    convert hc using 1
    · rw [h.bracket, smul_smul, show det (1, 0) (((m + 1 : ℕ) : ℤ), ((n + 1 : ℕ) : ℤ)) =
        ((n + 1 : ℕ) : ℤ) by simp [det], inv_mul_cancel₀ hd, one_smul]
      congr 1
      simp [Prod.ext_iff]
      ring
    · ring

/-- A product of letters of the quadrant on separated rows: the terms which lengthen different rows
multiply the coefficients of the letters. -/
theorem exists_prod_apply (κ : ℤ × ℤ → K)
    (hκ : ∀ x : ℤ × ℤ, 0 < x.1 → 0 < x.2 → IsRowOp e (P x) x.1.toNat
      (fun (i : Fin L) c => κ x * boxValue q i c ^ x.2.toNat))
    {r : ℕ} (x : Fin r → ℤ × ℤ) (hx : ∀ k, 0 < (x k).1 ∧ 0 < (x k).2) {lam : Fin L → ℕ}
    (hl : Gap (∑ k, (x k).1.toNat) lam) :
    ∃ C : (Fin r → Fin L) → K,
      (∀ f, Function.Injective f →
        C f = ∏ k, κ (x k) * boxValue q (f k) (lam (f k)) ^ (x k).2.toNat) ∧
      (List.ofFn (P ∘ x)).prod (e (rowsDiagram lam)) -
        ∑ f, C f • e (rowsDiagram (lam + ∑ k, Pi.single (f k) (x k).1.toNat)) ∈
        tallSpan (K := K) e L := by
  induction r with
  | zero => exact ⟨fun _ => 1, fun f _ => by simp, by simp⟩
  | succ r ih =>
    have hsplit := Fin.sum_univ_succ fun k => (x k).1.toNat
    obtain ⟨C, hC, hmem⟩ := ih (x ∘ Fin.succ) (fun k => hx k.succ)
      (hl.mono (by rw [hsplit]; exact Nat.le_add_left _ _))
    let d : (Fin r → Fin L) → Fin L → ℕ := fun f => ∑ k, Pi.single (f k) (x k.succ).1.toNat
    have hd : ∀ f, Gap (x 0).1.toNat (lam + d f) := fun f =>
      Gap.add (h := ∑ k : Fin r, (x k.succ).1.toNat) (by rw [← hsplit]; exact hl) fun i => by
        simp only [d, Finset.sum_apply]
        exact Finset.sum_le_sum fun k _ => by
          rcases eq_or_ne i (f k) with rfl | hne <;> simp [*]
    refine ⟨fun f => C (Fin.tail f) *
      (κ (x 0) * boxValue q (f 0) ((lam + d (Fin.tail f)) (f 0)) ^ (x 0).2.toNat),
      fun f hf => ?_, ?_⟩
    · have h0 : d (Fin.tail f) (f 0) = 0 := by
        simp only [d, Finset.sum_apply]
        exact Finset.sum_eq_zero fun k _ => Pi.single_eq_of_ne
          (fun he => Fin.succ_ne_zero k (hf he).symm) _
      simp only [Pi.add_apply, h0, add_zero, Fin.prod_univ_succ,
        hC (Fin.tail f) (hf.comp (Fin.succ_injective _))]
      rw [mul_comm]
      rfl
    · have hop := hκ (x 0) (hx 0).1 (hx 0).2
      have key := add_mem (hop.map_tall _ hmem) (sum_mem fun f (_ : f ∈ Finset.univ) =>
        Submodule.smul_mem _ (C f) (hop.apply_rows _ (hd f)))
      simp only [Function.comp_apply] at key
      rw [List.ofFn_succ, List.prod_cons, Module.End.mul_apply,
        ← (Fin.consEquiv fun _ => Fin L).sum_comp, Fintype.sum_prod_type_right]
      convert key using 1
      simp only [map_sub, map_sum, map_smul, smul_sub, Finset.smul_sum, smul_smul,
        Finset.sum_sub_distrib, Fin.consEquiv_apply, Fin.cons_zero, Fin.sum_univ_succ,
        Fin.cons_succ, Function.comp_apply, d, add_assoc]
      simp only [add_comm (Pi.single _ (x 0).1.toNat : Fin L → ℕ)]
      rw [← add_sub_assoc, sub_add_cancel]
      rfl

/-- The sum over the orders of the letters. -/
def symmetrize : Words K L →ₗ[K] Words K L :=
  ∑ σ : Equiv.Perm (Fin L), Finsupp.lmapDomain K K fun x => x ∘ σ

/-- The symmetrisation commutes with the Hankel operator. -/
theorem symmetrize_hankelShift (j : ℤ) (M : ℕ) (g : Words K L) :
    symmetrize (hankelShift s j L M g) = hankelShift s j L M (symmetrize g) := by
  simp only [symmetrize, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => map_hankelOp _ _ _ (fun k f => ?_) L M g
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single x c =>
    simp only [shift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.linearCombination_single, map_smul, Finsupp.mapDomain_finsetSum,
      Finsupp.smul_single]
    congr 1
    refine Eq.symm (Fintype.sum_equiv σ _ _ fun i => ?_)
    congr 1
    funext l
    simp [Pi.single_apply, σ.injective.eq_iff]

/-- The symmetrisation of a combination of words of the quadrant that acts as zero is zero. -/
theorem IsFockAction.symmetrize_eq_zero (h : IsFockAction s q P e α β) (g : Words K L)
    (hg : ∀ x, g x ≠ 0 → ∀ i, 0 < (x i).1 ∧ 0 < (x i).2) (h0 : wordEval P g = 0) :
    symmetrize g = 0 := by
  classical
  choose κ₀ hκ₀ hop₀ using h.exists_isRowOp (L := L)
  let κ : ℤ × ℤ → K := fun x => κ₀ (x.1.toNat - 1) (x.2.toNat - 1)
  have hκ : ∀ x : ℤ × ℤ, 0 < x.1 → 0 < x.2 → IsRowOp e (P x) x.1.toNat
      (fun (i : Fin L) c => κ x * boxValue q i c ^ x.2.toNat) := by
    rintro ⟨a, b⟩ ha hb
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, a = ((m + 1 : ℕ) : ℤ) := ⟨a.toNat - 1, by grind⟩
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = ((n + 1 : ℕ) : ℤ) := ⟨b.toNat - 1, by grind⟩
    simpa [κ] using hop₀ m n
  set S : Words K L := symmetrize g with hS
  have hSpos : ∀ y, S y ≠ 0 → ∀ i, 0 < (y i).1 ∧ 0 < (y i).2 := by
    intro y hy i
    simp only [hS, symmetrize, LinearMap.sum_apply, Finsupp.finsetSum_apply,
      Finsupp.lmapDomain_apply] at hy
    obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1
      (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hσ))
    exact hg x (Finsupp.mem_support_iff.1 hx) (σ i)
  ext y₀
  by_contra hy₀
  rw [Finsupp.zero_apply] at hy₀
  let μ : Fin L → ℕ := fun i => (y₀ i).1.toNat
  let T := S.support.filter fun y => (fun i => (y i).1.toNat) = μ
  let B : ℕ := 1 + ∑ y ∈ T, ∑ i, (y i).2.toNat
  let G : ℕ := ∑ i, μ i + ∑ x ∈ g.support, ∑ k, (x k).1.toNat
  let base : Fin L → ℕ := fun i => (G + 1) * (L - i)
  let wt : Fin L → ℕ := fun i => B ^ (L - 1 - i : ℕ)
  let lam : ℕ → Fin L → ℕ := fun k i => base i + k * wt i
  have hgap : ∀ k, Gap G (lam k) := by
    intro k a b hab
    have h1 : k * wt b ≤ k * wt a :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    obtain ⟨d, hd⟩ : ∃ d, L - (a : ℕ) = L - b + 1 + d := ⟨b - a - 1, by omega⟩
    simp only [lam, base, hd, mul_add, mul_one]
    omega
  let F : (Fin L → ℕ) → (Fin L → ℤ × ℤ) → K := fun l y =>
    if (fun i => (y i).1.toNat) = μ then ∏ i, κ (y i) * boxValue q i (l i) ^ (y i).2.toNat else 0
  have hzero : ∀ k, ∑ y ∈ T, S y * ∏ i, κ (y i) * boxValue q i (lam k i) ^ (y i).2.toNat = 0 := by
    intro k
    have hμ : Antitone (lam k + μ) := (((hgap k).mono (h := 0 + ∑ i, μ i) (by omega)).add
      fun i => Finset.single_le_sum (fun i _ => Nat.zero_le (μ i)) (Finset.mem_univ i)).antitone
    obtain ⟨φ, hφ0, hφ⟩ := exists_coordinate h.independent hμ
    have hval : ∀ x ∈ g.support, φ ((List.ofFn (P ∘ x)).prod (e (rowsDiagram (lam k)))) =
        ∑ σ : Equiv.Perm (Fin L), F (lam k) (x ∘ σ) := by
      intro x hx
      have hxp := hg x (Finsupp.mem_support_iff.1 hx)
      have hsum : ∑ l, (x l).1.toNat ≤ G := le_add_left (Finset.single_le_sum
        (f := fun x : Fin L → ℤ × ℤ => ∑ k, (x k).1.toNat) (fun _ _ => Nat.zero_le _) hx)
      obtain ⟨C, hC, hmem⟩ := exists_prod_apply κ hκ x hxp ((hgap k).mono hsum)
      rw [sub_eq_zero.1 ((map_sub φ _ _).symm.trans (hφ0 _ hmem)), map_sum]
      have hant : ∀ f : Fin L → Fin L,
          Antitone (lam k + ∑ l, Pi.single (f l) (x l).1.toNat) := fun f =>
        (((hgap k).mono (h := 0 + G) (by omega)).add fun i => by
          rw [Finset.sum_apply]
          exact le_trans (Finset.sum_le_sum fun l _ => by
            rcases eq_or_ne i (f l) with rfl | hne <;> simp [*]) hsum).antitone
      simp only [map_smul, hφ _ (hant _), smul_eq_mul, mul_ite, mul_one, mul_zero, add_right_inj,
        ← Finset.sum_filter]
      refine Eq.trans ?_ (Finset.sum_filter (fun σ : Equiv.Perm (Fin L) =>
        (fun i => (x (σ i)).1.toNat) = μ) (fun σ : Equiv.Perm (Fin L) =>
          ∏ i, κ (x (σ i)) * boxValue q i (lam k i) ^ (x (σ i)).2.toNat))
      have hbij : ∀ f : Fin L → Fin L, ∑ l, Pi.single (f l) (x l).1.toNat = μ →
          Function.Bijective f := fun f hf => Finite.surjective_iff_bijective.1 fun i => by
        by_contra! hne
        have hpos : 0 < μ i := by
          have := (hSpos y₀ hy₀ i).1
          simp only [μ]
          omega
        rw [← hf, Finset.sum_apply,
          Finset.sum_eq_zero fun l _ => Pi.single_eq_of_ne (hne l).symm _] at hpos
        exact lt_irrefl _ hpos
      have hdisp : ∀ σ : Equiv.Perm (Fin L), ∑ l, Pi.single (σ.symm l) (x l).1.toNat =
          fun i => (x (σ i)).1.toNat := fun σ => by
        funext i
        rw [Finset.sum_apply, Finset.sum_eq_single (σ i) (fun l _ hl => Pi.single_eq_of_ne
          (fun he => hl (by rw [he, Equiv.apply_symm_apply])) _) (by simp)]
        simp
      refine Finset.sum_bij'
        (fun f hf => (Equiv.ofBijective f (hbij f (Finset.mem_filter.1 hf).2)).symm)
        (fun σ _ => ⇑σ.symm) (fun f hf => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        (fun σ hσ => Finset.mem_filter.2
          ⟨Finset.mem_univ _, (hdisp σ).trans (Finset.mem_filter.1 hσ).2⟩)
        (fun f hf => by simp) (fun σ _ => Equiv.ext fun a => by
          rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply, Equiv.symm_apply_apply]) fun f hf => ?_
      · rw [← hdisp]
        simpa using (Finset.mem_filter.1 hf).2
      · rw [hC f (hbij f (Finset.mem_filter.1 hf).2).injective]
        exact Fintype.prod_equiv (Equiv.ofBijective f (hbij f (Finset.mem_filter.1 hf).2)) _ _
          fun a => by simp only [Equiv.symm_apply_apply]; rfl
    have h1 : Finsupp.linearCombination K (F (lam k)) S = 0 := by
      have h2 := congrArg (fun A : Module.End K V => φ (A (e (rowsDiagram (lam k))))) h0
      simp only [wordEval, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
        LinearMap.smul_apply, map_sum, map_smul, LinearMap.zero_apply, map_zero] at h2
      simp only [hS, symmetrize, LinearMap.sum_apply, map_sum, Finsupp.lmapDomain_apply,
        Finsupp.linearCombination_mapDomain]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum]
      rw [Finset.sum_comm]
      refine Eq.trans (Finset.sum_congr rfl fun x hx => ?_) h2
      rw [hval x hx, Finset.smul_sum]
      rfl
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, F, T, Finset.sum_filter] using h1
  let ν : (Fin L → ℤ × ℤ) → ℕ := fun y => ∑ i, (y i).2.toNat * wt i
  let c : (Fin L → ℤ × ℤ) → K := fun y =>
    S y * ∏ i, κ (y i) * boxValue q i (base i) ^ (y i).2.toNat
  have hgeo : ∀ k, ∑ y ∈ T, c y * ((q : K) ^ ν y) ^ k = 0 := by
    intro k
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) (hzero k)
    simp only [c, lam, boxValue_add, mul_assoc, ν, ← pow_mul, Finset.sum_mul]
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, mul_assoc]
    congr 3
    ring
  have hνinj : ∀ a ∈ T, ∀ b ∈ T, ν a = ν b → a = b := by
    intro a ha b hb hab
    have hlt : ∀ y ∈ T, ∀ i, (y i).2.toNat < B := fun y hy i => by
      have h1 := Finset.single_le_sum (f := fun i => (y i).2.toNat) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      have h2 := Finset.single_le_sum (f := fun y : Fin L → ℤ × ℤ => ∑ i, (y i).2.toNat)
        (fun _ _ => Nat.zero_le _) hy
      simp only [B]
      omega
    let digits : ∀ y ∈ T, Fin L → Fin B := fun y hy i => ⟨(y i.rev).2.toNat, hlt y hy _⟩
    have hν : ∀ y (hy : y ∈ T), ν y = finFunctionFinEquiv (digits y hy) := fun y hy => by
      rw [finFunctionFinEquiv_apply]
      refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
      simp only [digits, wt, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
      congr 2
      omega
    rw [hν a ha, hν b hb] at hab
    have hdig := finFunctionFinEquiv.injective (Fin.ext hab)
    funext i
    obtain ⟨hSa, hma⟩ := Finset.mem_filter.1 ha
    obtain ⟨hSb, hmb⟩ := Finset.mem_filter.1 hb
    have h1 : (a i).1.toNat = (b i).1.toNat := (congrFun hma i).trans (congrFun hmb i).symm
    have h2 : (a i).2.toNat = (b i).2.toNat := by
      have := congrArg Fin.val (congrFun hdig i.rev)
      simpa [digits] using this
    have ha' := hSpos a (Finsupp.mem_support_iff.1 hSa) i
    have hb' := hSpos b (Finsupp.mem_support_iff.1 hSb) i
    exact Prod.ext (by omega) (by omega)
  have hpow : Function.Injective fun k : ℕ => (q : K) ^ k := fun a b hab => by
    by_contra hne
    refine h.q_order ((a : ℤ) - b) (by omega) ?_
    rw [zpow_sub, zpow_natCast, zpow_natCast, mul_inv_eq_one]
    exact Units.ext (by simpa using hab)
  have hv := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (f := fun a => (q : K) ^ ν (T.equivFin.symm a).1) (v := fun a => c (T.equivFin.symm a).1)
    (fun a b hab => T.equivFin.symm.injective (Subtype.ext
      (hνinj _ (T.equivFin.symm a).2 _ (T.equivFin.symm b).2 (hpow hab))))
    (fun k => by
      rw [← T.equivFin.sum_comp]
      simp only [Equiv.symm_apply_apply]
      rw [Finset.sum_coe_sort T fun y => c y * ((q : K) ^ ν y) ^ (k : ℕ)]
      exact hgeo k)
  have hy₀T : y₀ ∈ T := Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hy₀, rfl⟩
  have hc := congrFun hv (T.equivFin ⟨y₀, hy₀T⟩)
  simp only [Equiv.symm_apply_apply, Pi.zero_apply, c, mul_eq_zero, hy₀, false_or,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] at hc
  obtain ⟨i, hi⟩ := hc
  rcases hi with hi | hi
  · exact hκ₀ _ _ hi
  · exact pow_ne_zero _ (Units.ne_zero _) hi

/-- **Independence.** The monomials of lists of non-zero vectors no two of which are permutations
of each other are linearly independent. -/
theorem IsFockAction.linearIndependent_monomial [CharZero K] (h : IsFockAction s q P e α β)
    {ι : Type*}
    (l : ι → List (ℤ × ℤ)) (hl0 : ∀ i, (0 : ℤ × ℤ) ∉ l i)
    (hperm : ∀ i i', (l i).Perm (l i') → i = i') :
    LinearIndependent K fun i => ((l i).map P).prod := by
  classical
  rw [linearIndependent_iff']
  intro I a hI
  by_contra! hne
  obtain ⟨i₀, hi₀, hmax⟩ := (I.filter fun i => a i ≠ 0).exists_max_image (fun i => (l i).length)
    (by obtain ⟨i, hi, hai⟩ := hne; exact ⟨i, Finset.mem_filter.2 ⟨hi, hai⟩⟩)
  obtain ⟨hiI, hai⟩ := Finset.mem_filter.1 hi₀
  set n₀ := (l i₀).length
  let tup : ∀ n : ℕ, ι → Fin n → ℤ × ℤ := fun n i k => (l i).getD k 0
  let top := I.filter fun i => (l i).length = n₀
  let bd : ℕ := ∑ i ∈ top, ∑ k, ((tup n₀ i k).1.natAbs + (tup n₀ i k).2.natAbs)
  let j : ℤ := (bd : ℤ) + 1
  let M : ℕ := bd + 1
  have hofFn : ∀ i, List.ofFn (tup (l i).length i) = l i := fun i =>
    List.ext_getElem (by simp) fun k h1 h2 => by simp [tup, List.getD_eq_getElem?_getD]
  have hprod : ∀ i, wordEval P (Finsupp.single (tup (l i).length i) (1 : K)) =
      ((l i).map P).prod := fun i => by
    rw [wordEval_single, one_smul, ← List.map_ofFn, hofFn]
  let f : Words K n₀ := ∑ i ∈ top, a i • Finsupp.single (tup n₀ i) 1
  have hf : wordEval P (hankelShift s j n₀ M f) = 0 := by
    let Θ : Module.End K (Module.End K V) := hankelOp (fun k =>
      LinearMap.mulLeft K (P (direction j k)) - LinearMap.mulRight K (P (direction j k))) n₀ M
    have hterm : ∀ i ∈ I, (if (l i).length = n₀ then
        a i • wordEval P (hankelShift s j n₀ M (Finsupp.single (tup n₀ i) 1)) else 0) =
        Θ (a i • ((l i).map P).prod) := by
      intro i hi
      rw [map_smul, ← hprod, ← wordEval_hankelShift s j h.bracket]
      split_ifs with hlen
      · rw [← hlen]
      · rcases eq_or_ne (a i) 0 with h0 | h0
        · rw [h0, zero_smul]
        · have := lt_of_le_of_ne (hmax i (Finset.mem_filter.2 ⟨hi, h0⟩)) hlen
          rw [hankelShift_eq_zero_of_lt s j this, map_zero, smul_zero]
    simp only [f, map_sum, top, Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_)
      ((map_sum Θ _ _).symm.trans ((congrArg Θ hI).trans (map_zero Θ)))
    rw [← hterm i hi]
    split_ifs with hlen <;>
      simp only [← map_smul, Finsupp.smul_single_one, map_zero]
  have hbd : ∀ i ∈ top, ∀ k, (tup n₀ i k).1.natAbs + (tup n₀ i k).2.natAbs ≤ bd := fun i hi k =>
    le_trans (Finset.single_le_sum (f := fun k => (tup n₀ i k).1.natAbs + (tup n₀ i k).2.natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
      (Finset.single_le_sum (f := fun i => ∑ k, ((tup n₀ i k).1.natAbs + (tup n₀ i k).2.natAbs))
        (fun _ _ => Nat.zero_le _) hi)
  have hpos : ∀ y, hankelShift s j n₀ M f y ≠ 0 → ∀ k, 0 < (y k).1 ∧ 0 < (y k).2 := by
    intro y hy k
    simp only [f, map_sum, map_smul, Finsupp.finsetSum_apply] at hy
    obtain ⟨i, hi, hiy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    obtain ⟨hoff, hge⟩ := le_of_hankelShift_ne_zero s j (M := M) (x := tup n₀ i) (y := y)
      (fun h0 => hiy (by simp [h0])) k
    have := hbd i hi k
    simp only [offset, j, M] at hoff hge
    refine ⟨by omega, ?_⟩
    have h2 : 0 ≤ ((bd : ℤ) + 1) * ((y k).1 - (tup n₀ i k).1 - (bd + 1)) :=
      mul_nonneg (by omega) (by push_cast at hge; omega)
    have h3 : -(bd : ℤ) ≤ (tup n₀ i k).2 := by omega
    nlinarith
  have hsym : symmetrize f = 0 := by
    refine hankelShift_eq_zero_imp s j h.s_order (M := M) (fun y hy k => ?_)
      ((symmetrize_hankelShift j M f).symm.trans (h.symmetrize_eq_zero _ hpos hf))
    simp only [symmetrize, LinearMap.sum_apply, Finsupp.finsetSum_apply,
      Finsupp.lmapDomain_apply] at hy
    obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1
      (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hσ))
    simp only [f, Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hx
    obtain ⟨i, hi, hix⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain rfl : tup n₀ i = x := by
      by_contra hne
      exact hix (by simp [Finsupp.single_eq_of_ne' hne])
    intro ho
    simp only [Function.comp_apply] at ho
    have hlen := (Finset.mem_filter.1 hi).2
    have hmem : tup n₀ i (σ k) ∈ l i := by
      have := hofFn i
      rw [hlen] at this
      rw [← this, List.mem_ofFn]
      exact ⟨_, rfl⟩
    have hb := hbd i hi (σ k)
    refine hl0 i ?_
    have hz : tup n₀ i (σ k) = 0 := by
      simp only [offset, j] at ho
      have h1 : (tup n₀ i (σ k)).1 = 0 := by
        by_contra h1
        have := congrArg Int.natAbs (sub_eq_zero.1 ho)
        rw [Int.natAbs_mul] at this
        have h3 : ((bd : ℤ) + 1).natAbs = bd + 1 := by omega
        have h4 : 1 ≤ (tup n₀ i (σ k)).1.natAbs := Int.natAbs_pos.2 h1
        rw [h3] at this
        nlinarith
      rw [h1] at ho
      exact Prod.ext h1 (by simpa using ho)
    rwa [hz] at hmem
  have hcoef := DFunLike.congr_fun hsym (tup n₀ i₀)
  simp only [f, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Finsupp.zero_apply] at hcoef
  rw [Finset.sum_eq_single i₀] at hcoef
  · simp only [symmetrize, LinearMap.sum_apply, Finsupp.finsetSum_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.single_apply, smul_eq_mul, mul_eq_zero, hai, false_or,
      Finset.sum_boole, Nat.cast_eq_zero, Finset.card_eq_zero] at hcoef
    exact (hcoef ▸ Finset.notMem_empty (1 : Equiv.Perm (Fin n₀)))
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
  · intro i hi hii
    simp only [symmetrize, LinearMap.sum_apply, Finsupp.finsetSum_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => Finsupp.single_eq_of_ne ?_)
    intro he
    refine hii (hperm i i₀ ?_)
    have h1 := hofFn i
    rw [(Finset.mem_filter.1 hi).2] at h1
    rw [← h1, ← hofFn i₀, he]
    exact (Equiv.Perm.ofFn_comp_perm σ _).symm
  · intro hn
    exact (hn (Finset.mem_filter.2 ⟨hiI, rfl⟩)).elim

/-- The monomials ordered by an antisymmetric relation are linearly independent. -/
theorem IsFockAction.linearIndependent_sorted [CharZero K] (h : IsFockAction s q P e α β)
    (r : ℤ × ℤ → ℤ × ℤ → Prop) [Std.Antisymm r] :
    LinearIndependent K fun l : {l : List (ℤ × ℤ) // l.Pairwise r ∧ (0 : ℤ × ℤ) ∉ l} =>
      (l.1.map P).prod :=
  IsFockAction.linearIndependent_monomial
    (ι := {l : List (ℤ × ℤ) // l.Pairwise r ∧ (0 : ℤ × ℤ) ∉ l})
    h Subtype.val (fun l => l.2.2) (fun a b hab =>
      Subtype.ext (List.Perm.eq_of_pairwise (le := r)
        (fun x y _ _ hxy hyx => Std.Antisymm.antisymm x y hxy hyx) a.2.1 b.2.1 hab))

end SkeinStructure
