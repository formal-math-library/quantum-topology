/-
The full twist on the singular vectors of a tensor power of a simple module.
-/
import Canon.Lemmas.QuantumInvariant.TorusKnot.BlockCrossing
import Canon.Lemmas.QuantumInvariant.BraidingPartialTrace
import Canon.Lemmas.QuantumInvariant.BraidingUnit
import Canon.Lemmas.QuantumInvariant.BraidingYangBaxter
import Canon.Lemmas.QuantumInvariant.TensorGeneration
import Canon.Lemmas.QuantumInvariant.TwistDual
import Canon.Lemmas.QuantumInvariant.WeightFormRing
import Canon.Lemmas.Braid.Torus

/-!
# The full twist on singular vectors

Let `V` be the irreducible module of highest weight `l` of the quantum group of a Cartan datum of
finite type, at a parameter that is not a root of unity, and `c` its braiding.  On a singular
vector of weight `μ` of the `m`-th tensor power the full twist `(σ₁ ⋯ σ_(m-1)) ^ m` is the scalar
`θ_μ θ_l ^ (-m)`.

The proof needs no ribbon element.  Let `X` be the `m`-th tensor power and `z` a vector of weight
`κ` of `X` killed by every `F_i`.  Carrying the block `X` past one factor sends `z ⊗ e` to
`v ^ (κ, ν) e ⊗ z` for `e` of weight `ν`: this holds for singular `e` crossing by crossing, and
both sides commute with the `F_i`.  Hence the partial trace of the crossing of two copies of `X`
multiplies `z` by `v ^ (κ, κ - 2ρ)`.  By Markov moves this partial trace is `θ_l ^ m` times the
full twist, which commutes with the quantum group, and the value passes to the singular vectors
through an element of the quantum group that carries them to vectors killed by every `F_i`.

## Main results

* `QuantumInvariant.ascProd_siteNat_pow_mulVec`: the scalar, for the operators of the letters.
* `QuantumInvariant.wordOp_torusBraid_self_mulVec`: the scalar, for a word of the full twist.
-/

open scoped Kronecker

namespace QuantumInvariant

open IsLinkValue SiteMatrix QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- A function on the weights is realised by a matrix that multiplies the vectors of weight `ν` by
the value at `ν`. -/
theorem exists_matrix_mulVec_weightVectors (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (y : (I → ℤ) → K) :
    ∃ G : Matrix ι ι K, ∀ ν, ∀ x ∈ weightVectors C s ρ ν, G.mulVec x = y ν • x := by
  classical
  refine ⟨∑ μ ∈ (finite_setOf_weightProj_ne_zero (ρ := ρ) hq hW).toFinset,
    y μ • weightProj C s ρ μ, fun ν x hx => ?_⟩
  rw [Matrix.sum_mulVec, Finset.sum_eq_single ν]
  · rw [Matrix.smul_mulVec, weightProj_mulVec_of_mem hq hW hx]
  · intro μ _ hμ
    rw [Matrix.smul_mulVec, weightProj_mulVec_of_mem_of_ne hq hW hx hμ.symm, smul_zero]
  · intro hν
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hν
    rw [Matrix.smul_mulVec, weightProj_mulVec_of_mem hq hW hx]
    have h1 := weightProj_mulVec_of_mem hq hW hx
    rw [hν, Matrix.zero_mulVec] at h1
    rw [← h1, smul_zero]

omit [DecidableEq ι] in
/-- A vector of the tensor power is the sum of its slices tensored with the basis vectors. -/
theorem eq_sum_snocVec [DecidableEq ι] (m : ℕ) (x : (Fin (m + 1) → ι) → K) :
    x = ∑ z : ι, snocVec m (fun c => x (Fin.snoc c z)) (Pi.single z 1) := by
  funext f
  rw [Finset.sum_apply, Finset.sum_eq_single (f (Fin.last m))]
  · simp [snocVec, Fin.snoc_init_self]
  · intro z _ hz
    simp [snocVec, hz.symm]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- An operator on the first factors acts on `x ⊗ e` through `x`. -/
theorem extend_mulVec_snocVec (m : ℕ) (A : Matrix (Fin m → ι) (Fin m → ι) K)
    (x : (Fin m → ι) → K) (e : ι → K) :
    (extend A).mulVec (snocVec m x e) = snocVec m (A.mulVec x) e := by
  funext f
  simp only [Matrix.mulVec, dotProduct, snocVec, Finset.sum_mul]
  rw [sum_snoc]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (f (Fin.last m))]
  · rw [extend_apply, Fin.snoc_last, if_pos rfl, Fin.init_snoc]
    ring
  · intro z _ hz
    rw [extend_apply, Fin.snoc_last, if_neg (Ne.symm hz), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- An operator on the last factor acts on `x ⊗ e` through `e`. -/
theorem single_last_mulVec_snocVec (m : ℕ) (B : Matrix ι ι K) (x : (Fin m → ι) → K) (e : ι → K) :
    (single (Fin.last m) B).mulVec (snocVec m x e) = snocVec m x (B.mulVec e) := by
  funext f
  simp only [Matrix.mulVec, dotProduct, snocVec, Finset.mul_sum]
  rw [sum_snoc, Finset.sum_eq_single (Fin.init f)]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [single_apply, Fin.snoc_last, Fin.init_snoc, if_pos]
    · ring
    · intro l hl
      induction l using Fin.lastCases with
      | last => exact absurd rfl hl
      | cast l => rw [Fin.snoc_castSucc]; rfl
  · intro c _ hc
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [single_apply, if_neg, zero_mul]
    intro h
    apply hc
    funext l
    have := h l.castSucc (Fin.castSucc_lt_last l).ne
    rw [Fin.snoc_castSucc] at this
    exact this.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `F_i` on `x ⊗ e`. -/
theorem slotF_mulVec_snocVec (i : I) (m : ℕ) (x : (Fin m → ι) → K) (e : ι → K) :
    (slotF C s ρ i (m + 1)).mulVec (snocVec m x e) =
      snocVec m ((slotF C s ρ i m).mulVec x)
          ((ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1))).mulVec e) +
        snocVec m x ((ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec e) := by
  rw [slotF_succ, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, single_last_mulVec_snocVec,
    extend_mulVec_snocVec, single_last_mulVec_snocVec]

omit [Fintype ι] [DecidableEq ι] in
/-- A vector on the first factor and a product on the others form a product. -/
theorem consVec_snocVec (m : ℕ) (e : ι → K) (x : (Fin m → ι) → K) (b : ι → K) :
    consVec (m + 1) e (snocVec m x b) = snocVec (m + 1) (consVec m e x) b := by
  funext f
  simp only [consVec, snocVec]
  rw [mul_assoc]
  rfl

/-- `F_i` on `e ⊗ z`. -/
theorem slotF_mulVec_consVec (i : I) :
    ∀ (m : ℕ) (e : ι → K) (z : (Fin m → ι) → K),
      (slotF C s ρ i (m + 1)).mulVec (consVec m e z) =
        consVec m ((ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec e)
            ((powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
              (-Finsupp.single i 1)))).mulVec z) +
          consVec m e ((slotF C s ρ i m).mulVec z)
  | 0, e, z => by
    have h1 : ∀ e : ι → K, consVec 0 e z = snocVec 0 z e := fun e => by
      funext f
      simp only [consVec, snocVec]
      rw [mul_comm, Subsingleton.elim (Fin.tail f) (Fin.init f)]
      rfl
    have h0 : (slotF C s ρ i 0).mulVec z = 0 := Matrix.zero_mulVec z
    have h2 : consVec 0 e (0 : (Fin 0 → ι) → K) = 0 := by funext f; simp [consVec]
    have h3 : ∀ b : ι → K, snocVec 0 (0 : (Fin 0 → ι) → K) b = 0 := fun b => by
      funext f; simp [snocVec]
    rw [h1, slotF_mulVec_snocVec, h0, h2, h3, powOp_fin_zero, Matrix.one_mulVec, h1]
    exact (zero_add _).trans (add_zero _).symm
  | m + 1, e, z => by
    conv_lhs => rw [eq_sum_snocVec m z]
    conv_rhs => rw [eq_sum_snocVec m z]
    have hlin : ∀ (n : ℕ) (a : ι → K) (u : ι → (Fin n → ι) → K),
        consVec n a (∑ b, u b) = ∑ b, consVec n a (u b) := fun n a u => by
      funext f
      simp [consVec, Finset.mul_sum]
    have hadd : ∀ (n : ℕ) (a : ι → K) (u v : (Fin n → ι) → K),
        consVec n a (u + v) = consVec n a u + consVec n a v := fun n a u v => by
      funext f
      simp [consVec, mul_add]
    have haddS : ∀ (n : ℕ) (u v : (Fin n → ι) → K) (b : ι → K),
        snocVec n (u + v) b = snocVec n u b + snocVec n v b := fun n u v b => by
      funext f
      simp [snocVec, add_mul]
    rw [hlin, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum, hlin, hlin,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [consVec_snocVec, slotF_mulVec_snocVec, slotF_mulVec_consVec i m, slotF_mulVec_snocVec,
      powOp_mulVec_snocVec, hadd, consVec_snocVec, consVec_snocVec, consVec_snocVec, haddS]
    exact add_assoc _ _ _

/-! ### The block past one factor -/

/-- If `c` sends `x ⊗ y` to `y ⊗ Λ x` for every `x`, carrying a block past `y` sends `z ⊗ y` to
`y ⊗ Λ^(⊗) z`. -/
theorem ascProd_siteNat_mulVec_snocVec {c : Matrix (ι × ι) (ι × ι) K} {Λ : Matrix ι ι K}
    {y : ι → K}
    (hc : ∀ x : ι → K, c.mulVec (fun p => x p.1 * y p.2) = fun p => y p.1 * Λ.mulVec x p.2) :
    ∀ (m : ℕ) (z : (Fin m → ι) → K),
      (Garside.ascProd (siteNat c (m + 1)) m).mulVec (snocVec m z y) =
        consVec m y ((powOp Λ).mulVec z)
  | 0, z => by
    rw [Garside.ascProd_zero, Matrix.one_mulVec, powOp_fin_zero, Matrix.one_mulVec]
    funext f
    simp only [snocVec, consVec]
    rw [mul_comm, Subsingleton.elim (Fin.tail f) (Fin.init f)]
    rfl
  | m + 1, z => by
    have hsucc : Garside.ascProd (fun i => siteNat c (m + 1 + 1) (i + 1)) m =
        embedOp Fin.succ (Garside.ascProd (siteNat c (m + 1)) m) := by
      rw [embedOp_ascProd c Fin.succ (j := 1) (fun i => by rw [Fin.val_succ, add_comm]) m
        (Nat.lt_succ_self m)]
      exact ascProd_congr fun i _ => congrArg _ (add_comm i 1)
    rw [ascProd_succ_left, hsucc, ← Matrix.mulVec_mulVec]
    -- after the crossings of the slots `1, …`
    have hw : (embedOp Fin.succ (Garside.ascProd (siteNat c (m + 1)) m)).mulVec
          (snocVec (m + 1) z y) =
        fun g => y (g 1) *
          (powOp Λ).mulVec (fun q => z (Fin.cons (g 0) q)) (Fin.tail (Fin.tail g)) := by
      funext g
      rw [embedOp_mulVec_apply (Fin.succ_injective _)]
      have h1 := congrFun (ascProd_siteNat_mulVec_snocVec hc m (fun q => z (Fin.cons (g 0) q)))
        (Fin.tail g)
      simp only [Matrix.mulVec, dotProduct, consVec] at h1
      refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) (h1.trans rfl)
      have ht : Function.extend Fin.succ t g = Fin.cons (g 0) t := by
        funext i
        induction i using Fin.cases with
        | zero =>
          rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => Fin.succ_ne_zero a ha, Fin.cons_zero]
        | succ i => rw [(Fin.succ_injective _).extend_apply, Fin.cons_succ]
      rw [ht]
      simp only [snocVec]
      congr 1
      congr 1
      · refine congrArg z (funext fun i => ?_)
        induction i using Fin.cases with
        | zero => exact Fin.cons_zero (α := fun _ => ι) _ _
        | succ i =>
          simp only [Fin.init]
          rw [Fin.cons_succ, ← Fin.succ_castSucc, Fin.cons_succ]
          rfl
    rw [hw, siteNat_of_lt c (by omega)]
    funext f
    simp only [Matrix.mulVec, dotProduct]
    -- the crossing of the slots `0` and `1`
    have hpair : ∑ g : Fin (m + 1 + 1) → ι, pair (0 : Fin (m + 1 + 1)) 1 c f g *
          (y (g 1) * (powOp Λ).mulVec (fun q => z (Fin.cons (g 0) q)) (Fin.tail (Fin.tail g))) =
        ∑ a : ι, ∑ b : ι, c (f 0, f 1) (a, b) *
          (y b * (powOp Λ).mulVec (fun q => z (Fin.cons a q)) (Fin.tail (Fin.tail f))) := by
      rw [sum_cons]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [sum_cons, Finset.sum_congr rfl fun b _ => Finset.sum_eq_single (Fin.tail (Fin.tail f))
        ?_ ?_]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [pair_apply, if_pos]
        · rfl
        · intro l hl0 hl1
          induction l using Fin.cases with
          | zero => exact absurd rfl hl0
          | succ l =>
            induction l using Fin.cases with
            | zero => exact absurd rfl hl1
            | succ l => rfl
      · intro q _ hq
        rw [pair_apply, if_neg, zero_mul]
        intro h
        apply hq
        funext i
        exact (h i.succ.succ (Fin.succ_ne_zero _) (fun hh => Fin.succ_ne_zero i
          (Fin.succ_injective _ hh))).symm
      · intro h
        exact absurd (Finset.mem_univ _) h
    refine Eq.trans (Finset.sum_congr rfl fun g _ => rfl) (Eq.trans hpair ?_)
    have hca : ∀ a, ∑ b, c (f 0, f 1) (a, b) * y b = y (f 0) * Λ (f 1) a := by
      intro a
      have h1 := congrFun (hc (Pi.single a 1)) (f 0, f 1)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h1
      rw [Finset.sum_eq_single a (fun x _ hx => ?_) (fun h => absurd (Finset.mem_univ _) h)] at h1
      · simp only [Pi.single_eq_same, one_mul] at h1
        rw [h1]
        congr 1
        rw [Finset.sum_eq_single a (fun x _ hx => by rw [Pi.single_eq_of_ne hx, mul_zero])
          (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one]
      · exact Finset.sum_eq_zero fun b _ => by rw [Pi.single_eq_of_ne hx, zero_mul, mul_zero]
    have hpow : (powOp Λ).mulVec z (Fin.tail f) = ∑ a : ι, Λ (f 1) a *
        (powOp Λ).mulVec (fun q => z (Fin.cons a q)) (Fin.tail (Fin.tail f)) := by
      simp only [Matrix.mulVec, dotProduct, powOp, Matrix.of_apply, Finset.mul_sum]
      rw [sum_cons]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]
      rfl
    simp only [consVec]
    rw [hpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, ← hca a, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring

/-- The braiding sends `x ⊗ y`, for `y` singular, to `y ⊗ Λ x` with `Λ` the matrix of the pairing
with the weight of `y`. -/
theorem braiding_mulVec_of_isSingular
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {c : Matrix (ι × ι) (ι × ι) K}
    (hc : IsBraiding C s ρ c) {ν : I → ℤ} {y : ι → K} (hy : IsWeightVector C s ρ ν y)
    (hys : IsSingular C s ρ y) {Λ : Matrix ι ι K}
    (hΛ : ∀ κ, ∀ x ∈ weightVectors C s ρ κ,
      Λ.mulVec x = ((s ^ C.scaledWeightForm κ ν : Kˣ) : K) • x) (x : ι → K) :
    c.mulVec (fun p => x p.1 * y p.2) = fun p => y p.1 * Λ.mulVec x p.2 := by
  have hx : x ∈ ⨆ μ, weightVectors C s ρ μ := by
    rw [hW]
    exact Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem κ x hx =>
    rw [hc.2.2.2 κ ν x y hx hy hys, hΛ κ x hx]
    funext p
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  | zero =>
    have h0 : (fun p : ι × ι => (0 : ι → K) p.1 * y p.2) = 0 := by
      funext p
      simp
    rw [h0, Matrix.mulVec_zero, Matrix.mulVec_zero]
    funext p
    simp
  | add a b _ _ ha hb =>
    have h0 : (fun p : ι × ι => (a + b) p.1 * y p.2) =
        (fun p : ι × ι => a p.1 * y p.2) + fun p : ι × ι => b p.1 * y p.2 := by
      funext p
      simp [add_mul]
    rw [h0, Matrix.mulVec_add, ha, hb, Matrix.mulVec_add]
    funext p
    simp [mul_add]

/-- The operators of the letters commute with the quantum group. -/
theorem isIntertwiner_ascProd_siteNat {c : Matrix (ι × ι) (ι × ι) K} (hc : IsBraiding C s ρ c)
    (n k : ℕ) : IsIntertwiner C s ρ n (Garside.ascProd (siteNat c n) k) := by
  induction k with
  | zero => exact isIntertwiner_one n
  | succ k ih =>
    rw [Garside.ascProd_succ]
    refine ih.mul ?_
    by_cases h : k + 1 < n
    · rw [siteNat_of_lt c h]
      exact isIntertwiner_pair hc.1 hc.2.1 hc.2.2.1 _ _ rfl
    · rw [siteNat, dif_neg h]
      exact isIntertwiner_one n

/-- **A block past one factor.**  For a vector `z` of weight `κ` of the tensor power that every
`F_i` kills, carrying the block past one factor sends `z ⊗ e` to `Λ e ⊗ z`, with `Λ` the matrix
of the pairing with `κ`. -/
theorem ascProd_siteNat_mulVec_of_forall_F_eq_zero
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {col : ι → I → ℤ}
    (hρ : IsHighestWeightSum C s ρ col) {c : Matrix (ι × ι) (ι × ι) K}
    (hc : IsBraiding C s ρ c) {m : ℕ} {κ : I → ℤ} {z : (Fin m → ι) → K}
    (hz : IsWeightVector C s (tensorPowRep C s ρ m) κ z)
    (hzF : ∀ i, (slotF C s ρ i m).mulVec z = 0) {Λ : Matrix ι ι K}
    (hΛ : ∀ ν, ∀ x ∈ weightVectors C s ρ ν,
      Λ.mulVec x = ((s ^ C.scaledWeightForm κ ν : Kˣ) : K) • x) (e : ι → K) :
    (Garside.ascProd (siteNat c (m + 1)) m).mulVec (snocVec m z e) =
      consVec m (Λ.mulVec e) z := by
  have hW := hρ.iSup_weightVectors_eq_top hq
  set T := Garside.ascProd (siteNat c (m + 1)) m
  let L : Submodule K (ι → K) :=
    { carrier := {e | T.mulVec (snocVec m z e) = consVec m (Λ.mulVec e) z}
      zero_mem' := by
        have h1 : snocVec m z (0 : ι → K) = 0 := by funext f; simp [snocVec]
        have h2 : consVec m (0 : ι → K) z = 0 := by funext f; simp [consVec]
        simp only [Set.mem_ofPred_eq, h1, Matrix.mulVec_zero, h2]
      add_mem' := fun {a b} ha hb => by
        have h1 : snocVec m z (a + b) = snocVec m z a + snocVec m z b := by
          funext f; simp [snocVec, mul_add]
        have h2 : consVec m (Λ.mulVec a + Λ.mulVec b) z =
            consVec m (Λ.mulVec a) z + consVec m (Λ.mulVec b) z := by
          funext f; simp [consVec, add_mul]
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [h1, Matrix.mulVec_add, ha, hb, Matrix.mulVec_add, h2]
      smul_mem' := fun r a ha => by
        have h1 : snocVec m z (r • a) = r • snocVec m z a := by
          funext f; simp [snocVec, mul_left_comm]
        have h2 : consVec m (r • Λ.mulVec a) z = r • consVec m (Λ.mulVec a) z := by
          funext f; simp [consVec, mul_assoc]
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [h1, Matrix.mulVec_smul, ha, Matrix.mulVec_smul, h2] }
  set S : Submodule K (ι → K) := ⨆ ν, L ⊓ weightVectors C s ρ ν with hS
  -- stability under the lowering operators
  have hF : ∀ i, ∀ a ∈ S, (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec a ∈ S := by
    intro i a ha
    rw [hS] at ha
    induction ha using Submodule.iSup_induction' with
    | mem ν a ha =>
      obtain ⟨haL, haW⟩ := Submodule.mem_inf.1 ha
      have hFa := F_mulVec_mem_weightVectors haW i
      refine Submodule.mem_iSup_of_mem (ν - C.simpleRoot i) (Submodule.mem_inf.2 ⟨?_, hFa⟩)
      change T.mulVec _ = _
      have hK := K_mulVec_of_mem_weightVectors (ρ := tensorPowRep C s ρ m) hz
        (-Finsupp.single i 1)
      rw [tensorPowRep_K] at hK
      have hsum : ∑ j, (-Finsupp.single i (1 : ℤ)) j * ((C.d j : ℤ) * κ j) =
          -((C.d i : ℤ) * κ i) := by
        rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp
      rw [hsum] at hK
      have h0 : ∀ b : ι → K, snocVec m (0 : (Fin m → ι) → K) b = 0 := fun b => by
        funext f; simp [snocVec]
      have h0' : ∀ b : ι → K, consVec m b (0 : (Fin m → ι) → K) = 0 := fun b => by
        funext f; simp [consVec]
      have h1 : snocVec m z ((ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec a) =
          (slotF C s ρ i (m + 1)).mulVec (snocVec m z a) := by
        rw [slotF_mulVec_snocVec, hzF i, h0, zero_add]
      rw [h1, Matrix.mulVec_mulVec, ((isIntertwiner_ascProd_siteNat hc (m + 1) m).2.1 i).eq,
        ← Matrix.mulVec_mulVec, haL, slotF_mulVec_consVec, hzF i, h0', add_zero, hK,
        hΛ ν a haW, hΛ _ _ hFa, Matrix.mulVec_smul]
      funext f
      simp only [consVec, Pi.smul_apply, smul_eq_mul]
      have hexp : C.scaledWeightForm κ (ν - C.simpleRoot i) =
          C.scaledWeightForm κ ν + C.index * -((C.d i : ℤ) * κ i) := by
        have h2 := C.scaledWeightForm_add_left (ν - C.simpleRoot i) (C.simpleRoot i) κ
        rw [sub_add_cancel, C.scaledWeightForm_simpleRoot_left, C.scaledWeightForm_comm ν,
          C.scaledWeightForm_comm (ν - _)] at h2
        rw [h2]
        ring
      rw [hexp, zpow_add, zpow_mul, Units.val_mul]
      ring
    | zero =>
      rw [Matrix.mulVec_zero]
      exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
      rw [Matrix.mulVec_add]
      exact Submodule.add_mem _ ha hb
  obtain ⟨x, hxwt, hxsing, hspan⟩ := exists_span_fMono_mulVec_eq_top C s ρ hq col hρ
  -- the singular vectors
  have hsing : ∀ μ, x μ ∈ S := by
    intro μ
    refine Submodule.mem_iSup_of_mem μ (Submodule.mem_inf.2 ⟨?_, hxwt μ⟩)
    obtain ⟨Λ₀, hΛ₀⟩ := exists_matrix_mulVec_weightVectors hq hW
      fun ν => ((s ^ C.scaledWeightForm ν μ : Kˣ) : K)
    have hz0 := powOp_mulVec_of_isWeightVector hq hW (by simp [CartanDatum.scaledWeightForm])
      (fun a b => by rw [C.scaledWeightForm_add_left, zpow_add, Units.val_mul]) hΛ₀ hz
    change T.mulVec _ = _
    rw [ascProd_siteNat_mulVec_snocVec
      (braiding_mulVec_of_isSingular hW hc (hxwt μ) (hxsing μ) hΛ₀) m z, hz0,
      hΛ μ (x μ) (hxwt μ)]
    funext f
    simp only [consVec, Pi.smul_apply, smul_eq_mul]
    ring
  have hpow : ∀ (i : I) (n : ℕ), ∀ a ∈ S,
      (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i ^ n)).mulVec a ∈ S := by
    intro i n
    induction n with
    | zero => intro a ha; rwa [pow_zero, map_one, Matrix.one_mulVec]
    | succ n ih =>
      intro a ha
      rw [pow_succ, map_mul, ← Matrix.mulVec_mulVec]
      exact ih _ (hF i a ha)
  have hmono : ∀ l : List (I × ℕ), ∀ a ∈ S, (ρ (fMono C s l)).mulVec a ∈ S := by
    intro l
    induction l with
    | nil => intro a ha; rwa [fMono_nil, map_one, Matrix.one_mulVec]
    | cons q l ih =>
      intro a ha
      rw [fMono_cons, map_mul, ← Matrix.mulVec_mulVec, dividedPowerB, map_smul,
        Matrix.smul_mulVec]
      exact Submodule.smul_mem _ _ (hpow q.1 _ _ (ih a ha))
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨l, μ, rfl⟩
    exact hmono l _ (hsing μ)
  exact (htop.ge.trans (iSup_le fun ν => inf_le_left) : (⊤ : Submodule K (ι → K)) ≤ L)
    (Submodule.mem_top (x := e))

/-! ### The full twist -/

/-- **The full twist on singular vectors.**  On a singular vector of weight `μ` of the
`(p + 1)`-st tensor power of the irreducible module of highest weight `l` the `(p + 1)`-st power
of the ascending product of the braidings is the scalar `θ_μ θ_l ^ (-(p + 1))`. -/
theorem ascProd_siteNat_pow_mulVec (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {l : I → ℤ}
    (hρ : IsHighestWeightSum C s ρ fun _ => l) {w₀ : List I} (hw₀ : C.IsLongestWord w₀) (p : ℕ)
    {μ : I → ℤ} {x : (Fin (p + 1) → ι) → K}
    (hx : IsWeightVector C s (tensorPowRep C s ρ (p + 1)) μ x)
    (hxs : IsSingular C s (tensorPowRep C s ρ (p + 1)) x) :
    (Garside.ascProd (siteNat (braiding C s ρ ρ w₀) (p + 1)) p ^ (p + 1)).mulVec x =
      ((s ^ (IsKnotValue.scaledCasimir C μ -
        ((p + 1 : ℕ) : ℤ) * IsKnotValue.scaledCasimir C l) : Kˣ) : K) • x := by
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw₀
  have hW := hρ.iSup_weightVectors_eq_top hq
  have hbr := isBraiding_braiding C s hq ρ (fun _ => l) hρ w₀ hw₀
  set c := braiding C s ρ ρ w₀
  set G := ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) with hG
  set Z := Garside.ascProd (siteNat c (p + 1)) p ^ (p + 1) with hZ
  set a : Kˣ := s ^ IsKnotValue.scaledCasimir C l with ha
  have hWt := iSup_weightVectors_tensorPowRep hW (p + 1)
  obtain ⟨u, huinj, huwt, huF⟩ :=
    exists_mulVec_forall_F_mulVec_eq_zero hq hWt hw₀ hx hxs
  set z := (tensorPowRep C s ρ (p + 1) u).mulVec x with hzdef
  set κ := C.weightWord w₀ μ with hκ
  have hzF : ∀ i, (slotF C s ρ i (p + 1)).mulVec z = 0 := fun i => by
    rw [← tensorPowRep_F]
    exact huF i
  obtain ⟨Λ, hΛ⟩ := exists_matrix_mulVec_weightVectors hq hW
    fun ν => ((s ^ C.scaledWeightForm κ ν : Kˣ) : K)
  have hT := ascProd_siteNat_mulVec_of_forall_F_eq_zero hq hρ hbr huwt hzF hΛ
  -- the partial trace is the full twist
  have htrace : blockTrace G (p + 1) (carryOp c p (p + 1)) =
      (a : K) ^ (p + 1) • Z := by
    have h := blockTrace_carryOp (G := G) (a := (a : K)) (IsBraiding.yangBaxter C s ρ hq _ hρ hbr)
      (partialTrace_braiding C s ρ hq l hρ w₀ hw₀) p (p + 1) 0
    rw [pow_zero, one_mul, add_zero] at h
    exact h
  have hval := blockTrace_mulVec (G := G) (c := c) hT
  have hGz : (powOp G).mulVec z = ((s ^ (-(C.index * C.form C.twoRho κ)) : Kˣ) : K) • z := by
    rw [hG, ← tensorPowRep_K C s ρ, K_mulVec_of_mem_weightVectors huwt, ← zpow_mul]
    congr 3
    unfold CartanDatum.form
    simp only [Finsupp.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]
  have hΛz : (powOp Λ).mulVec z = ((s ^ C.scaledWeightForm κ κ : Kˣ) : K) • z :=
    powOp_mulVec_of_isWeightVector hq hW (by simp [CartanDatum.scaledWeightForm])
      (fun b b' => by
        rw [C.scaledWeightForm_comm κ, C.scaledWeightForm_add_left, zpow_add, Units.val_mul,
          C.scaledWeightForm_comm b, C.scaledWeightForm_comm b']) hΛ huwt
  have hexp : C.scaledWeightForm κ κ + -(C.index * C.form C.twoRho κ) =
      IsKnotValue.scaledCasimir C μ := by
    have e1 := C.scaledWeightForm_weightWord w₀ μ μ
    have e2 := CartanDatum.IsLongestWord.scaledWeightForm_rho_weightWord C hw₀ μ
    have e3 := C.scaledWeightForm_toWeight_left C.twoRho κ
    have e4 := C.scaledWeightForm_toWeight_left C.twoRho μ
    rw [hC.toWeight_twoRho] at e3 e4
    have e5 : IsKnotValue.scaledCasimir C μ =
        C.scaledWeightForm μ μ + C.scaledWeightForm (2 • C.rho) μ := by
      unfold IsKnotValue.scaledCasimir
      rw [C.scaledWeightForm_comm μ, C.scaledWeightForm_add_left]
    rw [e5, ← e3, hκ, e1, e2]
    ring
  rw [htrace, hGz, Matrix.mulVec_smul, hΛz, smul_smul, Matrix.smul_mulVec] at hval
  have hZz : Z.mulVec z = ((s ^ (IsKnotValue.scaledCasimir C μ -
      ((p + 1 : ℕ) : ℤ) * IsKnotValue.scaledCasimir C l) : Kˣ) : K) • z := by
    have ha0 : ((a : K) ^ (p + 1)) ≠ 0 := pow_ne_zero _ a.ne_zero
    refine smul_right_injective _ ha0 ?_
    change (a : K) ^ (p + 1) • Z.mulVec z = (a : K) ^ (p + 1) • _
    rw [hval, smul_smul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, ha,
      ← zpow_natCast, ← zpow_mul, ← zpow_add, ← zpow_add]
    congr 3
    rw [← hexp]
    push_cast
    ring
  -- transport to the singular vector
  have hpowI : ∀ k, IsIntertwiner C s ρ (p + 1)
      (Garside.ascProd (siteNat c (p + 1)) p ^ k) := by
    intro k
    induction k with
    | zero => exact isIntertwiner_one _
    | succ k ih => rw [pow_succ]; exact ih.mul (isIntertwiner_ascProd_siteNat hbr _ _)
  have hcomm : ∀ v, Z * tensorPowRep C s ρ (p + 1) v = tensorPowRep C s ρ (p + 1) v * Z :=
    fun v => ((hpowI (p + 1)).commute_tensorPowRep v).eq
  have hZx : Z.mulVec x ∈ weightVectors C s (tensorPowRep C s ρ (p + 1)) μ := fun i => by
    rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hx i, Matrix.mulVec_smul]
  have hsub : Z.mulVec x - ((s ^ (IsKnotValue.scaledCasimir C μ -
      ((p + 1 : ℕ) : ℤ) * IsKnotValue.scaledCasimir C l) : Kˣ) : K) • x ∈
      weightVectors C s (tensorPowRep C s ρ (p + 1)) μ :=
    Submodule.sub_mem _ hZx (Submodule.smul_mem _ _ hx)
  refine sub_eq_zero.1 (huinj _ hsub ?_)
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hcomm,
    ← Matrix.mulVec_mulVec, ← hzdef, hZz, sub_self]

/-- The full twist is the power of the descending product of the generators too. -/
theorem _root_.Braid.torusBraid_self_eq_descProd_pow (m : ℕ) :
    Braid.torusBraid m (m : ℤ) =
      Garside.descProd (Braid.BraidGroup.σNat m) (m - 1) ^ m := by
  have h := Braid.garside_mul_torusBraid m (m : ℤ)
  rw [Braid.torusBraid_self, ← pow_succ', Braid.dualGarside_eq_σNat_descProd, zpow_natCast,
    pow_succ] at h
  rw [Braid.torusBraid_self]
  exact mul_right_cancel h

/-- **The full twist on singular vectors, for a word.**  On a singular vector of weight `μ` of
the `m`-th tensor power of the irreducible module of highest weight `l` the operator of a word
of the full twist on `m` strands is the scalar `θ_μ θ_l ^ (-m)`. -/
theorem wordOp_torusBraid_self_mulVec (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {l : I → ℤ}
    (hρ : IsHighestWeightSum C s ρ fun _ => l) {w₀ : List I} (hw₀ : C.IsLongestWord w₀) {m : ℕ}
    (hm : 0 < m) (w : List (Fin (m - 1) × Bool))
    (hw : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.torusBraid m m) {μ : I → ℤ}
    {x : (Fin m → ι) → K} (hx : IsWeightVector C s (tensorPowRep C s ρ m) μ x)
    (hxs : IsSingular C s (tensorPowRep C s ρ m) x) :
    (wordOp (braiding C s ρ ρ w₀) w).mulVec x =
      ((s ^ (IsKnotValue.scaledCasimir C μ -
        (m : ℤ) * IsKnotValue.scaledCasimir C l) : Kˣ) : K) • x := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  have hcu := isUnit_det_braiding C s ρ hq (fun _ => l) hρ w₀ hw₀
  have hybe := IsBraiding.yangBaxter C s ρ hq _ hρ
    (isBraiding_braiding C s hq ρ (fun _ => l) hρ w₀ hw₀)
  set U := braidUnit (braiding C s ρ ρ w₀) hcu hybe (p + 1) with hU
  have hgen : ∀ i, i < p → (U (Braid.BraidGroup.σNat (p + 1) i))⁻¹.val =
      siteNat (braiding C s ρ ρ w₀) (p + 1) i := by
    intro i hi
    rw [Braid.BraidGroup.σNat_of_lt (show i < p + 1 - 1 by omega),
      siteNat_eq_siteOp _ (show i < p + 1 - 1 by omega), hU, braidUnit, Braid.BraidGroup.lift_σ]
    rfl
  have hdesc : ∀ k, k ≤ p →
      (U (Garside.descProd (Braid.BraidGroup.σNat (p + 1)) k))⁻¹.val =
        Garside.ascProd (siteNat (braiding C s ρ ρ w₀) (p + 1)) k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Garside.descProd_zero, map_one, inv_one, Units.val_one, Garside.ascProd_zero]
    | succ k ih =>
      intro hk
      rw [Garside.descProd_succ, map_mul, mul_inv_rev, Units.val_mul, ih (by omega),
        hgen k (by omega), Garside.ascProd_succ]
  rw [← val_inv_braidUnit_mk _ hcu hybe w, hw, Braid.torusBraid_self_eq_descProd_pow, map_pow,
    ← inv_pow, Units.val_pow_eq_pow_val, ← hU,
    show p + 1 - 1 = p from rfl, hdesc p le_rfl]
  exact ascProd_siteNat_pow_mulVec hq hρ hw₀ p hx hxs

end QuantumInvariant
