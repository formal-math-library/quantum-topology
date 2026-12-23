import Canon.ChainFactorization.CalabiYau.AssociatedCategory
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.RingTheory.OrzechProperty

/-!
# The cohomology ring of a circle as an extended Calabi–Yau category

The dual numbers `K[ε]` with `ε` of homological degree `-1` form a Frobenius algebra whose trace
takes `ε` to `1`, of degree one.  The value at `n` intervals is the exterior algebra on `n`
generators of degree `-1`, which is the `n`-th tensor power of the dual numbers; the multiplication
substitutes one generator for two, the pairing contracts, the copairing multiplies by the
difference of two generators.

## Main definitions

* `ChainFactorization.CircleCohomology.circle`: the extended category of dimension one.
-/

universe w u

open CategoryTheory
open scoped TensorProduct

namespace ChainFactorization.CircleCohomology

noncomputable section

section Algebra

variable {K : Type w} [CommRing K] {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N]

/-- Contraction with a functional. -/
abbrev contract (φ : Module.Dual K M) : ExteriorAlgebra K M →ₗ[K] ExteriorAlgebra K M :=
  CliffordAlgebra.contractLeft φ

theorem contract_map (A : M →ₗ[K] N) (φ : Module.Dual K N) (x : ExteriorAlgebra K M) :
    contract φ (ExteriorAlgebra.map A x) = ExteriorAlgebra.map A (contract (φ ∘ₗ A) x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp [contract]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x m hx =>
    simp only [map_mul, ExteriorAlgebra.map_apply_ι, contract,
      CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, LinearMap.comp_apply] at hx ⊢
    rw [hx]

theorem ι_mul_eq (v : M) (x : ExteriorAlgebra K M) :
    ExteriorAlgebra.ι K v * x = CliffordAlgebra.involute x * ExteriorAlgebra.ι K v := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm
  | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]
  | ι_mul x m hx =>
    rw [map_mul, CliffordAlgebra.involute_ι, ← mul_assoc,
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap v m), neg_mul, mul_assoc, hx,
      neg_mul, neg_mul, mul_assoc]

theorem ι_mul_ι_mul (v w : M) (y : ExteriorAlgebra K M) :
    ExteriorAlgebra.ι K v * (ExteriorAlgebra.ι K w * y) =
      -(ExteriorAlgebra.ι K w * (ExteriorAlgebra.ι K v * y)) := by
  rw [← mul_assoc, eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap v w), neg_mul,
    mul_assoc]

theorem anticomm_diff (a b c d : M) (y : ExteriorAlgebra K M) :
    ExteriorAlgebra.ι K c * (ExteriorAlgebra.ι K a * y) -
          ExteriorAlgebra.ι K d * (ExteriorAlgebra.ι K a * y) -
        (ExteriorAlgebra.ι K c * (ExteriorAlgebra.ι K b * y) -
          ExteriorAlgebra.ι K d * (ExteriorAlgebra.ι K b * y)) =
      ExteriorAlgebra.ι K a * (ExteriorAlgebra.ι K d * y) -
          ExteriorAlgebra.ι K b * (ExteriorAlgebra.ι K d * y) -
        (ExteriorAlgebra.ι K a * (ExteriorAlgebra.ι K c * y) -
          ExteriorAlgebra.ι K b * (ExteriorAlgebra.ι K c * y)) := by
  rw [ι_mul_ι_mul c a, ι_mul_ι_mul d a, ι_mul_ι_mul c b, ι_mul_ι_mul d b]
  abel

theorem contract_mul (φ : Module.Dual K M) (x y : ExteriorAlgebra K M) :
    contract φ (x * y) = contract φ x * y + CliffordAlgebra.involute x * contract φ y := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp [contract, CliffordAlgebra.contractLeft_algebraMap_mul]
  | add x z hx hz => simp only [add_mul, map_add, hx, hz]; abel
  | ι_mul x m hx =>
    simp only [contract, mul_assoc, CliffordAlgebra.contractLeft_ι_mul, map_mul,
      CliffordAlgebra.involute_ι, sub_mul, neg_mul, smul_mul_assoc] at hx ⊢
    rw [hx, mul_add]
    abel

/-- A homogeneous element is an eigenvector of the involution. -/
theorem involute_of_mem {k : ℕ} {x : ExteriorAlgebra K M} (hx : x ∈ ⋀[K]^k M) :
    CliffordAlgebra.involute x = ((k : ℤ).negOnePow : ℤ) • x := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add x y i _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | mem_mul m hm i x _ hx =>
    obtain ⟨m, rfl⟩ := hm
    rw [map_mul, hx, Nat.cast_succ, Int.negOnePow_succ, Units.val_neg, neg_smul, ← mul_smul_comm]
    erw [CliffordAlgebra.involute_ι]
    rw [neg_mul]

/-- Homogeneous elements commute up to the Koszul sign. -/
theorem mul_comm_of_mem {k l : ℕ} {x y : ExteriorAlgebra K M} (hx : x ∈ ⋀[K]^k M)
    (hy : y ∈ ⋀[K]^l M) : x * y = (((k : ℤ) * l).negOnePow : ℤ) • (y * x) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => simp [Algebra.commutes]
  | add x z i _ _ hx hz => rw [add_mul, mul_add, hx, hz, smul_add]
  | mem_mul m hm i x _ hx =>
    obtain ⟨m, rfl⟩ := hm
    rw [mul_assoc, hx, mul_smul_comm, ← mul_assoc, ← mul_assoc, ι_mul_eq m y,
      involute_of_mem hy, smul_mul_assoc, smul_mul_assoc, smul_smul, ← Units.val_mul,
      ← Int.negOnePow_add, Nat.cast_succ]
    ring_nf

theorem map_mem {k : ℕ} (A : M →ₗ[K] N) {x : ExteriorAlgebra K M} (hx : x ∈ ⋀[K]^k M) :
    ExteriorAlgebra.map A x ∈ ⋀[K]^k N := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [AlgHom.commutes]; exact Submodule.algebraMap_mem r
  | add x y i _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mem_mul m hm i x _ hx =>
    obtain ⟨m, rfl⟩ := hm
    rw [map_mul]
    show _ ∈ LinearMap.range (ExteriorAlgebra.ι K) ^ i.succ
    rw [pow_succ']
    exact Submodule.mul_mem_mul ⟨A m, (ExteriorAlgebra.map_apply_ι A m).symm⟩ hx

theorem ι_mul_mem {k : ℕ} (v : M) {x : ExteriorAlgebra K M} (hx : x ∈ ⋀[K]^k M) :
    ExteriorAlgebra.ι K v * x ∈ ⋀[K]^(k + 1) M := by
  show _ ∈ LinearMap.range (ExteriorAlgebra.ι K) ^ (k + 1)
  rw [pow_succ']
  exact Submodule.mul_mem_mul ⟨v, rfl⟩ hx

theorem contract_mem (φ : Module.Dual K M) {k : ℕ} {x : ExteriorAlgebra K M}
    (hx : x ∈ ⋀[K]^(k + 1) M) : contract φ x ∈ ⋀[K]^k M := by
  suffices h : ∀ (l : ℕ) (z : ExteriorAlgebra K M), z ∈ ⋀[K]^l M →
      contract φ z ∈ ⋀[K]^(l - 1) M ∧ (l = 0 → contract φ z = 0) by
    exact (h (k + 1) x hx).1
  intro l z hz
  induction hz using Submodule.pow_induction_on_left' with
  | algebraMap r => simp [contract]
  | add x y i _ _ hx hy =>
    rw [map_add]
    exact ⟨add_mem hx.1 hy.1, fun h => by rw [hx.2 h, hy.2 h, add_zero]⟩
  | mem_mul m hm i x hxm hx =>
    obtain ⟨m, rfl⟩ := hm
    refine ⟨?_, fun h => absurd h i.succ_ne_zero⟩
    erw [CliffordAlgebra.contractLeft_ι_mul]
    refine sub_mem (Submodule.smul_mem _ _ hxm) ?_
    cases i with
    | zero => erw [hx.2 rfl, mul_zero]; exact zero_mem _
    | succ i => exact ι_mul_mem m hx.1

theorem contract_eq_zero (φ : Module.Dual K M) {x : ExteriorAlgebra K M} (hx : x ∈ ⋀[K]^0 M) :
    contract φ x = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, algebraMap K (ExteriorAlgebra K M) r = x := by
    simpa [pow_zero, Submodule.mem_one] using hx
  simp [contract]

end Algebra

section Positions

variable (K : Type w) [CommRing K] {Λ : Type u} {α β γ δ : List (Λ × Λ)}

/-- One coordinate for each interval. -/
abbrev Space (α : List (Λ × Λ)) : Type w := Fin α.length → K

/-- The exterior algebra on the intervals. -/
abbrev Value (α : List (Λ × Λ)) : Type w := ExteriorAlgebra K (Space K α)

/-- The generator at a position, zero past the end. -/
def gen (α : List (Λ × Λ)) (i : ℕ) : Space K α := fun j => if j.1 = i then 1 else 0

/-- Moving coordinates along a map of positions; positions sent past the end are dropped. -/
def push (f : ℕ → ℕ) (α β : List (Λ × Λ)) : Space K α →ₗ[K] Space K β where
  toFun v j := ∑ i : Fin α.length, if f i = j.1 then v i else 0
  map_add' v v' := funext fun j => by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  map_smul' c v := funext fun j => by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

/-- The sum of the coordinates at the positions in `P`. -/
def coord (P : ℕ → Bool) (α : List (Λ × Λ)) : Module.Dual K (Space K α) where
  toFun v := ∑ i : Fin α.length, if P i then v i else 0
  map_add' v v' := by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  map_smul' c v := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

variable {K}

@[simp]
theorem push_gen (f : ℕ → ℕ) (i : ℕ) :
    push K f α β (gen K α i) = if i < α.length then gen K β (f i) else 0 := by
  funext j
  simp only [push, LinearMap.coe_mk, AddHom.coe_mk, gen]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨i, h⟩ : Fin α.length)
      (fun b _ hb => by simp [show b.1 ≠ i from fun e => hb (Fin.ext e)]) (by simp)]
    simp [gen, eq_comm]
  · exact Finset.sum_eq_zero fun b _ => by simp [show b.1 ≠ i from fun e => h (e ▸ b.2)]

@[simp]
theorem coord_gen (P : ℕ → Bool) (i : ℕ) :
    coord K P α (gen K α i) = if i < α.length ∧ P i then 1 else 0 := by
  simp only [coord, LinearMap.coe_mk, AddHom.coe_mk, gen]
  by_cases h : i < α.length
  · rw [Finset.sum_eq_single (⟨i, h⟩ : Fin α.length)
      (fun b _ hb => by simp [show b.1 ≠ i from fun e => hb (Fin.ext e)]) (by simp)]
    simp [h]
  · rw [if_neg fun e => h e.1]
    exact Finset.sum_eq_zero fun b _ => by simp [show b.1 ≠ i from fun e => h (e ▸ b.2)]

/-- Linear maps out of a space of coordinates are equal if they agree at every position. -/
theorem hom_ext {N : Type*} [AddCommGroup N] [Module K N] {A B : Space K α →ₗ[K] N}
    (h : ∀ i < α.length, A (gen K α i) = B (gen K α i)) : A = B := by
  refine (Pi.basisFun K (Fin α.length)).ext fun i => ?_
  have e : gen K α i.1 = Pi.basisFun K (Fin α.length) i := by
    funext j
    simp [gen, Pi.single_apply, Fin.ext_iff]
  rw [← e]
  exact h i i.2

/-- Two substitutions in succession are one. -/
theorem push_comp (f g : ℕ → ℕ) : push K g β γ ∘ₗ push K f α β =
    push K (fun i => if f i < β.length then g (f i) else γ.length + i) α γ :=
  hom_ext fun i hi => by
    simp only [LinearMap.comp_apply, push_gen, if_pos hi]
    split_ifs with h
    · simp
    · funext j
      simp [gen]
      omega

/-- The coordinates after a substitution. -/
theorem coord_comp (f : ℕ → ℕ) (P : ℕ → Bool) : coord K P β ∘ₗ push K f α β =
    coord K (fun i => decide (f i < β.length) && P (f i)) α :=
  hom_ext fun i hi => by simp [hi]

theorem coord_congr {P Q : ℕ → Bool} (e : ∀ i < α.length, P i = Q i) :
    coord K P α = coord K Q α :=
  hom_ext fun i hi => by simp [hi, e i hi]

/-- Substitutions agree if they agree wherever one of them keeps a position. -/
theorem push_congr' {f g : ℕ → ℕ}
    (e : ∀ i < α.length, f i = g i ∨ (β.length ≤ f i ∧ β.length ≤ g i)) :
    push K f α β = push K g α β :=
  hom_ext fun i hi => by
    simp only [push_gen, if_pos hi]
    rcases e i hi with h | ⟨h, h'⟩
    · rw [h]
    · funext j
      have := j.2
      simp only [gen]
      rw [if_neg (by omega), if_neg (by omega)]

theorem push_comp_eq {f : ℕ → ℕ} {g : ℕ → ℕ} {h : ℕ → ℕ}
    (e : ∀ i < α.length, f i < β.length ∧ g (f i) = h i) :
    push K g β γ ∘ₗ push K f α β = push K h α γ :=
  hom_ext fun i hi => by simp [hi, (e i hi).1, (e i hi).2]

theorem push_congr {f g : ℕ → ℕ} (e : ∀ i < α.length, f i = g i) :
    push K f α β = push K g α β :=
  hom_ext fun i hi => by simp [hi, e i hi]

theorem push_id : push K id α α = LinearMap.id :=
  hom_ext fun i hi => by simp [hi]

/-- Substitution of generators. -/
abbrev rename (f : ℕ → ℕ) (α β : List (Λ × Λ)) : Value K α →ₐ[K] Value K β :=
  ExteriorAlgebra.map (push K f α β)

theorem map_map_apply {M N P : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup P] [Module K P] (g : N →ₗ[K] P) (f : M →ₗ[K] N) (x : ExteriorAlgebra K M) :
    ExteriorAlgebra.map g (ExteriorAlgebra.map f x) = ExteriorAlgebra.map (g ∘ₗ f) x :=
  (AlgHom.congr_fun (ExteriorAlgebra.map_comp_map f g) x : _)

/-- Where a permutation sends a position, moved past the end off the domain. -/
def posFun (σ : IntervalPerm α β) (i : ℕ) : ℕ :=
  if h : i < α.length then σ.equiv ⟨i, h⟩ else β.length + i

theorem posFun_lt (σ : IntervalPerm α β) {i : ℕ} (h : i < α.length) :
    posFun σ i < β.length := by
  rw [posFun, dif_pos h]
  exact Fin.is_lt _

theorem posFun_ofEq (h : α = β) {i : ℕ} (hi : i < α.length) :
    posFun (IntervalPerm.ofEq h) i = i := by
  rw [posFun, dif_pos hi]
  rfl

theorem posFun_refl {i : ℕ} (hi : i < α.length) : posFun (IntervalPerm.refl α) i = i := by
  rw [posFun, dif_pos hi]
  rfl

theorem posFun_trans (σ : IntervalPerm α β) (τ : IntervalPerm β γ) {i : ℕ} (hi : i < α.length) :
    posFun (σ.trans τ) i = posFun τ (posFun σ i) := by
  rw [posFun, dif_pos hi, posFun, dif_pos (posFun_lt σ hi)]
  simp [posFun, dif_pos hi, IntervalPerm.trans]

theorem posFun_append (σ : IntervalPerm α β) (τ : IntervalPerm γ δ) {i : ℕ}
    (hi : i < (α ++ γ).length) : posFun (σ.append τ) i =
      if i < α.length then posFun σ i else β.length + posFun τ (i - α.length) := by
  have hi' : i < α.length + γ.length := by simpa using hi
  rw [posFun, dif_pos hi]
  refine (IntervalPerm.pos_append σ τ ⟨i, hi⟩).trans ?_
  split_ifs with h
  · rw [posFun, dif_pos h]
  · rw [posFun, dif_pos (show i - α.length < γ.length by
      have h' : ¬i < α.length := h
      omega)]

theorem posFun_swap (α β : List (Λ × Λ)) {i : ℕ} (hi : i < (α ++ β).length) :
    posFun (IntervalPerm.swap α β) i = if i < α.length then β.length + i else i - α.length := by
  rw [posFun, dif_pos hi]
  exact IntervalPerm.pos_swap α β ⟨i, hi⟩

theorem posFun_swapLast (α β γ : List (Λ × Λ)) {i : ℕ} (hi : i < ((α ++ β) ++ γ).length) :
    posFun (IntervalPerm.swapLast α β γ) i = if i < α.length then i else
      if i < α.length + β.length then i + γ.length else i - β.length := by
  rw [posFun, dif_pos hi]
  exact IntervalPerm.pos_swapLast α β γ ⟨i, hi⟩

end Positions

section Values

variable {K : Type w} [CommRing K] {Λ : Type u} {α β γ : List (Λ × Λ)}

/-- Homological degree `-k` is the `k`-th exterior power. -/
def degree (α : List (Λ × Λ)) (n : ℤ) : Submodule K (Value K α) :=
  if n ≤ 0 then ⋀[K]^(-n).toNat (Space K α) else ⊥

theorem mem_degree {n : ℤ} {x : Value K α} :
    x ∈ degree α n ↔ x = 0 ∨ ∃ k : ℕ, n = -k ∧ x ∈ ⋀[K]^k (Space K α) := by
  unfold degree
  split_ifs with h
  · refine ⟨fun hx => .inr ⟨(-n).toNat, by omega, hx⟩, ?_⟩
    rintro (rfl | ⟨k, rfl, hx⟩)
    · exact zero_mem _
    · rwa [neg_neg, Int.toNat_natCast]
  · refine ⟨fun hx => .inl hx, ?_⟩
    rintro (rfl | ⟨k, rfl, -⟩)
    · exact zero_mem _
    · exact absurd (by omega) h

theorem mem_degree_of_mem {k : ℕ} {x : Value K α} (hx : x ∈ ⋀[K]^k (Space K α)) :
    x ∈ degree α (-k) :=
  mem_degree.2 (.inr ⟨k, rfl, hx⟩)

theorem isInternal_degree (α : List (Λ × Λ)) : DirectSum.IsInternal (degree (K := K) α) := by
  have h := DirectSum.Decomposition.isInternal (fun k : ℕ => ⋀[K]^k (Space K α))
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  refine ⟨fun n => ?_, top_unique (h.2 ▸ iSup_le fun k => le_iSup_of_le (-k : ℤ) ?_)⟩
  · by_cases hn : n ≤ 0
    · refine (h.1 (-n).toNat).mono (le_of_eq (if_pos hn)) (iSup₂_le fun m hm => ?_)
      unfold degree
      split_ifs with hm'
      · exact le_iSup₂_of_le (-m).toNat (by omega) le_rfl
      · exact bot_le
    · rw [show degree α n = ⊥ from if_neg hn]
      exact disjoint_bot_left
  · exact fun x hx => mem_degree_of_mem hx

theorem rename_mem_degree (f : ℕ → ℕ) {n : ℤ} {x : Value K α} (hx : x ∈ degree α n) :
    rename f α β x ∈ degree β n := by
  rcases mem_degree.1 hx with rfl | ⟨k, rfl, hk⟩
  · simp
  · exact mem_degree_of_mem (map_mem _ hk)

/-- The complexes: exterior algebras with zero differential. -/
abbrev family (K : Type w) [CommRing K] (Λ : Type u) : ComplexFamily.{w, w} K (List (Λ × Λ)) where
  obj α := ModuleCat.of K (Value K α)
  deg := degree
  decomposition α := DirectSum.IsInternal.chooseDecomposition _ (isInternal_degree α)
  d _ := 0
  d_mem _ := zero_mem _
  d_d _ := rfl

/-- The comparison: the product of the two exterior algebras, the first placed first. -/
def product (α β : List (Λ × Λ)) : Value K α ⊗[K] Value K β →ₗ[K] Value K (α ++ β) :=
  LinearMap.mul' K (Value K (α ++ β)) ∘ₗ
    TensorProduct.map (rename id α (α ++ β)).toLinearMap
      (rename (α.length + ·) β (α ++ β)).toLinearMap

theorem product_tmul (x : Value K α) (y : Value K β) :
    product α β (x ⊗ₜ y) = rename id α (α ++ β) x * rename (α.length + ·) β (α ++ β) y := rfl

theorem gen_mul_product (α β : List (Λ × Λ)) {i : ℕ} (hi : i < (α ++ β).length)
    {z : Value K (α ++ β)} (hz : z ∈ LinearMap.range (product (K := K) α β)) :
    ExteriorAlgebra.ι K (gen K (α ++ β) i) * z ∈ LinearMap.range (product (K := K) α β) := by
  have hi' : i < α.length + β.length := by simpa using hi
  obtain ⟨t, rfl⟩ := hz
  induction t with
  | zero => simp
  | add s t hs ht => rw [map_add, mul_add]; exact add_mem hs ht
  | tmul x y =>
    by_cases h : i < α.length
    · refine ⟨(ExteriorAlgebra.ι K (gen K α i) * x) ⊗ₜ y, ?_⟩
      simp [product_tmul, h, mul_assoc]
    · refine ⟨CliffordAlgebra.involute x ⊗ₜ (ExteriorAlgebra.ι K (gen K β (i - α.length)) * y), ?_⟩
      have hinv : ∀ z : Value K α, rename id α (α ++ β) (CliffordAlgebra.involute z) =
          CliffordAlgebra.involute (rename id α (α ++ β) z) := fun z => by
        induction z using CliffordAlgebra.left_induction with
        | algebraMap r => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | ι_mul a m ha =>
          simp only [map_mul, CliffordAlgebra.involute_ι, map_neg,
            ExteriorAlgebra.map_apply_ι, ha]
      rw [product_tmul, hinv, map_mul, ExteriorAlgebra.map_apply_ι, push_gen,
        if_pos (by omega : i - α.length < β.length), product_tmul, ← mul_assoc,
        ← mul_assoc, show α.length + (i - α.length) = i by omega, ← ι_mul_eq]

theorem product_surjective (α β : List (Λ × Λ)) : Function.Surjective (product (K := K) α β) := by
  intro z
  show z ∈ LinearMap.range (product (K := K) α β)
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => exact ⟨algebraMap K _ r ⊗ₜ 1, by simp [product_tmul]⟩
  | add a b ha hb => exact add_mem ha hb
  | ι_mul a m ha =>
    rw [← (Pi.basisFun K (Fin (α ++ β).length)).sum_repr m, map_sum, Finset.sum_mul]
    refine sum_mem fun i _ => ?_
    rw [map_smul, smul_mul_assoc]
    refine Submodule.smul_mem _ _ ?_
    rw [show Pi.basisFun K (Fin (α ++ β).length) i = gen K (α ++ β) i.1 from funext fun j => by
      simp [gen, Pi.single_apply, Fin.ext_iff]]
    exact gen_mul_product α β i.2 ha

theorem product_bijective (α β : List (Λ × Λ)) : Function.Bijective (product (K := K) α β) := by
  let b := fun γ : List (Λ × Λ) => (Pi.basisFun K (Fin γ.length)).ExteriorAlgebra
  have hcard : Fintype.card (Finset (Fin (α ++ β).length)) =
      Fintype.card (Finset (Fin α.length) × Finset (Fin β.length)) := by
    simp [pow_add]
  let e : Value K (α ++ β) ≃ₗ[K] Value K α ⊗[K] Value K β :=
    (b (α ++ β)).equiv ((b α).tensorProduct (b β)) (Fintype.equivOfCardEq hcard)
  have : Module.Finite K (Value K α ⊗[K] Value K β) :=
    Module.Finite.of_basis ((b α).tensorProduct (b β))
  have hs : Function.Surjective (e.toLinearMap ∘ₗ product α β) :=
    e.surjective.comp (product_surjective α β)
  exact ⟨fun x y h => OrzechProperty.injective_of_surjective_endomorphism _ hs
    (congrArg e h), product_surjective α β⟩

/-- The interval functor. -/
abbrev intervals (K : Type w) [CommRing K] (Λ : Type u) : IntervalFunctor.{w, u, w} K Λ where
  toComplexFamily := family K Λ
  perm {α β} σ := (rename (posFun σ) α β).toLinearMap
  comparison := product
  perm_mem {_ _} _ {_ _} h := rename_mem_degree _ h
  d_perm _ _ := by simp
  perm_refl α x := by
    show rename (posFun (IntervalPerm.refl α)) α α x = x
    rw [rename, push_congr fun i hi => posFun_refl hi, show push K (fun i => i) α α = _ from push_id,
      ExteriorAlgebra.map_id]
    rfl
  perm_trans {α β γ} σ τ x := by
    show rename _ α γ x = rename _ β γ (rename _ α β x)
    rw [map_map_apply, push_comp_eq fun i hi => ⟨posFun_lt σ hi, (posFun_trans σ τ hi).symm⟩]
  comparison_mem {α β p q x y} hx hy := by
    show product α β (x ⊗ₜ y) ∈ degree (α ++ β) (p + q)
    rw [product_tmul]
    rcases mem_degree.1 hx with rfl | ⟨k, rfl, hk⟩
    · simp
    rcases mem_degree.1 hy with rfl | ⟨l, rfl, hl⟩
    · simp
    rw [show -(k : ℤ) + -(l : ℤ) = -((k + l : ℕ) : ℤ) by omega]
    exact mem_degree_of_mem (SetLike.mul_mem_graded (map_mem _ hk) (map_mem _ hl))
  d_comparison {α β p x} y hx := by simp
  comparison_perm {α α' β β'} σ τ x y := by
    show product α' β' (rename _ α α' x ⊗ₜ rename _ β β' y) =
      rename _ _ _ (product α β (x ⊗ₜ y))
    simp only [product_tmul, map_mul, map_map_apply]
    congr 3
    all_goals refine hom_ext fun i hi => ?_
    · simp [hi, posFun_lt σ hi, posFun_append, Nat.lt_add_right]
    · simp [hi, posFun_lt τ hi, posFun_append]
  comparison_assoc α β γ x y z := by
    show rename _ _ _ (product (α ++ β) γ (product α β (x ⊗ₜ y) ⊗ₜ z)) =
      product α (β ++ γ) (x ⊗ₜ product β γ (y ⊗ₜ z))
    simp only [product_tmul, map_mul, map_map_apply, mul_assoc]
    refine congrArg₂ (· * ·) (congrArg (fun A => ExteriorAlgebra.map A x) (hom_ext fun i hi => ?_))
      (congrArg₂ (· * ·) (congrArg (fun A => ExteriorAlgebra.map A y) (hom_ext fun i hi => ?_))
        (congrArg (fun A => ExteriorAlgebra.map A z) (hom_ext fun i hi => ?_)))
    all_goals simp [hi, posFun_ofEq, Nat.lt_add_right, add_assoc]
  comparison_symm {α β p q x y} hx hy := by
    show rename _ _ _ (product α β (x ⊗ₜ y)) = (p * q).negOnePow • product β α (y ⊗ₜ x)
    have eq1 : push K (posFun (IntervalPerm.swap α β)) (α ++ β) (β ++ α) ∘ₗ
        push K id α (α ++ β) = push K (β.length + ·) α (β ++ α) :=
      hom_ext fun i hi => by simp [hi, posFun_swap, Nat.lt_add_right]
    have eq2 : push K (posFun (IntervalPerm.swap α β)) (α ++ β) (β ++ α) ∘ₗ
        push K (α.length + ·) β (α ++ β) = push K id β (β ++ α) :=
      hom_ext fun i hi => by simp [hi, posFun_swap]
    simp only [product_tmul, map_mul, map_map_apply, eq1, eq2]
    rcases mem_degree.1 hx with rfl | ⟨k, rfl, hk⟩
    · simp
    rcases mem_degree.1 hy with rfl | ⟨l, rfl, hl⟩
    · simp
    rw [Units.smul_def, neg_mul_neg]
    exact mul_comm_of_mem (map_mem _ hk) (map_mem _ hl)
  isHomologyIso_comparison α β := by
    refine ⟨?_, fun x _ hx => ?_, fun z _ => ?_⟩
    · ext
      simp [tensorD]
    · obtain ⟨y, hy⟩ := hx
      exact ⟨0, (map_zero _).trans ((product_bijective α β).1 (hy.symm.trans
        (map_zero (product (K := K) α β)).symm)).symm⟩
    · obtain ⟨x, rfl⟩ := product_surjective (K := K) α β z
      exact ⟨x, by simp [tensorD], 0, by simp⟩

/-- The action of the discs: two generators become one, a unit adds no generator, the pairing
contracts, the copairing multiplies by the difference of the two new generators. -/
def act : ∀ (g : Disc Λ) (α : List (Λ × Λ)),
    Value K (α ++ g.source) →ₗ[K] Value K (α ++ g.target)
  | .mult L _, α => if L.length = 3 then (rename (min · α.length) _ _).toLinearMap else 0
  | .unit _, _ => (rename id _ _).toLinearMap
  | .pairing _ _, α =>
    (rename id _ _).toLinearMap ∘ₗ contract (coord K (fun i => decide (α.length ≤ i)) _)
  | .copairing _ _, α =>
    LinearMap.mulLeft K (ExteriorAlgebra.ι K
      (gen K _ α.length - gen K _ (α.length + 1))) ∘ₗ (rename id _ _).toLinearMap

theorem length_arcs (L : List Λ) : (arcs L).length = L.length - 1 := by
  simp [arcs]

theorem act_mem (g : Disc Λ) (α : List (Λ × Λ)) {p : ℤ} {x : Value K (α ++ g.source)}
    (hx : x ∈ degree (α ++ g.source) p) :
    act g α x ∈ degree (α ++ g.target) (p + g.deg 1) := by
  cases g with
  | mult L h =>
    simp only [act]
    split_ifs with h3
    · simpa [Disc.deg, h3] using rename_mem_degree _ hx
    · exact zero_mem _
  | unit a => simpa [Disc.deg, act] using rename_mem_degree _ hx
  | pairing a b =>
    rcases mem_degree.1 hx with rfl | ⟨k, rfl, hk⟩
    · exact (map_zero (act (K := K) (Disc.pairing a b) α)).symm ▸ zero_mem _
    · cases k with
      | zero => simp [act, contract_eq_zero _ hk]
      | succ k =>
        rw [show -((k + 1 : ℕ) : ℤ) + (Disc.pairing a b).deg 1 = -(k : ℤ) by simp [Disc.deg]]
        exact mem_degree_of_mem (map_mem _ (contract_mem _ hk))
  | copairing a b =>
    rcases mem_degree.1 hx with rfl | ⟨k, rfl, hk⟩
    · exact (map_zero (act (K := K) (Disc.copairing a b) α)).symm ▸ zero_mem _
    · rw [show -(k : ℤ) + (Disc.copairing a b).deg 1 = -((k + 1 : ℕ) : ℤ) by
        simp [Disc.deg]; ring]
      exact mem_degree_of_mem (ι_mul_mem _ (map_mem _ hk))

@[simp]
theorem act_mult (L : List Λ) (h : 3 ≤ L.length) (α : List (Λ × Λ))
    (x : Value K (α ++ (Disc.mult L h).source)) : act (.mult L h) α x =
      if L.length = 3 then rename (min · α.length) _ (α ++ (Disc.mult L h).target) x else 0 := by
  simp only [act]
  split_ifs <;> rfl

@[simp]
theorem act_unit (a : Λ) (α : List (Λ × Λ)) (x : Value K (α ++ (Disc.unit a).source)) :
    act (.unit a) α x = rename id _ (α ++ (Disc.unit a).target) x := rfl

@[simp]
theorem act_pairing (a b : Λ) (α : List (Λ × Λ))
    (x : Value K (α ++ (Disc.pairing a b).source)) : act (.pairing a b) α x =
      rename id _ (α ++ (Disc.pairing a b).target)
        (contract (coord K (fun i => decide (α.length ≤ i)) _) x) := rfl

@[simp]
theorem act_copairing (a b : Λ) (α : List (Λ × Λ))
    (x : Value K (α ++ (Disc.copairing a b).source)) : act (.copairing a b) α x =
      ExteriorAlgebra.ι K (gen K _ α.length - gen K _ (α.length + 1)) *
        rename id _ (α ++ (Disc.copairing a b).target) x := rfl

/-- A disc applied between other intervals. -/
def actMiddle (g : Disc Λ) (α β : List (Λ × Λ)) (x : Value K ((α ++ g.source) ++ β)) :
    Value K ((α ++ g.target) ++ β) :=
  rename (posFun (IntervalPerm.swapLast α β g.target)) _ _
    (act g (α ++ β) (rename (posFun (IntervalPerm.swapLast α g.source β)) _ _ x))

/-- A position after one generator has been removed. -/
def dropPos (n m i : ℕ) : ℕ := if i < n then i else if i < n + 2 then m + i else i - 2

set_option backward.isDefEq.respectTransparency false in
theorem actMiddle_mult (L : List Λ) (h : 3 ≤ L.length) (α β : List (Λ × Λ))
    (x : Value K ((α ++ (Disc.mult L h).source) ++ β)) : actMiddle (.mult L h) α β x =
      if L.length = 3 then ExteriorAlgebra.map
        (push K (fun i => if i ≤ α.length then i else i - 1) _
          ((α ++ (Disc.mult L h).target) ++ β)) x else 0 := by
  simp only [actMiddle, act_mult, rename]
  split_ifs with h3
  · simp only [map_map_apply, push_comp]
    refine congrArg (fun A => ExteriorAlgebra.map A x) (push_congr' fun i hi => ?_)
    simp [Disc.source, Disc.target, length_arcs, h3] at hi ⊢
    split_ifs <;> simp_all [posFun_swapLast, length_arcs] <;> grind
  · exact map_zero _

set_option backward.isDefEq.respectTransparency false in
theorem actMiddle_unit (a : Λ) (α β : List (Λ × Λ))
    (x : Value K ((α ++ (Disc.unit a).source) ++ β)) : actMiddle (.unit a) α β x =
      ExteriorAlgebra.map (push K (fun i => if i < α.length then i else i + 1) _
          ((α ++ (Disc.unit a).target) ++ β)) x := by
  simp only [actMiddle, act_unit, rename, map_map_apply, push_comp]
  refine congrArg (fun A => ExteriorAlgebra.map A x) (push_congr' fun i hi => ?_)
  simp [Disc.source, Disc.target] at hi ⊢
  split_ifs <;> simp_all [posFun_swapLast]
  all_goals grind

theorem posFun_swapLast_nil (α β : List (Λ × Λ)) (i : ℕ) :
    posFun (IntervalPerm.swapLast α β []) i =
      if i < α.length + β.length then i else α.length + β.length + i := by
  by_cases hi : i < α.length + β.length
  · rw [posFun_swapLast _ _ _ (by simpa using hi), if_pos hi, List.length_nil]
    split_ifs <;> omega
  · rw [posFun, dif_neg (by simpa using hi), if_neg hi]
    simp

set_option backward.isDefEq.respectTransparency false in
theorem actMiddle_pairing (a b : Λ) (α β : List (Λ × Λ))
    (x : Value K ((α ++ (Disc.pairing a b).source) ++ β)) : actMiddle (.pairing a b) α β x =
      ExteriorAlgebra.map (push K (dropPos α.length (α.length + β.length)) _
          ((α ++ (Disc.pairing a b).target) ++ β))
        (contract (coord K (fun i => decide (α.length ≤ i) && decide (i < α.length + 2)) _) x) := by
  simp only [actMiddle, act_pairing, rename, contract_map, map_map_apply, push_comp, coord_comp]
  refine congr (congrArg (fun A => ⇑(ExteriorAlgebra.map A)) (push_congr' fun i hi => ?_))
    (congrArg (fun φ => contract φ x) (coord_congr fun i hi => ?_))
  · simp [Disc.source, Disc.target, dropPos] at hi ⊢
    split_ifs <;> simp_all [posFun_swapLast, posFun_swapLast_nil] <;> grind
  · simp [Disc.source] at hi ⊢
    simp_all [posFun_swapLast]
    grind

set_option backward.isDefEq.respectTransparency false in
theorem actMiddle_copairing (a b : Λ) (α β : List (Λ × Λ))
    (x : Value K ((α ++ (Disc.copairing a b).source) ++ β)) : actMiddle (.copairing a b) α β x =
      ExteriorAlgebra.ι K (gen K ((α ++ (Disc.copairing a b).target) ++ β) α.length -
          gen K _ (α.length + 1)) *
        ExteriorAlgebra.map (push K (fun i => if i < α.length then i else i + 2) _
          ((α ++ (Disc.copairing a b).target) ++ β)) x := by
  simp only [actMiddle, act_copairing, rename, map_mul, ExteriorAlgebra.map_apply_ι, map_sub,
    map_map_apply, push_comp]
  refine congrArg₂ (· * ·) ?_
    (congrArg (fun A => ExteriorAlgebra.map A x) (push_congr' fun i hi => ?_))
  · simp [Disc.target, posFun_swapLast, add_assoc]
    congr 1
    omega
  · simp [Disc.source, Disc.target] at hi ⊢
    split_ifs <;> simp_all [posFun_swapLast]
    all_goals grind

theorem rename_congr {f g : ℕ → ℕ} (x : Value K α)
    (e : ∀ i < α.length, f i = g i ∨ (β.length ≤ f i ∧ β.length ≤ g i)) :
    ExteriorAlgebra.map (push K f α β) x = ExteriorAlgebra.map (push K g α β) x := by
  rw [push_congr' e]

theorem rename_contract_congr {f g : ℕ → ℕ} {P Q : ℕ → Bool} (x : Value K α)
    (e : ∀ i < α.length, f i = g i ∨ (β.length ≤ f i ∧ β.length ≤ g i))
    (e' : ∀ i < α.length, P i = Q i) :
    ExteriorAlgebra.map (push K f α β) (CliffordAlgebra.contractLeft (coord K P α) x) =
      ExteriorAlgebra.map (push K g α β) (CliffordAlgebra.contractLeft (coord K Q α) x) := by
  rw [push_congr' e, coord_congr e']

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem act_act (g h : Disc Λ) (α : List (Λ × Λ)) (x : Value K ((α ++ g.source) ++ h.source)) :
    act h (α ++ g.target) (actMiddle g α h.source x) =
      (((g.deg 1 * h.deg 1).negOnePow : ℤ) •
        actMiddle g α h.target (act h (α ++ g.source) x) :
        Value K ((α ++ g.target) ++ h.target)) := by
  cases g <;> cases h <;>
    simp only [actMiddle_mult, actMiddle_unit, actMiddle_pairing, actMiddle_copairing, act_mult,
      act_unit, act_pairing, act_copairing] <;> (try split_ifs) <;>
    simp [Disc.deg, Disc.source, Disc.target, rename, contract_map, map_map_apply, push_comp,
      coord_comp, map_sub, mul_sub, sub_mul, contract, CliffordAlgebra.contractLeft_ι_mul,
      length_arcs, dropPos, *] <;>
    (try refine rename_congr x fun i hi => ?_) <;>
    (try refine rename_contract_congr x (fun i hi => ?_) (fun i hi => ?_)) <;>
    (try (simp [Disc.source, length_arcs, *] at hi ⊢; grind)) <;>
    (try (simp only [Nat.add_assoc, Nat.reduceAdd]; congr 2 <;>
      refine rename_congr x fun i hi => ?_ <;>
      simp [Disc.source, length_arcs, *] at hi ⊢ <;> grind)) <;>
    (try rfl)
  case pairing.pairing a b c e =>
    rw [CliffordAlgebra.contractLeft_comm, map_neg]
    refine congrArg Neg.neg ?_
    refine congr (congrArg (fun A => ⇑(ExteriorAlgebra.map A)) (push_congr' fun i hi => ?_))
      (congr (congrArg (fun φ => ⇑(CliffordAlgebra.contractLeft φ)) (coord_congr fun i hi => ?_))
        (congrArg (fun φ => CliffordAlgebra.contractLeft φ x) (coord_congr fun i hi => ?_)))
    all_goals simp at hi ⊢ <;> grind
  case pairing.copairing a b c e =>
    rw [if_neg (by omega), ← sub_eq_add_neg]
    congr 2 <;> refine rename_contract_congr x (fun i hi => ?_) (fun i hi => ?_) <;>
      simp [Disc.source] at hi ⊢ <;> grind
  case copairing.pairing a b c e =>
    rw [neg_add_eq_sub]
    congr 2 <;> refine rename_contract_congr x (fun i hi => ?_) (fun i hi => ?_) <;>
      simp [Disc.source] at hi ⊢ <;> grind
  case copairing.copairing a b c e =>
    rw [show α.length + 2 + 1 = α.length + 3 from rfl,
      show α.length + 1 + 2 = α.length + 3 from rfl]
    refine (anticomm_diff _ _ _ _ _).trans ?_
    congr 2 <;> (congr 1; refine congrArg _ (rename_congr x fun i hi => ?_)) <;>
      simp [Disc.source] at hi ⊢ <;> grind

theorem act_mult_of_ne (L : List Λ) (h : 3 ≤ L.length) (h' : L.length ≠ 3) (α : List (Λ × Λ)) :
    act (K := K) (.mult L h) α = 0 :=
  if_neg h'

theorem act_mult_of_eq (L : List Λ) (h : 3 ≤ L.length) (h' : L.length = 3) (α : List (Λ × Λ)) :
    act (K := K) (.mult L h) α = (rename (min · α.length) _ _).toLinearMap :=
  if_pos h'

theorem length_eq (σ : IntervalPerm α β) : α.length = β.length := by
  simpa using Fintype.card_congr σ.equiv

theorem posFun_ofEq' (h : α = β) (i : ℕ) :
    posFun (IntervalPerm.ofEq h) i = if i < α.length then i else β.length + i := by
  split_ifs with hi
  · exact posFun_ofEq h hi
  · rw [posFun, dif_neg hi]

theorem posFun_append_refl (σ : IntervalPerm α β) (γ : List (Λ × Λ)) (i : ℕ) :
    posFun (σ.append (IntervalPerm.refl γ)) i = if i < α.length then posFun σ i else
      if i < α.length + γ.length then i else α.length + γ.length + i := by
  have := length_eq σ
  by_cases hi : i < α.length + γ.length
  · rw [posFun_append _ _ (by simpa using hi)]
    split_ifs with h
    · rfl
    · rw [posFun_refl (by omega)]
      omega
  · rw [posFun, dif_neg (by simpa using hi), if_neg (by omega), if_neg hi]
    simp
    omega

set_option backward.isDefEq.respectTransparency false in
theorem act_perm (g : Disc Λ) (σ : IntervalPerm α β) (x : Value K (α ++ g.source)) :
    rename (posFun (σ.append (IntervalPerm.refl g.target))) _ _ (act g α x) =
      act g β (rename (posFun (σ.append (IntervalPerm.refl g.source))) _ _ x) := by
  have hlen : α.length = β.length := length_eq σ
  have hσ : ∀ j, j < α.length → posFun σ j < β.length := fun j => posFun_lt σ
  cases g <;>
    simp only [act_mult, act_unit, act_pairing, act_copairing, rename] <;> (try split_ifs) <;>
    simp only [map_zero, contract_map, map_map_apply, push_comp, coord_comp, map_mul,
      ExteriorAlgebra.map_apply_ι, map_sub] <;>
    (try refine rename_congr x fun i hi => ?_) <;>
    (try refine rename_contract_congr x (fun i hi => ?_) (fun i hi => ?_))
  case pos =>
    simp [Disc.source, Disc.target, length_arcs, posFun_append_refl, *] at hi ⊢
    grind
  case unit =>
    simp [Disc.source, Disc.target, posFun_append_refl, *] at hi ⊢
    grind
  case pairing.refine_1 =>
    simp [Disc.source, Disc.target, posFun_append_refl, *] at hi ⊢
    grind
  case pairing.refine_2 =>
    simp [Disc.source, posFun_append_refl, *] at hi ⊢
    grind
  case copairing a b =>
    refine congrArg₂ (· * ·) ?_ (rename_congr x fun i hi => ?_)
    · simp [Disc.target, posFun_append_refl, hlen]
    · simp [Disc.source, Disc.target, posFun_append_refl, *] at hi ⊢
      grind

set_option backward.isDefEq.respectTransparency false in
theorem actBetween_mult (L : List Λ) (h : 3 ≤ L.length) (α β : List (Λ × Λ)) :
    (intervals K Λ).actBetween act (.mult L h) α β =
      if L.length = 3 then (rename (fun i => if i ≤ α.length then i else i - 1) _ _).toLinearMap
      else 0 := by
  refine LinearMap.ext fun x => (actMiddle_mult L h α β x).trans ?_
  split_ifs <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- A summand of the relation is a substitution: the last three generators become one. -/
theorem relationTerm_eq (L : List Λ) (hL : 2 ≤ L.length) (r s : ℕ) (h : r + s < L.length)
    (hs : 2 ≤ s) (hs' : s + 2 ≤ L.length) (α : List (Λ × Λ)) :
    (intervals K Λ).relationTerm act L hL r s h hs hs' α =
      if L.length = 4 then (rename (min · α.length) _ _).toLinearMap else 0 := by
  have e₁ : (block L r s).length = min (s + 1) (L.length - r) := by simp [block]
  have e₂ : (outer L r s).length = min (r + 1) L.length + (L.length - (r + s)) := by simp [outer]
  rw [IntervalFunctor.relationTerm, actBetween_mult]
  by_cases h4 : L.length = 4
  · rw [if_pos (by omega), act_mult_of_eq _ _ (by omega), if_pos h4]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [map_map_apply, map_map_apply, map_map_apply, map_map_apply]
    refine congrArg (fun A => ExteriorAlgebra.map A x) (hom_ext fun i hi => ?_)
    simp [length_arcs, h4] at hi
    simp [posFun_ofEq', Disc.source, Disc.target, length_arcs, outer, block, h4, hi]
    obtain rfl : s = 2 := by omega
    have hr : r < 2 := by omega
    rw [if_pos (by omega)]
    interval_cases r <;>
      simp [posFun_ofEq', length_arcs, h4] <;> split_ifs <;>
      simp [length_arcs, h4] <;> (try split_ifs) <;>
      first
      | (exfalso; omega)
      | (erw [push_gen]; done)
      | (erw [push_gen]
         rw [if_pos (by simp [List.length_append]), posFun_ofEq _ (by simp [List.length_append])]
         all_goals (congr 1; omega))
  · rw [if_neg h4]
    by_cases hs2 : (block L r s).length = 3
    · rw [act_mult_of_ne _ _ (by omega)]
      simp
    · rw [if_neg hs2]
      simp

theorem relationSum_eq_zero (L : List Λ) (h : 2 ≤ L.length) (α : List (Λ × Λ)) :
    (intervals K Λ).relationSum act L h α = 0 := by
  simp only [IntervalFunctor.relationSum, relationTerm_eq]
  by_cases h4 : L.length = 4
  · simp [h4, Finset.sum_range_succ, Int.negOnePow_even 2 even_two]
  · refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
    split_ifs with hrs
    · exact smul_zero _
    · rfl

set_option backward.isDefEq.respectTransparency false in
theorem act_comparison (g : Disc Λ) (γ α : List (Λ × Λ)) {p : ℤ} {x : Value K γ}
    (y : Value K (α ++ g.source)) (hx : x ∈ degree γ p) :
    product γ (α ++ g.target) (x ⊗ₜ act g α y) =
      ((p * g.deg 1).negOnePow : ℤ) • rename (posFun (IntervalPerm.ofEq (List.append_assoc γ α g.target))) _ _
        (act g (γ ++ α) (rename (posFun (IntervalPerm.ofEq (List.append_assoc γ α g.source).symm)) _ _
          (product γ (α ++ g.source) (x ⊗ₜ y)))) := by
  rcases mem_degree.1 hx with rfl | ⟨k, rfl, hk⟩
  · simp
  rw [product_tmul, product_tmul]
  cases g with
  | mult L h =>
    by_cases h3 : L.length = 3
    · simp [act_mult, Disc.deg, h3]
      simp only [rename, map_map_apply, push_comp]
      congr 1 <;> refine rename_congr _ fun i hi => ?_ <;>
        simp [Disc.source, Disc.target, length_arcs, posFun_ofEq', h3] at hi ⊢ <;> grind
    · simp [act_mult, h3]
  | unit a =>
    simp [Disc.deg]
    simp only [rename, map_map_apply, push_comp]
    congr 1 <;> refine rename_congr _ fun i hi => ?_ <;>
      simp [Disc.source, Disc.target, posFun_ofEq'] at hi ⊢ <;> grind
  | pairing a b =>
    simp only [act_pairing, rename, map_mul, contract_mul, map_map_apply, contract_map, map_add,
      push_comp, coord_comp]
    rw [involute_of_mem (map_mem _ hk)]
    have z : ∀ P : ℕ → Bool, (∀ i < γ.length, P i = false) → coord K P γ = 0 := fun P e =>
      hom_ext fun i hi => by simp [hi, e i hi]
    simp only [map_zsmul, map_map_apply, push_comp, smul_mul_assoc, smul_add, smul_smul,
      ← Units.val_mul, ← Int.negOnePow_add]
    rw [show (-(k : ℤ) * Disc.deg 1 (Disc.pairing a b) + k) = 0 by simp [Disc.deg]]
    rw [Int.negOnePow_zero, Units.val_one, one_smul]
    rw [z _ fun i hi => by simp [posFun_ofEq', Disc.source]; split_ifs <;> omega]
    simp [contract]
    congr 1
    · refine rename_congr _ fun i hi => ?_
      simp [Disc.source, Disc.target, posFun_ofEq'] at hi ⊢
      grind
    · refine rename_contract_congr _ (fun i hi => ?_) (fun i hi => ?_) <;>
        simp [Disc.source, Disc.target, posFun_ofEq'] at hi ⊢ <;> grind
  | copairing a b =>
    simp only [act_copairing, rename, map_mul, map_map_apply, ExteriorAlgebra.map_apply_ι,
      push_comp]
    rw [← mul_assoc, ← mul_assoc, ι_mul_eq, involute_of_mem (map_mem _ hk)]
    simp only [smul_mul_assoc, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    rw [show (-(k : ℤ) * Disc.deg 1 (Disc.copairing a b) + k) = ((2 * k : ℤ)) by
      simp [Disc.deg]; ring, Int.negOnePow_two_mul, Units.val_one, one_smul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (rename_congr _ fun i hi => ?_) (congrArg _ ?_))
      (rename_congr _ fun i hi => ?_)
    · simp [Disc.source, Disc.target, posFun_ofEq'] at hi ⊢
      grind
    · rw [map_sub, map_sub, push_gen, push_gen, push_gen, push_gen]
      simp [Disc.target, posFun_ofEq']
      grind
    · simp [Disc.source, Disc.target, posFun_ofEq'] at hi ⊢
      grind

theorem rename_eq_self {f : ℕ → ℕ} (x : Value K α) (e : ∀ i < α.length, f i = i) :
    rename f α α x = x := by
  rw [rename, push_congr e, show push K (fun i => i) α α = _ from push_id,
    ExteriorAlgebra.map_id, AlgHom.id_apply]

theorem rename_rename (f g : ℕ → ℕ) (x : Value K α) : rename g β γ (rename f α β x) =
    rename (fun i => if f i < β.length then g (f i) else γ.length + i) α γ x := by
  rw [map_map_apply, push_comp]

theorem map_add_ι_mul_contract {M : Type*} [AddCommGroup M] [Module K M] (P : M →ₗ[K] M) (e : M)
    (φ : Module.Dual K M) (h : ∀ v, P v + φ v • e = v) (x : ExteriorAlgebra K M) :
    ExteriorAlgebra.map P x + ExteriorAlgebra.ι K e * ExteriorAlgebra.map P (contract φ x) = x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp [contract]
  | add a b ha hb =>
    calc _ = (ExteriorAlgebra.map P a + ExteriorAlgebra.ι K e * ExteriorAlgebra.map P (contract φ a))
          + (ExteriorAlgebra.map P b + ExteriorAlgebra.ι K e *
            ExteriorAlgebra.map P (contract φ b)) := by simp only [map_add, mul_add]; abel
      _ = a + b := by rw [ha, hb]
  | ι_mul a m ha =>
    show ExteriorAlgebra.map P (ExteriorAlgebra.ι K m * a) + ExteriorAlgebra.ι K e *
      ExteriorAlgebra.map P (contract φ (ExteriorAlgebra.ι K m * a)) = ExteriorAlgebra.ι K m * a
    have hm : ExteriorAlgebra.ι K m = ExteriorAlgebra.ι K (P m) + φ m • ExteriorAlgebra.ι K e := by
      rw [← map_smul, ← map_add, h]
    simp only [contract, CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul,
      ExteriorAlgebra.map_apply_ι] at ha ⊢
    conv_rhs => rw [← ha, hm]
    simp only [add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm,
      ← mul_assoc, eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap e (P m)),
      neg_mul, ExteriorAlgebra.ι_sq_zero, zero_mul, smul_zero]
    abel

theorem contract_zigzag {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (A : N →ₗ[K] M) (B : M →ₗ[K] N) (φ : Module.Dual K N) (w : N) (x : ExteriorAlgebra K M)
    (hw : φ w = 1) (h : A ∘ₗ B - (φ ∘ₗ B).smulRight (A w) = LinearMap.id) :
    ExteriorAlgebra.map A (contract φ (ExteriorAlgebra.ι K w * ExteriorAlgebra.map B x)) = x := by
  have e : contract φ (ExteriorAlgebra.ι K w * ExteriorAlgebra.map B x) =
      φ w • ExteriorAlgebra.map B x -
        ExteriorAlgebra.ι K w * contract φ (ExteriorAlgebra.map B x) :=
    CliffordAlgebra.contractLeft_ι_mul _ _ _
  rw [e, hw, one_smul, contract_map, map_sub, map_mul, ExteriorAlgebra.map_apply_ι,
    map_map_apply, map_map_apply, sub_eq_add_neg, ← neg_mul, ← map_neg]
  exact map_add_ι_mul_contract (A ∘ₗ B) (-(A w)) (φ ∘ₗ B)
    (fun m => by
      simpa [sub_eq_add_neg] using LinearMap.congr_fun h m) x

theorem exists_algebraMap_nil (x : Value K ([] : List (Λ × Λ))) :
    ∃ r, algebraMap K _ r = x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => exact ⟨r, rfl⟩
  | add a b ha hb =>
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨t, rfl⟩ := hb
    exact ⟨r + t, map_add _ r t⟩
  | ι_mul a m ha =>
    exact ⟨0, by rw [map_zero, show m = 0 from funext fun j => absurd j.2 (by simp), map_zero, zero_mul]⟩

set_option backward.isDefEq.respectTransparency false in
/-- The closed operation contracts all its generators and is zero unless there are three. -/
theorem closedOperation_eq (L : List Λ) (h : 3 ≤ L.length) (α : List (Λ × Λ))
    (x : Value K ((α ++ arcs L) ++ [(L.getLast (List.ne_nil_of_length_pos (by omega)),
      L.head (List.ne_nil_of_length_pos (by omega)))])) :
    (intervals K Λ).closedOperation act L h α x = if L.length = 3 then
      ExteriorAlgebra.map (push K id _ α)
        (contract (coord K (fun i => decide (α.length ≤ i)) _) x) else 0 := by
  simp only [IntervalFunctor.closedOperation, actBetween_mult]
  by_cases h3 : L.length = 3
  · rw [if_pos h3, if_pos h3]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [act_pairing]
    simp only [rename, contract_map, map_map_apply, push_comp, coord_comp]
    refine congr (congrArg (fun A => ⇑(ExteriorAlgebra.map A)) (hom_ext fun i hi => ?_))
      (congrArg (fun φ => contract φ x) (coord_congr fun i hi => ?_))
    · simp [Disc.source, length_arcs, h3] at hi
      rw [LinearMap.comp_apply]
      erw [push_gen, push_gen]
      rw [if_pos (by simp [Disc.source, length_arcs, h3]; omega),
        if_pos (by simp [Disc.source, Disc.target, posFun_ofEq']; grind)]
      erw [push_gen]
      simp [Disc.source, Disc.target, length_arcs, posFun_ofEq', h3]
      rw [if_pos hi]
      funext j
      have := j.2
      split_ifs <;> simp [gen] <;> grind
    · simp [Disc.source, length_arcs, h3] at hi ⊢
      simp [Disc.target, posFun_ofEq']
      grind
  · simp [h3]

end Values

set_option backward.isDefEq.respectTransparency false in
/-- The cohomology of a circle as a unital extended Calabi–Yau category of dimension one. -/
def circle (K : Type w) [CommRing K] (Λ : Type u) : UnitalExtendedCalabiYau.{w, u, w} K Λ 1 where
  toIntervalFunctor := intervals K Λ
  act := act
  act_mem := act_mem
  d_act g α x := by
    cases g with
    | mult L h => simp [IntervalFunctor.discBoundary, relationSum_eq_zero]
    | _ => simp [IntervalFunctor.discBoundary]
  act_perm g {α β} σ x := act_perm g σ x
  act_comparison g γ α {p x} y hx := act_comparison g γ α y hx
  act_act g h α x := act_act g h α x
  mult_unit_right a b α x := by
    show act (.mult [a, b, b] (by simp)) α
      (rename (posFun _) _ _ (act (.unit b) (α ++ [(a, b)]) (rename (posFun _) _ _ x))) = x
    rw [act_unit, act_mult_of_eq _ _ rfl]
    rw [AlgHom.toLinearMap_apply, rename_rename, rename_rename, rename_rename]
    refine rename_eq_self x fun i hi => ?_
    simp at hi ⊢
    simp [posFun_ofEq', length_arcs, Disc.source, Disc.target, hi]
    grind
  mult_unit_left a b α x := by
    show act (.mult [a, a, b] (by simp)) α (rename (posFun _) _ _ (rename (posFun _) _ _
      (act (.unit a) (α ++ [(a, b)]) (rename (posFun _) _ _ x)))) = x
    rw [act_unit, act_mult_of_eq _ _ rfl]
    rw [AlgHom.toLinearMap_apply, rename_rename, rename_rename, rename_rename, rename_rename]
    refine rename_eq_self x fun i hi => ?_
    simp at hi ⊢
    simp [posFun_ofEq', length_arcs, Disc.source, Disc.target, hi]
    rw [posFun_swapLast _ _ _ (by simp; omega)]
    simp
    grind
  mult_unit_higher L h4 i hi e α x := by
    rw [act_mult_of_ne _ _ (by omega)]
    simp
  pairing_symm a b α x := by
    show act (.pairing a b) α x = act (.pairing b a) α (rename (posFun _) _ _ x)
    rw [act_pairing, act_pairing]
    simp only [rename, contract_map, map_map_apply, push_comp, coord_comp]
    have e : ∀ i, i < α.length + 2 →
        posFun ((IntervalPerm.refl α).append (IntervalPerm.swap [(a, b)] [(b, a)])) i =
          if i < α.length then i else 2 * α.length + 1 - i := fun i hi => by
      rw [posFun_append _ _ (by simpa using hi)]
      split_ifs with h
      · exact posFun_refl h
      · rw [posFun_swap _ _ (by simp; omega)]
        simp
        split_ifs <;> omega
    refine rename_contract_congr x (fun i hi => ?_) (fun i hi => ?_) <;>
      simp [Disc.source] at hi ⊢ <;> simp [Disc.target, e i hi] <;> grind
  zigzag a b α x := by
    show rename (posFun _) _ _ (actMiddle (.pairing a b) α [(a, b)] (rename (posFun _) _ _
      (act (.copairing b a) (α ++ [(a, b)]) (rename (posFun _) _ _ x)))) = x
    rw [act_copairing, actMiddle_pairing]
    simp only [rename, map_mul, ExteriorAlgebra.map_apply_ι]
    rw [map_map_apply, map_map_apply, map_map_apply]
    refine contract_zigzag _ _ _ _ x ?_ (hom_ext fun i hi => ?_)
    · rw [map_sub, map_sub, push_gen, push_gen]
      simp [Disc.source, Disc.target, posFun_ofEq']
    · simp only [LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
        LinearMap.id_apply]
      have hi' : i ≤ α.length := by simpa using hi
      rw [map_sub, push_gen, push_gen, push_gen, if_pos hi,
        if_pos (by simp [Disc.target]), if_pos (by simp [Disc.target]), push_gen,
        if_pos (by simp [Disc.source, posFun_ofEq', hi']), push_gen,
        if_pos (by simp [Disc.target, posFun_ofEq', hi']; omega),
        coord_gen, map_sub, push_gen, push_gen, push_gen, map_sub]
      simp [Disc.source, Disc.target, posFun_ofEq', dropPos, hi']
      rcases hi'.eq_or_lt with rfl | hlt
      · simp [show ¬ α.length + 1 + 1 < α.length by omega,
          show ¬ α.length + 1 + (α.length + 1) ≤ α.length by omega]
      · have h₁ : i < α.length + 3 := by omega
        simp only [h₁, if_pos, hlt, hlt.not_ge, false_and, and_false, if_false, sub_zero]
        rw [push_gen, if_pos (by simp; omega), posFun_ofEq _ (by simp; omega)]
  cyclic a c M h h' α x := by
    rw [closedOperation_eq, closedOperation_eq]
    rcases M with _ | ⟨e, _ | ⟨f, M⟩⟩
    · simp at h
    · rw [if_pos (show [a, c, e].length = 3 from rfl),
        if_pos (show ([c, e] ++ [a]).length = 3 from rfl), show (([e].length : ℤ) + 1).negOnePow = 1 from
        Int.negOnePow_even 2 even_two, one_smul]
      show _ = ExteriorAlgebra.map _ (contract _ (ExteriorAlgebra.map (push K (posFun _) _ _) x))
      simp only [contract_map, map_map_apply]
      have hr : ∀ i, i < α.length + 3 → posFun (IntervalFunctor.rotateFirst a c [e] α) i =
          if i < α.length then i else if i = α.length then α.length + 2 else i - 1 := fun i hi => by
        have H : i < (α ++ arcs [a, c, e] ++
            [([a, c, e].getLast (List.cons_ne_nil _ _), a)]).length := by
          simp [length_arcs]; omega
        rw [IntervalFunctor.rotateFirst, posFun_trans _ _ H, posFun_trans _ _ H,
          posFun_ofEq _ (posFun_lt _ (posFun_lt _ H)), posFun_ofEq _ H,
          posFun_swapLast _ _ _ (by simp [length_arcs]; omega)]
        simp [length_arcs]
        grind
      rw [push_comp, coord_comp]
      refine rename_contract_congr x (fun i hi => ?_) (fun i hi => ?_)
      · simp [length_arcs] at hi
        simp [length_arcs, hr i hi]
        grind
      · simp [length_arcs] at hi
        simp [length_arcs, hr i hi]
        grind
    · simp

end

end ChainFactorization.CircleCohomology
