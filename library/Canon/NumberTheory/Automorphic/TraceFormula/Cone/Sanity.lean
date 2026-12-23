import Canon.NumberTheory.Automorphic.TraceFormula.Cone
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

noncomputable section

open Set RootPairing

namespace TraceFormulaConeSanity

theorem sum_unique' {κ A : Type*} [AddCommMonoid A] [Unique κ] {_f : Fintype κ} (g : κ → A) :
    ∑ i, g i = g default :=
  Fintype.sum_unique g

theorem sum_empty' {κ A : Type*} [AddCommMonoid A] [IsEmpty κ] {_f : Fintype κ} (g : κ → A) :
    ∑ i, g i = 0 :=
  Fintype.sum_empty g

theorem inv_unique_apply {κ : Type*} [Unique κ] {_f : Fintype κ} {_d : DecidableEq κ}
    (A : Matrix κ κ ℝ) (h : A default default ≠ 0) (i j : κ) :
    A⁻¹ i j = (A default default)⁻¹ := by
  have hA : A⁻¹ = Matrix.of fun _ _ => (A default default)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    ext k l
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply, Matrix.of_apply,
      Subsingleton.elim k default, Subsingleton.elim l default, if_pos rfl, inv_mul_cancel₀ h]
  rw [hA, Matrix.of_apply]

theorem inv_singleton {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (δ : b.support)
    {_f : Fintype ({δ} : Set b.support)} {_d : DecidableEq ({δ} : Set b.support)}
    (i j : ({δ} : Set b.support)) :
    ((b.cartanMatrixIn ℝ).submatrix Subtype.val Subtype.val)⁻¹ i j = 1 / 2 := by
  rw [inv_unique_apply]
  · simp [Set.default_coe_singleton]
  · simp [Set.default_coe_singleton]

/-- The roots `±α` of `PGL₂` in `Hom(ℝ, ℝ)`: `α = id`. -/
def rootP : Fin 2 ↪ Module.Dual ℝ ℝ :=
  ⟨fun i => (![1, -1] : Fin 2 → ℝ) i • LinearMap.id, fun i j h => by
    have := LinearMap.congr_fun h 1
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at this⟩

/-- The coroots `±α^∨ = ±2` of `PGL₂`. -/
def corootP : Fin 2 ↪ ℝ :=
  ⟨![2, -2], fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h⟩

theorem rootP_apply (i : Fin 2) : rootP i = (![1, -1] : Fin 2 → ℝ) i • LinearMap.id := rfl

theorem corootP_apply (i : Fin 2) : corootP i = ![2, -2] i := rfl

/-- The root datum of `PGL₂` over `ℝ`: `⟨α, x⟩ = x`, `α^∨ = 2`. -/
def pgl2 : RootPairing (Fin 2) ℝ (Module.Dual ℝ ℝ) ℝ where
  toLinearMap := (Module.Dual.eval ℝ ℝ).flip
  root := rootP
  coroot := corootP
  root_coroot_two i := by fin_cases i <;> norm_num [rootP_apply, corootP_apply]
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;> ext <;> norm_num [rootP_apply, corootP_apply]
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> norm_num [rootP_apply, corootP_apply]

theorem coroot_apply (i : Fin 2) : pgl2.coroot i = ![2, -2] i := rfl

/-- The base `{α}` of `PGL₂` (the Borel `P₀`). -/
def pgl2Base : pgl2.Base where
  support := {0}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton' fun r h => by
      simpa [pgl2, rootP_apply] using LinearMap.congr_fun h 1
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton' fun r h => by simpa [pgl2, corootP_apply] using h
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp, by ext; simp [pgl2, rootP_apply]⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp, by simp [pgl2, corootP_apply]⟩)

theorem isPos_zero : pgl2Base.IsPos 0 :=
  RootPairing.Base.isPos_of_mem_support (Finset.mem_singleton_self 0)

theorem isPos_iff : ∀ i : Fin 2, pgl2Base.IsPos i ↔ i = 0
  | 0 => ⟨fun _ => rfl, fun _ => isPos_zero⟩
  | 1 => ⟨fun h1 => ((RootPairing.Base.IsPos.neg_iff_not pgl2Base 0).mp h1 isPos_zero).elim,
      fun h => absurd h (by decide)⟩

/-- The simple root `α` as an element of the support. -/
def a0 : pgl2Base.support := ⟨0, Finset.mem_singleton_self 0⟩

theorem eq_a0 (j : pgl2Base.support) : j = a0 := Subtype.ext (Finset.mem_singleton.1 j.2)

instance : Unique pgl2Base.support := ⟨⟨a0⟩, eq_a0⟩

theorem pgl2_toLinearMap (f : Module.Dual ℝ ℝ) (y : ℝ) : pgl2.toLinearMap f y = f y := rfl

theorem pgl2_root_apply (i : Fin 2) : pgl2.root i = (![1, -1] : Fin 2 → ℝ) i • LinearMap.id := rfl

/-- `ϖ_α = α / 2` (the inverse Cartan matrix of `A₁` is `1/2`), for any decidability instance. -/
theorem cartan_inv {_i : DecidableEq pgl2Base.support} :
    (pgl2Base.cartanMatrixIn ℝ)⁻¹ = Matrix.of fun _ _ => (1 / 2 : ℝ) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  rw [eq_a0 i, eq_a0 j, Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq,
    Matrix.of_apply, show (default : pgl2Base.support) = a0 from rfl,
    RootPairing.Base.cartanMatrixIn_apply_same]
  norm_num

/-- The dot product on `ℝ²`. -/
def dotR : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun _ _ _ => by rw [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring)
    (fun _ _ _ => by rw [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring)

theorem dotR_apply (x y : ℝ × ℝ) : dotR x y = x.1 * y.1 + x.2 * y.2 := rfl

theorem isPerfPair_dotR : dotR.IsPerfPair := by
  refine LinearMap.IsPerfPair.of_bijective _ ⟨fun x y h => ?_, fun f => ?_⟩
  · have h1 := LinearMap.congr_fun h (1, 0)
    have h2 := LinearMap.congr_fun h (0, 1)
    simp only [dotR_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact Prod.ext h1 h2
  · refine ⟨(f (1, 0), f (0, 1)), LinearMap.ext fun y => ?_⟩
    have hy : y = y.1 • ((1 : ℝ), (0 : ℝ)) + y.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_rhs => rw [hy, map_add, map_smul, map_smul]
    rw [dotR_apply, smul_eq_mul, smul_eq_mul]; ring

/-- The roots of `A₂`: `α, β, α + β, -α, -β, -(α + β)` (`α = x₁`, `β = x₂` on `𝔞₀ = ℝ²`). -/
def a2Root : Fin 6 → ℝ × ℝ := ![(1, 0), (0, 1), (1, 1), (-1, 0), (0, -1), (-1, -1)]

/-- The coroots of `A₂`. -/
def a2Coroot : Fin 6 → ℝ × ℝ := ![(2, -1), (-1, 2), (1, 1), (-2, 1), (1, -2), (-1, -1)]

/-- The reflection `s_i` on root indices. -/
def a2Refl : Fin 6 → Fin 6 → Fin 6 :=
  ![![3, 2, 1, 0, 5, 4], ![2, 4, 0, 5, 1, 3], ![4, 3, 5, 1, 0, 2],
    ![3, 2, 1, 0, 5, 4], ![2, 4, 0, 5, 1, 3], ![4, 3, 5, 1, 0, 2]]

theorem a2Refl_involutive (i : Fin 6) : Function.Involutive (a2Refl i) := by
  have h : ∀ i j : Fin 6, a2Refl i (a2Refl i j) = j := by decide
  exact h i

theorem a2Root_injective : Function.Injective a2Root := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [a2Root, Prod.ext_iff] <;> norm_num at h

theorem a2Coroot_injective : Function.Injective a2Coroot := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [a2Coroot, Prod.ext_iff] <;> norm_num at h

/-- The root pairing of type `A₂` (of `PGL₃`) over `ℝ`. -/
def a2 : RootPairing (Fin 6) ℝ (ℝ × ℝ) (ℝ × ℝ) where
  toLinearMap := dotR
  isPerfPair_toLinearMap := isPerfPair_dotR
  root := ⟨a2Root, a2Root_injective⟩
  coroot := ⟨a2Coroot, a2Coroot_injective⟩
  root_coroot_two i := by
    fin_cases i <;> simp [dotR_apply, a2Root, a2Coroot] <;> norm_num
  reflectionPerm i := (a2Refl_involutive i).toPerm
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;>
      simp [dotR_apply, a2Root, a2Coroot, a2Refl, Prod.ext_iff] <;> norm_num
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;>
      simp [dotR_apply, a2Root, a2Coroot, a2Refl, Prod.ext_iff] <;> norm_num

theorem a2_pairing (i : Fin 6) (x : ℝ × ℝ) :
    a2.toLinearMap (a2.root i) x = (a2Root i).1 * x.1 + (a2Root i).2 * x.2 := rfl

theorem a2_root_apply (i : Fin 6) : a2.root i = a2Root i := rfl

theorem a2_coroot_apply (i : Fin 6) : a2.coroot i = a2Coroot i := rfl

theorem a2_root_mem_closure {s : Set (ℝ × ℝ)} (h0 : a2.root 0 ∈ AddSubmonoid.closure s)
    (h1 : a2.root 1 ∈ AddSubmonoid.closure s) (i : Fin 6) :
    a2.root i ∈ AddSubmonoid.closure s ∨ -a2.root i ∈ AddSubmonoid.closure s := by
  simp only [a2_root_apply] at h0 h1 ⊢
  have h2 : a2Root 2 = a2Root 0 + a2Root 1 := by simp [a2Root]
  have h3 : -a2Root 3 = a2Root 0 := by simp [a2Root]
  have h4 : -a2Root 4 = a2Root 1 := by simp [a2Root]
  have h5 : -a2Root 5 = a2Root 0 + a2Root 1 := by simp [a2Root]
  fin_cases i
  · exact Or.inl h0
  · exact Or.inl h1
  · exact Or.inl (h2 ▸ add_mem h0 h1)
  · exact Or.inr (h3 ▸ h0)
  · exact Or.inr (h4 ▸ h1)
  · exact Or.inr (h5 ▸ add_mem h0 h1)

theorem a2_coroot_mem_closure {s : Set (ℝ × ℝ)} (h0 : a2.coroot 0 ∈ AddSubmonoid.closure s)
    (h1 : a2.coroot 1 ∈ AddSubmonoid.closure s) (i : Fin 6) :
    a2.coroot i ∈ AddSubmonoid.closure s ∨ -a2.coroot i ∈ AddSubmonoid.closure s := by
  simp only [a2_coroot_apply] at h0 h1 ⊢
  have h2 : a2Coroot 2 = a2Coroot 0 + a2Coroot 1 := by simp [a2Coroot]; norm_num
  have h3 : -a2Coroot 3 = a2Coroot 0 := by simp [a2Coroot]
  have h4 : -a2Coroot 4 = a2Coroot 1 := by simp [a2Coroot]
  have h5 : -a2Coroot 5 = a2Coroot 0 + a2Coroot 1 := by simp [a2Coroot]; norm_num
  fin_cases i
  · exact Or.inl h0
  · exact Or.inl h1
  · exact Or.inl (h2 ▸ add_mem h0 h1)
  · exact Or.inr (h3 ▸ h0)
  · exact Or.inr (h4 ▸ h1)
  · exact Or.inr (h5 ▸ add_mem h0 h1)

/-- The base `Δ₀ = {α, β}` of `A₂` (the Borel `P₀` of `PGL₃`). -/
def a2Base : a2.Base where
  support := {0, 1}
  linearIndepOn_root := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    simpa [a2_root_apply, a2Root, Prod.ext_iff] using h
  linearIndepOn_coroot := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    simp only [a2_coroot_apply, a2Coroot, Prod.ext_iff] at h
    simp at h
    constructor <;> linarith [h.1, h.2]
  root_mem_or_neg_mem := a2_root_mem_closure
    (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
  coroot_mem_or_neg_mem := a2_coroot_mem_closure
    (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)

theorem a2_support : a2Base.support = {0, 1} := rfl

/-- The simple roots `α`, `β` as elements of the support. -/
def sα : a2Base.support := ⟨0, by simp [a2_support]⟩

/-- See `sα`. -/
def sβ : a2Base.support := ⟨1, by simp [a2_support]⟩

theorem sα_ne_sβ : sα ≠ sβ := fun h => by simpa [sα, sβ] using congrArg Subtype.val h

theorem support_cases (i : a2Base.support) : i = sα ∨ i = sβ := by
  obtain ⟨i, hi⟩ := i
  rw [a2_support, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem sum_support {A : Type*} [AddCommMonoid A] (f : a2Base.support → A) :
    ∑ i, f i = f sα + f sβ :=
  Fintype.sum_eq_add sα sβ sα_ne_sβ fun i ⟨h1, h2⟩ => by
    rcases support_cases i with rfl | rfl
    exacts [absurd rfl h1, absurd rfl h2]

/-- The Cartan matrix of `A₂`: `2` on the diagonal, `-1` off it. -/
theorem a2_cartan (i j : a2Base.support) :
    a2Base.cartanMatrixIn ℝ i j = if i = j then 2 else -1 := by
  have h := RootPairing.Base.algebraMap_cartanMatrixIn_apply (S := ℝ) a2Base i j
  rw [Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [h, ← RootPairing.root_coroot_eq_pairing]
  rcases support_cases i with rfl | rfl <;> rcases support_cases j with rfl | rfl <;>
    simp only [sα_ne_sβ, sα_ne_sβ.symm, if_true, if_false] <;>
    simp [sα, sβ, a2_pairing, a2_coroot_apply, a2Root, a2Coroot]

/-- `C⁻¹ = (1/3) [[2, 1], [1, 2]]`, for any decidability instance. -/
theorem a2_cartan_inv {_i : DecidableEq a2Base.support} :
    (a2Base.cartanMatrixIn ℝ)⁻¹ = Matrix.of fun i j => if i = j then (2 / 3 : ℝ) else 1 / 3 := by
  apply Matrix.inv_eq_left_inv
  ext i j
  rw [Matrix.mul_apply, sum_support, Matrix.one_apply]
  simp only [Matrix.of_apply, a2_cartan]
  rcases support_cases i with rfl | rfl <;> rcases support_cases j with rfl | rfl <;>
    simp [sα_ne_sβ, sα_ne_sβ.symm] <;> norm_num

theorem a2_toLinearMap (x y : ℝ × ℝ) : a2.toLinearMap x y = x.1 * y.1 + x.2 * y.2 := rfl

@[simp] theorem default_val : ((default : pgl2Base.support) : Fin 2) = 0 := rfl

@[simp] theorem sα_val : (sα : Fin 6) = 0 := rfl

@[simp] theorem sβ_val : (sβ : Fin 6) = 1 := rfl

@[simp] theorem a0_val : ((a0 : pgl2Base.support) : Fin 2) = 0 := rfl

instance : Unique (univ : Set pgl2Base.support) :=
  ⟨⟨⟨a0, mem_univ _⟩⟩, fun i => Subtype.ext (eq_a0 i.1)⟩

@[simp] theorem default_univ_val :
    ((default : (univ : Set pgl2Base.support)) : pgl2Base.support) = a0 := rfl

theorem root0_ne : pgl2.root 0 ≠ 0 := fun h => by
  have := LinearMap.congr_fun h 1
  simp [pgl2_root_apply] at this

theorem sα_notMem : sα ∉ ({sβ} : Set a2Base.support) := by simp [sα_ne_sβ]

theorem parabolicRestriction_empty {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) :
    b.parabolicRestriction ∅ = 1 := by
  unfold Base.parabolicRestriction
  rw [sum_empty', sub_zero]

theorem parabolicProjection_empty {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) :
    b.parabolicProjection ∅ = 1 := by
  unfold Base.parabolicProjection
  rw [sum_empty', sub_zero]

theorem parabolicSimpleRoot_empty {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base)
    (i : {i : b.support // i ∉ (∅ : Set b.support)}) :
    b.parabolicSimpleRoot ∅ i = P.root i.1.1 := by
  rw [Base.parabolicSimpleRoot, parabolicRestriction_empty]
  rfl

theorem parabolicSimpleCoroot_empty {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base)
    (i : {i : b.support // i ∉ (∅ : Set b.support)}) :
    b.parabolicSimpleCoroot ∅ i = P.coroot i.1.1 := by
  rw [Base.parabolicSimpleCoroot, parabolicProjection_empty]
  rfl

/-- `λ_P = λ - ½ λ(δ^∨) δ` for `Θ = {δ}`. -/
theorem parabolicRestriction_singleton {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (δ : b.support)
    (x : M) :
    b.parabolicRestriction {δ} x = x - (1 / 2 : ℝ) • (P.toLinearMap x (P.coroot δ) • P.root δ) := by
  unfold Base.parabolicRestriction
  rw [sum_unique', sum_unique', inv_singleton]
  simp [Set.default_coe_singleton, LinearMap.smulRight_apply]

/-- `ϖ_α(H) = H / 2` on `PGL₂`. -/
theorem pgl2_weight (i : pgl2Base.support) (H : ℝ) :
    pgl2.toLinearMap (pgl2Base.rootSpanFundamentalWeight i) H = H / 2 := by
  unfold Base.rootSpanFundamentalWeight
  rw [sum_unique', cartan_inv]
  simp [pgl2_toLinearMap, pgl2_root_apply]
  ring

/-- The weight of `M_G = G` (`Θ = univ`) on `PGL₂`: `Σ_j (C⁻¹)_{ij} α_j(H) = H / 2`. -/
theorem pgl2_relWeight {_f : Fintype (univ : Set pgl2Base.support)}
    {_d : DecidableEq (univ : Set pgl2Base.support)} (i : (univ : Set pgl2Base.support)) (H : ℝ) :
    ∑ j : (univ : Set pgl2Base.support), ((pgl2Base.cartanMatrixIn ℝ).submatrix Subtype.val
      Subtype.val)⁻¹ i j * pgl2.toLinearMap (pgl2.root j.1.1) H = H / 2 := by
  rw [sum_unique', inv_unique_apply]
  · simp [Matrix.submatrix_apply, RootPairing.Base.cartanMatrixIn_apply_same, pgl2_toLinearMap,
      pgl2_root_apply]
    ring
  · simp [Matrix.submatrix_apply, RootPairing.Base.cartanMatrixIn_apply_same]

/-- `ϖ_α(H) = (2H₁ + H₂)/3` on `A₂`. -/
theorem a2_weight_α (H : ℝ × ℝ) :
    a2.toLinearMap (a2Base.rootSpanFundamentalWeight sα) H = (2 * H.1 + H.2) / 3 := by
  unfold Base.rootSpanFundamentalWeight
  rw [sum_support, a2_cartan_inv]
  simp [Matrix.of_apply, sα_ne_sβ, a2_toLinearMap, a2_root_apply, a2Root]
  ring

/-- `ϖ_β(H) = (H₁ + 2H₂)/3` on `A₂`. -/
theorem a2_weight_β (H : ℝ × ℝ) :
    a2.toLinearMap (a2Base.rootSpanFundamentalWeight sβ) H = (H.1 + 2 * H.2) / 3 := by
  unfold Base.rootSpanFundamentalWeight
  rw [sum_support, a2_cartan_inv]
  simp [Matrix.of_apply, sα_ne_sβ.symm, a2_toLinearMap, a2_root_apply, a2Root]
  ring

theorem a2_univ_diff_β : (univ \ {sβ} : Set a2Base.support).ncard = 1 := by
  rw [show (univ \ {sβ} : Set a2Base.support) = {sα} from ext fun i => by
    rcases support_cases i with rfl | rfl <;> simp [sα_ne_sβ, sα_ne_sβ.symm], ncard_singleton]

theorem mem_rootVanishingSubspace_empty (x : ℝ) :
    x ∈ pgl2.rootVanishingSubspace (Subtype.val '' (∅ : Set pgl2Base.support)) := by
  simp [RootPairing.rootVanishingSubspace]

/-- `λ = log 2 · x` on `𝔞_M = ℝ ⧸ 0` (`L = ∅`), with values in `ℂ`. -/
def lamLog2 : (ℝ ⧸ Submodule.span ℝ (pgl2.coroot '' ∅)) →ₗ[ℝ] ℂ :=
  (Submodule.span ℝ (pgl2.coroot '' ∅)).liftQ
    (Complex.ofRealCLM.toLinearMap ∘ₗ (Real.log 2 • LinearMap.id))
    (by rw [Set.image_empty, Submodule.span_empty]; exact bot_le)

theorem rootVanishingSubspace_empty_a2 :
    a2.rootVanishingSubspace (Subtype.val '' (∅ : Set a2Base.support)) = ⊤ := by
  simp [RootPairing.rootVanishingSubspace]

/-- The longest Weyl element `w₀ = −(α ↔ β)` of `A₂` on `𝔞₀ = ℝ²`: `H ↦ (−H₂, −H₁)`, so that
`α ∘ w₀ = −β` and `β ∘ w₀ = −α`. -/
def a2LongestWeyl : a2.rootVanishingSubspace (Subtype.val '' (∅ : Set a2Base.support)) ≃ₗ[ℝ]
    a2.rootVanishingSubspace (Subtype.val '' (∅ : Set a2Base.support)) :=
  (LinearEquiv.ofTop _ rootVanishingSubspace_empty_a2).trans
    (((LinearEquiv.prodComm ℝ ℝ ℝ).trans (LinearEquiv.neg ℝ)).trans
      (LinearEquiv.ofTop _ rootVanishingSubspace_empty_a2).symm)

theorem a2_isPos_support (i : a2Base.support) : a2Base.IsPos i :=
  RootPairing.Base.isPos_of_mem_support i.2

/-- The weight of `M_G = G` on `A₂` at `α`: `Σ_j (C⁻¹)_{αj} α_j(H) = (2H₁ + H₂)/3 = ϖ_α(H)`. -/
theorem a2_relWeight_univ {_f : Fintype (univ : Set a2Base.support)}
    {_d : DecidableEq (univ : Set a2Base.support)} (H : ℝ × ℝ) :
    ∑ j : (univ : Set a2Base.support), ((a2Base.cartanMatrixIn ℝ).submatrix Subtype.val
      Subtype.val)⁻¹ ⟨sα, mem_univ _⟩ j * a2.toLinearMap (a2.root j.1.1) H =
      (2 * H.1 + H.2) / 3 := by
  classical
  have he : (Subtype.val : ↥(univ : Set a2Base.support) → a2Base.support) =
      ⇑(Equiv.Set.univ a2Base.support) := rfl
  rw [he, Matrix.inv_submatrix_equiv, a2_cartan_inv]
  rw [← (Equiv.Set.univ a2Base.support).symm.sum_comp]
  rw [sum_support]
  simp [Matrix.of_apply, sα_ne_sβ, a2_toLinearMap, a2_root_apply, a2Root]
  ring

/-- The opposite base `{-α}` of `PGL₂` (the Borel `B̄`). -/
def pgl2BaseOpp : pgl2.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton' fun r h => by
      simpa [pgl2, rootP_apply] using LinearMap.congr_fun h 1
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton' fun r h => by simpa [pgl2, corootP_apply] using h
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp, by ext; simp [pgl2, rootP_apply]⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp, by simp [pgl2, corootP_apply]⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)

theorem isPosOpp_iff : ∀ i : Fin 2, pgl2BaseOpp.IsPos i ↔ i = 1
  | 0 => ⟨fun h0 => ((RootPairing.Base.IsPos.neg_iff_not pgl2BaseOpp 1).mp h0
      (RootPairing.Base.isPos_of_mem_support (Finset.mem_singleton_self 1))).elim,
      fun h => absurd h (by decide)⟩
  | 1 => ⟨fun _ => rfl,
      fun _ => RootPairing.Base.isPos_of_mem_support (Finset.mem_singleton_self 1)⟩

theorem pgl2_reflectionPerm (i j : Fin 2) : pgl2.reflectionPerm i j = Equiv.swap 0 1 j := rfl

/-- On `PGL₂`, a root set has Levi `T` (`L = ∅`) iff it does not contain both `±α`. -/
theorem pgl2_leviRootSet_eq_empty {Ψ : Set (Fin 2)} :
    pgl2.leviRootSet Ψ = ∅ ↔ ¬(0 ∈ Ψ ∧ 1 ∈ Ψ) := by
  rw [eq_empty_iff_forall_notMem]
  constructor
  · rintro h ⟨h0, h1⟩
    exact h 0 ⟨h0, h1⟩
  · rintro h i ⟨hi, hi'⟩
    change pgl2.reflectionPerm i i ∈ Ψ at hi'
    rw [pgl2_reflectionPerm] at hi'
    fin_cases i
    · exact h ⟨hi, hi'⟩
    · exact h ⟨hi', hi⟩

theorem pgl2_isClosedRootSet_singleton (i : Fin 2) : pgl2.IsClosedRootSet {i} := by
  intro j hj k hk l hl
  rw [mem_singleton_iff] at hj hk
  rw [hj, hk] at hl
  have := LinearMap.congr_fun hl 1
  fin_cases i <;> fin_cases l <;> norm_num [pgl2_root_apply] at this

/-- `B = {α} ∈ 𝒫(T)` on `PGL₂`. -/
theorem mem_parabolicRootSetsWithLevi_B :
    ({0} : Set (Fin 2)) ∈ pgl2.parabolicRootSetsWithLevi ∅ :=
  ⟨⟨pgl2Base, pgl2_isClosedRootSet_singleton 0, fun i hi => (isPos_iff i).1 hi⟩,
    pgl2_leviRootSet_eq_empty.2 fun h => absurd h.2 (by simp)⟩

/-- `B̄ = {-α} ∈ 𝒫(T)` on `PGL₂`. -/
theorem mem_parabolicRootSetsWithLevi_Bbar :
    ({1} : Set (Fin 2)) ∈ pgl2.parabolicRootSetsWithLevi ∅ :=
  ⟨⟨pgl2BaseOpp, pgl2_isClosedRootSet_singleton 1, fun i hi => (isPosOpp_iff i).1 hi⟩,
    pgl2_leviRootSet_eq_empty.2 fun h => absurd h.1 (by simp)⟩

theorem pgl2_mk_eq_iff (x y : ℝ) :
    (Submodule.Quotient.mk x : ℝ ⧸ Submodule.span ℝ (pgl2.coroot '' ∅)) =
      Submodule.Quotient.mk y ↔ x = y := by
  rw [Submodule.Quotient.eq, Set.image_empty, Submodule.span_empty, Submodule.mem_bot, sub_eq_zero]

open Classical in
/-- `Y^c` on `𝔞_T = ℝ ⧸ 0` (`L = ∅`): `Y_Ψ = c` if `α ∈ Ψ`, `-c` otherwise, so
`Y_B − Y_B̄ = 2c = c α^∨`. -/
def pgl2OrthFamily (c : ℝ) : Set (Fin 2) → ℝ ⧸ Submodule.span ℝ (pgl2.coroot '' ∅) :=
  fun Ψ => Submodule.Quotient.mk (if 0 ∈ Ψ then c else -c)

/-- The adjacency element `β_{Ψ,Ψ'}` of two members of `𝒫(T)` on `PGL₂`, when it exists, is the
image of a coroot `α_i^∨` with `α_i ∈ Ψ` and `-α_i ∈ Ψ'`. -/
theorem pgl2_adjacentParabolicCoroot {Ψ Ψ' : Set (Fin 2)}
    (hΨ : Ψ ∈ pgl2.parabolicRootSetsWithLevi ∅)
    (h : ∃ β ∈ pgl2.separatingCorootImages Ψ Ψ', ∀ γ ∈ pgl2.separatingCorootImages Ψ Ψ',
      ∃ n : ℕ, 0 < n ∧ γ = n • β) :
    ∃ i ∈ Ψ, Equiv.swap 0 1 i ∈ Ψ' ∧
      Submodule.quotEquivOfEq (pgl2.leviCorootSpan Ψ) _
        (congrArg (fun L => Submodule.span ℝ (pgl2.coroot '' L)) hΨ.2)
        (pgl2.adjacentParabolicCoroot Ψ Ψ') = Submodule.Quotient.mk (pgl2.coroot i) := by
  classical
  rw [RootPairing.adjacentParabolicCoroot, dif_pos h]
  obtain ⟨_, ⟨i, ⟨hi, hi'⟩, rfl⟩, hx⟩ := h.choose_spec.1
  refine ⟨i, hi.1, hi'.1, ?_⟩
  rw [← hx]
  rfl

/-- `τ_{P₀}` on `A₂` is the indicator of the acute chamber `{α > 0, β > 0}`. -/
theorem a2_chamber_empty (H : ℝ × ℝ) :
    a2Base.chamberIndicator ∅ H = if 0 < H.1 ∧ 0 < H.2 then 1 else 0 := by
  unfold Base.chamberIndicator
  by_cases h : 0 < H.1 ∧ 0 < H.2
  · rw [if_pos h, if_pos]
    rintro ⟨i, -⟩
    rcases support_cases i with rfl | rfl
    · simpa [parabolicSimpleRoot_empty, a2_toLinearMap, a2_root_apply, a2Root] using h.1
    · simpa [parabolicSimpleRoot_empty, a2_toLinearMap, a2_root_apply, a2Root] using h.2
  · rw [if_neg h, if_neg]
    intro h'
    have h1 := h' ⟨sα, notMem_empty _⟩
    have h2 := h' ⟨sβ, notMem_empty _⟩
    simp only [parabolicSimpleRoot_empty, a2_toLinearMap, a2_root_apply] at h1 h2
    norm_num [a2Root] at h1 h2
    exact h ⟨h1, h2⟩

/-- `τ_{P₀}(1, -1/4) = 0` on `A₂`: the point lies in the obtuse cone but not in the chamber. -/
theorem chamberIndicator_a2_offChamber :
    a2Base.chamberIndicator ∅ ((1 : ℝ), (-1 / 4 : ℝ)) = 0 := by
  rw [a2_chamber_empty]
  norm_num

/-- For the maximal `P` with `Θ = {β}` on `A₂`, `τ_P(-1/4, 1) = 1`: it tests `α_P = α + β/2`, not
`α` (which is negative there). -/
theorem chamberIndicator_a2_levi :
    a2Base.chamberIndicator {sβ} ((-1 / 4 : ℝ), (1 : ℝ)) = 1 := by
  unfold Base.chamberIndicator
  rw [if_pos]
  rintro ⟨i, hi⟩
  rcases support_cases i with rfl | rfl
  · rw [Base.parabolicSimpleRoot, parabolicRestriction_singleton]
    norm_num [a2_toLinearMap, a2_root_apply, a2_coroot_apply, a2Root, a2Coroot]
  · exact absurd (mem_singleton sβ) hi

/-- `τ_G = 1`. -/
theorem chamberIndicator_univ {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (H : N) :
    b.chamberIndicator univ H = 1 := by
  unfold Base.chamberIndicator
  rw [if_pos]
  rintro ⟨i, hi⟩
  exact absurd (mem_univ i) hi

/-- `τ̂_{P₀}(1, -1/4) = 1` on `A₂`: `ϖ_α = 7/12 > 0`, `ϖ_β = 1/6 > 0` although `β < 0`. -/
theorem corootConeIndicator_a2_obtuse :
    a2Base.corootConeIndicator ∅ ((1 : ℝ), (-1 / 4 : ℝ)) = 1 := by
  unfold Base.corootConeIndicator
  rw [if_pos]
  rintro ⟨i, -⟩
  rcases support_cases i with rfl | rfl
  · rw [a2_weight_α]; norm_num
  · rw [a2_weight_β]; norm_num

/-- `τ̂_{P₀}(β^∨) = 0` on `A₂`: `ϖ_α(β^∨) = 0`, the cone is open. -/
theorem corootConeIndicator_a2_wall :
    a2Base.corootConeIndicator ∅ ((-1 : ℝ), (2 : ℝ)) = 0 := by
  unfold Base.corootConeIndicator
  rw [if_neg]
  intro h
  have := h ⟨sα, notMem_empty _⟩
  rw [a2_weight_α] at this
  norm_num at this

/-- `τ̂_G = 1`. -/
theorem corootConeIndicator_univ {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (H : N) :
    b.corootConeIndicator univ H = 1 := by
  unfold Base.corootConeIndicator
  rw [if_pos]
  rintro ⟨i, hi⟩
  exact absurd (mem_univ i) hi

/-- For `Θ = {β}` on `A₂`, `τ̂_P(H) = 1` when `ϖ_α(H) > 0`. -/
theorem a2_corootCone_β (H : ℝ × ℝ) (h : 0 < 2 * H.1 + H.2) :
    a2Base.corootConeIndicator {sβ} H = 1 := by
  unfold Base.corootConeIndicator
  rw [if_pos]
  rintro ⟨i, hi⟩
  rcases support_cases i with rfl | rfl
  · rw [a2_weight_α]; linarith
  · exact absurd (mem_singleton sβ) hi

/-- For `Θ = {β}` on `A₂`, `τ̂_P = [ϖ_α > 0]`. -/
theorem a2_corootCone_β_iff (H : ℝ × ℝ) :
    a2Base.corootConeIndicator {sβ} H = if 0 < 2 * H.1 + H.2 then 1 else 0 := by
  by_cases h : 0 < 2 * H.1 + H.2
  · rw [if_pos h, a2_corootCone_β _ h]
  · rw [if_neg h]
    unfold Base.corootConeIndicator
    rw [if_neg]
    intro h'
    have := h' ⟨sα, sα_notMem⟩
    rw [a2_weight_α] at this
    exact h (by linarith)

/-- `τ_{P₁}^G = τ_{P₁}`. -/
theorem relativeChamberIndicator_univ {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (Θ₁ : Set b.support)
    (H : N) : b.relativeChamberIndicator Θ₁ univ H = b.chamberIndicator Θ₁ H := by
  unfold Base.relativeChamberIndicator Base.chamberIndicator
  by_cases h : ∀ i : {i : b.support // i ∉ Θ₁}, 0 < P.toLinearMap (b.parabolicSimpleRoot Θ₁ i) H
  · rw [if_pos h, if_pos]
    intro i hi
    exact h ⟨i.1, hi⟩
  · rw [if_neg h, if_neg]
    intro h'
    exact h fun i => h' ⟨i.1, mem_univ _⟩ i.2

/-- `τ_{P₀}^P` for `Θ = {β}` on `A₂` only tests `β`: it is `1` whenever `β(H) > 0`. -/
theorem relativeChamberIndicator_a2 (H : ℝ × ℝ) (hH : 0 < H.2) :
    a2Base.relativeChamberIndicator ∅ {sβ} H = 1 := by
  unfold Base.relativeChamberIndicator
  rw [if_pos]
  rintro ⟨i, hi⟩ h
  rw [mem_singleton_iff] at hi
  subst hi
  rw [parabolicSimpleRoot_empty]
  simpa [a2_toLinearMap, a2_root_apply, a2Root] using hH

/-- `τ_{P₀}^P(-1, 1) = 1` for `Θ = {β}` on `A₂`, although `α(-1, 1) < 0`. -/
theorem relativeChamberIndicator_a2_value :
    a2Base.relativeChamberIndicator ∅ {sβ} ((-1 : ℝ), (1 : ℝ)) = 1 :=
  relativeChamberIndicator_a2 _ (by norm_num)

/-- `τ_P^P = 1`. -/
theorem relativeChamberIndicator_self {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (Θ : Set b.support)
    (H : N) : b.relativeChamberIndicator Θ Θ H = 1 := by
  unfold Base.relativeChamberIndicator
  rw [if_pos]
  intro i h
  exact absurd i.2 h

/-- `τ̂_{P₀}^P(-3, 1) = 1` for `Θ = {β}` on `A₂`: the weight of `M_P` is `β/2`, positive there,
while the weight `ϖ_β` of `G` is `-1/3`. -/
theorem relativeCorootConeIndicator_a2 :
    a2Base.relativeCorootConeIndicator ∅ {sβ} ((-3 : ℝ), (1 : ℝ)) = 1 := by
  unfold Base.relativeCorootConeIndicator
  rw [if_pos]
  rintro i -
  rw [sum_unique', inv_singleton]
  norm_num [Set.default_coe_singleton, a2_toLinearMap, a2_root_apply, a2Root]

/-- `τ̂_P^P = 1` (the `Q = P` term of (9.1)). -/
theorem relativeCorootConeIndicator_self {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (Θ : Set b.support)
    (H : N) : b.relativeCorootConeIndicator Θ Θ H = 1 := by
  unfold Base.relativeCorootConeIndicator
  rw [if_pos]
  intro i h
  exact absurd i.2 h

/-- `τ̂_{P₀}^G = τ̂_{P₀}` on `PGL₂`: both are `[H > 0]`. -/
theorem pgl2_relCorootCone (H : ℝ) :
    pgl2Base.relativeCorootConeIndicator ∅ univ H = if 0 < H then 1 else 0 := by
  unfold Base.relativeCorootConeIndicator
  by_cases h : 0 < H
  · rw [if_pos h, if_pos]
    intro i _
    rw [pgl2_relWeight]
    linarith
  · rw [if_neg h, if_neg]
    intro h'
    have := h' default (notMem_empty _)
    rw [pgl2_relWeight] at this
    exact h (by linarith)

/-- `τ̂_P^G` for `Θ = {β}` on `A₂` is `[ϖ_α > 0]`: the weight of `M_G = G` at `α` is `ϖ_α`. -/
theorem a2_relCorootCone_univ (H : ℝ × ℝ) :
    a2Base.relativeCorootConeIndicator {sβ} univ H = if 0 < 2 * H.1 + H.2 then 1 else 0 := by
  unfold Base.relativeCorootConeIndicator
  by_cases h : 0 < 2 * H.1 + H.2
  · rw [if_pos h, if_pos]
    rintro ⟨i, hmem⟩ hi
    rcases support_cases i with rfl | rfl
    · rw [a2_relWeight_univ]; linarith
    · exact absurd (mem_singleton sβ) hi
  · rw [if_neg h, if_neg]
    intro h'
    have := h' ⟨sα, mem_univ _⟩ sα_notMem
    rw [a2_relWeight_univ] at this
    exact h (by linarith)

open Classical in
/-- On `A₂`, `σ_{P₀}^{P₂} = τ_{P₀}^{P₂} τ̂_{P₂} − τ_{P₀}` for `P₂` maximal (`Θ₂ = {β}`). -/
theorem arthurSigma_a2 (H : ℝ × ℝ) :
    a2Base.arthurSigma ∅ {sβ} H = a2Base.relativeChamberIndicator ∅ {sβ} H *
      a2Base.corootConeIndicator {sβ} H - a2Base.chamberIndicator ∅ H := by
  have hne : ({sβ} : Set a2Base.support) ≠ univ := fun h => sα_notMem (h ▸ mem_univ sα)
  unfold Base.arthurSigma
  rw [Finset.sum_eq_add_of_mem {sβ} univ (Finset.mem_filter.2 ⟨Finset.mem_univ _, subset_refl _⟩)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, subset_univ _⟩) hne ?_, relativeChamberIndicator_univ,
    corootConeIndicator_univ, sdiff_self, ncard_empty, a2_univ_diff_β]
  · ring
  · rintro c hc ⟨h1, h2⟩
    exfalso
    have hβ : sβ ∈ c := (Finset.mem_filter.1 hc).2 (mem_singleton sβ)
    by_cases hα : sα ∈ c
    · exact h2 (eq_univ_of_forall fun i => by rcases support_cases i with rfl | rfl <;> assumption)
    · exact h1 (ext fun i => by
        rcases support_cases i with rfl | rfl <;> simp [hα, hβ, sα_ne_sβ])

/-- Figure 8.5: on `A₂`, `σ_{P₀}^{P₂}(1, 1) = 0` (the corner of the chamber is cancelled) and
`σ_{P₀}^{P₂}(0, 1) = 1` (the wall `α = 0` lies in the half-open cone spanned by `ϖ_β^∨`,
included, and `β^∨`, excluded). -/
theorem arthurSigma_a2_values :
    a2Base.arthurSigma ∅ {sβ} ((1 : ℝ), (1 : ℝ)) = 0 ∧
      a2Base.arthurSigma ∅ {sβ} ((0 : ℝ), (1 : ℝ)) = 1 := by
  rw [arthurSigma_a2, arthurSigma_a2, relativeChamberIndicator_a2 _ (by norm_num),
    relativeChamberIndicator_a2 _ (by norm_num), a2_corootCone_β _ (by norm_num),
    a2_corootCone_β _ (by norm_num), a2_chamber_empty, a2_chamber_empty]
  norm_num

/-- `σ_{P₁}^G = τ_{P₁}`: with `P₂ = G`, `Q` ranges over `G` alone. -/
theorem arthurSigma_univ {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (Θ₁ : Set b.support) (H : N) :
    b.arthurSigma Θ₁ univ H = b.chamberIndicator Θ₁ H := by
  classical
  unfold Base.arthurSigma
  rw [Finset.sum_eq_single_of_mem univ (Finset.mem_filter.2 ⟨Finset.mem_univ _, subset_refl _⟩)
    fun Θ hΘ hne => absurd (univ_subset_iff.1 (Finset.mem_filter.1 hΘ).2) hne,
    relativeChamberIndicator_univ, corootConeIndicator_univ, sdiff_self, ncard_empty]
  ring

open Classical in
/-- `Γ'_G(H, X) = 1`. -/
theorem arthurGammaPrime_univ {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (H X : N) :
    b.arthurGammaPrime univ H X = 1 := by
  rw [Base.arthurGammaPrime, Finset.sum_eq_zero fun Q _ =>
    absurd (subset_univ _) (Finset.mem_filter.1 Q.2).2.2, corootConeIndicator_univ]
  simp

open Classical in
/-- On `PGL₂`, `Γ'_{P₀}(H, X) = τ̂_{P₀}(H) − τ̂_{P₀}(H − X) = [H > 0] − [H > X]`. -/
theorem arthurGammaPrime_pgl2 (H X : ℝ) :
    pgl2Base.arthurGammaPrime ∅ H X = (if 0 < H then 1 else 0) - if 0 < H - X then 1 else 0 := by
  have hmem : (univ : Set pgl2Base.support) ∈ Finset.univ.filter ((∅ : Set pgl2Base.support) ⊂ ·) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, empty_ssubset.2 ⟨a0, mem_univ _⟩⟩
  rw [Base.arthurGammaPrime, Finset.sum_attach _ (fun Q => (-1) ^ Qᶜ.ncard *
      pgl2Base.relativeCorootConeIndicator ∅ Q H * pgl2Base.arthurGammaPrime Q H X),
    Finset.sum_eq_single_of_mem univ hmem ?_, arthurGammaPrime_univ, pgl2_relCorootCone]
  · have hc : pgl2Base.corootConeIndicator ∅ (H - X) = if 0 < H - X then 1 else 0 := by
      unfold Base.corootConeIndicator
      by_cases h : 0 < H - X
      · rw [if_pos h, if_pos]
        rintro ⟨i, -⟩
        rw [pgl2_weight]
        linarith
      · rw [if_neg h, if_neg]
        intro h'
        have := h' ⟨a0, notMem_empty _⟩
        rw [pgl2_weight] at this
        exact h (by linarith)
    rw [hc]
    simp only [compl_empty, ncard_univ, Nat.card_unique, compl_univ, ncard_empty, pow_zero,
      pow_one]
    ring
  · intro Q hQ hne
    exfalso
    obtain ⟨j, hj⟩ := empty_ssubset.1 (Finset.mem_filter.1 hQ).2
    exact hne (eq_univ_of_forall fun i => by rw [eq_a0 i]; rw [eq_a0 j] at hj; exact hj)

/-- Figure 9.1 in rank one: `Γ'_{P₀}(·, X)` is the indicator of `(0, X]` (`X = 2`). -/
theorem arthurGammaPrime_pgl2_interval :
    pgl2Base.arthurGammaPrime ∅ 1 2 = 1 ∧ pgl2Base.arthurGammaPrime ∅ 2 2 = 1 ∧
      pgl2Base.arthurGammaPrime ∅ 0 2 = 0 ∧ pgl2Base.arthurGammaPrime ∅ 3 2 = 0 := by
  simp only [arthurGammaPrime_pgl2]
  norm_num

open Classical in
/-- Figure 9.1 (`G = SL(3)`, `P` maximal, `Θ = {β}`): for `ϖ_α(X) > 0`, `Γ'_P(·, X)` is the
indicator of the half-open interval `0 < ϖ_α(H) ≤ ϖ_α(X)`. -/
theorem arthurGammaPrime_a2_maximal (H X : ℝ × ℝ) (hX : 0 < 2 * X.1 + X.2) :
    a2Base.arthurGammaPrime {sβ} H X =
      if 0 < 2 * H.1 + H.2 ∧ 2 * H.1 + H.2 ≤ 2 * X.1 + X.2 then 1 else 0 := by
  have hne : ({sβ} : Set a2Base.support) ≠ univ := fun h => sα_notMem (h ▸ mem_univ sα)
  have hmem :
      (univ : Set a2Base.support) ∈ Finset.univ.filter (({sβ} : Set a2Base.support) ⊂ ·) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, ssubset_univ_iff.2 hne⟩
  have hc : ({sβ} : Set a2Base.support)ᶜ.ncard = 1 := by
    rw [← a2_univ_diff_β, compl_eq_univ_sdiff]
  rw [Base.arthurGammaPrime, Finset.sum_attach _ (fun Q => (-1) ^ Qᶜ.ncard *
      a2Base.relativeCorootConeIndicator {sβ} Q H * a2Base.arthurGammaPrime Q H X),
    Finset.sum_eq_single_of_mem univ hmem ?_, arthurGammaPrime_univ, a2_relCorootCone_univ,
    a2_corootCone_β_iff, hc, compl_univ, ncard_empty]
  · simp only [Prod.fst_sub, Prod.snd_sub]
    have key : (0 < 2 * (H.1 - X.1) + (H.2 - X.2)) ↔ ¬(2 * H.1 + H.2 ≤ 2 * X.1 + X.2) := by
      rw [not_le]; constructor <;> intro h <;> linarith
    by_cases h1 : 0 < 2 * H.1 + H.2 <;> by_cases h2 : 2 * H.1 + H.2 ≤ 2 * X.1 + X.2
    · simp [h1, h2, key]
    · simp [h1, h2, key]
    · simp [h1, h2, key]
    · exact absurd (hX.trans (not_le.1 h2)) h1
  · intro Q hQ hQne
    exfalso
    obtain ⟨j, hjQ, hj⟩ := exists_of_ssubset (Finset.mem_filter.1 hQ).2
    have hβ : sβ ∈ Q := (Finset.mem_filter.1 hQ).2.1 (mem_singleton sβ)
    have hjα : j = sα := by
      rcases support_cases j with rfl | rfl
      · rfl
      · exact absurd (mem_singleton sβ) hj
    subst hjα
    exact hQne (eq_univ_of_forall fun i => by
      rcases support_cases i with rfl | rfl <;> assumption)

/-- On `PGL₂`: `φ_{P₀}(0, ·) = [ϖ > 0]` (`Λ(α^∨) = 0 ≤ 0`), `φ_{P₀}(α, ·) = [ϖ ≤ 0]`. -/
theorem langlandsChamberIndicator_pgl2 :
    pgl2Base.langlandsChamberIndicator ∅ 0 1 = 1 ∧
      pgl2Base.langlandsChamberIndicator ∅ (pgl2.root 0) 1 = 0 ∧
      pgl2Base.langlandsChamberIndicator ∅ (pgl2.root 0) (-1) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold Base.langlandsChamberIndicator
  · rw [if_pos]
    rintro ⟨i, -⟩
    rw [pgl2_weight]
    exact ⟨fun _ => by norm_num, fun h => by simp at h⟩
  · rw [if_neg]
    intro h
    have := (h ⟨a0, notMem_empty _⟩).2
    rw [pgl2_weight, parabolicSimpleCoroot_empty, pgl2_toLinearMap] at this
    norm_num [pgl2_root_apply, coroot_apply] at this
  · rw [if_pos]
    rintro ⟨i, hi⟩
    rw [pgl2_weight, parabolicSimpleCoroot_empty, pgl2_toLinearMap, eq_a0 i]
    norm_num [pgl2_root_apply, coroot_apply]

/-- `φ_G(Λ, ·) = 1`: `Δ_G` is empty. -/
theorem langlandsChamberIndicator_univ {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (Λ : M) (H : N) :
    b.langlandsChamberIndicator univ Λ H = 1 := by
  unfold Base.langlandsChamberIndicator
  rw [if_pos]
  rintro ⟨i, hi⟩
  exact absurd (mem_univ i) hi

open Classical in
/-- For `Λ` in the positive chamber `(𝔞_Q^*)^+`, `φ_Q(Λ, H) = Π_{α ∈ Δ_Q} [ϖ_α(H) ≤ 0]`. -/
theorem langlandsChamberIndicator_of_mem_positiveChamber {ι M N : Type*} [AddCommGroup M]
    [Module ℝ M] [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base)
    (Θ : Set b.support) (Λ : M) (hΛ : Λ ∈ b.positiveChamber Θ) (H : N) :
    b.langlandsChamberIndicator Θ Λ H =
      if ∀ i : {i : b.support // i ∉ Θ},
        P.toLinearMap (b.rootSpanFundamentalWeight i.1) H ≤ 0 then 1 else 0 := by
  unfold Base.langlandsChamberIndicator
  congr 1
  apply propext
  refine forall_congr' fun i => ⟨fun h => h.2 (hΛ.2 i), fun h => ⟨fun h' => ?_, fun _ => h⟩⟩
  exact absurd (hΛ.2 i) (not_lt.2 h')

/-- `ε_Q(Λ) = 1` for `Λ` in the positive chamber `(𝔞_Q^*)^+`. -/
theorem langlandsSign_of_mem_positiveChamber {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (Θ : Set b.support)
    (Λ : M) (h : Λ ∈ b.positiveChamber Θ) : b.langlandsSign Θ Λ = 1 := by
  have hs : {i : {i : b.support // i ∉ Θ} |
      P.toLinearMap Λ (b.parabolicSimpleCoroot Θ i) ≤ 0} = ∅ :=
    eq_empty_iff_forall_notMem.2 fun i hi => not_le.2 (h.2 i) hi
  unfold Base.langlandsSign
  rw [hs, ncard_empty, pow_zero]

/-- `ε_{P₀}(0) = -1` on `PGL₂`: `Λ(α^∨) = 0 ≤ 0` counts. -/
theorem langlandsSign_pgl2_zero : pgl2Base.langlandsSign ∅ 0 = -1 := by
  have hs : {i : {i : pgl2Base.support // i ∉ (∅ : Set pgl2Base.support)} |
      pgl2.toLinearMap 0 (pgl2Base.parabolicSimpleCoroot ∅ i) ≤ 0} = {⟨a0, notMem_empty _⟩} := by
    ext i
    simp only [mem_ofPred_eq, map_zero, LinearMap.zero_apply, le_refl, true_iff, mem_singleton_iff]
    exact Subtype.ext (eq_a0 _)
  unfold Base.langlandsSign
  rw [hs, ncard_singleton, pow_one]

/-- On `PGL₂` (`P₁ = P₁' = B`): `P^1 = G` and `P^{-1} = B` (`s⁻¹α = -α < 0`). -/
theorem weylSetParabolic_pgl2 :
    pgl2Base.weylSetParabolic ∅ ∅ (LinearEquiv.refl ℝ _) = univ ∧
      pgl2Base.weylSetParabolic ∅ ∅ (LinearEquiv.neg ℝ) = ∅ := by
  constructor
  · refine eq_univ_of_forall fun i => ?_
    obtain rfl := eq_a0 i
    refine Or.inr ⟨notMem_empty _, pgl2.root 0,
      ⟨root0_ne, 0, isPos_zero, by rw [parabolicRestriction_empty]; rfl⟩, fun H => ?_⟩
    rw [parabolicSimpleRoot_empty]
    rfl
  · refine eq_empty_iff_forall_notMem.2 fun i hi => ?_
    obtain rfl := eq_a0 i
    rcases hi with hi | ⟨h, φ, ⟨-, j, hj, rfl⟩, hH⟩
    · exact notMem_empty _ hi
    · obtain rfl := (isPos_iff j).1 hj
      have := hH ⟨1, mem_rootVanishingSubspace_empty 1⟩
      rw [parabolicRestriction_empty, parabolicSimpleRoot_empty] at this
      norm_num [pgl2_toLinearMap, pgl2_root_apply] at this

/-- `P^s ⊇ P₁'`. -/
theorem subset_weylSetParabolic {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (Θ₁ Θ₁' : Set b.support)
    (s : P.rootVanishingSubspace (Subtype.val '' Θ₁) ≃ₗ[ℝ]
      P.rootVanishingSubspace (Subtype.val '' Θ₁')) :
    Θ₁' ⊆ b.weylSetParabolic Θ₁ Θ₁' s :=
  subset_union_left

/-- On `A₂` (`P₁ = P₁' = P₀`): `P^1 = G`, and `P^{w₀} = P₀` for the longest Weyl element
(`w₀⁻¹α = -β`, `w₀⁻¹β = -α`). -/
theorem weylSetParabolic_a2 :
    a2Base.weylSetParabolic ∅ ∅ (LinearEquiv.refl ℝ _) = univ ∧
      a2Base.weylSetParabolic ∅ ∅ a2LongestWeyl = ∅ := by
  constructor
  · refine eq_univ_of_forall fun i => Or.inr ⟨notMem_empty _, a2.root i,
      ⟨fun h => ?_, i, a2_isPos_support i, by rw [parabolicRestriction_empty]; rfl⟩, fun H => ?_⟩
    · rcases support_cases i with rfl | rfl <;>
        simp [a2_root_apply, a2Root, Prod.ext_iff] at h
    · rw [parabolicSimpleRoot_empty]
      rfl
  · refine eq_empty_iff_forall_notMem.2 fun i hi => ?_
    rcases hi with hi | ⟨h, φ, ⟨-, j, hj, rfl⟩, hH⟩
    · exact notMem_empty _ hi
    · have h1 := hH ⟨(1, 0), by rw [rootVanishingSubspace_empty_a2]; trivial⟩
      have h2 := hH ⟨(0, 1), by rw [rootVanishingSubspace_empty_a2]; trivial⟩
      rw [parabolicRestriction_empty, parabolicSimpleRoot_empty] at h1 h2
      change a2.toLinearMap (a2.root j) (1, 0) = a2.toLinearMap (a2.root i.1) (-0, -1) at h1
      change a2.toLinearMap (a2.root j) (0, 1) = a2.toLinearMap (a2.root i.1) (-1, -0) at h2
      rcases support_cases i with rfl | rfl
      · have hj4 : j = 4 := by
          revert h1 h2
          fin_cases j <;> norm_num [a2_pairing, a2Root]
          rfl
        subst hj4
        exact (RootPairing.Base.IsPos.neg_iff_not a2Base 1).1 hj (a2_isPos_support sβ)
      · have hj3 : j = 3 := by
          revert h1 h2
          fin_cases j <;> norm_num [a2_pairing, a2Root]
          rfl
        subst hj3
        exact (RootPairing.Base.IsPos.neg_iff_not a2Base 0).1 hj (a2_isPos_support sα)

/-- `Y = 0` is a positive `(G,M)`-orthogonal set (Corollary 17.5's trivial set). -/
theorem isLeviOrthogonalSet_zero {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (P : RootPairing ι ℝ M N) (L : Set ι) :
    P.IsLeviOrthogonalSet (Ici 0) L 0 := by
  intro Ψ _ Ψ' _ _
  exact ⟨0, mem_Ici.2 le_rfl, by simp⟩

/-- On `PGL₂` with `L = ∅`, `Y^c` (`Y_B − Y_B̄ = c α^∨`) is a `(G,T)`-orthogonal set with
coefficients in any `S ∋ c`. -/
theorem isLeviOrthogonalSet_pgl2 (S : Set ℝ) (c : ℝ) (hc : c ∈ S) :
    pgl2.IsLeviOrthogonalSet S ∅ (pgl2OrthFamily c) := by
  intro Ψ hΨ Ψ' hΨ' h
  obtain ⟨i, hi, hi', he⟩ := pgl2_adjacentParabolicCoroot hΨ h
  refine ⟨c, hc, ?_⟩
  rw [he, pgl2OrthFamily, pgl2OrthFamily, ← Submodule.Quotient.mk_sub,
    ← Submodule.Quotient.mk_smul, pgl2_mk_eq_iff, coroot_apply]
  have hL := pgl2_leviRootSet_eq_empty.1 hΨ.2
  have hL' := pgl2_leviRootSet_eq_empty.1 hΨ'.2
  fin_cases i
  · have h0' : (0 : Fin 2) ∉ Ψ' := fun h0 => hL' ⟨h0, hi'⟩
    simp only [Fin.zero_eta, Fin.isValue] at hi
    rw [if_pos hi, if_neg h0']
    norm_num; ring
  · have h0 : (0 : Fin 2) ∉ Ψ := fun h0 => hL ⟨h0, hi⟩
    have h0' : (0 : Fin 2) ∈ Ψ' := by simpa using hi'
    rw [if_neg h0, if_pos h0']
    norm_num; ring

/-- Positivity is not orthogonality: on `PGL₂` (`L = ∅`, `𝒫(T) = {B, B̄}`), the family with
`Y_B − Y_B̄ = α^∨` is a positive `(G,T)`-orthogonal set, while the family with
`Y_B − Y_B̄ = −α^∨` is orthogonal (`S = univ`) but not positive. -/
theorem isLeviOrthogonalSet_pgl2_positive :
    pgl2.IsLeviOrthogonalSet (Ici 0) ∅ (pgl2OrthFamily 1) ∧
      pgl2.IsLeviOrthogonalSet univ ∅ (pgl2OrthFamily (-1)) ∧
      ¬pgl2.IsLeviOrthogonalSet (Ici 0) ∅ (pgl2OrthFamily (-1)) := by
  refine ⟨isLeviOrthogonalSet_pgl2 _ 1 (mem_Ici.2 zero_le_one),
    isLeviOrthogonalSet_pgl2 _ _ (mem_univ _), fun hY => ?_⟩
  have hsep : pgl2.leviProjection {0} (pgl2.coroot 0) ∈ pgl2.separatingCorootImages {0} {1} :=
    ⟨pgl2.coroot 0, ⟨0, ⟨⟨rfl, by rw [mem_parabolicRootSetsWithLevi_B.2]; exact notMem_empty _⟩,
      ⟨(by decide : Equiv.swap (0 : Fin 2) 1 0 = 1),
        by rw [mem_parabolicRootSetsWithLevi_Bbar.2]; exact notMem_empty _⟩⟩, rfl⟩, rfl⟩
  have hadj : ∃ β ∈ pgl2.separatingCorootImages {0} {1},
      ∀ γ ∈ pgl2.separatingCorootImages {0} {1}, ∃ n : ℕ, 0 < n ∧ γ = n • β := by
    refine ⟨_, hsep, ?_⟩
    rintro _ ⟨_, ⟨j, ⟨hj, -⟩, rfl⟩, rfl⟩
    exact ⟨1, one_pos, by rw [hj.1, one_smul]⟩
  obtain ⟨r, hr, h⟩ := hY {0} mem_parabolicRootSetsWithLevi_B {1}
    mem_parabolicRootSetsWithLevi_Bbar hadj
  obtain ⟨i, hi, -, he⟩ := pgl2_adjacentParabolicCoroot mem_parabolicRootSetsWithLevi_B hadj
  rw [mem_singleton_iff] at hi
  subst hi
  rw [he, pgl2OrthFamily, pgl2OrthFamily, ← Submodule.Quotient.mk_sub,
    ← Submodule.Quotient.mk_smul, pgl2_mk_eq_iff, coroot_apply] at h
  simp at h
  have := mem_Ici.1 hr
  linarith

/-- The trivial set `Y = 0` gives the family `c_P = 1`. -/
theorem orthogonalSetFamily_zero {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (P : RootPairing ι ℝ M N) (L Ψ : Set ι)
    (lam : (N ⧸ Submodule.span ℝ (P.coroot '' L)) →ₗ[ℝ] ℂ) :
    P.orthogonalSetFamily L 0 Ψ lam = 1 := by
  simp [RootPairing.orthogonalSetFamily]

/-- `c_P(λ, Y) = e^{λ(Y_P)} = e^{log 2} = 2` on `PGL₂` (`L = ∅`, `Y_P = 1`, `λ = log 2 · x`). -/
theorem orthogonalSetFamily_pgl2 :
    pgl2.orthogonalSetFamily ∅ (fun _ => Submodule.Quotient.mk 1) univ lamLog2 =
        Complex.exp (Real.log 2 : ℂ) ∧
      pgl2.orthogonalSetFamily ∅ (fun _ => Submodule.Quotient.mk 1) univ lamLog2 = 2 := by
  have h : pgl2.orthogonalSetFamily ∅ (fun _ => Submodule.Quotient.mk 1) univ lamLog2 =
      Complex.exp (Real.log 2 : ℂ) := by
    show Complex.exp (lamLog2 (Submodule.Quotient.mk 1)) = _
    rw [lamLog2, Submodule.liftQ_apply]
    congr 1
    simp
  refine ⟨h, ?_⟩
  rw [h, ← Complex.ofReal_exp, Real.exp_log two_pos]
  norm_num

end TraceFormulaConeSanity

