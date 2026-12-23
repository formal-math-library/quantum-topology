import Canon.NumberTheory.Automorphic.TraceFormula.RootDatum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

noncomputable section

open Set RootPairing

namespace TraceFormulaRootDatumSanity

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

theorem sum_filter_iff {κ A : Type*} [Fintype κ] [AddCommMonoid A] (p : κ → Prop)
    {_d : DecidablePred p} (s : Finset κ) (hs : ∀ i, p i ↔ i ∈ s) (g : κ → A) :
    ∑ i ∈ Finset.univ.filter p, g i = ∑ i ∈ s, g i := by
  congr 1
  ext i
  simp [hs]

theorem single_two_apply_eq_iff (a b : Fin 3) :
    (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) a = (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) b ↔
      (a = 2 ↔ b = 2) := by
  fin_cases a <;> fin_cases b <;> simp

theorem perm3_zero_eq_two :
    ∀ σ : Equiv.Perm (Fin 3), (σ 1 = 2 ↔ σ 2 = 2) → σ 0 = 2 := by decide

theorem perm3_two_eq_two :
    ∀ σ : Equiv.Perm (Fin 3), (σ 0 = 2 ↔ σ 1 = 2) → σ 2 = 2 := by decide

theorem perm3_not_const :
    ∀ σ : Equiv.Perm (Fin 3), (σ 0 = 2 ↔ σ 1 = 2) → ¬ (σ 1 = 2 ↔ σ 2 = 2) := by decide

theorem perm3_of_zero_eq_two :
    ∀ σ : Equiv.Perm (Fin 3), σ 0 = 2 → (σ 1 = 0 ∨ σ 1 = 1) ∧ (σ 2 = 0 ∨ σ 2 = 1) := by decide

theorem perm3_of_two_eq_two :
    ∀ σ : Equiv.Perm (Fin 3), σ 2 = 2 → (σ 0 = 0 ∨ σ 0 = 1) ∧ (σ 1 = 0 ∨ σ 1 = 1) := by decide

/-- `⟨α_i, α_j^∨⟩` is the Cartan entry `C_{ij}` (Mathlib's `cartanMatrixIn i j = pairingIn i j`). -/
theorem root_coroot_eq_cartanMatrixIn {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (i j : b.support) :
    P.toLinearMap (P.root i) (P.coroot j) = b.cartanMatrixIn ℝ i j := by
  rw [root_coroot_eq_pairing, ← b.algebraMap_cartanMatrixIn_apply ℝ, Algebra.algebraMap_self,
    RingHom.id_apply]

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

theorem pairing_root (i : Fin 2) (x : ℝ) :
    pgl2.toLinearMap (pgl2.root i) x = ![1, -1] i * x := rfl

theorem coroot_apply (i : Fin 2) : pgl2.coroot i = ![2, -2] i := rfl

theorem root_one : pgl2.root 1 = -pgl2.root 0 := by
  ext; simp [pgl2, rootP_apply]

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

theorem support_eq : pgl2Base.support = {0} := rfl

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

theorem forall_support {p : a2Base.support → Prop} : (∀ i, p i) ↔ p sα ∧ p sβ :=
  ⟨fun h => ⟨h _, h _⟩, fun h i => (support_cases i).elim (· ▸ h.1) (· ▸ h.2)⟩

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

theorem a2_isPos_zero : a2Base.IsPos 0 := Base.isPos_of_mem_support (by rw [a2_support]; simp)

theorem a2_isPos_one : a2Base.IsPos 1 := Base.isPos_of_mem_support (by rw [a2_support]; simp)

theorem a2_isPos_two : a2Base.IsPos 2 :=
  Base.IsPos.add a2_isPos_zero a2_isPos_one (by ext <;> simp [a2_root_apply, a2Root])

theorem a2_not_isPos_of {i j : Fin 6} (hi : a2Base.IsPos i) (h : a2.reflectionPerm i i = j) :
    ¬ a2Base.IsPos j := fun hj =>
  (Base.IsPos.neg_iff_not a2Base i).mp (by rw [← h] at hj; exact hj) hi

theorem a2_isPos_iff (i : Fin 6) : a2Base.IsPos i ↔ i ∈ ({0, 1, 2} : Finset (Fin 6)) := by
  fin_cases i
  · exact iff_of_true a2_isPos_zero (by decide)
  · exact iff_of_true a2_isPos_one (by decide)
  · exact iff_of_true a2_isPos_two (by decide)
  · exact iff_of_false (a2_not_isPos_of a2_isPos_zero (by decide)) (by decide)
  · exact iff_of_false (a2_not_isPos_of a2_isPos_one (by decide)) (by decide)
  · exact iff_of_false (a2_not_isPos_of a2_isPos_two (by decide)) (by decide)

theorem a2_filter {_d : DecidablePred fun i : Fin 6 => a2Base.IsPos i} :
    Finset.univ.filter (fun i => a2Base.IsPos i) = {0, 1, 2} := by
  ext i; simp [a2_isPos_iff]

theorem pgl2_filter {_d : DecidablePred fun i : Fin 2 => pgl2Base.IsPos i} :
    Finset.univ.filter (fun i => pgl2Base.IsPos i) = {0} := by
  ext i; simp [isPos_iff]

theorem sα_notMem : sα ∉ ({sβ} : Set a2Base.support) := by simp [sα_ne_sβ]

/-- The composition `(2, 1)` of `3`. -/
def c21 : Composition 3 := ⟨[2, 1], fun {i} h => by simp at h; omega, rfl⟩

/-- The first block of `(2, 1)`. -/
def b0 : Fin c21.length := ⟨0, by decide⟩

/-- The second block of `(2, 1)`. -/
def b1 : Fin c21.length := ⟨1, by decide⟩

theorem c21_index_0 : c21.index 0 = b0 := by
  rw [show (0 : Fin 3) = c21.embedding b0 ⟨0, by decide⟩ from Fin.ext (by decide),
    Composition.index_embedding]

theorem c21_index_1 : c21.index 1 = b0 := by
  rw [show (1 : Fin 3) = c21.embedding b0 ⟨1, by decide⟩ from Fin.ext (by decide),
    Composition.index_embedding]

theorem c21_index_2 : c21.index 2 = b1 := by
  rw [show (2 : Fin 3) = c21.embedding b1 ⟨0, by decide⟩ from Fin.ext (by decide),
    Composition.index_embedding]

/-- `ϖ_α = α / 2` on `PGL₂` (a wrong normalisation, e.g. `C` for `C⁻¹`, gives `2α`). -/
theorem simpleWeight_pgl2_apply (x : ℝ) :
    pgl2.toLinearMap (pgl2Base.rootSpanFundamentalWeight a0) x = x / 2 := by
  rw [Base.rootSpanFundamentalWeight, cartan_inv, Fintype.sum_unique, Matrix.of_apply, map_smul,
    LinearMap.smul_apply, show ((default : pgl2Base.support) : Fin 2) = 0 from rfl, pairing_root]
  simp only [Matrix.cons_val_zero, one_mul, smul_eq_mul]
  ring

/-- `ϖ_α = (2α + β)/3 = (2/3, 1/3)` on `A₂`. -/
theorem simpleWeight_a2 : a2Base.rootSpanFundamentalWeight sα = (2 / 3, 1 / 3) := by
  rw [Base.rootSpanFundamentalWeight, a2_cartan_inv, sum_support]
  simp only [Matrix.of_apply, sα_ne_sβ, if_true, if_false]
  ext <;> simp [sα, sβ, a2_root_apply, a2Root]

/-- `ϖ_α^∨ = 1` on `PGL₂` (`α(ϖ_α^∨) = 1`, `α^∨ = 2`). -/
theorem simpleCoweight_pgl2 : pgl2Base.simpleCoweight a0 = 1 := by
  rw [Base.simpleCoweight, cartan_inv, Fintype.sum_unique, Matrix.of_apply,
    show ((default : pgl2Base.support) : Fin 2) = 0 from rfl, coroot_apply]
  norm_num

/-- `ϖ_α^∨ = (1, 0)` on `A₂`: `α(ϖ_α^∨) = 1`, `β(ϖ_α^∨) = 0`. -/
theorem simpleCoweight_a2 : a2Base.simpleCoweight sα = (1, 0) := by
  rw [Base.simpleCoweight, a2_cartan_inv, sum_support]
  simp only [Matrix.of_apply, sα_ne_sβ.symm, if_true, if_false]
  ext <;> simp [sα, sβ, a2_coroot_apply, a2Coroot] <;> norm_num

open Classical in
/-- `⟨α_k, ϖ_i^∨⟩ = δ_{ki}`: `Δ̂₀^∨` is the basis dual to `Δ₀`, whenever the Cartan matrix `C` is
invertible (always, for finite `ι`). `A₁` and `A₂` have symmetric `C`; this tells `C⁻¹` from its
transpose (on `B₂`, `C (C⁻¹)ᵀ ≠ 1`). -/
theorem root_simpleCoweight {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (h : IsUnit (b.cartanMatrixIn ℝ).det)
    (k i : b.support) :
    P.toLinearMap (P.root k) (b.simpleCoweight i) = if k = i then 1 else 0 := by
  have hC := congrFun (congrFun (Matrix.mul_nonsing_inv _ h) k) i
  rw [Matrix.mul_apply, Matrix.one_apply] at hC
  rw [← hC, Base.simpleCoweight, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, root_coroot_eq_cartanMatrixIn, mul_comm]

/-- `P = P₀`: `𝔞_{P₀} = 𝔞₀`, the projection is the identity. -/
theorem parabolicProjection_of_isEmpty {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (Θ : Set b.support)
    [IsEmpty Θ] : b.parabolicProjection Θ = 1 := by
  rw [Base.parabolicProjection, sum_empty', sub_zero]

/-- `P = P₀`: the restriction is the identity. -/
theorem parabolicRestriction_of_isEmpty {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (Θ : Set b.support)
    [IsEmpty Θ] : b.parabolicRestriction Θ = 1 := by
  rw [Base.parabolicRestriction, sum_empty', sub_zero]

/-- On `A₂`, `Θ = {β}`: `H_P = (x₁ + x₂/2, 0) ∈ ker β`. -/
theorem parabolicProjection_a2 (x : ℝ × ℝ) :
    a2Base.parabolicProjection {sβ} x = (x.1 + x.2 / 2, 0) := by
  simp only [Base.parabolicProjection, sum_unique', LinearMap.sub_apply, Module.End.one_apply,
    LinearMap.smul_apply, LinearMap.smulRight_apply, inv_singleton, Set.default_coe_singleton]
  ext <;> simp [sβ, a2_toLinearMap, a2_root_apply, a2_coroot_apply, a2Root, a2Coroot] <;> ring

/-- On `PGL₂`, `P = G`: `𝔞_G = 0`, the projection is `0`. -/
theorem parabolicProjection_pgl2_G (x : ℝ) : pgl2Base.parabolicProjection {a0} x = 0 := by
  simp only [Base.parabolicProjection, sum_unique', LinearMap.sub_apply, Module.End.one_apply,
    LinearMap.smul_apply, LinearMap.smulRight_apply, inv_singleton, Set.default_coe_singleton]
  simp [a0, pairing_root, coroot_apply]
  ring

/-- On `A₂`, `Θ = {β}`: `λ_P = (λ₁, λ₁/2)`, which vanishes on `β^∨ = (-1, 2)`. -/
theorem parabolicRestriction_a2 (x : ℝ × ℝ) :
    a2Base.parabolicRestriction {sβ} x = (x.1, x.1 / 2) := by
  simp only [Base.parabolicRestriction, sum_unique', LinearMap.sub_apply, Module.End.one_apply,
    LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.flip_apply, inv_singleton,
    Set.default_coe_singleton]
  ext <;> simp [sβ, a2_toLinearMap, a2_root_apply, a2_coroot_apply, a2Root, a2Coroot]
  ring

/-- On `PGL₂`, `P = G`: `𝔞_G^* = 0`, every restriction is `0`. -/
theorem parabolicRestriction_pgl2_G (f : Module.Dual ℝ ℝ) :
    pgl2Base.parabolicRestriction {a0} f = 0 := by
  have h2 : f 2 = 2 * f 1 := by rw [← smul_eq_mul 2 (f 1), ← map_smul, smul_eq_mul, mul_one]
  ext
  simp only [Base.parabolicRestriction, sum_unique', LinearMap.sub_apply, Module.End.one_apply,
    LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.flip_apply, inv_singleton,
    Set.default_coe_singleton]
  simp [a0, pgl2_toLinearMap, pgl2_root_apply, coroot_apply, h2]

open Classical in
/-- `δ(H_P) = 0` for `δ ∈ Θ`: `H_P ∈ 𝔞_P`, whenever `C_Θ` is invertible (always, for finite `ι`).
Sensitive to `C_Θ⁻¹` against its transpose, which the symmetric `A₁`, `A₂` tests are not. -/
theorem root_parabolicProjection {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (Θ : Set b.support)
    (h : IsUnit ((b.cartanMatrixIn ℝ).submatrix (Subtype.val : Θ → b.support) Subtype.val).det)
    (δ : Θ) (H : N) :
    P.toLinearMap (P.root δ.1.1) (b.parabolicProjection Θ H) = 0 := by
  simp only [Base.parabolicProjection, LinearMap.sub_apply, Module.End.one_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, map_sub, map_sum,
    map_smul, smul_eq_mul, root_coroot_eq_cartanMatrixIn]
  have e : ∀ x : Θ, ∑ y : Θ,
      ((b.cartanMatrixIn ℝ).submatrix (Subtype.val : Θ → b.support) Subtype.val)⁻¹ y x *
        (P.toLinearMap (P.root x.1.1) H * b.cartanMatrixIn ℝ δ.1 y.1) =
      P.toLinearMap (P.root x.1.1) H *
        (((b.cartanMatrixIn ℝ).submatrix (Subtype.val : Θ → b.support) Subtype.val) *
          ((b.cartanMatrixIn ℝ).submatrix (Subtype.val : Θ → b.support) Subtype.val)⁻¹ :
            Matrix Θ Θ ℝ) δ x :=
    fun x => by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.submatrix_apply]
      ring
  rw [Finset.sum_congr rfl fun x _ => e x, Matrix.mul_nonsing_inv _ h, sub_eq_zero]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

open Classical in
/-- `λ_P(ε^∨) = 0` for `ε ∈ Θ`: `λ_P` vanishes on `𝔞₀^P`, whenever `C_Θ` is invertible (always,
for finite `ι`). Sensitive to `C_Θ⁻¹` against its transpose, which the symmetric `A₁`, `A₂` and
`A_{n−1}` tests are not. -/
theorem parabolicRestriction_coroot {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (Θ : Set b.support)
    (h : IsUnit ((b.cartanMatrixIn ℝ).submatrix (Subtype.val : Θ → b.support) Subtype.val).det)
    (ε : Θ) (f : M) :
    P.toLinearMap (b.parabolicRestriction Θ f) (P.coroot ε.1.1) = 0 := by
  simp only [Base.parabolicRestriction, LinearMap.sub_apply, Module.End.one_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.flip_apply,
    map_sub, map_sum, map_smul, smul_eq_mul, root_coroot_eq_cartanMatrixIn]
  rw [Finset.sum_comm]
  have e : ∀ y : Θ, ∑ x : Θ,
      ((b.cartanMatrixIn ℝ).submatrix (Subtype.val : Θ → b.support) Subtype.val)⁻¹ y x *
        (P.toLinearMap f (P.coroot y.1.1) * b.cartanMatrixIn ℝ x.1 ε.1) =
      P.toLinearMap f (P.coroot y.1.1) *
        (((b.cartanMatrixIn ℝ).submatrix (Subtype.val : Θ → b.support) Subtype.val)⁻¹ *
          ((b.cartanMatrixIn ℝ).submatrix (Subtype.val : Θ → b.support) Subtype.val) :
            Matrix Θ Θ ℝ) y ε :=
    fun y => by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.submatrix_apply]
      ring
  rw [Finset.sum_congr rfl fun y _ => e y, Matrix.nonsing_inv_mul _ h, sub_eq_zero]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

/-- `Φ_B = {α}` on `PGL₂`: only the positive root. -/
theorem parabolicRoots_pgl2_B : pgl2Base.parabolicRoots ∅ = {pgl2.root 0} := by
  ext x
  rw [Base.parabolicRoots, Set.mem_ofPred_eq, parabolicRestriction_of_isEmpty]
  constructor
  · rintro ⟨-, i, hi, rfl⟩
    rw [Module.End.one_apply, (isPos_iff i).1 hi]
    exact Set.mem_singleton _
  · rintro rfl
    exact ⟨pgl2.ne_zero 0, 0, isPos_zero, rfl⟩

/-- `Φ_G = ∅` (degenerate case `P = G`). -/
theorem parabolicRoots_pgl2_G : pgl2Base.parabolicRoots {a0} = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨hx, _, _, hi⟩ => hx (by rw [hi, parabolicRestriction_pgl2_G])

/-- `Φ_{P₁} = {(1, 1/2)}` on `A₂`, `Θ = {β}`: `α` and `α + β` restrict to one root (`dim 𝔫_α = 2`),
`β` to `0`. -/
theorem parabolicRoots_a2 : a2Base.parabolicRoots {sβ} = {((1 : ℝ), (1 / 2 : ℝ))} := by
  ext x
  rw [Base.parabolicRoots, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  simp only [parabolicRestriction_a2, a2_root_apply]
  constructor
  · rintro ⟨hne, i, hi, rfl⟩
    rw [a2_isPos_iff] at hi
    fin_cases i <;> simp [a2Root] at hi hne ⊢
  · rintro rfl
    exact ⟨by simp, 0, a2_isPos_zero, by simp [a2Root]⟩

/-- `⟨ρ_B, α^∨⟩ = m_α` on `PGL₂` (`= 1` for split groups): `½`, positivity and `m` all count. -/
theorem parabolicRho_pgl2_B (m : Fin 2 → ℕ) :
    pgl2.toLinearMap (pgl2Base.parabolicRho m ∅) (pgl2.coroot 0) = m 0 := by
  rw [Base.parabolicRho, pgl2_filter, Finset.sum_singleton, parabolicRestriction_of_isEmpty,
    Module.End.one_apply]
  simp [pairing_root, coroot_apply]
  ring

/-- `ρ_G = 0` (degenerate case `P = G`). -/
theorem parabolicRho_pgl2_G (m : Fin 2 → ℕ) : pgl2Base.parabolicRho m {a0} = 0 := by
  simp [Base.parabolicRho, parabolicRestriction_pgl2_G]

/-- `ρ₀ = α + β = (1, 1)` on `A₂` (`m = 1`). -/
theorem parabolicRho_a2_B : a2Base.parabolicRho (fun _ => 1) ∅ = (1, 1) := by
  rw [Base.parabolicRho, a2_filter, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, parabolicRestriction_of_isEmpty]
  ext <;> simp [a2_root_apply, a2Root] <;> norm_num

/-- `ρ_{P₁} = (1, 1/2) = (3/2) ϖ_α` on `A₂`, `Θ = {β}` (`m = 1`). -/
theorem parabolicRho_a2_P1 : a2Base.parabolicRho (fun _ => 1) {sβ} = (1, 1 / 2) := by
  rw [Base.parabolicRho, a2_filter, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [parabolicRestriction_a2, a2_root_apply, Nat.cast_one, one_smul]
  ext <;> simp [a2Root] <;> norm_num

/-- `Δ_{P₁} = {α_P} = {(1, 1/2)}` on `A₂`, `Θ = {β}` (not `α = (1, 0)`, nor `ϖ_α`). -/
theorem parabolicSimpleRoot_a2 : a2Base.parabolicSimpleRoot {sβ} ⟨sα, sα_notMem⟩ = (1, 1 / 2) := by
  rw [Base.parabolicSimpleRoot, parabolicRestriction_a2]
  simp [sα, a2_root_apply, a2Root]

/-- `Δ_B = {α}` on `PGL₂`. -/
theorem parabolicSimpleRoot_pgl2_B :
    pgl2Base.parabolicSimpleRoot ∅ ⟨a0, Set.notMem_empty a0⟩ = pgl2.root 0 := by
  rw [Base.parabolicSimpleRoot, parabolicRestriction_of_isEmpty, Module.End.one_apply]
  rfl

/-- `Δ_{P₁}^∨ = {(3/2, 0)}` on `A₂`, `Θ = {β}`: the projection of `α^∨ = (2, -1)` to `ker β`. -/
theorem parabolicSimpleCoroot_a2 :
    a2Base.parabolicSimpleCoroot {sβ} ⟨sα, sα_notMem⟩ = (3 / 2, 0) := by
  rw [Base.parabolicSimpleCoroot, parabolicProjection_a2]
  ext <;> simp [sα, a2_coroot_apply, a2Coroot]
  norm_num

/-- `Δ_P^∨` is dual to `Δ̂_P`: `ϖ_α((α^∨)_P) = 1` on `A₂`, `Θ = {β}`. -/
theorem simpleWeight_parabolicSimpleCoroot_a2 :
    a2.toLinearMap (a2Base.rootSpanFundamentalWeight sα)
      (a2Base.parabolicSimpleCoroot {sβ} ⟨sα, sα_notMem⟩) = 1 := by
  rw [simpleWeight_a2, parabolicSimpleCoroot_a2, a2_toLinearMap]
  norm_num

/-- `ϖ_α ∈ (𝔞_{P₁}^*)^+` on `A₂`, `Θ = {β}`. -/
theorem simpleWeight_mem_positiveChamber_a2 :
    a2Base.rootSpanFundamentalWeight sα ∈ a2Base.positiveChamber {sβ} := by
  rw [Base.positiveChamber, Set.mem_ofPred_eq]
  refine ⟨fun δ hδ => ?_, fun ⟨i, hi⟩ => ?_⟩
  · rw [Set.mem_singleton_iff.1 hδ, simpleWeight_a2, a2_toLinearMap]
    norm_num [sβ, a2_coroot_apply, a2Coroot]
  · rcases support_cases i with rfl | rfl
    · rw [simpleWeight_parabolicSimpleCoroot_a2]; norm_num
    · exact absurd (Set.mem_singleton sβ) hi

/-- `α ∉ (𝔞_{P₁}^*)^+` on `A₂`, `Θ = {β}`: `α` is positive on `Δ_{P₁}^∨` but not in `𝔞_{P₁}^*`. -/
theorem root_notMem_positiveChamber_a2 : a2.root 0 ∉ a2Base.positiveChamber {sβ} := by
  rw [Base.positiveChamber, Set.mem_ofPred_eq]
  rintro ⟨h, -⟩
  have := h sβ (Set.mem_singleton sβ)
  simp [sβ, a2_toLinearMap, a2_root_apply, a2_coroot_apply, a2Root, a2Coroot] at this

/-- `0 ∉ (𝔞_B^*)^+` on `PGL₂`: the chamber is open. -/
theorem zero_notMem_positiveChamber_pgl2_B :
    (0 : Module.Dual ℝ ℝ) ∉ pgl2Base.positiveChamber ∅ := by
  rw [Base.positiveChamber, Set.mem_ofPred_eq]
  rintro ⟨-, h⟩
  have := h ⟨a0, Set.notMem_empty a0⟩
  simp at this

/-- `(𝔞_G^*)^+ = 𝔞_G^* = {0}` on `PGL₂` (degenerate case `P = G`: no simple roots). -/
theorem positiveChamber_pgl2_G : pgl2Base.positiveChamber {a0} = {0} := by
  ext f
  rw [Base.positiveChamber, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, -⟩
    have h0 := h a0 (Set.mem_singleton a0)
    have h2 : f 2 = 2 * f 1 := by rw [← smul_eq_mul 2 (f 1), ← map_smul, smul_eq_mul, mul_one]
    simp [a0, pgl2_toLinearMap, coroot_apply] at h0
    ext
    simp only [LinearMap.zero_apply]
    linarith
  · rintro rfl
    refine ⟨fun δ _ => by simp, fun i => absurd ?_ i.2⟩
    rw [eq_a0 i.1]
    exact Set.mem_singleton a0

/-- `w ∈ W₀` fixes `𝔞_G` (the common kernel of all roots) pointwise. -/
theorem coweightEquiv_apply_of_mem {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) (w : P.weylGroup) (H : N)
    (hH : H ∈ P.rootVanishingSubspace univ) : Equiv.coweightEquiv P P w.1 H = H := by
  obtain ⟨w, hw⟩ := w
  refine RootPairing.weylGroup.induction P (pred := fun w _ => Equiv.coweightEquiv P P w H = H)
    (fun i => ?_) rfl (fun x y _ _ hx hy => ?_) hw
  · have hi : P.root' i H = 0 := by
      simp only [RootPairing.rootVanishingSubspace, Submodule.mem_iInf, LinearMap.mem_ker] at hH
      exact hH i (Set.mem_univ i)
    change P.coreflection i H = H
    rw [RootPairing.coreflection_apply, hi, zero_smul, sub_zero]
  · change Equiv.coweightEquiv P P y (Equiv.coweightEquiv P P x H) = H
    rw [hx, hy]

/-- `W(𝔞_G, 𝔞_G)` is the single identity map (`𝔞_G` cut out by all roots). -/
theorem langlandsWeylSet_univ {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (P : RootPairing ι ℝ M N) :
    P.langlandsWeylSet univ univ = {LinearEquiv.refl ℝ _} := by
  ext e
  rw [RootPairing.langlandsWeylSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, hw⟩
    exact LinearEquiv.ext fun H => Subtype.ext ((hw H).trans (coweightEquiv_apply_of_mem P w H H.2))
  · rintro rfl
    exact ⟨1, fun H => rfl⟩

/-- The identity lies in `W(𝔞_P, 𝔞_P)`. -/
theorem refl_mem_langlandsWeylSet {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) (Θ : Set ι) :
    LinearEquiv.refl ℝ _ ∈ P.langlandsWeylSet Θ Θ := by
  rw [RootPairing.langlandsWeylSet, Set.mem_ofPred_eq]
  exact ⟨1, fun H => rfl⟩

/-- `s_α` acts on `𝔞₀ = ℝ` of `PGL₂` by `-1`: `-1 ∈ W(𝔞_P, 𝔞_P)`. -/
theorem neg_mem_langlandsWeylSet_pgl2 (Θ : Set (Fin 2)) :
    LinearEquiv.neg ℝ ∈ pgl2.langlandsWeylSet Θ Θ := by
  rw [RootPairing.langlandsWeylSet, Set.mem_ofPred_eq]
  refine ⟨weylGroup.ofIdx pgl2 0, fun H => ?_⟩
  change -(H : ℝ) = pgl2.coreflection 0 H
  rw [RootPairing.coreflection_apply]
  simp [RootPairing.root', pairing_root, coroot_apply]
  ring

/-- Every `w ∈ W₀` of `PGL₂` acts on `𝔞₀ = ℝ` by `±1`. -/
theorem coweight_pgl2 (w : Aut pgl2) (hw : w ∈ pgl2.weylGroup) :
    (∀ H, Equiv.coweightEquiv pgl2 pgl2 w H = H) ∨ ∀ H, Equiv.coweightEquiv pgl2 pgl2 w H = -H := by
  refine RootPairing.weylGroup.induction pgl2 (pred := fun w _ =>
    (∀ H, Equiv.coweightEquiv pgl2 pgl2 w H = H) ∨ ∀ H, Equiv.coweightEquiv pgl2 pgl2 w H = -H)
    (fun i => ?_) (Or.inl fun H => rfl) (fun x y _ _ hx hy => ?_) hw
  · refine Or.inr fun H => ?_
    change pgl2.coreflection i H = -H
    rw [RootPairing.coreflection_apply]
    fin_cases i <;> simp [RootPairing.root', pairing_root, coroot_apply] <;> ring
  · have e : ∀ H, Equiv.coweightEquiv pgl2 pgl2 (x * y) H =
        Equiv.coweightEquiv pgl2 pgl2 y (Equiv.coweightEquiv pgl2 pgl2 x H) := fun _ => rfl
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl fun H => by rw [e, hx, hy]
    · exact Or.inr fun H => by rw [e, hx, hy]
    · exact Or.inr fun H => by rw [e, hx, hy]
    · exact Or.inl fun H => by rw [e, hx, map_neg, hy, neg_neg]

/-- `W(𝔞_P, 𝔞_P)` of `PGL₂` consists of `±1` only (not `2 • 1`, say). -/
theorem langlandsWeylSet_pgl2 (Θ : Set (Fin 2)) (e) (he : e ∈ pgl2.langlandsWeylSet Θ Θ) (H) :
    (e H : ℝ) = H ∨ (e H : ℝ) = -H := by
  obtain ⟨w, hw⟩ := he
  rcases coweight_pgl2 w.1 w.2 with h | h
  · exact Or.inl ((hw H).trans (h H))
  · exact Or.inr ((hw H).trans (h H))

/-- Test (`GL(2)`, `P₁ = B`, `P = G`): the identity is in `W(B; G)`. -/
theorem subtype_mem_parabolicWeylSet_pgl2_G :
    (pgl2.rootVanishingSubspace (Subtype.val '' (∅ : Set pgl2Base.support))).subtype ∈
      pgl2Base.parabolicWeylSet ∅ {a0} := by
  rw [Base.parabolicWeylSet, Set.mem_ofPred_eq]
  refine ⟨∅, Set.empty_subset _, LinearEquiv.refl ℝ _, refl_mem_langlandsWeylSet _ _, rfl,
    fun i _ => ⟨pgl2.root 0, by rw [parabolicRoots_pgl2_B]; exact Set.mem_singleton _,
      fun H => ?_⟩⟩
  rw [Base.parabolicSimpleRoot, parabolicRestriction_of_isEmpty, Module.End.one_apply, eq_a0 i.1]
  rfl

/-- Test (`GL(2)`, `P₁ = B`, `P = G`): `s_α` (`-1`) is not in `W(B; G)`, as `s_α⁻¹α = -α < 0`;
so `W(B; G) = {1}`. -/
theorem neg_subtype_notMem_parabolicWeylSet_pgl2_G :
    -(pgl2.rootVanishingSubspace (Subtype.val '' (∅ : Set pgl2Base.support))).subtype ∉
      pgl2Base.parabolicWeylSet ∅ {a0} := by
  rw [Base.parabolicWeylSet, Set.mem_ofPred_eq]
  rintro ⟨Θ', -, s, -, hf, hpos⟩
  have h1 : (1 : ℝ) ∈ pgl2.rootVanishingSubspace (Subtype.val '' (∅ : Set pgl2Base.support)) := by
    simp [RootPairing.rootVanishingSubspace]
  obtain ⟨H1, hH1⟩ : ∃ H1 : pgl2.rootVanishingSubspace (Subtype.val '' (∅ : Set pgl2Base.support)),
      (H1 : ℝ) = 1 := ⟨⟨1, h1⟩, rfl⟩
  have hs : ((s H1 : _) : ℝ) = -1 := by
    have := LinearMap.congr_fun hf H1
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearEquiv.coe_coe, hH1] at this
    linarith
  by_cases ha : a0 ∈ Θ'
  · have h3 : pgl2.toLinearMap (pgl2.root 0) (s H1 : ℝ) = 0 := by
      have h0 := (s H1).2
      simp only [RootPairing.rootVanishingSubspace, Submodule.mem_iInf, LinearMap.mem_ker] at h0
      exact h0 0 ⟨a0, ha, rfl⟩
    rw [pairing_root, hs] at h3
    norm_num at h3
  · obtain ⟨φ, hφ, hH⟩ := hpos ⟨a0, ha⟩ (Set.mem_singleton a0)
    rw [parabolicRoots_pgl2_B, Set.mem_singleton_iff] at hφ
    have key := hH H1
    have : IsEmpty Θ' := ⟨fun x => ha (eq_a0 x.1 ▸ x.2)⟩
    rw [hφ, Base.parabolicSimpleRoot, parabolicRestriction_of_isEmpty, Module.End.one_apply,
      pairing_root, pairing_root, hs, hH1] at key
    norm_num [a0] at key

/-- Test (`GL(2)`, `P₁ = P = B`): `s_α ∈ W(B; B)`, no positivity being asked; so
`W(B; B) = {1, s_α}`. -/
theorem neg_subtype_mem_parabolicWeylSet_pgl2_B :
    -(pgl2.rootVanishingSubspace (Subtype.val '' (∅ : Set pgl2Base.support))).subtype ∈
      pgl2Base.parabolicWeylSet ∅ ∅ := by
  rw [Base.parabolicWeylSet, Set.mem_ofPred_eq]
  exact ⟨∅, subset_rfl, LinearEquiv.neg ℝ, neg_mem_langlandsWeylSet_pgl2 _,
    LinearMap.ext fun _ => rfl, fun i hi => absurd hi (Set.notMem_empty _)⟩

open Matrix.GeneralLinearGroup

/-- `(t₁, t₂) ↦ (t₁, t₁, t₂)` for `(2, 1)`, agreeing with Mathlib's `LinearMap.funLeft`. -/
theorem standardSplitComponentEmbedding_c21 (t : Fin c21.length → ℝ) :
    standardSplitComponentEmbedding c21 t = LinearMap.funLeft ℝ ℝ c21.index t ∧
      standardSplitComponentEmbedding c21 t = ![t b0, t b0, t b1] := by
  refine ⟨rfl, funext fun k => ?_⟩
  fin_cases k <;>
    simp [standardSplitComponentEmbedding, LinearMap.funLeft_apply, c21_index_0, c21_index_1,
      c21_index_2]

/-- One block (`P = G`): `𝔞_G ↪ 𝔞₀` is the diagonal `t ↦ (t₁, …, t₁)`. -/
theorem standardSplitComponentEmbedding_single (n : ℕ) (h : 0 < n)
    (t : Fin (Composition.single n h).length → ℝ) :
    standardSplitComponentEmbedding (Composition.single n h) t = fun _ => t ⟨0, by simp⟩ := by
  funext k
  have := ((Composition.single n h).index k).isLt
  have h1 : (Composition.single n h).length = 1 := Composition.single_length h
  exact congrArg t (Fin.ext (show ((Composition.single n h).index k : ℕ) = 0 by omega))

/-- `Δ₀^P = {β₁}` for `(2, 1)` (`β_i`, `i ≠ n₁ = 2`). -/
theorem standardLeviSimpleRoots_c21 :
    standardLeviSimpleRoots c21 =
      {LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 - LinearMap.proj 1} := by
  ext f
  rw [standardLeviSimpleRoots, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, hij, rfl, h0⟩
    fin_cases i <;> fin_cases j <;> simp at hij
    · rfl
    · exfalso
      have := LinearMap.congr_fun h0 (fun k => ((k : ℕ) : ℝ))
      simp [(standardSplitComponentEmbedding_c21 _).2, b0, b1] at this
  · rintro rfl
    refine ⟨0, 1, rfl, rfl, LinearMap.ext fun t => ?_⟩
    simp [(standardSplitComponentEmbedding_c21 _).2]

/-- One block (`P = G`): every simple root lies in `Δ₀^G`. -/
theorem standardLeviSimpleRoots_single (n : ℕ) (h : 0 < n) (i j : Fin n) (hij : (j : ℕ) = i + 1) :
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i - LinearMap.proj j) ∈
      standardLeviSimpleRoots (Composition.single n h) := by
  rw [standardLeviSimpleRoots, Set.mem_ofPred_eq]
  exact ⟨i, j, hij, rfl, LinearMap.ext fun t => by
    rw [LinearMap.comp_apply, standardSplitComponentEmbedding_single]; simp; rfl⟩

/-- `Δ_P = {t ↦ t₁ − t₂}` for `(2, 1)`. -/
theorem standardParabolicSimpleRoots_c21 :
    standardParabolicSimpleRoots c21 =
      {LinearMap.proj (R := ℝ) (φ := fun _ : Fin c21.length => ℝ) b0 - LinearMap.proj b1} := by
  ext g
  rw [standardParabolicSimpleRoots, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hg, i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact absurd (LinearMap.ext fun t => by simp [(standardSplitComponentEmbedding_c21 _).2]) hg
    · exact LinearMap.ext fun t => by simp [(standardSplitComponentEmbedding_c21 _).2]
  · rintro rfl
    refine ⟨fun h => ?_, 1, 2, rfl, LinearMap.ext fun t => ?_⟩
    · have := LinearMap.congr_fun h (fun k => ((k : ℕ) : ℝ))
      simp [b0, b1] at this
    · simp [(standardSplitComponentEmbedding_c21 _).2]

/-- One block (`P = G`): `Δ_G = ∅`. -/
theorem standardParabolicSimpleRoots_single (n : ℕ) (h : 0 < n) :
    standardParabolicSimpleRoots (Composition.single n h) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨hg, _, _, _, hgij⟩ => hg (hgij.trans
    (LinearMap.ext fun t => by
      rw [LinearMap.comp_apply, standardSplitComponentEmbedding_single]; simp; rfl))

section GLn

variable {n : ℕ}

theorem gl_root_apply (i : {p : Fin n × Fin n // p.1 ≠ p.2}) :
    (rootPairing n).root i =
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i.1.1 - LinearMap.proj i.1.2 := rfl

theorem gl_coroot_apply (i : {p : Fin n × Fin n // p.1 ≠ p.2}) :
    (rootPairing n).coroot i = Pi.single i.1.1 1 - Pi.single i.1.2 1 := rfl

theorem gl_toLinearMap (f : Module.Dual ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    (rootPairing n).toLinearMap f x = f x := rfl

theorem gl_mem_support (i : {p : Fin n × Fin n // p.1 ≠ p.2}) :
    i ∈ (standardBase n).support ↔ (i.1.2 : ℕ) = i.1.1 + 1 := by
  change i ∈ Finset.univ.filter _ ↔ _
  simp

theorem gl_isPos_of_lt (k l : Fin n) (h : k < l) :
    (standardBase n).IsPos ⟨(k, l), h.ne⟩ := by
  obtain ⟨m, hm⟩ : ∃ m, (l : ℕ) = k + m + 1 := ⟨l - k - 1, by rw [Fin.lt_def] at h; omega⟩
  induction m generalizing l with
  | zero => exact Base.isPos_of_mem_support ((gl_mem_support _).2 hm)
  | succ m ih =>
    have hl' : k + m + 1 < n := by omega
    have h1 : k < (⟨k + m + 1, hl'⟩ : Fin n) := by rw [Fin.lt_def]; simp
    have h2 : (⟨k + m + 1, hl'⟩ : Fin n) < l := by rw [Fin.lt_def]; simp; omega
    refine Base.IsPos.add (ih _ h1 rfl)
      (Base.isPos_of_mem_support (i := ⟨(⟨k + m + 1, hl'⟩, l), h2.ne⟩)
        ((gl_mem_support _).2 (by simp; omega))) ?_
    rw [gl_root_apply, gl_root_apply, gl_root_apply]
    abel

theorem gl_isPos_iff (i : {p : Fin n × Fin n // p.1 ≠ p.2}) :
    (standardBase n).IsPos i ↔ i.1.1 < i.1.2 := by
  obtain ⟨⟨k, l⟩, hkl⟩ := i
  rcases lt_or_gt_of_ne hkl with h | h
  · exact iff_of_true (gl_isPos_of_lt k l h) h
  · refine iff_of_false (fun hpos => ?_) (not_lt.2 h.le)
    let := (rootPairing n).indexNeg
    have e : -(⟨(l, k), h.ne⟩ : {p : Fin n × Fin n // p.1 ≠ p.2}) = ⟨(k, l), hkl⟩ :=
      Subtype.ext (Prod.ext (Equiv.swap_apply_left l k) (Equiv.swap_apply_right l k))
    have := (Base.IsPos.neg_iff_not (standardBase n) ⟨(l, k), h.ne⟩).1
    rw [e] at this
    exact this hpos (gl_isPos_of_lt l k h)

theorem gl_coreflection_apply (i : {p : Fin n × Fin n // p.1 ≠ p.2}) (H : Fin n → ℝ) :
    (rootPairing n).coreflection i H = fun j => H (Equiv.swap i.1.1 i.1.2 j) := by
  obtain ⟨⟨a, b⟩, hab⟩ := i
  rw [RootPairing.coreflection_apply]
  funext k
  change H k - (H a - H b) * (Pi.single a (1 : ℝ) - Pi.single b 1 : Fin n → ℝ) k =
    H (Equiv.swap a b k)
  simp only [ne_eq] at hab
  simp only [Pi.sub_apply, Pi.single_apply]
  by_cases hka : k = a
  · subst hka
    simp [hab]
  by_cases hkb : k = b
  · subst hkb
    simp [Ne.symm hab]
  · rw [Equiv.swap_apply_of_ne_of_ne hka hkb]
    simp [hka, hkb]

theorem gl_weyl_perm (w : (rootPairing n).weylGroup) :
    ∃ σ : Equiv.Perm (Fin n), ∀ H,
      Equiv.coweightEquiv (rootPairing n) (rootPairing n) w.1 H = fun j => H (σ j) := by
  obtain ⟨w, hw⟩ := w
  refine RootPairing.weylGroup.induction (rootPairing n) (pred := fun w _ =>
    ∃ σ : Equiv.Perm (Fin n), ∀ H,
      Equiv.coweightEquiv (rootPairing n) (rootPairing n) w H = fun j => H (σ j))
    (fun i => ⟨Equiv.swap i.1.1 i.1.2, fun H => gl_coreflection_apply i H⟩)
    ⟨1, fun H => rfl⟩ (fun x y _ _ ⟨σ, hσ⟩ ⟨τ, hτ⟩ => ⟨σ * τ, fun H => ?_⟩) hw
  change Equiv.coweightEquiv _ _ y (Equiv.coweightEquiv _ _ x H) = _
  rw [hσ, hτ]
  rfl

theorem gl_weyl_of_perm (σ : Equiv.Perm (Fin n)) :
    ∃ w : (rootPairing n).weylGroup, ∀ H,
      Equiv.coweightEquiv (rootPairing n) (rootPairing n) w.1 H = fun j => H (σ j) := by
  refine Equiv.Perm.swap_induction_on σ ⟨1, fun H => rfl⟩ fun f x y hxy ⟨w, hw⟩ => ?_
  refine ⟨weylGroup.ofIdx _ ⟨(x, y), hxy⟩ * w, fun H => ?_⟩
  change Equiv.coweightEquiv _ _ w.1 ((rootPairing n).coreflection ⟨(x, y), hxy⟩ H) = _
  rw [gl_coreflection_apply, hw]
  rfl

theorem gl_root_comp_embedding (c : Composition n) (i : {p : Fin n × Fin n // p.1 ≠ p.2})
    (t : Fin c.length → ℝ) :
    ((rootPairing n).root i ∘ₗ standardSplitComponentEmbedding c) t =
      t (c.index i.1.1) - t (c.index i.1.2) := rfl

theorem mem_standardLeviSupport (c : Composition n) (i : (standardBase n).support) :
    i ∈ standardLeviSupport c ↔ c.index i.1.1.1 = c.index i.1.1.2 := by
  change (rootPairing n).root i ∘ₗ standardSplitComponentEmbedding c = 0 ↔ _
  constructor
  · intro h
    have := LinearMap.congr_fun h (Pi.single (c.index i.1.1.1) 1)
    rw [gl_root_comp_embedding] at this
    by_contra hne
    simp [Ne.symm hne] at this
  · intro h
    exact LinearMap.ext fun t => by rw [gl_root_comp_embedding, h, sub_self]; rfl

theorem gl_parabolicRestriction_comp (c : Composition n) (f : Module.Dual ℝ (Fin n → ℝ)) :
    (standardBase n).parabolicRestriction (standardLeviSupport c) f ∘ₗ
        standardSplitComponentEmbedding c = f ∘ₗ standardSplitComponentEmbedding c := by
  refine LinearMap.ext fun t => ?_
  have hδ : ∀ δ : standardLeviSupport c,
      (rootPairing n).root δ.1.1 (standardSplitComponentEmbedding c t) = 0 :=
    fun δ => LinearMap.congr_fun δ.2 t
  simp [Base.parabolicRestriction, hδ]

/-- `Δ₀^P` of `standardLeviSimpleRoots c` is the image under the roots of `standardLeviSupport c`,
the `Θ` fed to the general definitions. -/
theorem standardLeviSimpleRoots_eq_image (c : Composition n) :
    standardLeviSimpleRoots c =
      (fun i : (standardBase n).support => (rootPairing n).root i) '' standardLeviSupport c := by
  ext f
  simp only [standardLeviSimpleRoots, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨i, j, hij, rfl, h0⟩
    exact ⟨⟨⟨(i, j), fun h => by simp only at h; subst h; omega⟩, (gl_mem_support _).2 hij⟩,
      h0, rfl⟩
  · rintro ⟨⟨⟨⟨i, j⟩, hij⟩, hs⟩, h0, rfl⟩
    exact ⟨i, j, (gl_mem_support _).1 hs, rfl, h0⟩

/-- `Δ_P` of `standardParabolicSimpleRoots c` is `parabolicSimpleRoot (standardLeviSupport c)`
read on `𝔞_P = ℝ^p` through `standardSplitComponentEmbedding c`. -/
theorem standardParabolicSimpleRoots_eq_range (c : Composition n) :
    standardParabolicSimpleRoots c = Set.range fun i : {i : (standardBase n).support //
      i ∉ standardLeviSupport c} =>
        (standardBase n).parabolicSimpleRoot (standardLeviSupport c) i ∘ₗ
          standardSplitComponentEmbedding c := by
  ext g
  simp only [standardParabolicSimpleRoots, Set.mem_ofPred_eq, Set.mem_range,
    Base.parabolicSimpleRoot, gl_parabolicRestriction_comp]
  constructor
  · rintro ⟨hg, i, j, hij, rfl⟩
    exact ⟨⟨⟨⟨(i, j), fun h => by simp only at h; subst h; omega⟩, (gl_mem_support _).2 hij⟩,
      fun h => hg h⟩, rfl⟩
  · rintro ⟨⟨⟨⟨⟨i, j⟩, hij⟩, hs⟩, hΘ⟩, rfl⟩
    exact ⟨hΘ, i, j, (gl_mem_support _).1 hs, rfl⟩

end GLn

/-- `β₁ = e₁^* − e₂^*` of `GL(3)` (indices from `0`). -/
def gβ₁ : (standardBase 3).support := ⟨⟨(0, 1), by decide⟩, (gl_mem_support _).2 rfl⟩

/-- `β₂ = e₂^* − e₃^*` of `GL(3)`. -/
def gβ₂ : (standardBase 3).support := ⟨⟨(1, 2), by decide⟩, (gl_mem_support _).2 rfl⟩

theorem gl3_support_cases (i : (standardBase 3).support) : i = gβ₁ ∨ i = gβ₂ := by
  obtain ⟨⟨⟨k, l⟩, hkl⟩, hi⟩ := i
  have h := (gl_mem_support _).1 hi
  simp only at h
  fin_cases k <;> fin_cases l <;>
    first | (left; rfl) | (right; rfl) | exact absurd h (by decide)

theorem gβ₁_ne_gβ₂ : gβ₁ ≠ gβ₂ := by decide

/-- The composition `(1, 1, 1)` of `3` (the Borel). -/
def c111 : Composition 3 := ⟨[1, 1, 1], fun {i} h => by simp at h; omega, rfl⟩

/-- The composition `(1, 2)` of `3`. -/
def c12 : Composition 3 := ⟨[1, 2], fun {i} h => by simp at h; omega, rfl⟩

theorem c111_index (k : Fin 3) : (c111.index k : ℕ) = k := by
  fin_cases k
  · show (c111.index 0 : ℕ) = 0
    rw [show ((0 : Fin 3)) = c111.embedding ⟨0, by decide⟩ ⟨0, by decide⟩ from
      Fin.ext (by decide), Composition.index_embedding]
  · show (c111.index 1 : ℕ) = 1
    rw [show ((1 : Fin 3)) = c111.embedding ⟨1, by decide⟩ ⟨0, by decide⟩ from
      Fin.ext (by decide), Composition.index_embedding]
  · show (c111.index 2 : ℕ) = 2
    rw [show ((2 : Fin 3)) = c111.embedding ⟨2, by decide⟩ ⟨0, by decide⟩ from
      Fin.ext (by decide), Composition.index_embedding]

theorem c12_index_0 : (c12.index 0 : ℕ) = 0 := by
  rw [show (0 : Fin 3) = c12.embedding ⟨0, by decide⟩ ⟨0, by decide⟩ from Fin.ext (by decide),
    Composition.index_embedding]

theorem c12_index_1 : (c12.index 1 : ℕ) = 1 := by
  rw [show (1 : Fin 3) = c12.embedding ⟨1, by decide⟩ ⟨0, by decide⟩ from Fin.ext (by decide),
    Composition.index_embedding]

theorem c12_index_2 : (c12.index 2 : ℕ) = 1 := by
  rw [show (2 : Fin 3) = c12.embedding ⟨1, by decide⟩ ⟨1, by decide⟩ from Fin.ext (by decide),
    Composition.index_embedding]

/-- `Δ₀^P = {β₁}` for `(2, 1)` as a `Set b.support` (not `{β₂}`, the simple root that
does not vanish on `𝔞_P`). -/
theorem standardLeviSupport_c21 : standardLeviSupport c21 = {gβ₁} := by
  ext i
  rw [mem_standardLeviSupport, Set.mem_singleton_iff]
  rcases gl3_support_cases i with rfl | rfl
  · simp [gβ₁, c21_index_0, c21_index_1]
  · rw [iff_false_intro gβ₁_ne_gβ₂.symm]
    simp [gβ₂, c21_index_1, c21_index_2, b0, b1]

/-- `Δ₀^B = ∅` for `(1, 1, 1)`. -/
theorem standardLeviSupport_c111 : standardLeviSupport c111 = ∅ := by
  ext i
  rw [mem_standardLeviSupport, Set.mem_empty_iff_false, iff_false, Fin.ext_iff, c111_index,
    c111_index]
  rcases gl3_support_cases i with rfl | rfl <;> simp [gβ₁, gβ₂]

/-- `Δ₀^P = {β₂}` for `(1, 2)`. -/
theorem standardLeviSupport_c12 : standardLeviSupport c12 = {gβ₂} := by
  ext i
  rw [mem_standardLeviSupport, Set.mem_singleton_iff, Fin.ext_iff]
  rcases gl3_support_cases i with rfl | rfl
  · rw [iff_false_intro gβ₁_ne_gβ₂]
    simp [gβ₁, c12_index_0, c12_index_1]
  · simp [gβ₂, c12_index_1, c12_index_2]

theorem gl3_mem_rootVanishingSubspace_singleton (i : (standardBase 3).support)
    (H : Fin 3 → ℝ) :
    H ∈ (rootPairing 3).rootVanishingSubspace (Subtype.val '' {i}) ↔
      H i.1.1.1 = H i.1.1.2 := by
  simp [RootPairing.rootVanishingSubspace, gl_toLinearMap, gl_root_apply, sub_eq_zero]

/-- Test (`GL(3)`, `p ≠ p'`): `W(𝔞_P, 𝔞_{P'}) = ∅` for `(2, 1)` and `(1, 1, 1)`. -/
theorem langlandsWeylSet_gl3_c21_c111 :
    (rootPairing 3).langlandsWeylSet (Subtype.val '' standardLeviSupport c21)
      (Subtype.val '' standardLeviSupport c111) = ∅ := by
  rw [standardLeviSupport_c111, standardLeviSupport_c21]
  refine Set.eq_empty_of_forall_notMem fun e ⟨w, hw⟩ => ?_
  have hmem : Equiv.coweightEquiv _ _ w.1 (Pi.single 0 1) ∈
      (rootPairing 3).rootVanishingSubspace
        (Subtype.val '' (∅ : Set (standardBase 3).support)) := by
    simp [RootPairing.rootVanishingSubspace]
  obtain ⟨H, hH⟩ := e.surjective ⟨_, hmem⟩
  have h1 : (H : Fin 3 → ℝ) = Pi.single 0 1 :=
    (Equiv.coweightEquiv _ _ w.1).injective ((hw H).symm.trans (congrArg Subtype.val hH))
  have h2 := (gl3_mem_rootVanishingSubspace_singleton gβ₁ H).1 H.2
  rw [h1] at h2
  simp [gβ₁] at h2

/-- Test (`GL(3)`, `p = p'`): `W(𝔞_P, 𝔞_{P'}) ≠ ∅` for `(2, 1)` and `(1, 2)`: `s_{e₁ − e₃}`
restricts to `𝔞_P ≃ 𝔞_{P'}`. -/
theorem langlandsWeylSet_gl3_c21_c12 :
    ((rootPairing 3).langlandsWeylSet (Subtype.val '' standardLeviSupport c21)
      (Subtype.val '' standardLeviSupport c12)).Nonempty := by
  rw [standardLeviSupport_c21, standardLeviSupport_c12]
  let E := LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (0 : Fin 3) 2)
  have hmap : ((rootPairing 3).rootVanishingSubspace (Subtype.val '' {gβ₁})).map
      (E : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) =
        (rootPairing 3).rootVanishingSubspace (Subtype.val '' {gβ₂}) := by
    ext H
    rw [Submodule.mem_map_equiv, gl3_mem_rootVanishingSubspace_singleton,
      gl3_mem_rootVanishingSubspace_singleton]
    simp [E, LinearEquiv.funCongrLeft_symm, gβ₁, gβ₂, Equiv.swap_apply_def, eq_comm]
  refine ⟨E.ofSubmodules _ _ hmap, ⟨weylGroup.ofIdx _ ⟨(0, 2), by decide⟩, fun H => ?_⟩⟩
  change (E H : Fin 3 → ℝ) = (rootPairing 3).coreflection ⟨(0, 2), by decide⟩ H
  rw [gl_coreflection_apply]
  rfl

/-- Every root vanishes on `𝔞_G` cut out by the simple roots `Δ₀`. -/
theorem mem_rootVanishingSubspace_univ_of_support {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) {H : N}
    (hH : H ∈ P.rootVanishingSubspace (Subtype.val '' (univ : Set b.support))) :
    H ∈ P.rootVanishingSubspace univ := by
  simp only [RootPairing.rootVanishingSubspace, Submodule.mem_iInf, LinearMap.mem_ker] at hH ⊢
  intro i _
  have hK : AddSubmonoid.closure (P.root '' b.support) ≤
      (LinearMap.ker (P.toLinearMap.flip H)).toAddSubmonoid :=
    AddSubmonoid.closure_le.2 (by
      rintro _ ⟨j, hj, rfl⟩
      exact hH j ⟨⟨j, hj⟩, mem_univ _, rfl⟩)
  rcases b.root_mem_or_neg_mem i with h | h
  · exact hK h
  · have := hK h
    simpa using this

/-- `W(𝔞_G, 𝔞_G) = {1}` with `𝔞_G` cut out by `Θ = Δ₀` (the standard parabolic `G`). -/
theorem langlandsWeylSet_support {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) :
    P.langlandsWeylSet (Subtype.val '' (univ : Set b.support))
      (Subtype.val '' (univ : Set b.support)) = {LinearEquiv.refl ℝ _} := by
  ext e
  rw [RootPairing.langlandsWeylSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, hw⟩
    exact LinearEquiv.ext fun H => Subtype.ext ((hw H).trans
      (coweightEquiv_apply_of_mem P w H (mem_rootVanishingSubspace_univ_of_support b H.2)))
  · rintro rfl
    exact ⟨1, fun H => rfl⟩

/-- The Cartan entry `⟨β₁, β₂^∨⟩ = -1` of `GL(3)` (`A₂`). -/
theorem rootPairing_pairing_gl3 :
    (rootPairing 3).pairing ⟨(0, 1), by decide⟩ ⟨(1, 2), by decide⟩ = -1 := by
  change (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 - LinearMap.proj 1 :
    Module.Dual ℝ (Fin 3 → ℝ)) (Pi.single 1 1 - Pi.single 2 1) = -1
  simp

/-- `e₁^* − e₃^* > 0` and `e₃^* − e₁^* < 0` for the standard base of `GL(3)`. -/
theorem standardBase_isPos_gl3 :
    (standardBase 3).IsPos ⟨(0, 2), by decide⟩ ∧
      ¬ (standardBase 3).IsPos ⟨(2, 0), by decide⟩ := by
  rw [gl_isPos_iff, gl_isPos_iff]
  decide

/-- `Φ_{P₀} = Φ₀`: with `Θ = ∅` the roots of `P` are the positive roots. -/
theorem mem_parabolicRoots_empty {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (φ : M) :
    φ ∈ b.parabolicRoots ∅ ↔ ∃ i, b.IsPos i ∧ φ = P.root i := by
  rw [Base.parabolicRoots, Set.mem_ofPred_eq, parabolicRestriction_of_isEmpty]
  simp only [Module.End.one_apply]
  constructor
  · rintro ⟨-, i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨P.ne_zero i, i, hi, rfl⟩

theorem gl3_rootVanishingSubspace_empty :
    (rootPairing 3).rootVanishingSubspace (Subtype.val '' (∅ : Set (standardBase 3).support)) =
      ⊤ := by
  ext
  simp [RootPairing.rootVanishingSubspace]

/-- Test (`GL(3)`, `P₁ = B` of `(1, 1, 1)`, `P` of `(2, 1)`): `W(B; P)` is the set of
`s ∈ S₃`, acting on `𝔞₀ = ℝ³` by `(sH)_j = H_{s⁻¹ j}`, with `s⁻¹(0) < s⁻¹(1)` (the index `0`, i.e.
the source's `i = 1`, is not a partial sum of `(2, 1)`); refinement is automatic for
`ν = (1, 1, 1)`. Three of the six permutations. -/
theorem parabolicWeylSet_gl3_c111_c21 :
    (standardBase 3).parabolicWeylSet (standardLeviSupport c111) (standardLeviSupport c21) =
      {f | ∃ s : Equiv.Perm (Fin 3), s.symm 0 < s.symm 1 ∧
        ∀ H : (rootPairing 3).rootVanishingSubspace (Subtype.val '' standardLeviSupport c111),
          (f H : Fin 3 → ℝ) = fun j => (H : Fin 3 → ℝ) (s.symm j)} := by
  rw [standardLeviSupport_c111, standardLeviSupport_c21]
  ext f
  rw [Base.parabolicWeylSet, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Θ', hΘ', s, ⟨w, hw⟩, rfl, hpos⟩
    obtain ⟨σ, hσ⟩ := gl_weyl_perm w
    have hs : ∀ H, (s H : Fin 3 → ℝ) = fun j => (H : Fin 3 → ℝ) (σ j) :=
      fun H => (hw H).trans (hσ H)
    rcases Set.subset_singleton_iff_eq.1 hΘ' with rfl | rfl
    · obtain ⟨φ, hφ, hH⟩ := hpos ⟨gβ₁, Set.notMem_empty _⟩ (Set.mem_singleton _)
      obtain ⟨i, hi, rfl⟩ := (mem_parabolicRoots_empty _ φ).1 hφ
      have hroot : (rootPairing 3).root i =
          (rootPairing 3).root ⟨(σ 0, σ 1), σ.injective.ne (by decide)⟩ := by
        refine LinearMap.ext fun x => ?_
        have := hH ⟨x, gl3_rootVanishingSubspace_empty ▸ Submodule.mem_top⟩
        rw [Base.parabolicSimpleRoot, parabolicRestriction_of_isEmpty, Module.End.one_apply,
          gl_toLinearMap, gl_toLinearMap, hs] at this
        simpa [gl_root_apply, gβ₁] using this
      have := (rootPairing 3).root.injective hroot
      rw [gl_isPos_iff, this] at hi
      exact ⟨σ.symm, by simpa using hi, fun H => by simp [hs]⟩
    · exfalso
      have := (gl3_mem_rootVanishingSubspace_singleton gβ₁ _).1
        (s ⟨Pi.single (σ 0) 1, gl3_rootVanishingSubspace_empty ▸ Submodule.mem_top⟩).2
      rw [hs] at this
      simp [gβ₁, σ.injective.eq_iff] at this
  · rintro ⟨t, ht, hf⟩
    obtain ⟨w, hw⟩ := gl_weyl_of_perm t.symm
    have hmap : ((rootPairing 3).rootVanishingSubspace
        (Subtype.val '' (∅ : Set (standardBase 3).support))).map
          (Equiv.coweightEquiv (rootPairing 3) (rootPairing 3) w.1 :
            (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) = (rootPairing 3).rootVanishingSubspace
              (Subtype.val '' (∅ : Set (standardBase 3).support)) := by
      rw [gl3_rootVanishingSubspace_empty, Submodule.map_top, LinearEquiv.range]
    refine ⟨∅, Set.empty_subset _, (Equiv.coweightEquiv _ _ w.1).ofSubmodules _ _ hmap,
      ⟨w, fun H => rfl⟩, ?_, ?_⟩
    · refine LinearMap.ext fun H => ?_
      change f H = Equiv.coweightEquiv _ _ w.1 H
      rw [hf, hw]
    · intro i hi
      rw [show i = ⟨gβ₁, Set.notMem_empty _⟩ from Subtype.ext (Set.mem_singleton_iff.1 hi)]
      refine ⟨(rootPairing 3).root ⟨(t.symm 0, t.symm 1), ht.ne⟩,
        (mem_parabolicRoots_empty _ _).2 ⟨_, (gl_isPos_iff _).2 ht, rfl⟩, fun H => ?_⟩
      rw [Base.parabolicSimpleRoot, parabolicRestriction_of_isEmpty, Module.End.one_apply]
      change _ = (rootPairing 3).toLinearMap _ (Equiv.coweightEquiv _ _ w.1 H)
      rw [hw]
      simp [gl_toLinearMap, gl_root_apply, gβ₁]

/-- Test (`GL(3)`, `P₁ = B`, `P` of `(2, 1)`): the transposition `s = (0 1)`, with
`s⁻¹(0) = 1 > 0 = s⁻¹(1)`, is cut out of `W(B; P)` by the order condition. -/
theorem swap_notMem_parabolicWeylSet_gl3 :
    LinearMap.funLeft ℝ ℝ (Equiv.swap (0 : Fin 3) 1) ∘ₗ
        ((rootPairing 3).rootVanishingSubspace
          (Subtype.val '' standardLeviSupport c111)).subtype ∉
      (standardBase 3).parabolicWeylSet (standardLeviSupport c111) (standardLeviSupport c21) := by
  rw [parabolicWeylSet_gl3_c111_c21]
  rintro ⟨s, hs, hf⟩
  have hmem : (fun j : Fin 3 => ((j : ℕ) : ℝ)) ∈
      (rootPairing 3).rootVanishingSubspace (Subtype.val '' standardLeviSupport c111) := by
    rw [standardLeviSupport_c111, gl3_rootVanishingSubspace_empty]
    exact Submodule.mem_top
  have h := hf ⟨_, hmem⟩
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.funLeft_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right] at h0 h1
  rw [Fin.lt_def] at hs
  norm_num at h0 h1
  have e0 : ((s.symm 0 : ℕ) : ℝ) = 1 := by exact_mod_cast h0.symm
  have e1 : ((s.symm 1 : ℕ) : ℝ) = 0 := by exact_mod_cast h1.symm
  have : (s.symm 0 : ℕ) = 1 := by exact_mod_cast e0
  have : (s.symm 1 : ℕ) = 0 := by exact_mod_cast e1
  omega

/-- An element of `W(𝔞_{Θ₁}, 𝔞_{Θ'})` of `GL(n)` acts on `𝔞_{Θ₁} ⊆ ℝⁿ` by a permutation. -/
theorem gl_langlandsWeylSet_perm {n : ℕ} {Θ₁ Θ' : Set {p : Fin n × Fin n // p.1 ≠ p.2}} {s}
    (hs : s ∈ (rootPairing n).langlandsWeylSet Θ₁ Θ') :
    ∃ σ : Equiv.Perm (Fin n), ∀ H,
      (s H : Fin n → ℝ) = fun j => (H : Fin n → ℝ) (σ j) := by
  obtain ⟨w, hw⟩ := hs
  obtain ⟨σ, hσ⟩ := gl_weyl_perm w
  exact ⟨σ, fun H => (hw H).trans (hσ H)⟩

/-- `λ_P = λ` on `𝔞_P`. -/
theorem parabolicRestriction_apply_of_mem {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (Θ : Set b.support)
    (f : M) {H : N} (hH : H ∈ P.rootVanishingSubspace (Subtype.val '' Θ)) :
    P.toLinearMap (b.parabolicRestriction Θ f) H = P.toLinearMap f H := by
  simp only [RootPairing.rootVanishingSubspace, Submodule.mem_iInf, LinearMap.mem_ker] at hH
  have hδ : ∀ δ : Θ, P.toLinearMap (P.root δ.1.1) H = 0 :=
    fun δ => hH _ ⟨δ.1, δ.2, rfl⟩
  simp [Base.parabolicRestriction, hδ]

/-- `e₃ = (0, 0, 1) ∈ 𝔞_{P₁}` for `(2, 1)`. -/
def e₃ : (rootPairing 3).rootVanishingSubspace (Subtype.val '' {gβ₁}) :=
  ⟨Pi.single 2 1, (gl3_mem_rootVanishingSubspace_singleton gβ₁ _).2 (by simp [gβ₁])⟩

theorem gl3_eq_of_mem_β₁ (H : (rootPairing 3).rootVanishingSubspace (Subtype.val '' {gβ₁})) :
    (H : Fin 3 → ℝ) 0 = (H : Fin 3 → ℝ) 1 := by
  simpa [gβ₁] using (gl3_mem_rootVanishingSubspace_singleton gβ₁ _).1 H.2

/-- Every `s ∈ W(𝔞_{P_(2,1)}, 𝔞_{P_(1,2)})` is `H ↦ (H₂, H₀, H₀)`. -/
theorem langlandsWeylSet_gl3_β₁_β₂_apply {s} (hs : s ∈ (rootPairing 3).langlandsWeylSet
    (Subtype.val '' {gβ₁}) (Subtype.val '' {gβ₂})) (H) :
    (s H : Fin 3 → ℝ) =
      ![(H : Fin 3 → ℝ) 2, (H : Fin 3 → ℝ) 0, (H : Fin 3 → ℝ) 0] := by
  obtain ⟨σ, hσ⟩ := gl_langlandsWeylSet_perm hs
  have h := (gl3_mem_rootVanishingSubspace_singleton gβ₂ _).1 (s e₃).2
  rw [hσ] at h
  have h0 := perm3_zero_eq_two σ ((single_two_apply_eq_iff _ _).1 h)
  obtain ⟨h1, h2⟩ := perm3_of_zero_eq_two σ h0
  have hH := gl3_eq_of_mem_β₁ H
  rw [hσ]
  funext j
  fin_cases j
  · simp [h0]
  · rcases h1 with h1 | h1 <;> simp [h1, hH]
  · rcases h2 with h2 | h2 <;> simp [h2, hH]

/-- Every `s ∈ W(𝔞_{P_(2,1)}, 𝔞_{P_(2,1)})` is the identity. -/
theorem langlandsWeylSet_gl3_β₁_β₁_apply {s} (hs : s ∈ (rootPairing 3).langlandsWeylSet
    (Subtype.val '' {gβ₁}) (Subtype.val '' {gβ₁})) (H) : (s H : Fin 3 → ℝ) = H := by
  obtain ⟨σ, hσ⟩ := gl_langlandsWeylSet_perm hs
  have h := (gl3_mem_rootVanishingSubspace_singleton gβ₁ _).1 (s e₃).2
  rw [hσ] at h
  have h2 := perm3_two_eq_two σ ((single_two_apply_eq_iff _ _).1 h)
  obtain ⟨h0, h1⟩ := perm3_of_two_eq_two σ h2
  have hH := gl3_eq_of_mem_β₁ H
  rw [hσ]
  funext j
  fin_cases j
  · rcases h0 with h0 | h0 <;> simp [h0, hH]
  · rcases h1 with h1 | h1 <;> simp [h1, hH]
  · simp [h2]

/-- `W(𝔞_{P_(2,1)}, 𝔞_∅) = ∅` (dimensions `2` and `3`). -/
theorem langlandsWeylSet_gl3_β₁_empty :
    (rootPairing 3).langlandsWeylSet (Subtype.val '' {gβ₁})
      (Subtype.val '' (∅ : Set (standardBase 3).support)) = ∅ := by
  have h := langlandsWeylSet_gl3_c21_c111
  rwa [standardLeviSupport_c21, standardLeviSupport_c111] at h

theorem gl3_mem_singleton_of_mem_univ {H : Fin 3 → ℝ}
    (h : H ∈ (rootPairing 3).rootVanishingSubspace
      (Subtype.val '' (univ : Set (standardBase 3).support))) (i : (standardBase 3).support) :
    H ∈ (rootPairing 3).rootVanishingSubspace (Subtype.val '' {i}) := by
  simp only [RootPairing.rootVanishingSubspace, Submodule.mem_iInf, LinearMap.mem_ker] at h ⊢
  rintro _ ⟨j, hj, rfl⟩
  exact h _ ⟨j, mem_univ _, rfl⟩

/-- `W(𝔞_{P_(2,1)}, 𝔞_G) = ∅` (dimensions `2` and `1`). -/
theorem langlandsWeylSet_gl3_β₁_univ :
    (rootPairing 3).langlandsWeylSet (Subtype.val '' {gβ₁})
      (Subtype.val '' (univ : Set (standardBase 3).support)) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun s hs => ?_
  obtain ⟨σ, hσ⟩ := gl_langlandsWeylSet_perm hs
  have h1 := (gl3_mem_rootVanishingSubspace_singleton gβ₁ _).1
    (gl3_mem_singleton_of_mem_univ (s e₃).2 gβ₁)
  have h2 := (gl3_mem_rootVanishingSubspace_singleton gβ₂ _).1
    (gl3_mem_singleton_of_mem_univ (s e₃).2 gβ₂)
  rw [hσ] at h1 h2
  exact perm3_not_const σ ((single_two_apply_eq_iff _ _).1 h1)
    ((single_two_apply_eq_iff _ _).1 h2)

theorem gl3_set_cases (Θ : Set (standardBase 3).support) :
    Θ = ∅ ∨ Θ = {gβ₁} ∨ Θ = {gβ₂} ∨ Θ = univ := by
  by_cases h1 : gβ₁ ∈ Θ <;> by_cases h2 : gβ₂ ∈ Θ
  · refine Or.inr (Or.inr (Or.inr (Set.eq_univ_of_forall fun i => ?_)))
    rcases gl3_support_cases i with rfl | rfl <;> assumption
  · refine Or.inr (Or.inl (Set.ext fun i => ?_))
    rcases gl3_support_cases i with rfl | rfl
    · simp [h1]
    · simp [h2, gβ₁_ne_gβ₂.symm]
  · refine Or.inr (Or.inr (Or.inl (Set.ext fun i => ?_)))
    rcases gl3_support_cases i with rfl | rfl
    · simp [h1, gβ₁_ne_gβ₂]
    · simp [h2]
  · refine Or.inl (Set.eq_empty_of_forall_notMem fun i hi => ?_)
    rcases gl3_support_cases i with rfl | rfl <;> contradiction

/-- Test (`GL(3)`, `P₁` of `(2, 1)`, `P` of `(1, 2)`): `W(P₁; P)` is the single map
`H ↦ (H₂, H₀, H₀)`, reached through `P₁' = P` (`Θ' = {β₂} ≠ Θ₁ = {β₁}`; `ν' = (1, 2)` refines
`(1, 2)`, and `Δ_{P₁'}^P = ∅` asks no positivity). -/
theorem parabolicWeylSet_gl3_c21_c12 :
    (standardBase 3).parabolicWeylSet (standardLeviSupport c21) (standardLeviSupport c12) =
      {f | ∀ H : (rootPairing 3).rootVanishingSubspace (Subtype.val '' standardLeviSupport c21),
        (f H : Fin 3 → ℝ) =
          ![(H : Fin 3 → ℝ) 2, (H : Fin 3 → ℝ) 0, (H : Fin 3 → ℝ) 0]} := by
  rw [standardLeviSupport_c21, standardLeviSupport_c12]
  ext f
  rw [Base.parabolicWeylSet, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Θ', hΘ', s, hs, rfl, -⟩
    rcases Set.subset_singleton_iff_eq.1 hΘ' with rfl | rfl
    · rw [langlandsWeylSet_gl3_β₁_empty] at hs
      exact absurd hs (Set.notMem_empty _)
    · exact fun H => langlandsWeylSet_gl3_β₁_β₂_apply hs H
  · intro hf
    have hne := langlandsWeylSet_gl3_c21_c12
    rw [standardLeviSupport_c21, standardLeviSupport_c12] at hne
    obtain ⟨s, hs⟩ := hne
    refine ⟨{gβ₂}, subset_rfl, s, hs, LinearMap.ext fun H => ?_,
      fun i hi => absurd hi i.2⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
      langlandsWeylSet_gl3_β₁_β₂_apply hs, hf]

/-- Test (`GL(3)`, `P₁` of `(2, 1)`, `P = G`): `W(P₁; G) = {1}`. The map `H ↦ (H₂, H₀, H₀)`
of `W(𝔞_{P₁}, 𝔞_{P_(1,2)})` is cut out by positivity: `β₁ ∘ s = H₂ − H₀` is not in
`Φ_{P₁} = {H₀ − H₂}`. -/
theorem parabolicWeylSet_gl3_c21_univ :
    (standardBase 3).parabolicWeylSet (standardLeviSupport c21) univ =
      {((rootPairing 3).rootVanishingSubspace
        (Subtype.val '' standardLeviSupport c21)).subtype} := by
  rw [standardLeviSupport_c21]
  ext f
  rw [Base.parabolicWeylSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨Θ', -, s, hs, rfl, hpos⟩
    rcases gl3_set_cases Θ' with rfl | rfl | rfl | rfl
    · rw [langlandsWeylSet_gl3_β₁_empty] at hs
      exact absurd hs (Set.notMem_empty _)
    · exact LinearMap.ext fun H => langlandsWeylSet_gl3_β₁_β₁_apply hs H
    · exfalso
      obtain ⟨φ, ⟨-, i, hi, rfl⟩, hφ⟩ :=
        hpos ⟨gβ₁, gβ₁_ne_gβ₂ ∘ Set.mem_singleton_iff.1⟩ (mem_univ _)
      have h := hφ e₃
      rw [parabolicRestriction_apply_of_mem _ _ _ e₃.2, Base.parabolicSimpleRoot,
        parabolicRestriction_apply_of_mem _ _ _ (s e₃).2,
        langlandsWeylSet_gl3_β₁_β₂_apply hs, gl_toLinearMap, gl_toLinearMap, gl_root_apply,
        gl_root_apply] at h
      rw [gl_isPos_iff] at hi
      obtain ⟨⟨a, b⟩, hab⟩ := i
      simp only at hi h
      clear hφ hpos
      simp only [e₃, gβ₁, LinearMap.sub_apply, LinearMap.proj_apply] at h
      revert hab hi h
      fin_cases a <;> fin_cases b <;> simp <;> norm_num
    · rw [langlandsWeylSet_gl3_β₁_univ] at hs
      exact absurd hs (Set.notMem_empty _)
  · rintro rfl
    refine ⟨{gβ₁}, subset_univ _, LinearEquiv.refl ℝ _, refl_mem_langlandsWeylSet _ _, rfl,
      fun i _ => ⟨(standardBase 3).parabolicRestriction {gβ₁} ((rootPairing 3).root gβ₂),
        ⟨fun h0 => ?_, gβ₂, Base.isPos_of_mem_support gβ₂.2, rfl⟩, fun H => ?_⟩⟩
    · have h := LinearMap.congr_fun h0 (e₃ : Fin 3 → ℝ)
      rw [LinearMap.zero_apply, ← gl_toLinearMap, parabolicRestriction_apply_of_mem _ _ _ e₃.2,
        gl_toLinearMap, gl_root_apply] at h
      simp [e₃, gβ₂] at h
    · have hi : i.1 = gβ₂ :=
        (gl3_support_cases i.1).resolve_left fun h => i.2 (Set.mem_singleton_iff.2 h)
      rw [Base.parabolicSimpleRoot, hi]
      rfl

end TraceFormulaRootDatumSanity
