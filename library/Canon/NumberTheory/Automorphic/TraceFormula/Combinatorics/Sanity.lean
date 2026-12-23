import Canon.NumberTheory.Automorphic.TraceFormula.Combinatorics
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

noncomputable section

open Set

namespace TraceFormulaCombinatoricsSanity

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

theorem mem_rvs {Θ : Set (Fin 2)} {x : ℝ} :
    x ∈ pgl2.rootVanishingSubspace Θ ↔ ∀ i ∈ Θ, ![1, -1] i * x = 0 := by
  simp only [RootPairing.rootVanishingSubspace, Submodule.mem_iInf, LinearMap.mem_ker]
  exact Iff.rfl

theorem leviRootSet_zero : pgl2.leviRootSet {0} = ∅ := by
  ext i; fin_cases i <;> simp [RootPairing.leviRootSet, RootPairing.negRootSet, pgl2]

theorem leviRootSet_univ : pgl2.leviRootSet univ = univ := by
  ext i; simp [RootPairing.leviRootSet, RootPairing.negRootSet]

theorem unip_zero : pgl2.unipotentRadicalRootSet {0} = {0} := by
  rw [RootPairing.unipotentRadicalRootSet, leviRootSet_zero, sdiff_empty]

theorem unip_univ : pgl2.unipotentRadicalRootSet univ = ∅ := by
  rw [RootPairing.unipotentRadicalRootSet, leviRootSet_univ, sdiff_self]

theorem rootSubsystem_empty : pgl2.rootSubsystem ∅ = ∅ := by
  ext i
  simp only [RootPairing.rootSubsystem, image_empty, Submodule.span_empty, Submodule.mem_bot,
    mem_ofPred_eq, mem_empty_iff_false, iff_false]
  exact pgl2.ne_zero i

theorem rootSubsystem_zero : pgl2.rootSubsystem {0} = univ := by
  refine eq_univ_of_forall fun i => ?_
  have h0 : pgl2.root 0 ∈ Submodule.span ℝ (pgl2.root '' {0}) :=
    Submodule.subset_span (mem_image_of_mem pgl2.root (mem_singleton (0 : Fin 2)))
  fin_cases i
  · exact h0
  · show pgl2.root 1 ∈ Submodule.span ℝ (⇑pgl2.root '' ({0} : Set (Fin 2)))
    rw [root_one]; exact Submodule.neg_mem _ h0

/-- `ϖ_α = α / 2` (the inverse Cartan matrix of `A₁` is `1/2`), for any decidability instance. -/
theorem cartan_inv {_i : DecidableEq pgl2Base.support} :
    (pgl2Base.cartanMatrixIn ℝ)⁻¹ = Matrix.of fun _ _ => (1 / 2 : ℝ) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  rw [eq_a0 i, eq_a0 j, Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq,
    Matrix.of_apply, show (default : pgl2Base.support) = a0 from rfl,
    RootPairing.Base.cartanMatrixIn_apply_same]
  norm_num

theorem weight_apply (i : pgl2Base.support) (x : ℝ) :
    pgl2.toLinearMap (pgl2Base.rootSpanFundamentalWeight i) x = x / 2 := by
  rw [RootPairing.Base.rootSpanFundamentalWeight, cartan_inv, Fintype.sum_unique, Matrix.of_apply,
    map_smul, LinearMap.smul_apply, show ((default : pgl2Base.support) : Fin 2) = 0 from rfl,
    pairing_root]
  simp only [Matrix.cons_val_zero, one_mul, smul_eq_mul]
  ring

/-- Degenerate case `M = G` (`L` all roots): there are no singular hyperplanes, as every root
vanishes on `𝔞_G = 0`. -/
theorem leviWalls_univ : pgl2.leviWalls univ = ∅ := by
  refine eq_empty_of_forall_notMem fun H ⟨K, ⟨i, _, hi, _⟩, _⟩ => hi ?_
  ext ⟨x, hx⟩
  rw [mem_rvs] at hx
  simp [pairing_root, show x = 0 by simpa using hx 0 (mem_univ 0)]

/-- `M = A₀` (`L = ∅`): the single singular hyperplane `{0}` of `𝔞₀ = ℝ`, cut out by `±α`. -/
theorem leviWalls_empty : pgl2.leviWalls ∅ = {⊥} := by
  have hker : ∀ i, LinearMap.ker ((pgl2.toLinearMap (pgl2.root i)).domRestrict
      (pgl2.rootVanishingSubspace ∅)) = ⊥ := fun i =>
    LinearMap.ker_eq_bot'.2 fun ⟨x, hx⟩ h => Subtype.ext <| by
      have h' : ![1, -1] i * x = 0 := by simpa [pairing_root] using h
      fin_cases i <;> simpa using h'
  have hne : (pgl2.toLinearMap (pgl2.root 0)).domRestrict (pgl2.rootVanishingSubspace ∅) ≠ 0 :=
    fun h => by
      have := LinearMap.congr_fun h ⟨1, by simp [mem_rvs]⟩
      simp [pairing_root] at this
  ext H
  simp only [RootPairing.leviWalls, RootPairing.rootArrangement, mem_image, mem_ofPred_eq,
    mem_singleton_iff]
  constructor
  · rintro ⟨K, ⟨i, -, -, rfl⟩, rfl⟩
    rw [hker, Submodule.map_bot]
  · rintro rfl
    exact ⟨⊥, ⟨0, by rw [rootSubsystem_empty]; exact notMem_empty 0, hne, (hker 0).symm⟩,
      Submodule.map_bot _⟩

/-- `𝔞_B^+ = (0, ∞)`: the positive chamber of the Borel `{α}` is where `α > 0`. -/
theorem parabolicChamber_borel : pgl2.parabolicChamber {0} = Ioi 0 := by
  ext H
  rw [RootPairing.parabolicChamber, leviRootSet_zero, unip_zero, mem_ofPred_eq, mem_rvs, mem_Ioi]
  constructor
  · rintro ⟨-, h⟩; simpa [pairing_root] using h 0 (mem_singleton 0)
  · intro h
    refine ⟨fun i hi => by simp at hi, fun i hi => ?_⟩
    rw [mem_singleton_iff.1 hi, pairing_root]; simpa using h

/-- Degenerate case `P = G`: `𝔞_G^+ = 𝔞_G = {0}`. -/
theorem parabolicChamber_univ : pgl2.parabolicChamber univ = {0} := by
  ext H
  rw [RootPairing.parabolicChamber, leviRootSet_univ, unip_univ, mem_ofPred_eq, mem_rvs,
    mem_singleton_iff]
  constructor
  · rintro ⟨h, -⟩; simpa using h 0 (mem_univ 0)
  · rintro rfl; exact ⟨fun i _ => mul_zero _, fun i hi => by simp at hi⟩

theorem dual_two (ν : Module.Dual ℝ ℝ) : ν 2 = 2 * ν 1 := by simpa using ν.map_smul 2 1

/-- `(𝔞_T^*)_B^+ = {λ | λ(α^∨) > 0}`, i.e. `λ(1) > 0`. -/
theorem parabolicDualChamber_borel : pgl2.parabolicDualChamber {0} = {ν | 0 < ν 1} := by
  ext ν
  rw [RootPairing.parabolicDualChamber, leviRootSet_zero, unip_zero, mem_ofPred_eq, mem_ofPred_eq]
  have h2 : pgl2.toLinearMap ν (pgl2.coroot 0) = 2 * ν 1 := dual_two ν
  constructor
  · rintro ⟨-, h⟩; have := h 0 (mem_singleton 0); rw [h2] at this; linarith
  · intro h
    refine ⟨fun i hi => by simp at hi, fun i hi => ?_⟩
    rw [mem_singleton_iff.1 hi, h2]; linarith

/-- Degenerate case `P = G`: `(𝔞_G^*)^+ = 𝔞_G^* = 0` (the forms vanishing on the coroots of `G`). -/
theorem parabolicDualChamber_univ : pgl2.parabolicDualChamber univ = {0} := by
  ext ν
  rw [RootPairing.parabolicDualChamber, leviRootSet_univ, unip_univ, mem_ofPred_eq,
    mem_singleton_iff]
  constructor
  · rintro ⟨h, -⟩
    have h0 : ν 2 = 0 := h 0 (mem_univ 0)
    have h2 := dual_two ν
    ext; simp only [LinearMap.zero_apply]; linarith
  · rintro rfl; exact ⟨fun i _ => by simp, fun i hi => by simp at hi⟩

/-- `s_α` acts on `𝔞₀ = ℝ` by `x ↦ -x`. -/
theorem coweight_reflection (x : ℝ) :
    RootPairing.Equiv.coweightEquiv pgl2 pgl2 (RootPairing.weylGroup.ofIdx pgl2 0).1 x = -x := by
  rw [show (RootPairing.weylGroup.ofIdx pgl2 0).1 = RootPairing.Equiv.reflection pgl2 0 from rfl,
    RootPairing.Equiv.reflection_coweightEquiv, RootPairing.coreflection_apply, pairing_root,
    coroot_apply]
  simp only [Matrix.cons_val_zero, one_mul, smul_eq_mul]
  ring

/-- `1 ∈ W^T(T)_reg`: the fixed space of `1` in `𝔞_T` is `𝔞_T`. -/
theorem one_mem_regularWeylSet : (1 : pgl2.weylGroup) ∈ pgl2.regularWeylSet ∅ ∅ :=
  ⟨one_mem _, fun x hx => hx, by ext x; exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩⟩

/-- `1 ∉ W^G(T)_reg`: its fixed space `𝔞_T = ℝ` is larger than `𝔞_G = 0`. -/
theorem one_notMem_regularWeylSet_univ : (1 : pgl2.weylGroup) ∉ pgl2.regularWeylSet ∅ univ := by
  rintro ⟨-, -, h⟩
  have h1 : (1 : ℝ) ∈ (pgl2.rootVanishingSubspace univ : Set ℝ) := by
    rw [← h]; exact ⟨by simp [mem_rvs], rfl⟩
  rw [SetLike.mem_coe, mem_rvs] at h1
  simpa using h1 0 (mem_univ 0)

/-- `s_α ∈ W^G(T)_reg`: its fixed space in `𝔞_T = ℝ` is `0 = 𝔞_G`. -/
theorem reflection_mem_regularWeylSet :
    RootPairing.weylGroup.ofIdx pgl2 0 ∈ pgl2.regularWeylSet ∅ univ := by
  refine ⟨Subgroup.subset_closure (mem_image_of_mem _ (mem_univ 0)), fun x _ => by simp [mem_rvs],
    ?_⟩
  ext x
  rw [mem_ofPred_eq, SetLike.mem_coe, mem_rvs, mem_rvs, coweight_reflection]
  constructor
  · rintro ⟨-, h⟩ i -
    have : x = 0 := by linarith
    simp [this]
  · intro h
    have : x = 0 := by simpa using h 0 (mem_univ 0)
    exact ⟨fun i hi => by simp at hi, by simp [this]⟩

/-- The index `α ∈ Δ₀^G ∖ Δ₀^{P₀}`. -/
def i0 : {i : pgl2Base.support // i.1 ∈ ({0} : Finset (Fin 2)) ∧ i.1 ∉ (∅ : Finset (Fin 2))} :=
  ⟨a0, Finset.mem_singleton_self 0, Finset.notMem_empty 0⟩

/-- The coroot `α^∨ = 2` as an element of `𝔞_{P₀}^G`. -/
def v2 : ↥(pgl2.rootVanishingSubspace ((∅ : Finset (Fin 2)) : Set (Fin 2)) ⊓
    Submodule.span ℝ (pgl2.coroot '' (({0} : Finset (Fin 2)) : Set (Fin 2)))) :=
  ⟨2, by simp [mem_rvs], Submodule.subset_span ⟨0, by simp, rfl⟩⟩

/-- `α(α^∨) = 2` for the element of `Δ_{P₀}^G`. -/
theorem relativeSimpleRoots_coroot : pgl2Base.relativeSimpleRoots ∅ {0} i0 v2 = 2 := by
  show pgl2.toLinearMap (pgl2.root 0) 2 = 2
  rw [pairing_root]; norm_num

/-- `ϖ_α(α^∨) = 1` for the element of `Δ̂_{P₀}^G`: it is dual to the coroot basis. -/
theorem relativeFundamentalWeights_coroot :
    pgl2Base.relativeFundamentalWeights ∅ {0} i0 v2 = 1 := by
  show pgl2.toLinearMap (pgl2Base.rootSpanFundamentalWeight a0) 2 = 1
  rw [weight_apply]; norm_num

/-- `Δ_{P₀}^G ≠ Δ̂_{P₀}^G` (`α ≠ ϖ_α = α/2`). -/
theorem relativeSimpleRoots_ne_weights :
    pgl2Base.relativeSimpleRoots ∅ {0} i0 ≠ pgl2Base.relativeFundamentalWeights ∅ {0} i0 :=
  fun h => by
    have := LinearMap.congr_fun h v2
    rw [relativeSimpleRoots_coroot, relativeFundamentalWeights_coroot] at this
    norm_num at this

/-- Degenerate case `P₁ = P₂`: `Δ_{P₁}^{P₁} = Δ̂_{P₁}^{P₁} = ∅` (their index type is empty), and
`𝔞_{P₁}^{P₁} = 0`, here for `P₁ = P₀` and `P₁ = G`. -/
theorem relativeBases_self :
    (∀ Θ : Finset (Fin 2), IsEmpty {i : pgl2Base.support // i.1 ∈ Θ ∧ i.1 ∉ Θ}) ∧
      ∀ Θ ⊆ pgl2Base.support, pgl2.rootVanishingSubspace (Θ : Set (Fin 2)) ⊓
        Submodule.span ℝ (pgl2.coroot '' (Θ : Set (Fin 2))) = ⊥ := by
  refine ⟨fun Θ => ⟨fun i => i.2.2 i.2.1⟩, fun Θ hΘ => ?_⟩
  rcases Finset.subset_singleton_iff.1 hΘ with rfl | rfl
  · simp
  · refine eq_bot_iff.2 fun x hx => ?_
    have := mem_rvs.1 hx.1 0 (by simp)
    simpa using this

theorem sum_pair_empty_zero (f : Finset (Fin 2) → ℤ) :
    ∑ Θ ∈ pgl2Base.support.powerset, f Θ = f ∅ + f {0} := by
  have h : ({0} : Finset (Fin 2)).powerset = {∅, {0}} := by decide
  rw [support_eq, h, Finset.sum_pair (Finset.singleton_ne_empty 0).symm]

open Classical in
/-- `χ^T_{P₀,G}(x) = F^{P₀}(x,T) · [α(H(x) − T) > 0]` (`σ_{P₀}^G = τ_{P₀}^G`), `𝔞_{P₀} = 𝔞₀ = ℝ`. -/
theorem truncationIndicator_borel_G (F : Set ℝ)
    (H : ℝ → pgl2.rootVanishingSubspace ((∅ : Finset (Fin 2)) : Set (Fin 2)))
    (T : pgl2.rootVanishingSubspace ((∅ : Finset (Fin 2)) : Set (Fin 2))) (x : ℝ) :
    pgl2Base.truncationIndicator ∅ {0} F H T x =
      (if x ∈ F then 1 else 0) * if 0 < (H x : ℝ) - T then 1 else 0 := by
  rw [RootPairing.Base.truncationIndicator, Finset.sum_filter, sum_pair_empty_zero]
  simp [pairing_root, support_eq]

open Classical in
/-- `χ^T` takes only the values `0` and `1`. -/
theorem truncationIndicator_zero_or_one (F : Set ℝ)
    (H : ℝ → pgl2.rootVanishingSubspace ((∅ : Finset (Fin 2)) : Set (Fin 2)))
    (T : pgl2.rootVanishingSubspace ((∅ : Finset (Fin 2)) : Set (Fin 2))) (x : ℝ) :
    pgl2Base.truncationIndicator ∅ {0} F H T x = 0 ∨
      pgl2Base.truncationIndicator ∅ {0} F H T x = 1 := by
  rw [truncationIndicator_borel_G]; split_ifs <;> simp

/-- `χ^T_{P₀,P₀} = 0`: `σ_{P₀}^{P₀} = τ̂_{P₀} − τ_{P₀}^G = [ϖ_α > 0] − [α > 0] = 0` as `P₀ ≠ G`. -/
theorem truncationIndicator_borel_borel (F : Set ℝ)
    (H : ℝ → pgl2.rootVanishingSubspace ((∅ : Finset (Fin 2)) : Set (Fin 2)))
    (T : pgl2.rootVanishingSubspace ((∅ : Finset (Fin 2)) : Set (Fin 2))) (x : ℝ) :
    pgl2Base.truncationIndicator ∅ ∅ F H T x = 0 := by
  have h : (0 < ((H x : ℝ) - T) / 2 ↔ 0 < (H x : ℝ) - T) := by
    constructor <;> intro <;> linarith
  rw [RootPairing.Base.truncationIndicator, Finset.sum_filter, sum_pair_empty_zero]
  simp only [weight_apply]
  simp [pairing_root, h, support_eq]
  intro _
  split_ifs <;> norm_num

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

/-- `ϖ_α = (2α + β)/3`. -/
theorem a2_weight_sα (x : ℝ × ℝ) :
    a2.toLinearMap (a2Base.rootSpanFundamentalWeight sα) x = (2 * x.1 + x.2) / 3 := by
  rw [RootPairing.Base.rootSpanFundamentalWeight, a2_cartan_inv, sum_support]
  simp only [Matrix.of_apply, sα_ne_sβ, if_true, if_false]
  simp [sα, sβ, a2_pairing, a2Root]
  ring

/-- `𝔞_{P₁} = ker β` for the maximal parabolic `P₁` with `Δ₀^{P₁} = {β}`. -/
theorem a2_mem_rvs_β {x : ℝ × ℝ} :
    x ∈ a2.rootVanishingSubspace (({1} : Finset (Fin 6)) : Set (Fin 6)) ↔ x.2 = 0 := by
  simp only [RootPairing.rootVanishingSubspace, Submodule.mem_iInf, LinearMap.mem_ker,
    Finset.coe_singleton, mem_singleton_iff, forall_eq, a2_pairing]
  simp [a2Root]

theorem sα_val : (sα : Fin 6) = 0 := rfl

theorem sβ_val : (sβ : Fin 6) = 1 := rfl

theorem a2_powerset : a2Base.support.powerset = {∅, {0}, {1}, {0, 1}} := by
  rw [a2_support]; decide

open Classical in
/-- `χ^T_{P₁,G}(x) = F^{P₁}(x,T) · [α(H(x) − T) > 0]` on `𝔞_{P₁} = ker β`
(`σ_{P₁}^G = τ_{P₁}^G`). -/
theorem truncationIndicator_a2_G {X : Type*} (F : Set X)
    (H : X → a2.rootVanishingSubspace (({1} : Finset (Fin 6)) : Set (Fin 6)))
    (T : a2.rootVanishingSubspace (({1} : Finset (Fin 6)) : Set (Fin 6))) (x : X) :
    a2Base.truncationIndicator {1} {0, 1} F H T x =
      (if x ∈ F then 1 else 0) * if 0 < ((H x - T : _) : ℝ × ℝ).1 then 1 else 0 := by
  rw [RootPairing.Base.truncationIndicator, Finset.sum_filter, a2_powerset,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [forall_support, sα_val, sβ_val]
  simp (config := { decide := true }) [a2_pairing, a2Root]

open Classical in
/-- Degenerate case `P₁ = P₂` maximal (`Δ₀^{P₁} = {β}`): `χ^T_{P₁,P₁} = 0`, since on
`𝔞_{P₁} = ker β` both `α` and `ϖ_α = (2α + β)/3` are positive multiples of `x₁`. -/
theorem truncationIndicator_a2_self {X : Type*} (F : Set X)
    (H : X → a2.rootVanishingSubspace (({1} : Finset (Fin 6)) : Set (Fin 6)))
    (T : a2.rootVanishingSubspace (({1} : Finset (Fin 6)) : Set (Fin 6))) (x : X) :
    a2Base.truncationIndicator {1} {1} F H T x = 0 := by
  have hy := a2_mem_rvs_β.1 (H x - T).2
  rw [RootPairing.Base.truncationIndicator, Finset.sum_filter, a2_powerset,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [forall_support, sα_val, sβ_val, a2_weight_sα]
  generalize ((H x - T : _) : ℝ × ℝ) = y at hy ⊢
  have h : (0 < (2 * y.1 + y.2) / 3 ↔ 0 < y.1) := by
    rw [hy]; constructor <;> intro <;> linarith
  simp (config := { decide := true }) [a2_pairing, a2Root, h]
  intro _
  split_ifs <;> norm_num

/-- `χ^T_{P₁,P₂}` takes only the values `0` and `1` for `P₁` maximal in `PGL₃`
(`Δ₀^{P₁} = {β}`, `P₂ ∈ {P₁, G}`). -/
theorem truncationIndicator_a2_zero_or_one {X : Type*} (Θ₂ : Finset (Fin 6))
    (hΘ : Θ₂ = {1} ∨ Θ₂ = {0, 1}) (F : Set X)
    (H : X → a2.rootVanishingSubspace (({1} : Finset (Fin 6)) : Set (Fin 6)))
    (T : a2.rootVanishingSubspace (({1} : Finset (Fin 6)) : Set (Fin 6))) (x : X) :
    a2Base.truncationIndicator {1} Θ₂ F H T x = 0 ∨
      a2Base.truncationIndicator {1} Θ₂ F H T x = 1 := by
  classical
  rcases hΘ with rfl | rfl
  · exact Or.inl (truncationIndicator_a2_self F H T x)
  · rw [truncationIndicator_a2_G]; split_ifs <;> simp

/-- Root spaces `𝔤_α = ℝ × 0`, `𝔤_{-α} = 0 × ℝ` in `𝔫 ⊕ 𝔫̄ = ℝ²`. -/
def rootSpace : Fin 2 → Submodule ℝ (ℝ × ℝ) :=
  ![LinearMap.range (LinearMap.inl ℝ ℝ ℝ), LinearMap.range (LinearMap.inr ℝ ℝ ℝ)]

theorem nbar_empty (Θ : Set (Fin 2)) :
    (⨆ (i) (_ : ¬ pgl2Base.IsPos i ∧ i ∉ pgl2.rootSubsystem Θ ∧ i ∈ pgl2.rootSubsystem Θ),
      rootSpace i) = ⊥ := by
  simp

/-- The root vector of `-α` lies in `n̄_{P₀}^G`. -/
theorem mem_oppositeNilradicalComplement :
    ((0 : ℝ), (1 : ℝ)) ∈ pgl2Base.oppositeNilradicalComplement rootSpace ∅ {0} := by
  simp only [RootPairing.Base.oppositeNilradicalComplement, mem_ofPred_eq, Finset.coe_empty,
    Finset.coe_singleton, rootSubsystem_empty, rootSubsystem_zero]
  refine ⟨Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem
    ⟨by simp [isPos_iff], by simp, mem_univ 1⟩ ⟨1, rfl⟩), fun Θ _ hΘ => ?_⟩
  rw [Finset.ssubset_singleton_iff.1 hΘ, Finset.coe_empty, rootSubsystem_empty]
  simp

/-- `0 ∉ n̄_{P₀}^G`: it already lies in `n̄_{P₀}^{P₀} = 0`. -/
theorem zero_notMem_oppositeNilradicalComplement :
    (0 : ℝ × ℝ) ∉ pgl2Base.oppositeNilradicalComplement rootSpace ∅ {0} :=
  fun h => h.2 ∅ subset_rfl (Finset.empty_ssubset_singleton) (Submodule.zero_mem _)

/-- Degenerate case `P₁ = P₂`: `n̄_{P₀}^{P₀} = {0}`. -/
theorem oppositeNilradicalComplement_self :
    pgl2Base.oppositeNilradicalComplement rootSpace ∅ ∅ = {0} := by
  ext ξ
  simp only [RootPairing.Base.oppositeNilradicalComplement, mem_ofPred_eq, mem_singleton_iff,
    nbar_empty, Submodule.mem_bot]
  exact ⟨fun h => h.1, fun h => ⟨h, fun Θ _ hΘ => absurd hΘ (Finset.not_ssubset_empty Θ)⟩⟩

/-- The Haar measure on `ℝ` giving `[0, 1]` volume `1`. -/
def μ₁ : MeasureTheory.Measure ℝ := (Module.Basis.singleton (Fin 1) ℝ).addHaar

/-- `θ_B(λ)` for `𝔞_T^G = ℝ`, `Δ^∨ = {2}`, `λ = id`: `vol(ℝ/2ℤ)⁻¹ · λ(2) = 2⁻¹ · 2 = 1`. -/
theorem thetaPolynomial_two :
    μ₁.thetaPolynomial ![(2 : ℝ)] Complex.ofRealCLM.toLinearMap = 1 := by
  simp [MeasureTheory.Measure.thetaPolynomial, μ₁,
    MeasureTheory.Measure.addHaar_parallelepiped, Module.Basis.det_apply, Matrix.det_unique,
    Module.Basis.toMatrix_apply, Module.Basis.singleton_repr]

/-- `θ_P` is homogeneous of degree `|Δ_P| = dim 𝔞_M^G`. -/
theorem thetaPolynomial_smul {E κ : Type*} [Fintype κ] [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] (μ : MeasureTheory.Measure E) (c : κ → E) (ν : E →ₗ[ℝ] ℂ) (t : ℂ) :
    μ.thetaPolynomial c (t • ν) = t ^ Fintype.card κ * μ.thetaPolynomial c ν := by
  simp only [MeasureTheory.Measure.thetaPolynomial, LinearMap.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  ring

/-- Degenerate case `M = G` (`θ_G`, `θ_Q` at `Q = G`, `θ_P^Q` at `P = Q`): on the zero space
`𝔞_G^G = ℝ⁰` with the empty family `Δ^∨ = ∅` and the Haar measure of the empty basis, `θ = 1`. -/
theorem thetaPolynomial_zero_space (c : Fin 0 → (Fin 0 → ℝ)) (ν : (Fin 0 → ℝ) →ₗ[ℝ] ℂ) :
    (Pi.basisFun ℝ (Fin 0)).addHaar.thetaPolynomial c ν = 1 := by
  obtain rfl : c = ⇑(Pi.basisFun ℝ (Fin 0)) := Subsingleton.elim _ _
  simp [MeasureTheory.Measure.thetaPolynomial, Module.Basis.addHaar_self]

/-- Degenerate family: `c = ((1, 0), (2, 0))` spans a line of `ℝ²`, its parallelepiped has volume
`0`, and `θ = 0` although `λ(c₁) λ(c₂) = 2 ≠ 0` for `λ = x₁`. -/
theorem thetaPolynomial_degenerate :
    (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).thetaPolynomial
      ![((1 : ℝ), (0 : ℝ)), (2, 0)] (Complex.ofRealCLM.toLinearMap ∘ₗ LinearMap.fst ℝ ℝ ℝ) =
      0 := by
  have h : MeasureTheory.volume (parallelepiped ![((1 : ℝ), (0 : ℝ)), (2, 0)]) = 0 := by
    refine MeasureTheory.measure_mono_null (t := univ ×ˢ {0}) ?_ ?_
    · intro x hx
      rw [mem_parallelepiped_iff] at hx
      obtain ⟨t, -, rfl⟩ := hx
      simp [Fin.sum_univ_two]
    · rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]; simp
  simp [MeasureTheory.Measure.thetaPolynomial, h]

theorem perm_eq_one {s : Equiv.Perm (Fin 2)} (h : s 0 = 0) : s = 1 := by
  revert s; decide

theorem perm_cases (s : Equiv.Perm (Fin 2)) : s = 1 ∨ s = Equiv.swap 0 1 := by
  revert s; decide

theorem swap_mem_range : Equiv.swap (0 : Fin 2) 1 ∈ pgl2.weylGroupToPerm.range :=
  ⟨RootPairing.weylGroup.ofIdx pgl2 0, rfl⟩

theorem image_zero_ne_empty (s : Equiv.Perm (Fin 2)) :
    ¬ (⇑s '' ((({0} : Finset (Fin 2))) : Set (Fin 2)) ⊆ ((∅ : Finset (Fin 2)) : Set (Fin 2))) :=
  fun h => by simpa using h (mem_image_of_mem s (Finset.mem_coe.2 (Finset.mem_singleton_self 0)))

/-- Degenerate case `P₁ = G`: `ψ^T_G = 1` (only `P = G`, `s = 1` contribute). -/
theorem truncationWeight_G (rep : Equiv.Perm (Fin 2) → ℝ) (H : ℝ → ℝ) (T y : ℝ) :
    pgl2Base.truncationWeight {0} rep H T y = 1 := by
  rw [RootPairing.Base.truncationWeight, sum_pair_empty_zero]
  have e1 : {s : Equiv.Perm (Fin 2) | s ∈ pgl2.weylGroupToPerm.range ∧
      ⇑s '' ((({0} : Finset (Fin 2))) : Set (Fin 2)) ⊆ ((∅ : Finset (Fin 2)) : Set (Fin 2)) ∧
      ∀ j ∈ (∅ : Finset (Fin 2)), j ∉ ⇑s '' ((({0} : Finset (Fin 2))) : Set (Fin 2)) →
        pgl2Base.IsPos (s⁻¹ j)} = ∅ :=
    eq_empty_of_forall_notMem fun s hs => image_zero_ne_empty s hs.2.1
  have e2 : {s : Equiv.Perm (Fin 2) | s ∈ pgl2.weylGroupToPerm.range ∧
      ⇑s '' ((({0} : Finset (Fin 2))) : Set (Fin 2)) ⊆ ((({0} : Finset (Fin 2))) : Set (Fin 2)) ∧
      ∀ j ∈ ({0} : Finset (Fin 2)), j ∉ ⇑s '' ((({0} : Finset (Fin 2))) : Set (Fin 2)) →
        pgl2Base.IsPos (s⁻¹ j)} = {1} := by
    ext s
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨-, h, -⟩
      exact perm_eq_one (by simpa using h (mem_image_of_mem s (Finset.mem_coe.2
        (Finset.mem_singleton_self 0))))
    · rintro rfl; exact ⟨one_mem _, by simp, by simp⟩
  rw [e1, e2, finsum_mem_empty, finsum_mem_singleton]
  simp [support_eq]

/-- `ψ^T_{P₀}(y) = 1 − [ϖ_α(H(y) − T) > 0] − [ϖ_α(H(s_α y) − T) > 0]` with `H = id`, `T = 0`,
`w_{s_α} = -1` acting on `ℝ` by multiplication. -/
theorem truncationWeight_borel (y : ℝ) :
    pgl2Base.truncationWeight ∅ (fun s => if s = 1 then 1 else -1) (fun z => z) 0 y =
      1 - (if 0 < y then 1 else 0) - (if 0 < -y then 1 else 0) := by
  rw [RootPairing.Base.truncationWeight, sum_pair_empty_zero]
  have e1 : {s : Equiv.Perm (Fin 2) | s ∈ pgl2.weylGroupToPerm.range ∧
      ⇑s '' ((∅ : Finset (Fin 2)) : Set (Fin 2)) ⊆ ((∅ : Finset (Fin 2)) : Set (Fin 2)) ∧
      ∀ j ∈ (∅ : Finset (Fin 2)), j ∉ ⇑s '' ((∅ : Finset (Fin 2)) : Set (Fin 2)) →
        pgl2Base.IsPos (s⁻¹ j)} = {1, Equiv.swap 0 1} := by
    ext s
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Finset.coe_empty, image_empty,
      subset_refl, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨fun _ => perm_cases s, ?_⟩
    rintro (rfl | rfl)
    · exact one_mem _
    · exact swap_mem_range
  have e2 : {s : Equiv.Perm (Fin 2) | s ∈ pgl2.weylGroupToPerm.range ∧
      ⇑s '' ((∅ : Finset (Fin 2)) : Set (Fin 2)) ⊆ ((({0} : Finset (Fin 2))) : Set (Fin 2)) ∧
      ∀ j ∈ ({0} : Finset (Fin 2)), j ∉ ⇑s '' ((∅ : Finset (Fin 2)) : Set (Fin 2)) →
        pgl2Base.IsPos (s⁻¹ j)} = {1} := by
    ext s
    simp only [mem_ofPred_eq, mem_singleton_iff, Finset.coe_empty, image_empty, empty_subset,
      Finset.mem_singleton, forall_eq, notMem_empty, not_false_eq_true, true_implies, true_and,
      isPos_iff]
    constructor
    · rintro ⟨-, h⟩; rw [← inv_eq_one]; exact perm_eq_one h
    · rintro rfl; exact ⟨one_mem _, rfl⟩
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have h1 : (0 < y / 2 ↔ 0 < y) := by constructor <;> intro <;> linarith
  rw [e1, e2, finsum_mem_pair hne, finsum_mem_singleton]
  simp only [weight_apply]
  simp [support_eq, hne.symm, h1]
  ring

/-- The basis `(c)` of `ℝ`, with coordinate `x ↦ c⁻¹ x`. -/
def lineBasis (c : ℝ) (hc : c ≠ 0) : Module.Basis (Fin 1) ℝ ℝ :=
  Module.Basis.ofEquivFun ((LinearEquiv.smulOfNeZero ℝ ℝ c⁻¹ (inv_ne_zero hc)).trans
    (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm)

theorem lineBasis_coord (c : ℝ) (hc : c ≠ 0) (i : Fin 1) (x : ℝ) :
    (lineBasis c hc).coord i x = c⁻¹ * x := by
  simp [lineBasis, Module.Basis.ofEquivFun_repr_apply]

theorem lineBasis_apply (c : ℝ) (hc : c ≠ 0) (i : Fin 1) : lineBasis c hc i = c := by
  have h := (lineBasis c hc).coord_apply i (lineBasis c hc i)
  rw [Module.Basis.repr_self, Finsupp.single_eq_same, lineBasis_coord] at h
  field_simp at h
  linarith

/-- `Δ_B^∨ = {2}`, `Δ_B̄^∨ = {-2}` on `𝔞_T^G = ℝ` (`true = B`, `false = B̄`). -/
def corootBasis (p : Bool) : Module.Basis (Fin 1) ℝ ℝ :=
  if p then lineBasis 2 two_ne_zero else lineBasis (-2) (by norm_num)

/-- The positive orthogonal set `Y_B = 1`, `Y_B̄ = -1`. -/
def Yset (p : Bool) : ℝ := if p then 1 else -1

theorem lineBasis_repr (c : ℝ) (hc : c ≠ 0) (i : Fin 1) (x : ℝ) :
    (lineBasis c hc).repr x i = c⁻¹ * x := by
  simp [lineBasis, Module.Basis.ofEquivFun_repr_apply]

/-- `ψ_M(0, Y) = 1`: `0` lies in the convex hull `[-1, 1]` of `Y`. -/
theorem orthogonalSetPsi_inside :
    Module.Basis.orthogonalSetPsi corootBasis LinearMap.id Yset 0 = 1 := by
  simp [Module.Basis.orthogonalSetPsi, corootBasis, Yset, lineBasis_apply, lineBasis_repr,
    Finset.filter_singleton]
  norm_num

/-- `ψ_M(H, Y) = 0` at `H = ±2`, outside the convex hull `[-1, 1]` (on either side). -/
theorem orthogonalSetPsi_outside :
    Module.Basis.orthogonalSetPsi corootBasis LinearMap.id Yset 2 = 0 ∧
      Module.Basis.orthogonalSetPsi corootBasis LinearMap.id Yset (-2) = 0 := by
  constructor <;>
  simp [Module.Basis.orthogonalSetPsi, corootBasis, Yset, lineBasis_apply, lineBasis_repr,
    Finset.filter_singleton] <;> norm_num

/-- Degenerate case `M = G`: `𝒫(G) = {G}`, `Δ_G^∨ = ∅` in `𝔞_G^G = ℝ⁰`, and `ψ_G = 1`. -/
theorem orthogonalSetPsi_G (Λ : Module.Dual ℝ (Fin 0 → ℝ)) (Y : Unit → Fin 0 → ℝ)
    (H : Fin 0 → ℝ) :
    Module.Basis.orthogonalSetPsi (κ := fun _ => Fin 0) (fun _ => Pi.basisFun ℝ (Fin 0)) Λ Y H =
      1 := by
  simp [Module.Basis.orthogonalSetPsi]

/-- The pair `(P₁, t) = (B, s_α)` over `P = B`. -/
def pairBs : {p : Finset (Fin 2) × Equiv.Perm (Fin 2) // p.2 ∈ pgl2.weylGroupToPerm.range ∧
    p.1 ⊆ pgl2Base.support ∧ ⇑p.2 '' ((∅ : Finset (Fin 2)) : Set (Fin 2)) = p.1} :=
  ⟨(∅, Equiv.swap 0 1), swap_mem_range, Finset.empty_subset _, by simp⟩

/-- The pair `(P₁, t) = (G, 1)` over `P = G`. -/
def pairG1 : {p : Finset (Fin 2) × Equiv.Perm (Fin 2) // p.2 ∈ pgl2.weylGroupToPerm.range ∧
    p.1 ⊆ pgl2Base.support ∧ ⇑p.2 '' (({0} : Finset (Fin 2)) : Set (Fin 2)) = p.1} :=
  ⟨({0}, 1), one_mem _, subset_rfl, by simp⟩

/-- `(B, s_α) ↦ s_α⁻¹ B s_α = B̄`, the opposite Borel (roots `{-α}`). -/
theorem weylPairParabolic_opposite : pgl2Base.weylPairParabolic ∅ pairBs = {1} := by
  have hpos : {i | pgl2Base.IsPos i} = {0} := by ext i; simp [isPos_iff]
  simp only [RootPairing.Base.weylPairParabolic, pairBs, Finset.coe_empty, rootSubsystem_empty,
    union_empty, hpos, image_singleton]
  simp [Equiv.Perm.inv_def, Equiv.symm_swap]

/-- `(G, 1) ↦ G`: the parabolic with all roots. -/
theorem weylPairParabolic_G : pgl2Base.weylPairParabolic {0} pairG1 = univ := by
  simp [RootPairing.Base.weylPairParabolic, pairG1, rootSubsystem_zero]

end TraceFormulaCombinatoricsSanity
