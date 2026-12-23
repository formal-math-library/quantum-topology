import Canon.LinearAlgebra.RootSystem.WeightLattice
import Mathlib.LinearAlgebra.RootSystem.Irreducible


noncomputable section

namespace WeightLatticeReducible

def dot : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

@[simp] theorem dot_apply (x y : ℚ × ℚ) : dot x y = x.1 * y.1 + x.2 * y.2 := rfl

theorem dot_bijective : Function.Bijective dot := by
  refine ⟨fun x y h => ?_, fun f => ⟨(f (1, 0), f (0, 1)), ?_⟩⟩
  · have h1 := LinearMap.congr_fun h (1, 0)
    have h2 := LinearMap.congr_fun h (0, 1)
    simp only [dot_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact Prod.ext h1 h2
  · ext <;> simp

def rootFun (i : Bool × Bool) : ℚ × ℚ :=
  bif i.1 then (bif i.2 then 2 else -2, 0) else (0, bif i.2 then 2 else -2)

def corootFun (i : Bool × Bool) : ℚ × ℚ :=
  bif i.1 then (bif i.2 then 1 else -1, 0) else (0, bif i.2 then 1 else -1)

def rootEmb : Bool × Bool ↪ ℚ × ℚ := ⟨rootFun, by
  rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ h <;> first | rfl | (norm_num [rootFun] at h)⟩

def corootEmb : Bool × Bool ↪ ℚ × ℚ := ⟨corootFun, by
  rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ h <;> first | rfl | (norm_num [corootFun] at h)⟩

@[simp] theorem rootEmb_apply (i : Bool × Bool) : rootEmb i = rootFun i := rfl

@[simp] theorem corootEmb_apply (i : Bool × Bool) : corootEmb i = corootFun i := rfl

def aOneAOne : RootPairing (Bool × Bool) ℚ (ℚ × ℚ) (ℚ × ℚ) where
  toLinearMap := dot
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.of_bijective _ dot_bijective
  root := rootEmb
  coroot := corootEmb
  root_coroot_two i := by
    rcases i with ⟨_ | _, _ | _⟩ <;> norm_num [rootFun, corootFun]
  reflectionPerm i := Equiv.swap (i.1, true) (i.1, false)
  reflectionPerm_root i j := by
    rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
      norm_num [rootFun, corootFun, Equiv.swap_apply_def]
  reflectionPerm_coroot i j := by
    rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
      norm_num [rootFun, corootFun, Equiv.swap_apply_def]

@[simp] theorem aOneAOne_pairing (x y : ℚ × ℚ) :
    aOneAOne.toLinearMap x y = x.1 * y.1 + x.2 * y.2 :=
  rfl

@[simp] theorem aOneAOne_root (i : Bool × Bool) : aOneAOne.root i = rootFun i := rfl

@[simp] theorem aOneAOne_coroot (i : Bool × Bool) : aOneAOne.coroot i = corootFun i := rfl


theorem half_mem_coweightLattice_not_mem_corootSpan :
    ((1 / 2 : ℚ), (0 : ℚ)) ∈ aOneAOne.coweightLattice ∧
      ((1 / 2 : ℚ), (0 : ℚ)) ∉ aOneAOne.corootSpan ℤ := by
  refine ⟨Submodule.mem_inf.2 ⟨?_, Submodule.mem_iInf _ |>.2 fun i => ?_⟩, fun h => ?_⟩
  · have h1 : ((1 : ℚ), (0 : ℚ)) ∈ aOneAOne.flip.rootSpan ℚ :=
      Submodule.subset_span ⟨(true, true), rfl⟩
    simpa using Submodule.smul_mem _ (1 / 2 : ℚ) h1
  · refine ⟨bif i.1 then (bif i.2 then 1 else -1) else 0, ?_⟩
    show _ = aOneAOne.toLinearMap (aOneAOne.root i) (1 / 2, 0)
    rcases i with ⟨_ | _, _ | _⟩ <;> norm_num [rootFun]
  · have hle : aOneAOne.corootSpan ℤ ≤
        (LinearMap.range (Algebra.linearMap ℤ ℚ)).comap (LinearMap.fst ℤ ℚ ℚ) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mem_range]
      rcases i with ⟨_ | _, _ | _⟩
      · exact ⟨0, by simp [corootFun]⟩
      · exact ⟨0, by simp [corootFun]⟩
      · exact ⟨-1, by simp [corootFun]⟩
      · exact ⟨1, by simp [corootFun]⟩
    obtain ⟨n, hn⟩ := hle h
    simp only [Algebra.linearMap_apply, algebraMap_int_eq, eq_intCast, LinearMap.fst_apply] at hn
    have h2 : ((2 * n : ℤ) : ℚ) = 1 := by push_cast; rw [hn]; norm_num
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega

theorem one_mem_weightLattice_not_mem_rootLattice :
    ((1 : ℚ), (0 : ℚ)) ∈ aOneAOne.weightLattice ∧
      ((1 : ℚ), (0 : ℚ)) ∉ aOneAOne.rootLattice := by
  refine ⟨Submodule.mem_inf.2 ⟨?_, Submodule.mem_iInf _ |>.2 fun i => ?_⟩, fun h => ?_⟩
  · have h1 : ((2 : ℚ), (0 : ℚ)) ∈ aOneAOne.rootSpan ℚ :=
      Submodule.subset_span ⟨(true, true), rfl⟩
    have h2 := Submodule.smul_mem _ (1 / 2 : ℚ) h1
    norm_num at h2
    simpa using h2
  · refine ⟨bif i.1 then (bif i.2 then 1 else -1) else 0, ?_⟩
    show _ = aOneAOne.toLinearMap (1, 0) (aOneAOne.coroot i)
    rcases i with ⟨_ | _, _ | _⟩ <;> norm_num [corootFun]
  · have hle : aOneAOne.rootLattice ≤
        (Submodule.span ℤ {(2 : ℚ)}).comap (LinearMap.fst ℤ ℚ ℚ) := by
      rw [RootPairing.rootLattice, RootPairing.rootSpan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_span_singleton]
      rcases i with ⟨_ | _, _ | _⟩
      · exact ⟨0, by simp [rootFun]⟩
      · exact ⟨0, by simp [rootFun]⟩
      · exact ⟨-1, by norm_num [rootFun]⟩
      · exact ⟨1, by norm_num [rootFun]⟩
    obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.1 (hle h)
    simp only [LinearMap.fst_apply, zsmul_eq_mul] at hn
    have h2 : ((2 * n : ℤ) : ℚ) = 1 := by push_cast; rw [← hn]; ring
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega


theorem not_isIrreducible : ¬ aOneAOne.IsIrreducible := by
  intro h
  have hinv : ∀ i, (ℚ ∙ ((1 : ℚ), (0 : ℚ))) ∈
      Module.End.invtSubmodule (aOneAOne.reflection i : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) := by
    intro i
    rw [Module.End.mem_invtSubmodule]
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe, RootPairing.reflection_apply,
      Submodule.mem_span_singleton]
    rcases i with ⟨_ | _, _ | _⟩
    · exact ⟨a, by ext <;> simp [RootPairing.coroot', rootFun, corootFun]⟩
    · exact ⟨a, by ext <;> simp [RootPairing.coroot', rootFun, corootFun]⟩
    · exact ⟨-a, by (ext <;> simp [RootPairing.coroot', rootFun, corootFun]); ring⟩
    · exact ⟨-a, by (ext <;> simp [RootPairing.coroot', rootFun, corootFun]); ring⟩
  have hne : (ℚ ∙ ((1 : ℚ), (0 : ℚ))) ≠ ⊥ := by
    rw [Ne, Submodule.span_singleton_eq_bot]
    simp
  have htop := h.eq_top_of_invtSubmodule_reflection _ hinv hne
  have hmem : ((0 : ℚ), (1 : ℚ)) ∈ ℚ ∙ ((1 : ℚ), (0 : ℚ)) := htop ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
  have e := congrArg Prod.snd ha
  simp at e

end WeightLatticeReducible
