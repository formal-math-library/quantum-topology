import Canon.Lemmas.ComplementaryLemmas.SchwartzBruhat.TotallyDisconnected
import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.WeilConstruction.Translates
import Mathlib.Algebra.Field.ZMod
import Mathlib.Topology.AlexandrovDiscrete
import Mathlib.Topology.Instances.ZMod

noncomputable section

open TensorProduct

namespace WeilRep.Sanity

/-- The indicator `1_{1}` of the point `1` of the discrete field `ZMod 3`, an element of
`S(ZMod 3)`. -/
def translatesIndicatorOne : ComplementaryLemmas.schwartzBruhat (ZMod 3) :=
  ⟨Set.indicator {1} 1, by
    rw [ComplementaryLemmas.schwartzBruhat_eq_smoothCompactSupportVec]
    exact ⟨IsLocallyConstant.of_discrete _,
      HasCompactSupport.intro isCompact_singleton fun _ hy => Set.indicator_of_notMem hy _⟩⟩

/-- For `ν = id` on `ZMod 3`, `1_{1} ⊗ 1 ∈ S(K, ω)` for `ω = 1` (`K' = 1`). -/
theorem indicatorOne_tmul_mem_equivariantSchwartz :
    translatesIndicatorOne ⊗ₜ (1 : ℂ) ∈
      equivariantSchwartz (F := ZMod 3) (MonoidHom.id (ZMod 3))
        (charRep (1 : (ZMod 3)ˣ →* ℂˣ)) := by
  intro h hh
  have h1 : h = 1 := by simpa [normOne, Units.map_id] using hh
  subst h1
  rw [map_one, map_one, TensorProduct.map_one]
  rfl

/-- For `ν = id` on `ZMod 3` and `ω = 1`, `φ_Φ = δ_1` for `Φ = 1_{1} ⊗ 1`. -/
theorem normKirillovFunction_indicatorOne (a : (Units.map (MonoidHom.id (ZMod 3))).range) :
    normKirillovFunction (F := ZMod 3) (MonoidHom.id (ZMod 3)) 1
        (translatesIndicatorOne ⊗ₜ (1 : ℂ)) a =
      if (a : (ZMod 3)ˣ) = 1 then 1 else 0 := by
  have hh : (MonoidHom.mem_range.mp a.2).choose = a := by
    exact (MonoidHom.mem_range.mp a.2).choose_spec
  simp only [normKirillovFunction, LinearMap.pi_apply, LinearMap.smul_apply, hh]
  simp [evalAt, translatesIndicatorOne]
  split_ifs with h <;> simp [h]

section Extend

variable {F K : Type*} [Field F] [Ring K] (ν : K →* F)

open Classical in
/-- The extension by zero of `φ` is `φ` on `F_+` and `0` off it. -/
theorem extendByZero_apply (φ : (Units.map ν).range → ℂ) (α : Fˣ) :
    extendByZero ν φ α = if h : α ∈ (Units.map ν).range then φ ⟨α, h⟩ else 0 := by
  split_ifs with h
  · exact Subtype.val_injective.extend_apply φ 0 ⟨α, h⟩
  · exact Function.extend_apply' _ _ _ fun ⟨b, hb⟩ => h (hb ▸ b.2)

/-- Agreement: `extendByZero` is Mathlib's `Function.extend` along the inclusion of the subgroup
`F_+ = ν(K^×)` into `F^×`, with default `0`. -/
theorem extendByZero_eq_extend (φ : (Units.map ν).range → ℂ) :
    extendByZero ν φ = Function.extend (Units.map ν).range.subtype φ 0 :=
  rfl

end Extend

/-- Test (`K = F = ℚ`, `ν(x) = x²`, `φ = 1`): the extension by zero of the constant `1` on the
squares is `1` at `4 = 2²` and `0` at `-1`, which is not a square. -/
theorem extendByZero_powMonoidHom_two :
    extendByZero (powMonoidHom 2 : ℚ →* ℚ) 1 (Units.mk0 4 (by norm_num)) = 1 ∧
      extendByZero (powMonoidHom 2 : ℚ →* ℚ) 1 (-1) = 0 := by
  classical
  have h4 : Units.mk0 (4 : ℚ) (by norm_num) ∈ (Units.map (powMonoidHom 2 : ℚ →* ℚ)).range :=
    ⟨Units.mk0 2 (by norm_num), Units.ext (by norm_num [Units.coe_map, powMonoidHom_apply])⟩
  have hn : (-1 : ℚˣ) ∉ (Units.map (powMonoidHom 2 : ℚ →* ℚ)).range := by
    rintro ⟨u, hu⟩
    have h : (u : ℚ) ^ 2 = -1 := by
      simpa [Units.coe_map, powMonoidHom_apply] using congrArg Units.val hu
    linarith [sq_nonneg (u : ℚ)]
  rw [extendByZero_apply, extendByZero_apply, dif_pos h4, dif_neg hn]
  exact ⟨rfl, rfl⟩

section Span

variable {F K : Type*} [Field F] [Ring K] [TopologicalSpace K] [IsTopologicalRing K]
  [LocallyCompactSpace K] (ν : K →* F)

open Classical in
/-- `V` contains the functions of `V_+` extended by zero outside `F_+`. -/
theorem extendByZero_mem_translatesSpace (ω : Kˣ →* ℂˣ) {ψ : (Units.map ν).range → ℂ}
    (hψ : ψ ∈ normKirillovSpace ν ω) :
    (fun α : Fˣ => if h : α ∈ (Units.map ν).range then ψ ⟨α, h⟩ else 0) ∈ translatesSpace ν ω :=
  Submodule.subset_span ⟨ψ, hψ, 1, funext fun α => by rw [mul_one, extendByZero_apply]⟩

/-- `V` is stable under the translations `φ ↦ φ(· a)`, for every `a ∈ F^×` (not only `a ∈ F_+`). -/
theorem translate_mem_translatesSpace (ω : Kˣ →* ℂˣ) (a : Fˣ) {φ : Fˣ → ℂ}
    (hφ : φ ∈ translatesSpace ν ω) : (fun α => φ (α * a)) ∈ translatesSpace ν ω := by
  have : translatesSpace ν ω ≤ (translatesSpace ν ω).comap (LinearMap.funLeft ℂ ℂ (· * a)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ψ, hψ, b, rfl⟩
    show LinearMap.funLeft ℂ ℂ (· * a) _ ∈ translatesSpace ν ω
    exact Submodule.subset_span ⟨ψ, hψ, a * b, funext fun α => by
      simp [LinearMap.funLeft_apply, mul_assoc]⟩
  exact this hφ

/-- Agreement: `V` is Mathlib's `Submodule.span` of the family of translates
`(ψ, a) ↦ (α ↦ ψ̃(αa))`, indexed by `V_+ × F^×`. -/
theorem translatesSpace_eq_span_range (ω : Kˣ →* ℂˣ) :
    translatesSpace ν ω = Submodule.span ℂ (Set.range fun p : normKirillovSpace ν ω × Fˣ =>
      fun α => extendByZero ν (p.1 : (Units.map ν).range → ℂ) (α * p.2)) := by
  rw [translatesSpace]
  congr 1
  ext φ
  constructor
  · rintro ⟨ψ, hψ, a, rfl⟩
    exact ⟨(⟨ψ, hψ⟩, a), rfl⟩
  · rintro ⟨⟨ψ, a⟩, rfl⟩
    exact ⟨ψ, ψ.2, a, rfl⟩

end Span

/-- Test (`K = F = ZMod 3`, `ν = id`, `ω = 1`): the point mass `δ_{-1}` at `-1 ∈ F^×` lies in
`V`, as the translate by `-1` of `δ_1 = φ_Φ ∈ V_+`, `Φ = 1_{1} ⊗ 1`; in particular `V ≠ 0`. -/
theorem translatesSpace_zmod_three :
    (fun α : (ZMod 3)ˣ => if α = -1 then (1 : ℂ) else 0) ∈
      translatesSpace (F := ZMod 3) (MonoidHom.id (ZMod 3)) 1 := by
  refine Submodule.subset_span ⟨_, Submodule.mem_map_of_mem
    indicatorOne_tmul_mem_equivariantSchwartz, -1, funext fun α => ?_⟩
  have hα : α * -1 ∈ (Units.map (MonoidHom.id (ZMod 3))).range := ⟨α * -1, by simp [Units.map_id]⟩
  rw [show α * -1 = ((⟨α * -1, hα⟩ : (Units.map (MonoidHom.id (ZMod 3))).range) : (ZMod 3)ˣ)
    from rfl, extendByZero_coe, normKirillovFunction_indicatorOne]
  simp only [mul_neg_one, neg_eq_iff_eq_neg]

end WeilRep.Sanity
