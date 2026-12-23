import Canon.NumberTheory.Automorphic.TraceFormula.GLTwo

noncomputable section

open scoped NNReal TensorProduct DirectSum
open TraceFormula LieModule LieModule.Cohomology

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "𝕄" => ℂ ⊗[ℂ] ℂ
local notation "ρ₀" => Representation.trivial ℂ Unit ℂ

namespace TraceFormula.GLTwoSanity

/-- `ℝ≥0` is infinite. -/
theorem infinite_nnreal : Infinite ℝ≥0 :=
  Infinite.of_injective (fun n : ℕ => (n : ℝ≥0)) Nat.cast_injective

/-- The Lie algebra `ℂ` is abelian. -/
theorem lie_complex (x y : ℂ) : ⁅x, y⁆ = 0 := by
  rw [Ring.lie_def, mul_comm, sub_self]

/-- `ℂ` acts trivially on `ℂ ⊗ ℂ`. -/
theorem lie_tensor_eq_zero (x : ℂ) (m : 𝕄) : ⁅x, m⁆ = 0 := by
  induction m using TensorProduct.induction_on with
  | zero => exact lie_zero x
  | tmul a b =>
    rw [TensorProduct.LieModule.lie_tmul_right, lie_complex, lie_complex,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  | add m n hm hn => rw [lie_add, hm, hn, add_zero]

/-- `dim (ℂ ⊗ ℂ) = 1`. -/
theorem finrank_tensor : Module.finrank ℂ 𝕄 = 1 := by
  simp [Module.finrank_tensorProduct]

/-- `d : C^0(ℂ, ℂ ⊗ ℂ) → C^1` vanishes (trivial action). -/
theorem differential_zero_eq (f : cochain ℂ ℂ 𝕄 0) : differential ℂ ℂ 𝕄 0 f = 0 := by
  ext
  simp [differential, differentialAction, AlternatingMap.alternatizeUncurryFin_apply,
    LinearMap.compAlternatingMap_apply, LieModule.toEnd_apply_apply, lie_tensor_eq_zero]

/-- `d : C^1(ℂ, ℂ ⊗ ℂ) → C^2` vanishes (trivial action, abelian `ℂ`). -/
theorem differential_one_eq (f : cochain ℂ ℂ 𝕄 1) : differential ℂ ℂ 𝕄 1 f = 0 := by
  have had : (LieAlgebra.ad ℂ ℂ : ℂ →ₗ[ℂ] Module.End ℂ ℂ) = 0 := by
    ext
    simp [LieAlgebra.ad_apply]
  ext
  simp [differential, differentialAction, differentialBracket, had,
    AlternatingMap.alternatizeUncurryFin_apply, LinearMap.compAlternatingMap_apply,
    LieModule.toEnd_apply_apply, lie_tensor_eq_zero]

/-- `dim C^0(ℂ, ℂ ⊗ ℂ) = 1`. -/
theorem finrank_cochain_zero : Module.finrank ℂ (cochain ℂ ℂ 𝕄 0) = 1 :=
  (AlternatingMap.constLinearEquivOfIsEmpty (R' := ℂ) (M'' := ℂ) (N'' := 𝕄)
    (ι := Fin 0)).finrank_eq.symm.trans finrank_tensor

/-- `dim C^1(ℂ, ℂ ⊗ ℂ) = 1`. -/
theorem finrank_cochain_one : Module.finrank ℂ (cochain ℂ ℂ 𝕄 1) = 1 := by
  let e : cochain ℂ ℂ 𝕄 1 ≃ₗ[ℂ] (ℂ →ₗ[ℂ] 𝕄) :=
    { (AlternatingMap.ofSubsingleton ℂ ℂ 𝕄 (0 : Fin 1)).symm with
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_linearMap, Module.finrank_self, finrank_tensor, one_mul]

/-- All cochains are `(𝔤, K)`-cochains for `𝔨 = 0`, trivial `K` and trivial coefficients. -/
theorem gKCochain_bot (q : ℕ) :
    gKCochain ℂ ℂ 𝕄 ⊥ (1 : Unit →* Module.End ℂ ℂ) (Representation.tprod ρ₀ ρ₀) q = ⊤ := by
  refine eq_top_iff.2 fun f _ =>
    And.intro (And.intro (fun z i hz => ?_) fun x hx z => ?_) fun k z => ?_
  · exact f.map_coord_zero i ((LieSubalgebra.mem_bot (z i)).1 hz)
  · obtain rfl := (LieSubalgebra.mem_bot x).1 hx
    simp [AlternatingMap.map_update_zero]
  · simp [Representation.trivial]

/-- For `𝔨 = 𝔤 = ℂ` every `0`-cochain is a `(𝔤, K)`-cochain. -/
theorem gKCochain_top_zero :
    gKCochain ℂ ℂ 𝕄 ⊤ (1 : Unit →* Module.End ℂ ℂ) (Representation.tprod ρ₀ ρ₀) 0 = ⊤ := by
  refine eq_top_iff.2 fun f _ =>
    And.intro (And.intro (fun z i _ => i.elim0) fun x _ z => ?_) fun k z => ?_
  · simp [lie_tensor_eq_zero]
  · simp [Representation.trivial]

/-- For `𝔨 = 𝔤 = ℂ` there are no nonzero `(𝔤, K)`-cochains of degree `1`. -/
theorem gKCochain_top_one :
    gKCochain ℂ ℂ 𝕄 ⊤ (1 : Unit →* Module.End ℂ ℂ) (Representation.tprod ρ₀ ρ₀) 1 = ⊥ := by
  refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot ℂ).2 ?_
  exact AlternatingMap.ext fun z => hf.1.1 z 0 (LieSubalgebra.mem_top _)

/-- Cocycles are everything when the subcomplex is everything and `d = 0`. -/
theorem cocycles_eq_top (S : ∀ q, Submodule ℂ (cochain ℂ ℂ 𝕄 q)) (q : ℕ) (hS : S q = ⊤)
    (hd : ∀ f, differential ℂ ℂ 𝕄 q f = 0) : cocycles ℂ ℂ 𝕄 S q = ⊤ := by
  rw [cocycles, hS, top_inf_eq, LinearMap.ker_eq_top]
  exact LinearMap.ext hd

/-- There are no `1`-coboundaries for the trivial module `ℂ ⊗ ℂ` of `ℂ`. -/
theorem coboundaries_one_eq_bot (S : ∀ q, Submodule ℂ (cochain ℂ ℂ 𝕄 q)) :
    coboundaries ℂ ℂ 𝕄 S 1 = ⊥ := by
  have hd : differential ℂ ℂ 𝕄 0 = 0 := LinearMap.ext differential_zero_eq
  rw [coboundaries, hd, Submodule.map_zero, Submodule.comap_bot,
    LinearMap.ker_eq_bot.2 fun f g h => AlternatingMap.coe_multilinearMap_injective h,
    inf_bot_eq]

/-- `H^q = C^q` when every cochain is a cocycle and there are no coboundaries. -/
theorem finrank_cohomologyOf_of_eq (S : ∀ q, Submodule ℂ (cochain ℂ ℂ 𝕄 q)) (q : ℕ)
    (hZ : cocycles ℂ ℂ 𝕄 S q = ⊤) (hB : coboundaries ℂ ℂ 𝕄 S q = ⊥) :
    Module.finrank ℂ (cohomologyOf ℂ ℂ 𝕄 S q) = Module.finrank ℂ (cochain ℂ ℂ 𝕄 q) := by
  have h1 : (coboundaries ℂ ℂ 𝕄 S q).comap (cocycles ℂ ℂ 𝕄 S q).subtype = ⊥ := by
    rw [hB, Submodule.comap_bot, Submodule.ker_subtype]
  exact ((Submodule.quotEquivOfEqBot _ h1).trans (LinearEquiv.ofEq _ _ hZ)).finrank_eq.trans
    (finrank_top ℂ _)

/-- `H^q = 0` when there are no cocycles. -/
theorem finrank_cohomologyOf_of_bot (S : ∀ q, Submodule ℂ (cochain ℂ ℂ 𝕄 q)) (q : ℕ)
    (hZ : cocycles ℂ ℂ 𝕄 S q = ⊥) : Module.finrank ℂ (cohomologyOf ℂ ℂ 𝕄 S q) = 0 := by
  have : Subsingleton (cocycles ℂ ℂ 𝕄 S q) := by rw [hZ]; infer_instance
  have : Subsingleton (cohomologyOf ℂ ℂ 𝕄 S q) := (Submodule.mkQ_surjective _).subsingleton
  exact Module.finrank_zero_of_subsingleton

/-- `C^q(ℂ, ℂ ⊗ ℂ) = 0` for `q ≥ 2`: `q ≥ 2` vectors of the line are linearly dependent. -/
theorem subsingleton_cochain_of_two_le (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (cochain ℂ ℂ 𝕄 q) := by
  refine ⟨fun f g => AlternatingMap.ext fun z => ?_⟩
  have hz : ¬ LinearIndependent ℂ z := fun h => by
    have := h.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_self] at this
    omega
  rw [f.map_linearDependent z hz, g.map_linearDependent z hz]

/-- `H^q = 0` for `q ≥ 2`, for any subcomplex of `C^•(ℂ, ℂ ⊗ ℂ)`. -/
theorem finrank_cohomologyOf_of_two_le (S : ∀ q, Submodule ℂ (cochain ℂ ℂ 𝕄 q)) (q : ℕ)
    (hq : 2 ≤ q) : Module.finrank ℂ (cohomologyOf ℂ ℂ 𝕄 S q) = 0 := by
  have := subsingleton_cochain_of_two_le q hq
  have : Subsingleton (cohomologyOf ℂ ℂ 𝕄 S q) := (Submodule.mkQ_surjective _).subsingleton
  exact Module.finrank_zero_of_subsingleton

/-- Mathlib's Euler characteristic of the cohomology of a subcomplex of `C^•(ℂ, ℂ ⊗ ℂ)` is
`dim H^0 - dim H^1`. -/
theorem eulerChar_cohomologyOf (S : ∀ q, Submodule ℂ (cochain ℂ ℂ 𝕄 q)) :
    GradedObject.eulerChar (ComplexShape.up ℕ) (fun q => ModuleCat.of ℂ (cohomologyOf ℂ ℂ 𝕄 S q))
      = Module.finrank ℂ (cohomologyOf ℂ ℂ 𝕄 S 0)
        - Module.finrank ℂ (cohomologyOf ℂ ℂ 𝕄 S 1) := by
  rw [GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ (Finset.range 2)
    ((GradedObject.finrankSupport_subset_iff _ _).2 fun q hq =>
      finrank_cohomologyOf_of_two_le S q (by simp at hq; omega))]
  simp [Finset.sum_range_succ]
  ring

/-- Test (one spectral parameter): the family `J_0 = id`, `J_t = 0` for `t ≠ 0` is a
spectral expansion of `J = id`. -/
theorem hasSpectralExpansion_single :
    HasSpectralExpansion (LinearMap.id : Module.Dual ℂ ℂ)
      (fun t => if t = 0 then LinearMap.id else 0) := by
  intro f
  convert hasSum_ite_eq (0 : ℝ≥0) f using 1
  · funext t
    split_ifs with ht <;> simp [ht]
  · exact LinearMap.id_apply f

/-- Non-instance (wrong total): the same family is not an expansion of `2 • id`. -/
theorem not_hasSpectralExpansion_two_smul :
    ¬ HasSpectralExpansion ((2 : ℂ) • LinearMap.id : Module.Dual ℂ ℂ)
      (fun t => if t = 0 then LinearMap.id else 0) := by
  intro h
  have h1 := (h 1).unique (hasSpectralExpansion_single 1)
  norm_num at h1

/-- Non-instance (divergence): the constant family `J_t = id` over all `t ≥ 0` diverges, so it is
no expansion of anything, in particular not of `0` (the value a `tsum` would assign). -/
theorem not_hasSpectralExpansion_const :
    ¬ HasSpectralExpansion (0 : Module.Dual ℂ ℂ) (fun _ => LinearMap.id) := by
  intro h
  have := infinite_nnreal
  have ht : Filter.Tendsto (fun _ : ℝ≥0 => (1 : ℂ)) Filter.cofinite (nhds 0) :=
    (h 1).summable.tendsto_cofinite_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

/-- Characterisation ((29.24(a)), `G` quasisplit): `I^E = I`, `I^E_t = I_t`, so the expansion of
`I^E` by `t` is the expansion (29.7) of `I`. -/
theorem hasSpectralExpansion_endoscopic_quasisplit {H 𝔈 : Type*} [AddCommGroup H] [Module ℂ H]
    {SI : 𝔈 → Type*} [∀ G', AddCommGroup (SI G')] [∀ G', Module ℂ (SI G')] (E : Set 𝔈)
    (ι : 𝔈 → ℚ) (S : ∀ G', ℝ≥0 → Module.Dual ℂ (SI G')) (S' : ∀ G', Module.Dual ℂ (SI G'))
    (tr : ∀ G', H →ₗ[ℂ] SI G') (I : Module.Dual ℂ H) (It : ℝ≥0 → Module.Dual ℂ H)
    (h : HasSpectralExpansion I It) :
    HasSpectralExpansion (globalEndoscopicLinearForm True E ι S' tr I)
      (gradedEndoscopicLinearForm True E ι S tr It) := by
  intro f
  simpa only [gradedEndoscopicLinearForm, globalEndoscopicLinearForm, endoscopicLinearForm,
    ↓reduceIte] using h f

/-- Test (`Y_M = ℙ¹`, `s = 1`): `λ_M` reads the degree-`2` coefficient, `λ_M(1·[2] + 5·[0]) = 1`
(not `0`, the degree-`s` coefficient, nor `5` or `6`). -/
theorem topDegreeFunctional_projectiveLine :
    topDegreeFunctional (Hq := fun _ : ℕ => ℂ) 1 (LinearEquiv.refl ℂ ℂ)
      (DirectSum.lof ℂ ℕ (fun _ => ℂ) 2 1 + DirectSum.lof ℂ ℕ (fun _ => ℂ) 0 5) = 1 := by
  simp [topDegreeFunctional, DirectSum.component.of]

/-- Degenerate (`M = G`, `s = 0`, `Y_M` a point): `λ_M` is the degree-`0` coefficient, transported
by `e` (here `e = 3 • id`): `λ_M(7·[0] + 2·[2]) = 21`. -/
theorem topDegreeFunctional_point :
    topDegreeFunctional (Hq := fun _ : ℕ => ℂ) 0 (LinearEquiv.smulOfNeZero ℂ ℂ 3 three_ne_zero)
      (DirectSum.lof ℂ ℕ (fun _ => ℂ) 0 7 + DirectSum.lof ℂ ℕ (fun _ => ℂ) 2 2) = 21 := by
  simp [topDegreeFunctional, DirectSum.component.of]
  norm_num

/-- Test (`𝔤 = ℂ` abelian, `𝔨 = 0`, trivial `K`, `π = µ = ℂ` trivial):
`H^0 = H^1 = ℂ`, `χ = 1 - 1 = 0` (the Euler characteristic of the circle). -/
theorem gKEulerCharacteristic_line :
    gKEulerCharacteristic ℂ ℂ ℂ ⊥ (1 : Unit →* Module.End ℂ ℂ) ρ₀ ρ₀ = 0 := by
  have h0 := finrank_cohomologyOf_of_eq _ 0
    (cocycles_eq_top _ 0 (gKCochain_bot 0) differential_zero_eq) rfl
  have h1 := finrank_cohomologyOf_of_eq _ 1
    (cocycles_eq_top _ 1 (gKCochain_bot 1) differential_one_eq) (coboundaries_one_eq_bot _)
  rw [gKEulerCharacteristic, eulerChar_cohomologyOf, h0, h1, finrank_cochain_zero,
    finrank_cochain_one]
  norm_num

/-- Agreement with Mathlib's `GradedObject.eulerChar` (`ComplexShape.up ℕ`, signs `(-1)^q`) on
the line (`𝔤 = ℂ`, `𝔨 = 0`, trivial `K`, `π = µ = ℂ`): both are `1 - 1 = 0`, where the unsigned
total dimension gives `2` and a sum dropping the top degree `1`. -/
theorem gKEulerCharacteristic_line_eq_eulerChar :
    gKEulerCharacteristic ℂ ℂ ℂ ⊥ (1 : Unit →* Module.End ℂ ℂ) ρ₀ ρ₀ =
      GradedObject.eulerChar (ComplexShape.up ℕ) (fun q => ModuleCat.of ℂ
        (gKCohomology ℂ ℂ 𝕄 ⊥ (1 : Unit →* Module.End ℂ ℂ) (Representation.tprod ρ₀ ρ₀) q)) := by
  rw [gKEulerCharacteristic_line, eulerChar_cohomologyOf,
    finrank_cohomologyOf_of_eq _ 0 (cocycles_eq_top _ 0 (gKCochain_bot 0) differential_zero_eq) rfl,
    finrank_cohomologyOf_of_eq _ 1 (cocycles_eq_top _ 1 (gKCochain_bot 1) differential_one_eq)
      (coboundaries_one_eq_bot _), finrank_cochain_zero, finrank_cochain_one, sub_self]

/-- Test (relative, `𝔨 = 𝔤 = ℂ`, trivial `K`, `π = µ = ℂ`): `H^0 = ℂ`, `H^1 = 0`, `χ = 1` (the
absolute cohomology `H^•(𝔤; ℂ)` would give `0`). -/
theorem gKEulerCharacteristic_relative_top :
    gKEulerCharacteristic ℂ ℂ ℂ ⊤ (1 : Unit →* Module.End ℂ ℂ) ρ₀ ρ₀ = 1 := by
  have h0 := finrank_cohomologyOf_of_eq _ 0
    (cocycles_eq_top _ 0 gKCochain_top_zero differential_zero_eq) rfl
  have h1 := finrank_cohomologyOf_of_bot
    (gKCochain ℂ ℂ 𝕄 ⊤ (1 : Unit →* Module.End ℂ ℂ) (Representation.tprod ρ₀ ρ₀)) 1
    (by rw [cocycles, gKCochain_top_one, bot_inf_eq])
  rw [gKEulerCharacteristic, eulerChar_cohomologyOf, h0, h1, finrank_cochain_zero]
  norm_num

end TraceFormula.GLTwoSanity

