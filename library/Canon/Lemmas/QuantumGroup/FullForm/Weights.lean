/-
Integral weight gradings extend an action of the restricted quantum group to the whole torus.
-/
import Canon.Lemmas.QuantumGroup.FullForm.Evaluation
import Canon.Lemmas.QuantumGroup.FullForm.Specialize
import Canon.QuantumGroup.ReductiveDatum

/-!
# Actions with integral weights extend to Lusztig's quantum group
-/

open scoped TensorProduct

noncomputable section

section Diagonal

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] {𝒜 : ι → Submodule k V}

/-- Two linear maps that agree on the pieces of a grading are equal. -/
theorem LinearMap.ext_of_iSup_eq_top {W : Type*} [AddCommGroup W] [Module k W]
    (h : ⨆ x, 𝒜 x = ⊤) {f g : V →ₗ[k] W} (hfg : ∀ x, ∀ v ∈ 𝒜 x, f v = g v) : f = g := by
  have : (⊤ : Submodule k V) ≤ LinearMap.eqLocus f g := by
    rw [← h]
    exact iSup_le fun x v hv => hfg x v hv
  exact LinearMap.ext fun v => this trivial

/-- The functions on the degrees act on a graded vector space, by their value at the degree. -/
theorem Module.End.exists_diagonal (h1 : iSupIndep 𝒜) (h2 : ⨆ x, 𝒜 x = ⊤) :
    ∃ D : (ι → k) →ₐ[k] Module.End k V, ∀ c x, ∀ v ∈ 𝒜 x, D c v = c x • v := by
  classical
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒜)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top h1 h2)
  have he : ∀ x v (hv : v ∈ 𝒜 x), e.symm v = DirectSum.lof k ι (fun x => 𝒜 x) x ⟨v, hv⟩ :=
    fun x v hv => (LinearEquiv.symm_apply_eq e).2 (DirectSum.coeLinearMap_lof 𝒜 x ⟨v, hv⟩).symm
  have key : ∀ c : ι → k, ∃ T : Module.End k V, ∀ x, ∀ v ∈ 𝒜 x, T v = c x • v := fun c =>
    ⟨DirectSum.toModule k ι V (fun x => c x • (𝒜 x).subtype) ∘ₗ e.symm.toLinearMap,
      fun x v hv => by
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, he x v hv, DirectSum.toModule_lof]
        rfl⟩
  choose D hD using key
  have hmem : ∀ c x v, v ∈ 𝒜 x → D c v ∈ 𝒜 x := fun c x v hv => by
    rw [hD c x v hv]
    exact Submodule.smul_mem _ _ hv
  refine ⟨AlgHom.ofLinearMap ⟨⟨D, fun c c' => ?_⟩, fun a c => ?_⟩ ?_ fun c c' => ?_, hD⟩
  · refine LinearMap.ext_of_iSup_eq_top h2 fun x v hv => ?_
    rw [LinearMap.add_apply, hD _ x v hv, hD _ x v hv, hD _ x v hv, Pi.add_apply, add_smul]
  · refine LinearMap.ext_of_iSup_eq_top h2 fun x v hv => ?_
    rw [RingHom.id_apply, LinearMap.smul_apply, hD _ x v hv, hD _ x v hv, Pi.smul_apply, smul_assoc]
  · refine LinearMap.ext_of_iSup_eq_top h2 fun x v hv => ?_
    exact (hD 1 x v hv).trans (one_smul k v)
  · refine LinearMap.ext_of_iSup_eq_top h2 fun x v hv => ?_
    exact (hD _ x v hv).trans ((smul_smul _ _ v).symm.trans
      ((congrArg _ (hD c' x v hv).symm).trans (hD c x _ (hmem c' x v hv)).symm))

end Diagonal

namespace QuantumGroup.LusztigUq

open KBinomial Uq

/-- Specialisation of `F[X, X⁻¹]` at a unit `ζ` sends the unit `X` to `ζ`. -/
theorem map_fieldSpecialization_laurentUnit (F : Type*) [Field F] (B : Type*) [CommRing B]
    [Algebra F B] (ζ : Bˣ) :
    letI := fieldSpecializationAlgebra F B ζ
    Units.map (algebraMap (laurentSubalgebra F F) B : laurentSubalgebra F F →* B)
      (laurentUnit F F) = ζ :=
  Units.ext (adjoinUnitEval_unit (genericParameter F) RatFunc.transcendental_X ζ)

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (q : ℂˣ)

/-- The value of the Cartan part of the full form at a weight `x` of `G`, at the complex number
`q`. -/
theorem exists_value (x : Λ) :
    letI := fieldSpecializationAlgebra ℚ ℂ q
    ∃ χ : torusForm (genericLaurent ℚ) (genericParameter ℚ) G.latticeDatum →ₐ[genericLaurent ℚ] ℂ,
      (∀ μ, χ (torusForm.K _ _ _ μ) = ((q ^ μ x : ℂˣ) : ℂ)) ∧
      (∀ μ c t, χ (torusForm.binom _ _ _ μ c t) = qBinomialInt q (μ x + c) t) ∧
      ∀ i c t, χ (torusForm.rootBinom _ _ _ i c t) =
        qBinomialInt (q ^ G.cartan.d i) (G.coroot i x + c) t := by
  let := fieldSpecializationAlgebra ℚ ℂ q
  obtain ⟨ε, h1, h2, h3⟩ := torusForm.exists_eval G.latticeDatum (AddMonoidHom.eval x)
    (fun i => G.coroot i x) fun i => by
      rw [ReductiveDatum.latticeDatum_root, AddMonoidHom.eval_apply_apply, AddMonoidHom.smul_apply,
        smul_eq_mul]
  have hu : Units.map (algebraMap (genericLaurent ℚ) ℂ : genericLaurent ℚ →* ℂ)
      (laurentUnit ℚ ℚ) = q := map_fieldSpecialization_laurentUnit ℚ ℂ q
  refine ⟨(Algebra.ofId (genericLaurent ℚ) ℂ).comp ε, fun μ => ?_, fun μ c t => ?_,
    fun i c t => ?_⟩
  · refine (congrArg (algebraMap (genericLaurent ℚ) ℂ) (h1 μ)).trans ?_
    rw [AddMonoidHom.eval_apply_apply, map_val_zpow, hu]
  · refine (congrArg (algebraMap (genericLaurent ℚ) ℂ) (h2 μ c t)).trans ?_
    rw [AddMonoidHom.eval_apply_apply, map_qBinomialInt, hu]
  · refine (congrArg (algebraMap (genericLaurent ℚ) ℂ) (h3 i c t)).trans ?_
    rw [map_qBinomialInt, map_pow, hu]

variable {G q}

/-- **Integral weights extend an action to the whole torus.**  An action of the restricted quantum
group on a space graded by the weights of `G`, on whose pieces the `K_μ` and the binomial elements
of the simple coroots act by their values at the weight and whose degrees the divided powers shift,
extends to Lusztig's quantum group, `[K_μ; 0 choose n]` acting by `[μ x choose n]` in degree `x`. -/
theorem exists_extension {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Module.End ℂ V) {𝒜 : Λ → Submodule ℂ V}
    (h1 : iSupIndep 𝒜) (h2 : ⨆ x, 𝒜 x = ⊤)
    (hK : ∀ (μ : Λ →+ ℤ) x, ∀ v ∈ 𝒜 x,
      ρ (RestrictedUq.K G.latticeDatum ℂ q μ) v = ((q ^ μ x : ℂˣ) : ℂ) • v)
    (hk : ∀ (i : I) (c : ℤ) (t : ℕ) x, ∀ v ∈ 𝒜 x,
      ρ (RestrictedUq.kBinomial G.latticeDatum ℂ q i c t) v =
        qBinomialInt (q ^ G.cartan.d i) (G.coroot i x + c) t • v)
    (hE : ∀ (i : I) (r : ℕ) x, ∀ v ∈ 𝒜 x,
      ρ (RestrictedUq.E G.latticeDatum ℂ q i r) v ∈ 𝒜 (x + r • G.root i))
    (hF : ∀ (i : I) (r : ℕ) x, ∀ v ∈ 𝒜 x,
      ρ (RestrictedUq.F G.latticeDatum ℂ q i r) v ∈ 𝒜 (x - r • G.root i)) :
    ∃ Φ : LusztigUq G.latticeDatum q →ₐ[ℂ] Module.End ℂ V,
      (∀ u, Φ (ofRestricted G.latticeDatum q u) = ρ u) ∧
        ∀ μ n x, ∀ v ∈ 𝒜 x, Φ (binom G.latticeDatum q μ n) v = qBinomialInt q (μ x) n • v := by
  let := fieldSpecializationAlgebra ℚ ℂ q
  let := laurentAlgebra q (Module.End ℂ V)
  have : IsScalarTower (genericLaurent ℚ) ℂ (Module.End ℂ V) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨D, hD⟩ := Module.End.exists_diagonal h1 h2
  choose χ χK χb χr using exists_value G q
  let f₀ : torusForm (genericLaurent ℚ) (genericParameter ℚ) G.latticeDatum →ₐ[genericLaurent ℚ]
      Module.End ℂ V := (D.restrictScalars (genericLaurent ℚ)).comp (AlgHom.pi χ)
  have hf₀ : ∀ t x, ∀ v ∈ 𝒜 x, f₀ t v = χ x t • v := fun t x v hv => hD _ x v hv
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_algHom ρ f₀
    (fun μ => LinearMap.ext_of_iSup_eq_top h2 fun x v hv => by rw [hK μ x v hv, hf₀ _ x v hv, χK])
    (fun i c t => LinearMap.ext_of_iSup_eq_top h2 fun x v hv => by
      rw [hk i c t x v hv, hf₀ _ x v hv, χr])
    (fun i n μ c t => LinearMap.ext_of_iSup_eq_top h2 fun x v hv => by
      rw [Module.End.mul_apply, Module.End.mul_apply, hf₀ _ _ _ (hE i n x v hv), hf₀ _ x v hv,
        map_smul, χb, χb, ReductiveDatum.latticeDatum_pairing, map_add, map_nsmul, nsmul_eq_mul,
        mul_comm (n : ℤ), add_right_comm, add_assoc (μ x)])
    (fun i n μ c t => LinearMap.ext_of_iSup_eq_top h2 fun x v hv => by
      rw [Module.End.mul_apply, Module.End.mul_apply, hf₀ _ _ _ (hF i n x v hv), hf₀ _ x v hv,
        map_smul, χb, χb, ReductiveDatum.latticeDatum_pairing, map_sub, map_nsmul, nsmul_eq_mul,
        mul_comm (n : ℤ), sub_eq_add_neg, add_right_comm, add_assoc (μ x)])
  exact ⟨Φ, hΦ, fun μ n x v hv => by rw [hΦ', hf₀ _ x v hv, χb, add_zero]⟩

end QuantumGroup.LusztigUq

end
