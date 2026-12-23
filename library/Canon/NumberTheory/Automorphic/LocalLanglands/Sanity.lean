import Canon.NumberTheory.Automorphic.LocalLanglands
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Canon.NumberTheory.ClassFieldTheory.WeilGroup.Representation

noncomputable section

open MeasureTheory ValuativeRel Topology IsNonarchimedeanLocalField
open scoped TensorProduct Classical

namespace LocalLanglandsSanity

section Helpers

variable {W V : Type*} [Group W] [AddCommGroup V] [Module ℂ V]

/-- If `ρ(Fr)` acts on `V^I` as a scalar `c`, `inertiaLFactor` is `((1 - q^{-s}c)^{dim V^I})⁻¹`
(the defining determinant, computed). Catches the wrong sign of the exponent (`q^{s}`) and a
missing inverse.
Catalogue: nt-def-local-langlands-l-function. -/
theorem inertiaLFactor_eq_of_smul (ρ : Representation ℂ W V) (I : Subgroup W) (Fr : W) (q : ℕ)
    (s c : ℂ) (hc : ∀ v ∈ Representation.invariants (ρ.comp I.subtype), ρ Fr v = c • v) :
    Representation.inertiaLFactor ρ I Fr q s = ((1 - (q : ℂ) ^ (-s) * c) ^
      Module.finrank ℂ (Representation.invariants (ρ.comp I.subtype)))⁻¹ := by
  have h : ∀ v ∈ Representation.invariants (ρ.comp I.subtype),
      ρ Fr v ∈ Representation.invariants (ρ.comp I.subtype) := fun v hv => by
    rw [hc v hv]; exact Submodule.smul_mem _ c hv
  have e : (1 : Module.End ℂ _) - ((q : ℂ) ^ (-s)) • (ρ Fr).restrict h =
      (1 - (q : ℂ) ^ (-s) * c) • LinearMap.id := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply,
        LinearMap.restrict_apply, hc x.1 x.2, SetLike.mk_smul_mk, AddSubgroupClass.coe_sub,
        LinearMap.id_coe, id_eq, sub_smul, one_smul, mul_smul, SetLike.val_smul]
  rw [Representation.inertiaLFactor, dif_pos h, e, LinearMap.det_smul, LinearMap.det_id, mul_one]

/-- For a trivially acting `ρ` the factor is `((1 - q^{-s})^{dim V})⁻¹`. -/
theorem inertiaLFactor_of_trivial (ρ : Representation ℂ W V) (I : Subgroup W) (Fr : W) (q : ℕ)
    (s : ℂ) (h : ∀ g, ρ g = 1) :
    Representation.inertiaLFactor ρ I Fr q s = ((1 - (q : ℂ) ^ (-s)) ^ Module.finrank ℂ V)⁻¹ := by
  have htop : Representation.invariants (ρ.comp I.subtype) = ⊤ := eq_top_iff.2 fun v _ =>
    (Representation.mem_invariants _ v).2 fun g => by simp only [MonoidHom.coe_comp,
        Subgroup.coe_subtype, Function.comp_apply, h, Module.End.one_apply]
  rw [inertiaLFactor_eq_of_smul ρ I Fr q s 1 (fun v _ => by simp only [h, Module.End.one_apply,
      one_smul]), htop, finrank_top, mul_one]

/-- A one-dimensional `ρ`, trivial on `I`, with `ρ(Fr) = c`. -/
theorem inertiaLFactor_of_scalar (ρ : Representation ℂ W ℂ) (I : Subgroup W) (Fr : W) (q : ℕ)
    (s c : ℂ) (hI : ∀ g ∈ I, ρ g = 1) (hc : ∀ v, ρ Fr v = c * v) :
    Representation.inertiaLFactor ρ I Fr q s = (1 - (q : ℂ) ^ (-s) * c)⁻¹ := by
  have htop : Representation.invariants (ρ.comp I.subtype) = ⊤ := eq_top_iff.2 fun v _ =>
    (Representation.mem_invariants _ v).2 fun g => by simp only [MonoidHom.coe_comp,
        Subgroup.coe_subtype, Function.comp_apply, hI g.1 g.2, Module.End.one_apply]
  rw [inertiaLFactor_eq_of_smul ρ I Fr q s c (fun v _ => by rw [hc, smul_eq_mul]), htop,
    finrank_top, Module.finrank_self, pow_one]

/-- `inertiaLFactor` is unchanged when `ρ` is conjugated by a linear automorphism `e`
(`e` carries `V^I` onto `V'^I`, conjugating the Frobenius action). -/
theorem inertiaLFactor_conj (ρ ρ' : Representation ℂ W V) (e : V ≃ₗ[ℂ] V)
    (he : ∀ g v, ρ' g v = e (ρ g (e.symm v))) (I : Subgroup W) (Fr : W) (q : ℕ) (s : ℂ) :
    Representation.inertiaLFactor ρ' I Fr q s = Representation.inertiaLFactor ρ I Fr q s := by
  have hP : Representation.invariants (ρ'.comp I.subtype) =
      (Representation.invariants (ρ.comp I.subtype)).map (e : V →ₗ[ℂ] V) := by
    ext v
    rw [Submodule.mem_map_equiv, Representation.mem_invariants, Representation.mem_invariants]
    refine forall_congr' fun g => ?_
    simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, he]
    exact e.eq_symm_apply.symm
  have hmem : ∀ v, v ∈ Representation.invariants (ρ'.comp I.subtype) ↔
      e.symm v ∈ Representation.invariants (ρ.comp I.subtype) := fun v => by
    rw [hP, Submodule.mem_map_equiv]
  unfold Representation.inertiaLFactor
  by_cases h : ∀ v ∈ Representation.invariants (ρ.comp I.subtype),
      ρ Fr v ∈ Representation.invariants (ρ.comp I.subtype)
  · have h' : ∀ v ∈ Representation.invariants (ρ'.comp I.subtype),
        ρ' Fr v ∈ Representation.invariants (ρ'.comp I.subtype) := fun v hv => by
      rw [hmem, he, e.symm_apply_apply]; exact h _ ((hmem v).1 hv)
    rw [dif_pos h, dif_pos h']
    congr 1
    let E : Representation.invariants (ρ.comp I.subtype) ≃ₗ[ℂ]
        Representation.invariants (ρ'.comp I.subtype) :=
      (e.submoduleMap _).trans (LinearEquiv.ofEq _ _ hP.symm)
    refine Eq.trans ?_ (LinearMap.det_conj _ E)
    congr 1
    refine LinearMap.ext fun x => Subtype.ext ?_
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply,
        AddSubgroupClass.coe_sub, SetLike.val_smul, LinearMap.coe_restrict_apply, he,
        LinearEquiv.trans_symm, LinearEquiv.ofEq_symm, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, LinearEquiv.trans_apply, map_sub, LinearEquiv.apply_symm_apply,
        map_smul, LinearEquiv.coe_ofEq_apply, LinearEquiv.submoduleMap_apply,
        LinearEquiv.submoduleMap_symm_apply, E]
  · have h' : ¬ ∀ v ∈ Representation.invariants (ρ'.comp I.subtype),
        ρ' Fr v ∈ Representation.invariants (ρ'.comp I.subtype) := fun h' => h fun v hv => by
      have := h' (e v) ((hmem _).2 (by rwa [e.symm_apply_apply]))
      rwa [hmem, he, e.symm_apply_apply, e.symm_apply_apply] at this
    rw [dif_neg h, dif_neg h']

/-- Canon's Artin factor `WeilRepresentation.lFactor` (catalogue nt-def-artin-l-function-2) is
`Representation.inertiaLFactor` of the underlying representation: for normal `I`, `σ(Φ)` preserves
`V^I`, so `inertiaLFactor` takes its `det` branch. Catches an `inertiaLFactor` that is not the
Artin-type factor `det(1 - q^{-s}σ(Φ) | V^I)⁻¹` (e.g. the exponent sign).
Catalogue: nt-def-local-langlands-l-function. -/
theorem weilRepresentation_lFactor_eq_inertiaLFactor [TopologicalSpace W] [FiniteDimensional ℂ V]
    (σ : WeilRepresentation W V) (I : Subgroup W) [I.Normal] (Φ : W)
    (q : ℕ) (s : ℂ) :
    WeilRepresentation.lFactor σ I Φ q s =
      Representation.inertiaLFactor σ.toRepresentation I Φ q s := by
  have h : ∀ v ∈ Representation.invariants (σ.toRepresentation.comp I.subtype),
      σ.toRepresentation Φ v ∈ Representation.invariants (σ.toRepresentation.comp I.subtype) :=
    fun v hv => (Representation.mem_invariants _ _).2 fun i => by
      have hi := (Representation.mem_invariants _ _).1 hv
        ⟨Φ⁻¹ * i * Φ, by simpa only [inv_inv] using ‹I.Normal›.conj_mem _ i.2 Φ⁻¹⟩
      simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype] at hi ⊢
      rw [← Module.End.mul_apply, ← map_mul, show (i : W) * Φ = Φ * (Φ⁻¹ * i * Φ) by group,
        map_mul, Module.End.mul_apply, hi]
  rw [Representation.inertiaLFactor, dif_pos h]
  rfl

/-- The standard representation of `SL₂(ℂ)` on `ℂ²`. -/
def stdSL : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) (Fin 2 → ℂ) where
  toFun g := Matrix.mulVecLin (g : Matrix (Fin 2) (Fin 2) ℂ)
  map_one' := by simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.mulVecLin_one]; rfl
  map_mul' g h := LinearMap.ext fun v => by simp only [Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mulVecLin_mul, LinearMap.coe_comp, Function.comp_apply, Matrix.mulVecBilin_apply,
      Matrix.mulVec_mulVec, Module.End.mul_apply]

/-- The group `U = ⟨(1 x; 0 1)⟩ ≤ SL₂(ℂ)` fixes every `v` with `v 1 = 0`. -/
theorem unipotent_mulVec_eq {u : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hu : u ∈ Subgroup.closure {g : Matrix.SpecialLinearGroup (Fin 2) ℂ |
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0})
    {v : Fin 2 → ℂ} (hv : v 1 = 0) : Matrix.mulVec (u : Matrix (Fin 2) (Fin 2) ℂ) v = v := by
  induction hu using Subgroup.closure_induction with
  | mem x hx =>
    ext i; fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.zero_eta, Fin.isValue,
        Fin.sum_univ_two, hx.1, one_mul, hv, mul_zero, add_zero, Fin.mk_one, hx.2, zero_mul]
  | one => simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  | mul x y _ _ hx hy => rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hy, hx]
  | inv x _ hx =>
    conv_lhs => rw [← hx]
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

/-- `ℂ^×` acting on `ℂ` by multiplication. -/
def scalarRep : Representation ℂ ℂˣ ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ : ℂ →ₐ[ℂ] Module.End ℂ ℂ).toRingHom.toMonoidHom.comp (Units.coeHom ℂ)

theorem scalarRep_apply (z : ℂˣ) (v : ℂ) : scalarRep z v = z * v := rfl

end Helpers

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ks : Type*) [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]

/-- The local L-function of the trivial representation is the zeta factor `(1 - q^{-s})⁻¹` of `K`.
Catches the wrong sign of the exponent (`q^{s}`) and `q` taken as the residue characteristic.
Catalogue: nt-def-local-langlands-l-function. -/
theorem localLFunction_trivial {L : Type*} [Group L] (φ : WeilDeligneGroup K Ks →* L) (s : ℂ) :
    localLFunction K Ks (Representation.trivial ℂ L ℂ) φ s =
      (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s))⁻¹ := by
  rw [localLFunction,
      inertiaLFactor_of_trivial _ _ _ _ _ (fun g => by ext; simp only [MonoidHom.coe_comp,
          Function.comp_apply, Representation.isTrivial_def, LinearMap.id_coe, id_eq,
          Module.End.one_apply]),
    Module.finrank_self, pow_one]

/-- Steinberg: for `φ = pr₂ : W_K × SL₂(ℂ) → SL₂(ℂ)` and the standard representation,
`L(s, φ) = (1 - q^{-1/2} q^{-s})⁻¹` (`= L(s + 1/2, 1)`). Catches invariants of `I_K` only
(`ker N` ignored: `V^I` is 2-dimensional) and the flipped `diag(q^{1/2}, q^{-1/2})` in `Fr`.
Catalogue: nt-def-local-langlands-l-function. -/
theorem localLFunction_steinberg (s : ℂ) :
    localLFunction K Ks stdSL (MonoidHom.snd _ _) s =
      (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s) * ((Real.sqrt (Nat.card 𝓀[K]) : ℝ) : ℂ)⁻¹)⁻¹ := by
  have hinv : ∀ v : Fin 2 → ℂ, v ∈ Representation.invariants
      ((stdSL.comp (MonoidHom.snd _ _)).comp (weilDeligneInertia K Ks).subtype) ↔ v 1 = 0 := by
    intro v
    rw [Representation.mem_invariants]
    constructor
    · intro h
      have hu : ((1 : WeilGroup K Ks), (⟨!![1, 1; 0, 1], by simp only [Matrix.det_fin_two_of,
          mul_one, mul_zero, sub_zero]⟩ :
          Matrix.SpecialLinearGroup (Fin 2) ℂ)) ∈ weilDeligneInertia K Ks :=
        Subgroup.mem_prod.2 ⟨one_mem _, Subgroup.subset_closure
          ⟨by simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Matrix.cons_val_fin_one],
            by simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
                Matrix.cons_val_fin_one, Matrix.cons_val_one]⟩⟩
      have := congrFun (h ⟨_, hu⟩) 0
      change (Matrix.mulVec (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) v) 0 = v 0 at this
      simpa only [Fin.isValue, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_two, one_mul,
          Matrix.cons_val_one, add_eq_left] using this
    · rintro hv ⟨⟨w, u⟩, hg⟩
      exact unipotent_mulVec_eq (Subgroup.mem_prod.1 hg).2 hv
  have hP : Representation.invariants ((stdSL.comp (MonoidHom.snd _ _)).comp
      (weilDeligneInertia K Ks).subtype) = ℂ ∙ (Pi.single 0 1 : Fin 2 → ℂ) := by
    ext v
    rw [hinv, Submodule.mem_span_singleton]
    constructor
    · intro h; exact ⟨v 0, by ext i; fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta,
        Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Fin.mk_one, ne_eq, one_ne_zero,
        not_false_eq_true, Pi.single_eq_of_ne, mul_zero, h]⟩
    · rintro ⟨a, rfl⟩; simp only [Fin.isValue, Pi.smul_apply, ne_eq, one_ne_zero,
        not_false_eq_true, Pi.single_eq_of_ne, smul_eq_mul, mul_zero]
  rw [localLFunction,
    inertiaLFactor_eq_of_smul _ _ _ _ _ ((Real.sqrt (Nat.card 𝓀[K]) : ℝ) : ℂ)⁻¹ ?_, hP,
    finrank_span_singleton (by simp only [Fin.isValue, ne_eq, Pi.single_eq_zero_iff, one_ne_zero,
        not_false_eq_true]), pow_one]
  intro v hv
  have h1 := (hinv v).1 hv
  ext i
  fin_cases i <;>
    simp only [stdSL, weilDeligneFrobenius, Subtype.forall, MonoidHom.coe_comp, MonoidHom.coe_mk,
        OneHom.coe_mk, MonoidHom.coe_snd, Function.comp_apply, Fin.zero_eta, Fin.isValue,
        Matrix.mulVecBilin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_two, Matrix.cons_val_one, h1,
        mul_zero, add_zero, Pi.smul_apply, smul_eq_mul, Fin.mk_one, zero_mul]

/-- An unramified character `χ` of `W'_K` (trivial on `I_K × U` and on `SL₂(ℂ)`) sending every
arithmetic Frobenius to `a` has `L(s, χ) = (1 - a q^{-s})⁻¹`. Catches a geometric Frobenius
(`a⁻¹` in place of `a`).
Catalogue: nt-def-local-langlands-l-function. -/
theorem localLFunction_unramifiedCharacter (χ : WeilDeligneGroup K Ks →* ℂˣ) (a : ℂˣ)
    (hI : ∀ g ∈ weilDeligneInertia K Ks, χ g = 1)
    (hSL : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℂ, χ (1, g) = 1)
    (hex : ∃ w : weilGroup K Ks, ∀ x : IntermediateField.maxUnramified 𝒪[K] K Ks,
      (w : Ks ≃ₐ[K] Ks) x = (frobeniusMaxUnramified K Ks x : Ks))
    (hχ : ∀ w : weilGroup K Ks, (∀ x : IntermediateField.maxUnramified 𝒪[K] K Ks,
      (w : Ks ≃ₐ[K] Ks) x = (frobeniusMaxUnramified K Ks x : Ks)) → χ (w, 1) = a) (s : ℂ) :
    localLFunction K Ks scalarRep χ s = (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s) * a)⁻¹ := by
  have hFr : χ (weilDeligneFrobenius K Ks) = a := by
    have e : ∀ p : WeilDeligneGroup K Ks, χ p = χ (p.1, 1) * χ (1, p.2) := fun p => by
      rw [← map_mul]; congr 1; ext <;> simp only [Prod.mk_mul_mk, mul_one, one_mul, Prod.mk.eta]
    have hw : (weilDeligneFrobenius K Ks).1 = (hex.choose : WeilGroup K Ks) := dif_pos hex
    rw [e, hw, hSL, mul_one]
    exact hχ _ hex.choose_spec
  exact inertiaLFactor_of_scalar _ _ _ _ _ _ (fun g hg => by simp only [MonoidHom.coe_comp,
      Function.comp_apply, hI g hg, map_one])
    (fun v => by simp only [MonoidHom.coe_comp, Function.comp_apply, hFr, scalarRep_apply])

/-- A character `χ` of `W'_K` nontrivial at `(i, 1)`, `i ∈ W_K` fixing `K^un` pointwise (an element
of inertia, stated through `maxUnramified`), has `L(s, χ) = 1`. Catches an inertia group missing
its `I_K` factor (`⊥ × U`: `V^I = ℂ` and the factor would be `(1 - χ(Fr) q^{-s})⁻¹`).
Catalogue: nt-def-local-langlands-l-function. -/
theorem localLFunction_ramified (χ : WeilDeligneGroup K Ks →* ℂˣ) (i : weilGroup K Ks)
    (hi : ∀ x : IntermediateField.maxUnramified 𝒪[K] K Ks, (i : Ks ≃ₐ[K] Ks) x = x)
    (hχ : χ (i, 1) ≠ 1) (s : ℂ) : localLFunction K Ks scalarRep χ s = 1 := by
  have hmem : ((i : WeilGroup K Ks), (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ)) ∈
      weilDeligneInertia K Ks := by
    refine Subgroup.mem_prod.2 ⟨?_, one_mem _⟩
    rw [Subgroup.mem_comap, Subgroup.coe_subtype, IntermediateField.mem_fixingSubgroup_iff]
    exact fun x hx => hi ⟨x, hx⟩
  have hzero : ∀ v ∈ Representation.invariants
      ((scalarRep.comp χ).comp (weilDeligneInertia K Ks).subtype), v = 0 := fun v hv => by
    have h := (Representation.mem_invariants _ v).1 hv ⟨_, hmem⟩
    change ((χ (i, 1) : ℂˣ) : ℂ) * v = v at h
    have h2 : (((χ (i, 1) : ℂˣ) : ℂ) - 1) * v = 0 := by rw [sub_mul, one_mul, h, sub_self]
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (by rwa [Ne, Units.val_eq_one]))
  rw [localLFunction, inertiaLFactor_eq_of_smul _ _ _ _ _ 0 fun v hv => by
      rw [hzero v hv, map_zero, smul_zero],
    (Submodule.finrank_eq_zero).2 ((Submodule.eq_bot_iff _).2 hzero), pow_zero, inv_one]

/-- Tate's `L(s, χ)` of a ramified quasi-character (nontrivial on `𝒪_K^×`) is `1`. Catches a
missing inertia (no `𝒪_K^×`-invariants taken: the factor would be `(1 - χ(ϖ)q^{-s})⁻¹`).
Catalogue: nt-def-local-epsilon-factor. -/
theorem quasiCharacterLFactor_of_ramified (χ : Kˣ →* ℂˣ) (u : Kˣ)
    (hu : normalizedAbsValue K u = 1) (hχ : χ u ≠ 1) (s : ℂ) : quasiCharacterLFactor K χ s = 1 := by
  rw [quasiCharacterLFactor, inertiaLFactor_eq_of_smul _ _ _ _ _ 0 ?_]
  · rw [(Submodule.finrank_eq_zero).2 ?_, pow_zero, inv_one]
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    have h := (Representation.mem_invariants _ v).1 hv ⟨u, by simpa only [MonoidHom.mem_ker,
        MonoidHom.coe_comp, MonoidHom.coe_mk, ZeroHom.toFun_eq_coe,
        MonoidWithZeroHom.toZeroHom_coe, Valuation.toMonoidWithZeroHom_coe_eq_coe, OneHom.coe_mk,
        Function.comp_apply, Units.coeHom_apply] using hu⟩
    simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype] at h
    change ((χ u : ℂˣ) : ℂ) * v = v at h
    have h2 : (((χ u : ℂˣ) : ℂ) - 1) * v = 0 := by rw [sub_mul, one_mul, h, sub_self]
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (by rwa [Ne, Units.val_eq_one]))
  · intro v hv
    have h := (Representation.mem_invariants _ v).1 hv ⟨u, by simpa only [MonoidHom.mem_ker,
        MonoidHom.coe_comp, MonoidHom.coe_mk, ZeroHom.toFun_eq_coe,
        MonoidWithZeroHom.toZeroHom_coe, Valuation.toMonoidWithZeroHom_coe_eq_coe, OneHom.coe_mk,
        Function.comp_apply, Units.coeHom_apply] using hu⟩
    simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype] at h
    change ((χ u : ℂˣ) : ℂ) * v = v at h
    have h2 : (((χ u : ℂˣ) : ℂ) - 1) * v = 0 := by rw [sub_mul, one_mul, h, sub_self]
    have hv0 := (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (by rwa [Ne, Units.val_eq_one]))
    rw [hv0, map_zero, smul_zero]

/-- Tate's `L(s, χ)` of an unramified quasi-character is `(1 - χ(ϖ) q^{-s})⁻¹`, `ϖ` a uniformiser.
Catches the wrong sign of the exponent and a Frobenius that is not a uniformiser.
Catalogue: nt-def-local-epsilon-factor. -/
theorem quasiCharacterLFactor_of_unramified (χ : Kˣ →* ℂˣ)
    (hχ : ∀ u : Kˣ, normalizedAbsValue K u = 1 → χ u = 1) (ϖ : Kˣ)
    (hϖ : normalizedAbsValue K ϖ = (Nat.card 𝓀[K] : NNReal)⁻¹) (s : ℂ) :
    quasiCharacterLFactor K χ s = (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s) * χ ϖ)⁻¹ := by
  have hex : ∃ ϖ : Kˣ, normalizedAbsValue K ϖ = (Nat.card 𝓀[K] : NNReal)⁻¹ := ⟨ϖ, hϖ⟩
  have hq : (Nat.card 𝓀[K] : NNReal)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.card_pos.ne')
  have hc : χ hex.choose = χ ϖ := by
    have h1 : normalizedAbsValue K ((hex.choose * ϖ⁻¹ : Kˣ) : K) = 1 := by
      rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hex.choose_spec, hϖ,
        mul_inv_cancel₀ hq]
    have := hχ _ h1
    rwa [map_mul, map_inv, mul_inv_eq_one] at this
  rw [quasiCharacterLFactor, dif_pos hex]
  refine inertiaLFactor_of_scalar _ _ _ _ _ _ (fun g hg => ?_) (fun v => ?_)
  · have : normalizedAbsValue K g = 1 := by simpa only [MonoidHom.mem_ker, MonoidHom.coe_comp,
      MonoidHom.coe_mk, ZeroHom.toFun_eq_coe, MonoidWithZeroHom.toZeroHom_coe,
      Valuation.toMonoidWithZeroHom_coe_eq_coe, OneHom.coe_mk, Function.comp_apply,
      Units.coeHom_apply] using hg
    ext; simp only [AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe,
        AlgHom.toRingHom_toMonoidHom, MonoidHom.coe_comp, MonoidHom.coe_coe, Function.comp_apply,
        hχ g this, map_one, Module.End.one_apply]
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_toMonoidHom,
      MonoidHom.coe_comp, MonoidHom.coe_coe, Function.comp_apply, hc, Units.coeHom_apply,
      Algebra.lsmul_coe, smul_eq_mul]

section Epsilon

variable [MeasurableSpace K]

/-- Tate's integrand `f(x)χ(x)|x|^{s-1}`, written out. -/
def srcIntegrand (χ : Kˣ →* ℂˣ) (s : ℂ) (f : K → ℂ) (x : K) : ℂ :=
  if h : x = 0 then 0 else f x * χ (Units.mk0 x h) * ((normalizedAbsValue K x : ℝ) : ℂ) ^ (s - 1)

/-- The source's Fourier transform `f̂(y) = ∫ f(x)ψ(xy)dx`. -/
def srcFourier (μ : Measure K) (ψ : AddChar K Circle) (f : K → ℂ) (y : K) : ℂ :=
  ∫ x, (ψ (x * y) : ℂ) * f x ∂μ

/-- If some entire function satisfies the local functional equation, `ε(·, χ, ψ, dx)` does
(the definition's own `choose_spec`). -/
theorem localEpsilonFactor_isLocalEpsilonFactor (μ : Measure K) (ψ : AddChar K Circle)
    (χ : Kˣ →* ℂˣ) (h : ∃ E, IsLocalEpsilonFactor K μ ψ χ E) :
    IsLocalEpsilonFactor K μ ψ χ (localEpsilonFactor K μ ψ χ) := by
  have e : localEpsilonFactor K μ ψ χ = h.choose := funext fun s => by
    rw [localEpsilonFactor, dif_pos h]
  rw [e]; exact h.choose_spec

/-- Uniqueness: an entire `E` satisfying Tate's functional equation, with `f̂(y) = ∫ f(x)ψ(xy)dx`,
`d^×x = |x|⁻¹dx`, and nonvanishing `Z(f, χ|·|^s)/L(s, χ)` near some `s₀`, is `ε(·, χ, ψ, dx)`.
The source's formulas are written out, so this catches Mathlib's `ψ(-xy)` Fourier
sign, `dx` in place of `d^×x` (`|x|^s`), and `ε` evaluated at the wrong point.
Catalogue: nt-def-local-epsilon-factor. -/
theorem localEpsilonFactor_eq_of_functionalEquation (μ : Measure K) (ψ : AddChar K Circle)
    (χ : Kˣ →* ℂˣ) (E : ℂ → ℂ) (hE : Differentiable ℂ E)
    (hFE : ∀ (s : ℂ), ∀ f ∈ compactlySupportedLocallyConstant K ℂ,
      Integrable (srcIntegrand K χ s f) μ →
      Integrable (srcIntegrand K χ⁻¹ (1 - s) (srcFourier K μ ψ f)) μ →
      (∫ x, srcIntegrand K χ⁻¹ (1 - s) (srcFourier K μ ψ f) x ∂μ) /
          quasiCharacterLFactor K χ⁻¹ (1 - s) =
        E s * ((∫ x, srcIntegrand K χ s f x ∂μ) / quasiCharacterLFactor K χ s))
    (s₀ : ℂ) (hU : ∀ᶠ s in 𝓝 s₀, ∃ f ∈ compactlySupportedLocallyConstant K ℂ,
      Integrable (srcIntegrand K χ s f) μ ∧
      Integrable (srcIntegrand K χ⁻¹ (1 - s) (srcFourier K μ ψ f)) μ ∧
      (∫ x, srcIntegrand K χ s f x ∂μ) / quasiCharacterLFactor K χ s ≠ 0) :
    localEpsilonFactor K μ ψ χ = E := by
  have hF : ∀ f : K → ℂ, (fun y => Fourier.fourierIntegral ψ μ f (-y)) = srcFourier K μ ψ f :=
    fun f => funext fun y => by
      simp only [Fourier.fourierIntegral_def, mul_neg, neg_neg, Circle.smul_def, smul_eq_mul,
          srcFourier]
  have hE' : IsLocalEpsilonFactor K μ ψ χ E := ⟨hE, fun s f hf h1 h2 => by
    rw [hF f] at h2 ⊢; exact hFE s f hf h1 h2⟩
  have h : ∃ E, IsLocalEpsilonFactor K μ ψ χ E := ⟨E, hE'⟩
  obtain ⟨hD', hFE'⟩ := h.choose_spec
  have hev : h.choose =ᶠ[𝓝 s₀] E := hU.mono fun s ⟨f, hf, h1, h2, hX⟩ => by
    have e1 := hFE' s f hf h1 (by rw [hF f]; exact h2)
    have e2 := hE'.2 s f hf h1 (by rw [hF f]; exact h2)
    exact mul_right_cancel₀ hX (e1.symm.trans e2)
  have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z _ => hD'.analyticAt z)
    (fun z _ => hE.analyticAt z) isPreconnected_univ (Set.mem_univ s₀) hev
  funext s
  rw [localEpsilonFactor, dif_pos h]
  exact hEq (Set.mem_univ s)

omit [MeasurableSpace K] in
/-- `tateIntegrand` is linear in the test function. -/
theorem tateIntegrand_const_mul (χ : Kˣ →* ℂˣ) (s a : ℂ) (f : K → ℂ) :
    tateIntegrand K χ s (fun y => a * f y) = fun x => a * tateIntegrand K χ s f x := by
  funext x
  unfold tateIntegrand
  split_ifs
  · rw [mul_zero]
  · rw [mul_assoc, mul_assoc, mul_assoc]

omit [MeasurableSpace K] in
/-- Degenerate value: Tate's integrand vanishes at `x = 0` (`0 ∉ K^×`). Catches an integrand that
takes `f(0)` (or any nonzero value) there.
Catalogue: nt-def-local-epsilon-factor. -/
theorem tateIntegrand_zero (χ : Kˣ →* ℂˣ) (s : ℂ) (f : K → ℂ) : tateIntegrand K χ s f 0 = 0 := by
  rw [tateIntegrand, dif_pos rfl]

omit [MeasurableSpace K] in
/-- Evaluation for unramified `χ`: at `x = ϖ^n u` (`ϖ` a uniformiser, `u` a unit) Tate's integrand
is `f(x) (χ(ϖ) q^{1-s})^n`, since `|x| = q^{-n}`. Catches `|x|^s` for `|x|^{s-1}` (`dx` taken for
`d^×x`), `χ⁻¹` for `χ` and `q^{s-1}` for `q^{1-s}`.
Catalogue: nt-def-local-epsilon-factor. -/
theorem tateIntegrand_uniformiser_pow_mul (χ : Kˣ →* ℂˣ)
    (hχ : ∀ u : Kˣ, normalizedAbsValue K u = 1 → χ u = 1) (ϖ : Kˣ)
    (hϖ : normalizedAbsValue K ϖ = (Nat.card 𝓀[K] : NNReal)⁻¹) (n : ℕ) (u : Kˣ)
    (hu : normalizedAbsValue K u = 1) (s : ℂ) (f : K → ℂ) :
    tateIntegrand K χ s f ((ϖ ^ n * u : Kˣ) : K) =
      f ((ϖ ^ n * u : Kˣ) : K) * ((χ ϖ : ℂ) * (Nat.card 𝓀[K] : ℂ) ^ (1 - s)) ^ n := by
  have hq : (0 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast Nat.card_pos
  have habs : ((normalizedAbsValue K ((ϖ ^ n * u : Kˣ) : K) : ℝ) : ℂ) =
      (((Nat.card 𝓀[K] : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hϖ, hu, mul_one]
    push_cast; rfl
  rw [tateIntegrand, dif_neg (Units.ne_zero _), Units.mk0_val, map_mul, map_pow, hχ u hu,
    mul_one, habs, Units.val_pow_eq_pow_val, mul_pow, ← mul_assoc]
  congr 1
  have hx : ((((Nat.card 𝓀[K] : ℝ)⁻¹ ^ n : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (pow_pos (inv_pos.2 hq) n).ne'
  have hq' : ((Nat.card 𝓀[K] : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Complex.cpow_def_of_ne_zero hx, Complex.cpow_def_of_ne_zero hq', ← Complex.exp_nat_mul,
    ← Complex.ofReal_log (pow_pos (inv_pos.2 hq) n).le, Real.log_pow, Real.log_inv,
    show ((Nat.card 𝓀[K] : ℕ) : ℂ) = ((Nat.card 𝓀[K] : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log hq.le]
  congr 1
  push_cast; ring

/-- Characterisation 2, first half, in predicate form: a solution for `dx` scaled by `c` is a
solution for `c·dx` (`ε(s, χ, ψ, c·dx) = c·ε(s, χ, ψ, dx)`). Catches a Fourier transform or a zeta
integral taken against a measure other than `dx` (the scaling would be `1` or `c²`).
Catalogue: nt-def-local-epsilon-factor. -/
theorem isLocalEpsilonFactor_smul_measure (μ : Measure K) (ψ : AddChar K Circle)
    (χ : Kˣ →* ℂˣ) (E : ℂ → ℂ) (c : ENNReal) (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (hE : IsLocalEpsilonFactor K μ ψ χ E) :
    IsLocalEpsilonFactor K (c • μ) ψ χ fun s => (c.toReal : ℂ) * E s := by
  have hc' : (c.toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (ENNReal.toReal_pos hc0 hc).ne'
  have hF : ∀ f : K → ℂ, (fun y => Fourier.fourierIntegral ψ (c • μ) f (-y)) =
      fun y => (c.toReal : ℂ) * Fourier.fourierIntegral ψ μ f (-y) := fun f => funext fun y => by
    rw [Fourier.fourierIntegral_def, Fourier.fourierIntegral_def, integral_smul_measure,
      Complex.real_smul]
  refine ⟨(differentiable_const _).mul hE.1, fun s f hf h1 h2 => ?_⟩
  rw [hF f, tateIntegrand_const_mul] at h2 ⊢
  rw [integrable_smul_measure hc0 hc] at h1 h2
  rw [integrable_const_mul_iff (isUnit_iff_ne_zero.2 hc') _] at h2
  have h := hE.2 s f hf h1 h2
  rw [integral_smul_measure, integral_smul_measure, integral_const_mul, Complex.real_smul,
    Complex.real_smul]
  calc _ = (c.toReal : ℂ) * (c.toReal : ℂ) *
        ((∫ x, tateIntegrand K χ⁻¹ (1 - s) (fun y => Fourier.fourierIntegral ψ μ f (-y)) x ∂μ) /
          quasiCharacterLFactor K χ⁻¹ (1 - s)) := by ring
    _ = _ := by rw [h]; ring

/-- Uniqueness in predicate form. An `IsLocalEpsilonFactor` solution `E`, with nonvanishing
`Z(f, χ|·|^s)/L(s, χ)` near some `s₀`, is `ε(·, χ, ψ, dx)` (identity theorem). -/
theorem localEpsilonFactor_eq_of_isLocalEpsilonFactor (μ : Measure K) (ψ : AddChar K Circle)
    (χ : Kˣ →* ℂˣ) (E : ℂ → ℂ) (hE : IsLocalEpsilonFactor K μ ψ χ E) (s₀ : ℂ)
    (hU : ∀ᶠ s in 𝓝 s₀, ∃ f ∈ compactlySupportedLocallyConstant K ℂ,
      Integrable (tateIntegrand K χ s f) μ ∧
      Integrable (tateIntegrand K χ⁻¹ (1 - s) fun y => Fourier.fourierIntegral ψ μ f (-y)) μ ∧
      (∫ x, tateIntegrand K χ s f x ∂μ) / quasiCharacterLFactor K χ s ≠ 0) :
    localEpsilonFactor K μ ψ χ = E := by
  have h : ∃ E, IsLocalEpsilonFactor K μ ψ χ E := ⟨E, hE⟩
  obtain ⟨hD', hFE'⟩ := h.choose_spec
  have hev : h.choose =ᶠ[𝓝 s₀] E := hU.mono fun s ⟨f, hf, h1, h2, hX⟩ =>
    mul_right_cancel₀ hX ((hFE' s f hf h1 h2).symm.trans (hE.2 s f hf h1 h2))
  have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z _ => hD'.analyticAt z)
    (fun z _ => hE.1.analyticAt z) isPreconnected_univ (Set.mem_univ s₀) hev
  funext s
  rw [localEpsilonFactor, dif_pos h]
  exact hEq (Set.mem_univ s)

/-- Characterisation 2, first half, in value form: `ε(s, χ, ψ, c·dx) = c·ε(s, χ, ψ, dx)` for
`0 < c < ∞`, when the equation for `dx` has a solution and the uniqueness hypothesis `hU` holds.
Catches an `ε` that ignores the measure (e.g. the solution for a fixed normalisation) or divides by
the scaling.
Catalogue: nt-def-local-epsilon-factor. -/
theorem localEpsilonFactor_smul_measure (μ : Measure K) (ψ : AddChar K Circle)
    (χ : Kˣ →* ℂˣ) (E : ℂ → ℂ) (hE : IsLocalEpsilonFactor K μ ψ χ E) (c : ENNReal) (hc0 : c ≠ 0)
    (hc : c ≠ ⊤) (s₀ : ℂ)
    (hU : ∀ᶠ s in 𝓝 s₀, ∃ f ∈ compactlySupportedLocallyConstant K ℂ,
      Integrable (tateIntegrand K χ s f) μ ∧
      Integrable (tateIntegrand K χ⁻¹ (1 - s) fun y => Fourier.fourierIntegral ψ μ f (-y)) μ ∧
      (∫ x, tateIntegrand K χ s f x ∂μ) / quasiCharacterLFactor K χ s ≠ 0) (s : ℂ) :
    localEpsilonFactor K (c • μ) ψ χ s = (c.toReal : ℂ) * localEpsilonFactor K μ ψ χ s := by
  have hc' : (c.toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (ENNReal.toReal_pos hc0 hc).ne'
  have hF : ∀ f : K → ℂ, (fun y => Fourier.fourierIntegral ψ (c • μ) f (-y)) =
      fun y => (c.toReal : ℂ) * Fourier.fourierIntegral ψ μ f (-y) := fun f => funext fun y => by
    rw [Fourier.fourierIntegral_def, Fourier.fourierIntegral_def, integral_smul_measure,
      Complex.real_smul]
  have h2 := localEpsilonFactor_eq_of_isLocalEpsilonFactor K (c • μ) ψ χ _
    (isLocalEpsilonFactor_smul_measure K μ ψ χ E c hc0 hc hE) s₀
    (hU.mono fun s ⟨f, hf, i1, i2, hX⟩ => ⟨f, hf, (integrable_smul_measure hc0 hc).2 i1, by
      rw [hF f, tateIntegrand_const_mul]; exact (integrable_smul_measure hc0 hc).2 (i2.const_mul _),
      by rw [integral_smul_measure, Complex.real_smul, mul_div_assoc]; exact mul_ne_zero hc' hX⟩)
  rw [h2, localEpsilonFactor_eq_of_isLocalEpsilonFactor K μ ψ χ E hE s₀ hU]

/-- Degenerate case `dx = 0`: both zeta integrals vanish, so every entire function solves the
functional equation, and only entire ones do. Catches a predicate that drops entireness or
divides by a zeta integral (which would exclude every `E` here).
Catalogue: nt-def-local-epsilon-factor. -/
theorem isLocalEpsilonFactor_zero_measure_iff (ψ : AddChar K Circle) (χ : Kˣ →* ℂˣ)
    (E : ℂ → ℂ) : IsLocalEpsilonFactor K 0 ψ χ E ↔ Differentiable ℂ E :=
  ⟨fun h => h.1, fun hE => ⟨hE, fun s f _ _ _ => by
    rw [integral_zero_measure, integral_zero_measure, zero_div, zero_div, mul_zero]⟩⟩

end Epsilon

section RankinSelberg

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {πD : WeilDeligneGroup K Ks →* Γ} {m n : ℕ}

/-- The tensor product representation acts by `(g, h)(v ⊗ w) = gv ⊗ hw`. Catches a factor acting
trivially or by the transpose/inverse.
Catalogue: nt-def-rankin-selberg-l-function-2. -/
theorem tensorProductRep_tmul (g : GL (Fin m) ℂ) (h : GL (Fin n) ℂ) (v : Fin m → ℂ)
    (w : Fin n → ℂ) : Matrix.GeneralLinearGroup.tensorProductRep m n (g, h) (v ⊗ₜ w) =
      Matrix.mulVec (g : Matrix (Fin m) (Fin m) ℂ) v ⊗ₜ
        Matrix.mulVec (h : Matrix (Fin n) (Fin n) ℂ) w :=
  rfl

end RankinSelberg

end LocalLanglandsSanity
