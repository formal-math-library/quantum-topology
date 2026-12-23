import Canon.NumberTheory.PAdicHodge.Breuil.Classification
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.RingTheory.WittVector.Compare

noncomputable section

open CategoryTheory TensorProduct

namespace NT.Witnesses.NumberTheory.PAdicHodge.Breuil.Classification

variable (p : ℕ) [Fact p.Prime]

local notation "𝔖" => BreuilKisinRing p (ZMod p)

/-- The ideal `p𝔖` of `𝔖 = W(𝔽_p)[[u]]`. -/
abbrev pIdeal : Ideal 𝔖 := Ideal.span {(p : 𝔖)}

/-- `p ≠ 0` in `𝔖 = W(𝔽_p)[[u]]`. -/
theorem natCast_ne_zero : (p : 𝔖) ≠ 0 := by
  intro h
  have h2 := congrArg (PowerSeries.constantCoeff (R := WittVector p (ZMod p))) h
  rw [map_natCast, map_zero] at h2
  have h3 := congrArg (WittVector.equiv (p := p)) h2
  rw [map_natCast, map_zero] at h3
  exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero h3

/-- `p𝔖` is stable under `φ_𝔖` (`φ_𝔖(p) = p`). -/
theorem pIdeal_le_comap : pIdeal p ≤ (pIdeal p).comap (BreuilKisinRing.frobenius p (ZMod p)) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
  exact Ideal.subset_span rfl

/-- The Frobenius of `𝔖/p𝔖`, induced by `φ_𝔖`. -/
def phiQuot : (𝔖 ⧸ pIdeal p) →ₛₗ[BreuilKisinRing.frobenius p (ZMod p)] (𝔖 ⧸ pIdeal p) :=
  Submodule.mapQ (pIdeal p) (pIdeal p) (BreuilKisinRing.frobenius p (ZMod p)).toSemilinearMap
    (pIdeal_le_comap p)

theorem phiQuot_mk (s : 𝔖) :
    phiQuot p (Submodule.Quotient.mk s) =
      Submodule.Quotient.mk (BreuilKisinRing.frobenius p (ZMod p) s) := rfl

theorem phiQuot_one : phiQuot p (Submodule.Quotient.mk 1) = Submodule.Quotient.mk 1 := by
  rw [phiQuot_mk, map_one]

/-- `𝔖/p𝔖` has projective dimension `≤ 1` over `𝔖`. -/
theorem hasProjectiveDimensionLE :
    HasProjectiveDimensionLE (ModuleCat.of 𝔖 (𝔖 ⧸ pIdeal p)) 1 := by
  let S : ShortComplex (ModuleCat 𝔖) :=
    ShortComplex.moduleCatMk (LinearMap.mulLeft 𝔖 (p : 𝔖)) (pIdeal p).mkQ
      (by
        ext
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.mkQ_apply,
          LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  have hS : S.ShortExact :=
    { exact := by
        rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
        exact ⟨t, ht.symm⟩
      mono_f := (ModuleCat.mono_iff_injective _).2 fun a b h =>
        mul_left_cancel₀ (M₀ := 𝔖) (b := a) (c := b) (natCast_ne_zero p) h
      epi_g := (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _) }
  have : Projective S.X₁ :=
    (IsProjective.iff_projective (R := 𝔖) (P := 𝔖)).1 inferInstance
  have : Projective S.X₂ :=
    (IsProjective.iff_projective (R := 𝔖) (P := 𝔖)).1 inferInstance
  exact hS.hasProjectiveDimensionLT_X₃ 1 inferInstance inferInstance

/-- `1 ⊗ φ : 𝔖 ⊗_{φ,𝔖} 𝔖/p𝔖 → 𝔖/p𝔖` is injective. -/
theorem injective_linearization :
    Function.Injective (BreuilKisinRing.linearization (phiQuot p)).hom := by
  let T := (ModuleCat.extendScalars (BreuilKisinRing.frobenius p (ZMod p))).obj
    (ModuleCat.of 𝔖 (𝔖 ⧸ pIdeal p))
  let one : 𝔖 ⧸ pIdeal p := Submodule.Quotient.mk 1
  let R' := (ModuleCat.restrictScalars (BreuilKisinRing.frobenius p (ZMod p))).obj
    (ModuleCat.of 𝔖 𝔖)
  let tm : 𝔖 → T := fun s => TensorProduct.tmul 𝔖 (M := R') (N := 𝔖 ⧸ pIdeal p) s one
  have hval : ∀ s : 𝔖, (BreuilKisinRing.linearization (phiQuot p)).hom (tm s) =
      Submodule.Quotient.mk s := fun s => by
    refine (rfl : _ = s • phiQuot p one).trans ?_
    rw [phiQuot_one, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  have hform : ∀ x : T, ∃ s : 𝔖, x = tm s := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, (TensorProduct.zero_tmul _ _).symm⟩
    | tmul s m =>
      obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      refine ⟨BreuilKisinRing.frobenius p (ZMod p) t * (show 𝔖 from s), ?_⟩
      have hm : (Submodule.Quotient.mk t : 𝔖 ⧸ pIdeal p) = t • one := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      rw [hm]
      exact (TensorProduct.smul_tmul t s one).symm
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, (TensorProduct.add_tmul (M := R') a b one).symm⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨s, rfl⟩ := hform x
  rw [hval, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  have hp : (0 : 𝔖 ⧸ pIdeal p) = (p : 𝔖) • one := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, eq_comm,
      Submodule.Quotient.mk_eq_zero]
    exact Ideal.subset_span rfl
  have hts : (t * p : 𝔖) = BreuilKisinRing.frobenius p (ZMod p) (p : 𝔖) * t := by
    rw [map_natCast, mul_comm]
  show tm (t * p) = 0
  rw [hts]
  refine Eq.trans ?_ ((TensorProduct.smul_tmul (M := R') (N := 𝔖 ⧸ pIdeal p) (p : 𝔖) t
    one).trans ?_)
  · rfl
  · rw [← hp]
    exact TensorProduct.tmul_zero _ _

variable (E : Polynomial (WittVector p (ZMod p)))

/-- The étale object `𝔖/p𝔖 = 𝔽_p[[u]]`, `φ` induced by `φ_𝔖`, of `Mod^{φ,tor}_{/𝔖}`
(`E`-height `0`): the Breuil–Kisin module of `ℤ/pℤ`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 11.2.1. -/
def modP : TorsionBreuilKisinModule p (ZMod p) E where
  carrier := 𝔖 ⧸ pIdeal p
  exists_pow_smul_eq_zero := ⟨1, fun m => by
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [pow_one, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)⟩
  projectiveDimension_le := hasProjectiveDimensionLE p
  phi := phiQuot p
  injective_linearization := injective_linearization p
  exists_hasEHeightLE := ⟨0, fun m => by
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [pow_zero, one_smul]
    have h : (Submodule.Quotient.mk t : 𝔖 ⧸ pIdeal p) = t • phiQuot p (Submodule.Quotient.mk 1) := by
      rw [phiQuot_one, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)⟩

/-- `𝔖/p𝔖 ≠ 0`: `1 ∉ p𝔖`, since `p` is not a unit of `ℤ_p`. -/
theorem modP_nontrivial : (Submodule.Quotient.mk 1 : (modP p E).carrier) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
  intro h
  have h2 := map_dvd (PowerSeries.constantCoeff (R := WittVector p (ZMod p))) h
  rw [map_natCast, map_one] at h2
  have h3 := map_dvd (WittVector.equiv (p := p)).toRingHom h2
  rw [map_natCast, map_one] at h3
  exact mem_nonunits_iff.1 PadicInt.p_nonunit (isUnit_of_dvd_one h3)

/-- The Eisenstein polynomial `E = u - 2` of `K = ℚ_2` over `W(𝔽_2) = ℤ_2`. -/
abbrev eisensteinTwo : Polynomial (WittVector 2 (ZMod 2)) := Polynomial.X - Polynomial.C 2

/-- The object `𝔖/2𝔖 = 𝔽_2[[u]]` of `Mod^{φ,tor}_{/𝔖}` at `p = 2`, `k = 𝔽_2`, `E = u - 2`, with
`φ` induced by `φ_𝔖` (`u ↦ u²`): the Breuil–Kisin module of `ℤ/2ℤ`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 11.2.1.
Catalogue: nt-def-the-category-mod-tor-s. -/
def modTwo : TorsionBreuilKisinModule 2 (ZMod 2) eisensteinTwo := modP 2 eisensteinTwo

/-- `𝔽_2[[u]] ≠ 0`. -/
theorem modTwo_nontrivial : Nontrivial modTwo.carrier :=
  ⟨⟨_, _, modP_nontrivial 2⟩⟩

/-- The identity of `𝔽_2[[u]]`, a morphism of `Mod^{φ,tor}_{/𝔖}` (`End = 𝔽_2`).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 11.2.1.
Catalogue: nt-def-the-category-mod-tor-s. -/
def modTwoId : TorsionBreuilKisinModule.Hom 2 (ZMod 2) eisensteinTwo modTwo modTwo :=
  ⟨LinearMap.id, fun _ => rfl⟩

/-- The identity of `𝔽_2[[u]]` is not the zero map. -/
theorem modTwoId_ne_zero : modTwoId.toLinearMap ≠ 0 := fun h =>
  modP_nontrivial 2 (LinearMap.congr_fun h (Submodule.Quotient.mk 1))

end NT.Witnesses.NumberTheory.PAdicHodge.Breuil.Classification
