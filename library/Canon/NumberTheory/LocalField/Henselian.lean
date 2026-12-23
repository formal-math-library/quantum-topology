import Canon.NumberTheory.LocalField.Unramified
import Canon.RepresentationTheory.Homological.GroupCohomology.CupProduct
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Valuation.RamificationGroup


universe u

local notation "Ẑ" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (Multiplicative ℤ))

namespace ValuationSubring

variable (K : Type*) {Ks : Type*} [Field K] [Field Ks] [Algebra K Ks]

def henselization [IsSepClosure K Ks] (W : ValuationSubring Ks) : Subring Ks :=
  (IntermediateField.fixedField (W.decompositionSubgroup K)).toSubfield.toSubring ⊓ W.toSubring

end ValuationSubring

namespace IntermediateField

variable (R K Ks : Type*) [CommRing R] [Field K] [Field Ks] [Algebra R K] [Algebra K Ks]
  [Algebra R Ks] [IsScalarTower R K Ks]

def maxUnramifiedIntegers [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [IsFractionRing R K] [IsSepClosure K Ks] : Subalgebra R (maxUnramified R K Ks) :=
  integralClosure R (maxUnramified R K Ks)

end IntermediateField

class IsQuasiFiniteField (k : Type u) [Field k] : Prop where
  perfectField : PerfectField k
  nonempty_galoisEquiv : Nonempty (Field.absoluteGaloisGroup k ≃ₜ* Ẑ)

def characterGroup (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    AddSubgroup (Additive G →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) where
  carrier := {χ | IsOpen ((AddMonoidHom.toMultiplicativeRight χ).ker : Set G)}
  add_mem' {χ ψ} hχ hψ := Subgroup.isOpen_mono (H₁ := (AddMonoidHom.toMultiplicativeRight χ).ker ⊓
      (AddMonoidHom.toMultiplicativeRight ψ).ker) (fun g hg => by
        have h₁ : χ (Additive.ofMul g) = 0 := ofAdd_eq_one.1 (MonoidHom.mem_ker.1 hg.1)
        have h₂ : ψ (Additive.ofMul g) = 0 := ofAdd_eq_one.1 (MonoidHom.mem_ker.1 hg.2)
        exact MonoidHom.mem_ker.2
          (ofAdd_eq_one.2 (by rw [AddMonoidHom.add_apply, h₁, h₂, add_zero])))
      (hχ.inter hψ)
  zero_mem' := by
    have h : (AddMonoidHom.toMultiplicativeRight
        (0 : Additive G →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))).ker = ⊤ := by
      ext g
      simp
    show IsOpen ((AddMonoidHom.toMultiplicativeRight
      (0 : Additive G →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))).ker : Set G)
    rw [h, Subgroup.coe_top]
    exact isOpen_univ
  neg_mem' {χ} hχ := by
    have h : (AddMonoidHom.toMultiplicativeRight (-χ)).ker =
        (AddMonoidHom.toMultiplicativeRight χ).ker := by
      ext g
      simp
    show IsOpen ((AddMonoidHom.toMultiplicativeRight (-χ)).ker : Set G)
    rw [h]
    exact hχ

structure IsQuasiFiniteField.Generator (k : Type u) [Field k] [IsQuasiFiniteField k] where
  galoisEquiv : Field.absoluteGaloisGroup k ≃ₜ* Ẑ
  frobenius_of_finite : Finite k → ∀ x : AlgebraicClosure k,
    @id (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
      (galoisEquiv.symm
        (ProfiniteGrp.ProfiniteCompletion.etaFn _ (Multiplicative.ofAdd (1 : ℤ)))) x =
        x ^ Nat.card k

namespace IsQuasiFiniteField.Generator

variable {k : Type u} [Field k] [IsQuasiFiniteField k] (s : Generator k)

noncomputable def element : Field.absoluteGaloisGroup k :=
  s.galoisEquiv.symm (ProfiniteGrp.ProfiniteCompletion.etaFn _ (Multiplicative.ofAdd (1 : ℤ)))

noncomputable def characterEval :
    characterGroup (Field.absoluteGaloisGroup k) →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) where
  toFun χ := (χ : Additive (Field.absoluteGaloisGroup k) →+ _) (Additive.ofMul s.element)
  map_zero' := rfl
  map_add' _ _ := rfl

end IsQuasiFiniteField.Generator

def IsHigherLocalField : ℕ → ∀ (K : Type u) [Field K], Prop
  | 0, K, _ => Finite K
  | d + 1, K, _ => ∃ O : ValuationSubring K, IsDiscreteValuationRing O ∧
      IsAdicComplete (IsLocalRing.maximalIdeal O) O ∧
      IsHigherLocalField d (IsLocalRing.ResidueField O)

namespace Field

variable (K Ks : Type) [Field K] [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]

noncomputable def unitsPowHom (a : Kˣ) :
    Rep.trivial ℤ (Ks ≃ₐ[K] Ks) ℤ ⟶ Rep.ofAlgebraAutOnUnits K Ks :=
  Rep.ofHom
    { toLinearMap :=
        (zmultiplesHom _ (Additive.ofMul (Units.map (algebraMap K Ks : K →* Ks) a))).toIntLinearMap
      isIntertwining' := fun σ => LinearMap.ext fun n => by
        have hu : σ • Units.map (algebraMap K Ks : K →* Ks) a =
            Units.map (algebraMap K Ks : K →* Ks) a :=
          Units.ext (by simp [AlgEquiv.smul_units_def])
        change n • Additive.ofMul (Units.map (algebraMap K Ks : K →* Ks) a) = Additive.ofMul
          (σ • Additive.toMul (n • Additive.ofMul (Units.map (algebraMap K Ks : K →* Ks) a)))
        rw [toMul_zsmul, toMul_ofMul, smul_zpow', hu, ofMul_zpow] }

noncomputable def integralH2 : ModuleCat ℤ :=
  letI : TopologicalSpace (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) ℤ) := ⊥
  haveI : DiscreteTopology (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) ℤ) := ⟨rfl⟩
  haveI : ∀ [SMul ℤ (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) ℤ)],
      ContinuousConstSMul ℤ (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) ℤ) :=
    ⟨fun _ => continuous_of_discreteTopology⟩
  ContinuousCohomology.inhomogeneousCohomology (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) ℤ)
    (by exact continuous_snd) 2

noncomputable def localHilbertPairing (a : Kˣ) : integralH2 K Ks ⟶ galoisH2 K Ks :=
  letI : TopologicalSpace (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) ℤ) := ⊥
  haveI : DiscreteTopology (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) ℤ) := ⟨rfl⟩
  haveI : ∀ [SMul ℤ (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) ℤ)],
      ContinuousConstSMul ℤ (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) ℤ) :=
    ⟨fun _ => continuous_of_discreteTopology⟩
  letI : TopologicalSpace (Rep.ofAlgebraAutOnUnits K Ks) := ⊥
  haveI : DiscreteTopology (Rep.ofAlgebraAutOnUnits K Ks) := ⟨rfl⟩
  haveI : ∀ [SMul ℤ (Rep.ofAlgebraAutOnUnits K Ks)],
      ContinuousConstSMul ℤ (Rep.ofAlgebraAutOnUnits K Ks) :=
    ⟨fun _ => continuous_of_discreteTopology⟩
  letI : TopologicalSpace Ksˣ := ⊥
  haveI : DiscreteTopology Ksˣ := ⟨rfl⟩
  haveI : ContinuousSMul (Ks ≃ₐ[K] Ks) Ksˣ := continuousSMul_iff_stabilizer_isOpen.2 fun v => by
    convert stabilizer_isOpen_of_isIntegral (K := K) (v : Ks) using 2
    ext σ
    simp [MulAction.mem_stabilizer_iff, Units.ext_iff, AlgEquiv.smul_units_def, AlgEquiv.smul_def]
  HomologicalComplex.homologyMap (ContinuousCohomology.inhomogeneousCochainsMap
    (Rep.ofAlgebraAutOnUnits K Ks)
    (continuous_prod_of_discrete_right.2 fun b =>
      (continuous_of_discreteTopology (f := fun v : Ksˣ =>
        (Additive.ofMul v : Rep.ofAlgebraAutOnUnits K Ks))).comp
        (continuous_id.smul (continuous_const (y := Additive.toMul b))))
    (B := Rep.trivial ℤ (Ks ≃ₐ[K] Ks) ℤ) (by exact continuous_snd)
    ⟨MonoidHom.id _, continuous_id⟩ (unitsPowHom K Ks a) continuous_of_discreteTopology) 2

noncomputable def characterToIntegralH2 (χ : characterGroup (Ks ≃ₐ[K] Ks)) :
    integralH2 K Ks :=
  letI : TopologicalSpace (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) ℤ) := ⊥
  haveI : DiscreteTopology (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) ℤ) := ⟨rfl⟩
  haveI : ∀ [SMul ℤ (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) ℤ)],
      ContinuousConstSMul ℤ (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) ℤ) :=
    ⟨fun _ => continuous_of_discreteTopology⟩
  let s : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) → ℚ := fun x => Int.fract x.out
  let F : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) → ℤ :=
    fun x y => ⌊s x + s y - s (x + y)⌋
  have hF : ∀ x y, ((F x y : ℤ) : ℚ) = s x + s y - s (x + y) := fun x y => by
    have hs : ∀ z, ((s z : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = z := fun z => by
      show ((Int.fract z.out : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = z
      rw [← Int.self_sub_floor, QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq',
        (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨⌊z.out⌋, by simp⟩),
        sub_zero]
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff
      (s x + s y - s (x + y))).1 (by rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, hs x,
        hs y, hs (x + y), sub_self]))
    rw [zsmul_one] at hn
    show ((⌊s x + s y - s (x + y)⌋ : ℤ) : ℚ) = _
    rw [← hn, Int.floor_intCast]
  let χ' : (Ks ≃ₐ[K] Ks) → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) := fun σ =>
    (χ : Additive (Ks ≃ₐ[K] Ks) →+ _) (Additive.ofMul σ)
  let U : Subgroup (Ks ≃ₐ[K] Ks) := (AddMonoidHom.toMultiplicativeRight
    (χ : Additive (Ks ≃ₐ[K] Ks) →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))).ker
  have hU : IsOpen (U : Set (Ks ≃ₐ[K] Ks)) := χ.2
  have hχ' : IsLocallyConstant χ' := IsLocallyConstant.iff_isOpen_fiber.2 fun q =>
    isOpen_iff_forall_mem_open.2 fun σ₀ hσ₀ => ⟨(σ₀ * ·) '' (U : Set (Ks ≃ₐ[K] Ks)),
      by
        rintro _ ⟨u, hu, rfl⟩
        have hu' : χ' u = 0 := ofAdd_eq_one.1 hu
        show (χ : Additive (Ks ≃ₐ[K] Ks) →+ _) (Additive.ofMul σ₀ + Additive.ofMul u) = q
        rw [map_add]
        exact (congrArg (· + _) hσ₀).trans ((congrArg (q + ·) hu').trans (add_zero q)),
      isOpenMap_mul_left σ₀ (U : Set (Ks ≃ₐ[K] Ks)) hU,
      ⟨1, U.one_mem, mul_one σ₀⟩⟩
  let c : C(Fin 2 → (Ks ≃ₐ[K] Ks), Rep.trivial ℤ (Ks ≃ₐ[K] Ks) ℤ) :=
    ⟨fun g => F (χ' (g 0)) (χ' (g 1)), ((hχ'.comp_continuous (continuous_apply 0)).comp₂
      (hχ'.comp_continuous (continuous_apply 1)) F).continuous⟩
  (ContinuousCohomology.inhomogeneousCochains (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) ℤ)
    (by exact continuous_snd)).homologyπ 2
    ((ContinuousCohomology.inhomogeneousCochains (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) ℤ)
      (by exact continuous_snd)).cyclesMk c 3 (by simp) (by
        refine ContinuousMap.ext fun g => Int.cast_injective (α := ℚ) ?_
        change (((inhomogeneousCochains.d (Rep.trivial ℤ (Ks ≃ₐ[K] Ks) ℤ) 2).hom c g : ℤ) : ℚ) = 0
        rw [inhomogeneousCochains.d_hom_apply]
        have hmul : ∀ σ τ, χ' (σ * τ) = χ' σ + χ' τ := fun σ τ => map_add _ _ _
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
        simp [c, Fin.contractNth, hmul, Fin.succ, Fin.castSucc]
        simp only [hF, add_assoc]
        ring))

noncomputable def localHilbertCharacterPairing (a : Kˣ) (χ : characterGroup (Ks ≃ₐ[K] Ks)) :
    galoisH2 K Ks :=
  (localHilbertPairing K Ks a).hom (characterToIntegralH2 K Ks χ)

end Field
