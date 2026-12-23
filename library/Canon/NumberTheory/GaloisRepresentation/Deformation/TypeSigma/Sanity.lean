import Canon.NumberTheory.GaloisRepresentation.Deformation.TypeSigma
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section

open ContinuousCohomology Matrix Matrix.GeneralLinearGroup IsLocalRing

set_option quotPrecheck false in
local notation "ξ[" h ";" z "](" σ ")" => (show C(Fin 1 → _, _) from
  ((inhomogeneousCochains _ h).iCycles 1).hom z) (fun _ => σ)
set_option quotPrecheck false in
local notation "π[" h "](" z ")" => ((inhomogeneousCochains _ h).homologyπ 1).hom z
set_option quotPrecheck false in
local notation "ε[" G "," K "," ℓ "," O "]" => (Units.map (algebraMap ℤ_[ℓ] O).toMonoidHom).comp
  ((cyclotomicCharacter K ℓ).comp (MulSemiringAction.toRingAut G K))

namespace Rat

variable {ℓ : ℕ}

/-- Every element of `Δ_q` has order dividing `ℓ^{q-1}`: `Δ_q` is an `ℓ`-group.
Catalogue: nt-con-taylor-wiles-auxiliary-group-q. -/
theorem taylorWilesGroup_pow_eq_one (q : ℕ) (x : taylorWilesGroup ℓ q) : x ^ ℓ ^ (q - 1) = 1 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact ⟨a, rfl⟩

/-- `Δ_7` for `ℓ = 3` is not trivial: the class of `3 ∈ (ℤ/7)^×` (a generator) is not `1`.
Catalogue: nt-con-taylor-wiles-auxiliary-group-q. -/
theorem taylorWilesGroup_three_seven_ne_one :
    (QuotientGroup.mk (ZMod.unitOfCoprime 3 (by norm_num : Nat.Coprime 3 7)) :
      taylorWilesGroup 3 7) ≠ 1 := by
  have hd : ∀ a : ZMod 7, a ^ 3 ≠ 3 := by decide
  rw [Ne, QuotientGroup.eq_one_iff]
  rintro ⟨y, hy⟩
  rw [powMonoidHom_apply] at hy
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h6 : y ^ 6 = 1 := by
    have := pow_card_eq_one (x := y)
    rwa [ZMod.card_units] at this
  rw [show 3 ^ (7 - 1) = 6 * 121 + 3 by norm_num, pow_add, pow_mul, h6, one_pow, one_mul] at hy
  have h3 := congrArg (fun u : (ZMod 7)ˣ ↦ (u : ZMod 7)) hy
  simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at h3
  exact hd _ h3

/-- `Δ_5` for `ℓ = 2` is all of `(ℤ/5)^×` (order 4, not the exponent-`2` quotient of order 2);
`Δ_7` for `ℓ = 3` has order 3.
Catalogue: nt-con-taylor-wiles-auxiliary-group-q. -/
theorem card_taylorWilesGroup :
    Nat.card (taylorWilesGroup 2 5) = 4 ∧ Nat.card (taylorWilesGroup 3 7) = 3 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  unfold taylorWilesGroup
  rw [← Subgroup.index_eq_card, ← Subgroup.index_eq_card, IsCyclic.index_powMonoidHom_range,
    IsCyclic.index_powMonoidHom_range, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ZMod.card_units, ZMod.card_units]
  norm_num

/-- Degenerate case: for `Q = ∅`, `Δ_Q` is trivial and `a_Q = 0`.
Catalogue: nt-con-taylor-wiles-auxiliary-group-q. -/
theorem taylorWilesAugmentationIdeal_empty (O : Type) [CommRing O] :
    taylorWilesAugmentationIdeal ℓ O ∅ = ⊥ := by
  unfold taylorWilesAugmentationIdeal
  rw [eq_bot_iff]
  intro f hf
  rw [Ideal.mem_bot]
  rw [RingHom.mem_ker, MonoidAlgebra.lift_apply, Finsupp.unique_single f.coeff,
    Finsupp.sum_single_index (by simp)] at hf
  ext
  simpa using hf

/-- `g - 1 ∈ a_Q` for every `g ∈ Δ_Q`.
Catalogue: nt-con-taylor-wiles-auxiliary-group-q. -/
theorem of_sub_one_mem_taylorWilesAugmentationIdeal (O : Type) [CommRing O] (Q : Finset ℕ)
    (g : ∀ q : Q, taylorWilesGroup ℓ q) :
    MonoidAlgebra.of O _ g - 1 ∈ taylorWilesAugmentationIdeal ℓ O Q := by
  rw [taylorWilesAugmentationIdeal, RingHom.mem_ker, map_sub, MonoidAlgebra.lift_of,
    MonoidHom.one_apply, MonoidAlgebra.one_def, MonoidAlgebra.lift_single, MonoidHom.one_apply,
    one_smul, sub_self]

/-- `a_Q` is proper: `1 ∉ a_Q` over a nonzero ring `O`.
Catalogue: nt-con-taylor-wiles-auxiliary-group-q. -/
theorem one_notMem_taylorWilesAugmentationIdeal (O : Type) [CommRing O] [Nontrivial O]
    (Q : Finset ℕ) : (1 : MonoidAlgebra O (∀ q : Q, taylorWilesGroup ℓ q)) ∉
      taylorWilesAugmentationIdeal ℓ O Q := by
  rw [taylorWilesAugmentationIdeal, RingHom.mem_ker, MonoidAlgebra.one_def,
    MonoidAlgebra.lift_single, MonoidHom.one_apply, one_smul]
  exact one_ne_zero

/-- `χ_q(σ)` is the class of the `a ∈ (ℤ/q)^×` with `σ ζ = ζ^a` for every `q`-th root of unity `ζ`.
Catalogue: nt-con-taylor-wiles-character-q. -/
theorem taylorWilesCharacter_spec (q : ℕ) [NeZero q] (σ : Gal(AlgebraicClosure ℚ/ℚ)) :
    ∃ a : (ZMod q)ˣ, taylorWilesCharacter ℓ q σ = QuotientGroup.mk a ∧
      ∀ t ∈ rootsOfUnity q (AlgebraicClosure ℚ),
        σ (t : AlgebraicClosure ℚ) = (t : AlgebraicClosure ℚ) ^ (a : ZMod q).val :=
  ⟨_, rfl, fun _ ht ↦ by
    exact modularCyclotomicCharacter.spec (AlgebraicClosure ℚ) _
      (MulSemiringAction.toRingAut _ _ σ) ht⟩

/-- `χ_q(σ) = 1` when `σ` fixes every `q`-th root of unity.
Catalogue: nt-con-taylor-wiles-character-q. -/
theorem taylorWilesCharacter_eq_one (q : ℕ) [NeZero q] (σ : Gal(AlgebraicClosure ℚ/ℚ))
    (h : ∀ t : AlgebraicClosure ℚ, t ^ q = 1 → σ t = t) : taylorWilesCharacter ℓ q σ = 1 := by
  unfold taylorWilesCharacter
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
  have key : modularCyclotomicCharacter (AlgebraicClosure ℚ)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ q)
      (MulSemiringAction.toRingAut Gal(AlgebraicClosure ℚ/ℚ) (AlgebraicClosure ℚ) σ) = 1 := by
    refine Units.ext (modularCyclotomicCharacter.unique _ _ _ fun t ht ↦ ?_).symm
    rcases Nat.lt_or_ge 1 q with hq | hq
    · rw [Units.val_one, ZMod.val_one'' hq.ne', pow_one]
      exact h t (by rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ht, Units.val_one])
    · have h1 : q = 1 := le_antisymm hq (Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
      subst h1
      have ht1 : t = 1 := by rwa [mem_rootsOfUnity, pow_one] at ht
      rw [ht1, Units.val_one, one_pow]
      exact map_one _
  rw [key, map_one]

/-- The `q`-component of `χ_Q` is `χ_q`.
Catalogue: nt-con-taylor-wiles-character-q. -/
theorem taylorWilesCharacterProd_apply (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (σ : Gal(AlgebraicClosure ℚ/ℚ)) (q : Q) :
    haveI : NeZero (q : ℕ) := ⟨(hQ q q.2).ne_zero⟩
    taylorWilesCharacterProd ℓ Q hQ σ q = taylorWilesCharacter ℓ q σ :=
  rfl

/-- `ad ρ(ψ)`: `σ · X = ψ(σ) ρ(σ) X ρ(σ)⁻¹`.
Catalogue: nt-def-dual-selmer-group. -/
theorem adjointTwist_apply {R G : Type} [CommRing R] [Monoid G] (ρ : G →* GL (Fin 2) R)
    (ψ : G →* Rˣ) (g : G) (X : Matrix (Fin 2) (Fin 2) R) :
    (adjointTwist ρ ψ).ρ g X = ((ψ g : Rˣ) : R) • ((ρ g).val * X * (ρ g)⁻¹.val) :=
  rfl

/-- On scalars `ad ρ(ψ)` is the character `ψ`: `σ · 1 = ψ(σ)` (the conjugation drops out).
Catalogue: nt-def-dual-selmer-group. -/
theorem adjointTwist_apply_one {R G : Type} [CommRing R] [Monoid G] (ρ : G →* GL (Fin 2) R)
    (ψ : G →* Rˣ) (g : G) : (adjointTwist ρ ψ).ρ g 1 = ((ψ g : Rˣ) : R) • 1 := by
  rw [adjointTwist_apply, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- `(ℤ_2/𝔪)^× = 𝔽_2^×` is trivial. -/
theorem subsingleton_units_residueField_two : Subsingleton (ResidueField ℤ_[2])ˣ := by
  have key : ∀ w : (ZMod 2)ˣ, w = 1 := by decide
  refine ⟨fun u v ↦ Units.ext (PadicInt.residueField.injective ?_)⟩
  have hu := congrArg Units.val (key (Units.map PadicInt.residueField.toMonoidHom u))
  have hv := congrArg Units.val (key (Units.map PadicInt.residueField.toMonoidHom v))
  exact hu.trans hv.symm

/-- Degenerate case: for `ℓ = 2`, `O = ℤ_2`, the trivial `ρ̄` is semi-stable: `ε̄ = 1` as
`𝔽_2^× = 1`, `k²` is ordinary with `M^{(-1)} = k²`, and `ρ̄(I_p) = 1`.
Catalogue: nt-def-semi-stable-galois-representation. -/
theorem isSemistableResidual_one_two
    (ι : ∀ (p : ℕ) [Fact p.Prime], AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p) :
    IsSemistableResidual 2 ι
      (1 : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 2) (ResidueField ℤ_[2])) where
  semistable := by
    have := subsingleton_units_residueField_two
    refine ⟨fun _ _ ↦ Subsingleton.elim _ _, Or.inr ⟨⊤, ?_, fun _ _ _ ↦ Submodule.mem_top,
      fun σ _ x _ ↦ ?_, fun _ _ _ ↦ Submodule.mem_top⟩⟩
    · let _ : TopologicalSpace (ResidueField ℤ_[2]) :=
        (maximalIdeal (ResidueField ℤ_[2])).adicTopology
      rw [Submodule.top_coe]
      exact isClosed_univ
    · have h1 : ∀ u : ℤ_[2]ˣ, residue ℤ_[2] (u : ℤ_[2]) = 1 := fun u ↦
        congrArg Units.val (Subsingleton.elim (Units.map (residue ℤ_[2]).toMonoidHom u) 1)
      ext i
      simp [toRepresentation, Algebra.smul_def, h1]
  card_inertia_dvd p _ _ := by
    rw [(Subgroup.map_eq_bot_iff _).mpr fun σ _ ↦ MonoidHom.mem_ker.mpr rfl, Subgroup.card_bot]
    exact one_dvd _

/-- `σ √-1 = -√-1` for some `σ ∈ G_ℚ`.
Catalogue: nt-def-deformation-of-type-wiles. -/
theorem exists_gal_apply_eq_neg {x : AlgebraicClosure ℚ} (hx : x ^ 2 = -1) :
    ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), σ x = -x := by
  have hnot : x ∉ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) := by
    intro h
    obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 h
    have ha : a ^ 2 = -1 := (algebraMap ℚ (AlgebraicClosure ℚ)).injective (by simpa using hx)
    nlinarith [sq_nonneg a]
  rw [InfiniteGalois.mem_bot_iff_fixed] at hnot
  obtain ⟨σ, hσ⟩ := not_forall.1 hnot
  refine ⟨σ, (sq_eq_sq_iff_eq_or_eq_neg.1 ?_).resolve_left hσ⟩
  rw [← map_pow, hx, map_neg, map_one]

/-- Degenerate case: `ρ = 1 : G_ℚ → GL_2(ℤ_2)` is of no type `Σ`, since `det ρ = 1 ≠ ε`
(`ε(σ) ≢ 1 mod 4` for `σ √-1 = -√-1`).
Catalogue: nt-def-deformation-of-type-wiles. -/
theorem not_isLiftingOfTypeSigma_one
    (ι : ∀ (p : ℕ) [Fact p.Prime], AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p)
    (ρbar : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 2) (ResidueField ℤ_[2])) (S : Finset ℕ) :
    ¬ IsLiftingOfTypeSigma 2 ι ρbar S (1 : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 2) ℤ_[2]) := by
  intro h
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) two_pos
  obtain ⟨σ, hσ⟩ := exists_gal_apply_eq_neg hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have he : cyclotomicCharacter (AlgebraicClosure ℚ) 2
      (MulSemiringAction.toRingAut Gal(AlgebraicClosure ℚ/ℚ) _ σ) = 1 := by
    have hd := congrArg Units.val (h.det_eq σ)
    simp only [MonoidHom.one_apply, map_one, Units.val_one] at hd
    ext1
    simpa using hd.symm
  have ht : Units.mk0 x hx0 ∈ rootsOfUnity (2 ^ 2) (AlgebraicClosure ℚ) := by
    have h4 : x ^ (2 ^ 2) = 1 := by rw [pow_two (2 : ℕ), pow_mul, hx]; norm_num
    rw [mem_rootsOfUnity]
    ext1
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    exact h4
  have hspec := modularCyclotomicCharacter.spec (AlgebraicClosure ℚ)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) (2 ^ 2))
    (MulSemiringAction.toRingAut Gal(AlgebraicClosure ℚ/ℚ) _ σ) ht
  rw [← cyclotomicCharacter.toZModPow, he] at hspec
  have hval : ((PadicInt.toZModPow 2 ((1 : ℤ_[2]ˣ) : ℤ_[2]) : ZMod (2 ^ 2))).val = 1 := by
    rw [Units.val_one, map_one]
    rfl
  rw [hval, pow_one] at hspec
  have hxx : x = -x := (hspec.symm.trans (by exact hσ))
  exact hx0 (by linear_combination hxx / 2)

variable [Fact ℓ.Prime]

/-- The restriction `G_{ℚ_ℓ} → G_ℚ` is restriction along `ι`: `ι (r(σ) x) = σ (ι x)`.
Catalogue: nt-def-semi-stable-galois-representation. -/
theorem localRestriction_commutes (ι : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl ℓ)
    (σ : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (x : AlgebraicClosure ℚ) :
    ι (localRestriction ℓ ι σ x) = σ (ι x) := by
  let _ : Algebra (AlgebraicClosure ℚ) (PadicAlgCl ℓ) := ι.toAlgebra
  have : IsScalarTower ℚ (AlgebraicClosure ℚ) (PadicAlgCl ℓ) :=
    .of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  have : Normal ℚ (AlgebraicClosure ℚ) := IsAlgClosure.normal ℚ _
  exact AlgEquiv.restrictNormal_commutes (σ.restrictScalars ℚ) (AlgebraicClosure ℚ) x

variable {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[ℓ] O]
  {ι : ∀ (p : ℕ) [Fact p.Prime], AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p}
  {ρbar : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 2) (ResidueField O)}

/-- If `ρ̄` is semi-stable, `ρ̄(σ)^ℓ = 1` on `I_p` for `p ≠ ℓ`.
Catalogue: nt-def-semi-stable-galois-representation. -/
theorem IsSemistableResidual.pow_eq_one (h : IsSemistableResidual ℓ ι ρbar) (p : ℕ)
    [Fact p.Prime] (hp : p ≠ ℓ) {σ : Gal(AlgebraicClosure ℚ/ℚ)} (hσ : σ ∈ inertiaGroup p (ι p)) :
    ρbar σ ^ ℓ = 1 := by
  have h1 : (⟨ρbar σ, σ, hσ, rfl⟩ : (inertiaGroup p (ι p)).map ρbar) ^ ℓ = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard _).trans (h.card_inertia_dvd p hp))
  simpa using congrArg Subtype.val h1

variable {R : Type} [CommRing R] [IsLocalRing R] [Algebra O R]
  {ρ : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 2) R}

/-- For `p ≠ ℓ` a semi-stable `ρ̄` is unramified at `p`, or `ρ̄(I_p)` is cyclic of order `ℓ`.
Catalogue: nt-def-semi-stable-galois-representation. -/
theorem IsSemistableResidual.unramified_or_cyclic (h : IsSemistableResidual ℓ ι ρbar) (p : ℕ)
    [Fact p.Prime] (hp : p ≠ ℓ) :
    (∀ σ ∈ inertiaGroup p (ι p), ρbar σ = 1) ∨
      (Nat.card ((inertiaGroup p (ι p)).map ρbar) = ℓ ∧
        IsCyclic ((inertiaGroup p (ι p)).map ρbar)) := by
  rcases (Nat.dvd_prime (Fact.out : ℓ.Prime)).1 (h.card_inertia_dvd p hp) with h1 | h1
  · refine Or.inl fun σ hσ ↦ ?_
    have hm := Subgroup.mem_map_of_mem ρbar hσ
    rw [Subgroup.card_eq_one.1 h1] at hm
    exact (Subgroup.mem_bot).1 hm
  · exact Or.inr ⟨h1, isCyclic_of_prime_card h1⟩

/-- Monotonicity in `Σ`: a lifting of type `Σ` is of type `Σ'` for `Σ ⊂ Σ'`.
Catalogue: nt-def-deformation-of-type-wiles. -/
theorem IsLiftingOfTypeSigma.mono {S S' : Finset ℕ} (hS : S ⊆ S')
    (h : IsLiftingOfTypeSigma ℓ ι ρbar S ρ) : IsLiftingOfTypeSigma ℓ ι ρbar S' ρ where
  isCompleteLocalNoetherian := h.isCompleteLocalNoetherian
  continuous := h.continuous
  reduction := h.reduction
  det_eq := h.det_eq
  semistable := h.semistable
  good hl := h.good fun h' ↦ hl (hS h')
  unramified p _ hp := h.unramified p fun h' ↦ hp (hS h')
  unipotent p _ hp := h.unipotent p fun h' ↦ hp (hS h')

/-- For `p ∉ Σ ∪ {ℓ}`, `ρ` of type `Σ` is unipotent on `I_p`: `tr ρ(σ) = 2`.
Catalogue: nt-def-deformation-of-type-wiles. -/
theorem IsLiftingOfTypeSigma.trace_eq_two {S : Finset ℕ} (h : IsLiftingOfTypeSigma ℓ ι ρbar S ρ)
    (p : ℕ) [Fact p.Prime] (hS : p ∉ S) (hp : p ≠ ℓ) {σ : Gal(AlgebraicClosure ℚ/ℚ)}
    (hσ : σ ∈ inertiaGroup p (ι p)) : trace (ρ σ).val = 2 := by
  obtain ⟨g, hg⟩ := h.unipotent p hS hp
  obtain ⟨-, h0, h1⟩ := hg σ hσ
  simp only [Units.val_mul] at h0 h1
  rw [← trace_units_conj' g (ρ σ).val, trace_fin_two, h0, h1]
  norm_num

/-- Monotonicity of `D` in `Σ`.
Catalogue: nt-def-the-deformation-condition-d-realising-type. -/
theorem typeSigmaCondition_mono [TopologicalSpace O] {S S' : Finset ℕ} (hS : S ⊆ S')
    (X : ProfiniteOGRep.{0, 0, 0} O Gal(AlgebraicClosure ℚ/ℚ))
    (h : typeSigmaCondition ℓ ι ρbar S X) : typeSigmaCondition ℓ ι ρbar S' X :=
  ⟨h.1, fun hl ↦ h.2.1 fun h' ↦ hl (hS h'), fun p _ hp ↦ h.2.2.1 p fun h' ↦ hp (hS h'),
    fun p _ hp ↦ h.2.2.2 p fun h' ↦ hp (hS h')⟩

/-- Degenerate case: for `ℓ ∈ Σ`, the zero module is an object of `D`.
Catalogue: nt-def-the-deformation-condition-d-realising-type. -/
theorem typeSigmaCondition_of_subsingleton [TopologicalSpace O] {S : Finset ℕ} (hℓ : ℓ ∈ S)
    (X : ProfiniteOGRep.{0, 0, 0} O Gal(AlgebraicClosure ℚ/ℚ)) [Subsingleton X.obj.V] :
    typeSigmaCondition ℓ ι ρbar S X := by
  refine ⟨Or.inr ⟨⊤, ?_, fun _ _ _ ↦ Submodule.mem_top, fun _ _ _ _ ↦ Subsingleton.elim _ _,
    fun _ _ _ ↦ Submodule.mem_top⟩, fun h ↦ absurd hℓ h, fun p _ _ _ _ ↦ ⟨⊤, ?_,
    fun _ _ _ _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ Submodule.mem_top⟩,
    fun _ _ _ _ _ _ _ _ ↦ Subsingleton.elim _ _⟩ <;>
  simp

/-- For `ρ̄` trivial every prime `p ≠ ℓ` lies in `Σ_ρ̄` (unramified).
Catalogue: nt-def-the-set-of-primes. -/
theorem mem_sigmaResidual_one (p : ℕ) (hp : p.Prime) (hpℓ : p ≠ ℓ) :
    p ∈ sigmaResidual ℓ ι (1 : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 2) (ResidueField O)) :=
  ⟨⟨hp⟩, Or.inr ⟨hpℓ, fun _ _ ↦ rfl⟩⟩

/-- `ℓ ∈ Σ_ρ̄` forces `ρ̄|_{G_ℓ}` good and ordinary (not merely one of them).
Catalogue: nt-def-the-set-of-primes. -/
theorem good_ordinary_of_mem_sigmaResidual (h : ℓ ∈ sigmaResidual ℓ ι ρbar) :
    PadicAlgCl.IsGoodRep ε[_, PadicAlgCl ℓ, ℓ, O] (ρbar.comp (localRestriction ℓ (ι ℓ))) ∧
      PadicAlgCl.IsOrdinaryRep ε[_, PadicAlgCl ℓ, ℓ, O] (ρbar.comp (localRestriction ℓ (ι ℓ))) := by
  obtain ⟨_, h | h⟩ := h
  · exact h.2
  · exact absurd rfl h.1

/-- `Σ_ρ̄` contains only primes: `4 ∉ Σ_ρ̄`.
Catalogue: nt-def-the-set-of-primes. -/
theorem four_notMem_sigmaResidual : 4 ∉ sigmaResidual ℓ ι ρbar := by
  rintro ⟨h, -⟩
  exact absurd h.out (by decide)

omit [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O] in
/-- The trivial `ρ̄` has no Taylor–Wiles prime (its Frobenius eigenvalues coincide).
Catalogue: nt-def-taylor-wiles-prime. -/
theorem not_isTaylorWilesPrime_one (q : ℕ) :
    ¬ IsTaylorWilesPrime ℓ ι (1 : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 2) (ResidueField O)) q := by
  rintro ⟨_, -, -, σ, -, α, β, hne, htr, hdet⟩
  simp only [MonoidHom.one_apply, Units.val_one, trace_one, Fintype.card_fin, det_one,
    Nat.cast_ofNat] at htr hdet
  have h2 : (α - β) ^ 2 = 0 := by linear_combination (-(α + β + 2)) * htr + 4 * hdet
  exact hne (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2))

omit [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O] in
/-- `ℓ` is not a Taylor–Wiles prime (`ℓ ≢ 1 mod ℓ`).
Catalogue: nt-def-taylor-wiles-prime. -/
theorem not_isTaylorWilesPrime_self : ¬ IsTaylorWilesPrime ℓ ι ρbar ℓ := by
  rintro ⟨_, h, -⟩
  have h1 := (Fact.out : ℓ.Prime).one_lt
  simp [Nat.ModEq, Nat.mod_self, Nat.mod_eq_of_lt h1] at h

/-- Conjugation in `GL_2` preserves the determinant. -/
theorem det_conj_GL {R : Type} [CommRing R] (g x : GL (Fin 2) R) :
    (g⁻¹ * x * g).val.det = x.val.det := by
  rw [← val_det_apply, ← val_det_apply, map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]

/-- `ξ_{q,Q}(σ)` is an eigenvalue of `ρ|_{G_q}(σ)`: it divides `det ρ(σ)`.
Catalogue: nt-def-taylor-wiles-deformation-character-q. -/
theorem TaylorWilesDeformationCharacter.det_eq_mul {Q : Finset ℕ} {α : ℕ → ResidueField R}
    (T : TaylorWilesDeformationCharacter ι Q ρ α) (q : ℕ) [Fact q.Prime] (hq : q ∈ Q) :
    ∃ η : Gal(PadicAlgCl q/ℚ_[q]) → R, ∀ σ,
      (ρ (localRestriction q (ι q) σ)).val.det = (T.localChar q hq σ : R) * η σ := by
  obtain ⟨g, η, hg⟩ := T.isDiagonal q hq
  refine ⟨η, fun σ ↦ ?_⟩
  rw [← det_conj_GL g, hg σ, det_diagonal, Fin.prod_univ_two]
  rfl

/-- With `Q = ∅`, `ξ_Q` is unramified everywhere.
Catalogue: nt-def-taylor-wiles-deformation-character-q. -/
theorem TaylorWilesDeformationCharacter.unramified_of_empty {α : ℕ → ResidueField R}
    (T : TaylorWilesDeformationCharacter ι ∅ ρ α) (p : ℕ) [Fact p.Prime]
    {σ : Gal(AlgebraicClosure ℚ/ℚ)} (hσ : σ ∈ inertiaGroup p (ι p)) : T.toMonoidHom σ = 1 :=
  T.unramified p (Finset.notMem_empty p) σ hσ

/-- `ξ_{q,Q}` is the `α_q`-eigencharacter: in a diagonalising basis the `(0,0)` entry of
`ρ(Frob_q)` reduces to `α_q`.
Catalogue: nt-def-taylor-wiles-deformation-character-q. -/
theorem TaylorWilesDeformationCharacter.residue_conj_frob {Q : Finset ℕ} {α : ℕ → ResidueField R}
    (T : TaylorWilesDeformationCharacter ι Q ρ α) (q : ℕ) [Fact q.Prime] (hq : q ∈ Q) :
    ∃ g : GL (Fin 2) R, ∀ σ ∈ PadicAlgCl.frobeniusSet q,
      residue R ((g⁻¹ * ρ (localRestriction q (ι q) σ) * g).val 0 0) = α q := by
  obtain ⟨g, η, hg⟩ := T.isDiagonal q hq
  exact ⟨g, fun σ hσ ↦ by rw [hg σ]; simpa using T.residue_frob q hq σ hσ⟩

end Rat

namespace Rat

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : ∀ (p : ℕ) [Fact p.Prime], AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p}
  {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [Algebra ℤ_[ℓ] R]
  {ρ : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 2) R}
  {hA : Continuous fun p : Gal(AlgebraicClosure ℚ/ℚ) × adjointRep ρ ↦ (adjointRep ρ).ρ p.1 p.2}
  {hAℓ : Continuous fun p : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) ×
    adjointRep (ρ.comp (localRestriction ℓ (ι ℓ))) ↦ (adjointRep _).ρ p.1 p.2}

/-- Monotonicity of `H¹_Σ(ℚ, ad⁰ρ)` in `Σ` (uses `H¹_f ⊂ H¹_ss`).
Catalogue: nt-def-selmer-group-wiles-adjoint-selmer-group-with-local-condition. -/
theorem selmerGroupTypeSigma_mono {S S' : Finset ℕ} (hS : S ⊆ S') :
    selmerGroupTypeSigma ℓ ι ρ hA hAℓ S ⊆ selmerGroupTypeSigma ℓ ι ρ hA hAℓ S' := by
  have key : finiteFlatClasses _ hAℓ ⊆ semistableClasses _ hAℓ := by
    unfold finiteFlatClasses
    split_ifs
    · rintro c ⟨z, hz, E, hE, hg⟩
      exact ⟨z, hz, E, hE, Or.inl hg⟩
    · exact subset_rfl
  rintro c ⟨h0, h1, z, z', hz, hzz, hl⟩
  refine ⟨h0, fun p _ hp ↦ h1 p fun h' ↦ hp (hS h'), z, z', hz, hzz, ?_⟩
  by_cases hℓ : ℓ ∈ S
  · rw [if_pos hℓ] at hl
    rwa [if_pos (hS hℓ)]
  · rw [if_neg hℓ] at hl
    split_ifs
    · exact key hl
    · exact hl

/-- Degenerate case: over a zero ring `R`, with `ℓ ∈ Σ`, every class lies in `H¹_Σ(ℚ, ad⁰ρ)`:
cocycles have trace `0`, classes vanish, and `E_ξ` is ordinary with `M^{(-1)} = E_ξ`.
Catalogue: nt-def-selmer-group-wiles-adjoint-selmer-group-with-local-condition. -/
theorem selmerGroupTypeSigma_eq_univ [Subsingleton R] {S : Finset ℕ} (hℓ : ℓ ∈ S) :
    selmerGroupTypeSigma ℓ ι ρ hA hAℓ S = Set.univ := by
  have hs : ∀ M : ModuleCat R, Subsingleton M := fun M ↦ Module.subsingleton R M
  refine Set.eq_univ_of_forall fun c ↦ ⟨⟨0, (hs _).elim _ _, fun _ ↦ Subsingleton.elim _ _⟩,
    fun p _ _ _ ↦ ?_, 0, 0, (hs _).elim _ _, fun _ ↦ Subsingleton.elim _ _, ?_⟩
  · rw [(hs _).elim c 0]
    exact zero_mem _
  · rw [if_pos hℓ]
    refine ⟨0, (hs _).elim _ _, 1, fun _ _ _ ↦ Subsingleton.elim _ _,
      Or.inr ⟨⊤, ?_, fun _ _ _ ↦ Submodule.mem_top, fun _ _ _ _ ↦ Subsingleton.elim _ _,
        fun _ _ _ ↦ Submodule.mem_top⟩⟩
    rw [Submodule.top_coe]
    apply isClosed_univ

variable {hB : Continuous fun p : Gal(AlgebraicClosure ℚ/ℚ) ×
    adjointTwist ρ ε[_, AlgebraicClosure ℚ, ℓ, R] ↦ (adjointTwist ρ ε[_, _, ℓ, R]).ρ p.1 p.2}
  {hBℓ : Continuous fun p : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) ×
    adjointTwist (ρ.comp (localRestriction ℓ (ι ℓ)))
      ((ε[_, AlgebraicClosure ℚ, ℓ, R]).comp (localRestriction ℓ (ι ℓ))) ↦
    (adjointTwist _ _).ρ p.1 p.2}
  {A : Type} [AddCommGroup A]

/-- The dual Selmer group is antitone in `Σ` (larger `L_Σ`, smaller `L_Σ^⊥`).
Catalogue: nt-def-dual-selmer-group. -/
theorem dualSelmerGroupTypeSigma_anti {S S' : Finset ℕ} (hS : S ⊆ S') (P) :
    dualSelmerGroupTypeSigma ℓ ι ρ hAℓ hB hBℓ S' (A := A) P ⊆
      dualSelmerGroupTypeSigma ℓ ι ρ hAℓ hB hBℓ S P := by
  have key : finiteFlatClasses _ hAℓ ⊆ semistableClasses _ hAℓ := by
    unfold finiteFlatClasses
    split_ifs
    · rintro c ⟨z, hz, E, hE, hg⟩
      exact ⟨z, hz, E, hE, Or.inl hg⟩
    · exact subset_rfl
  rintro c ⟨h0, h1, z, z', hz, hzz, hl⟩
  refine ⟨h0, fun p _ hp ↦ ?_, z, z', hz, hzz, fun x hx ↦ hl x ⟨?_, hx.2⟩⟩
  · have h1p := h1 p hp
    by_cases hpS : p ∈ S
    · rw [if_pos (hS hpS)] at h1p
      rwa [if_pos hpS]
    · rw [if_neg hpS]
      split_ifs at h1p
      · rw [Submodule.mem_comap, LinearMap.mem_ker.mp h1p]
        exact zero_mem _
      · exact h1p
  · have hx1 := hx.1
    by_cases hℓ : ℓ ∈ S
    · rw [if_pos hℓ] at hx1
      rwa [if_pos (hS hℓ)]
    · rw [if_neg hℓ] at hx1
      split_ifs
      · exact key hx1
      · exact hx1

/-- `0` lies in the dual Selmer group for every pairing `P`.
Catalogue: nt-def-dual-selmer-group. -/
theorem zero_mem_dualSelmerGroupTypeSigma (S : Finset ℕ) (P) :
    0 ∈ dualSelmerGroupTypeSigma ℓ ι ρ hAℓ hB hBℓ S (A := A) P := by
  refine ⟨⟨0, map_zero _, fun σ ↦ ?_⟩, fun p _ _ ↦ ?_, 0, 0, map_zero _, fun σ ↦ ?_,
    fun x _ ↦ ?_⟩
  · erw [map_zero]
    exact trace_zero (Fin 2) R
  · split_ifs
    · exact zero_mem _
    · exact zero_mem _
  · erw [map_zero, map_zero]
    rfl
  · rw [map_zero]
    exact map_zero (P x)

/-- At `p ∈ Σ ∖ {ℓ}` the dual condition is `L_{Σ,p}^⊥ = 0`: classes of the dual Selmer group
restrict to `0` on `G_p` (the Selmer group imposes nothing there).
Catalogue: nt-def-dual-selmer-group. -/
theorem restriction_eq_zero_of_mem_dualSelmerGroupTypeSigma {S : Finset ℕ} (P)
    {c : inhomogeneousCohomology (adjointTwist ρ ε[_, AlgebraicClosure ℚ, ℓ, R]) hB 1}
    (hc : c ∈ dualSelmerGroupTypeSigma ℓ ι ρ hAℓ hB hBℓ S (A := A) P) (p : ℕ) [Fact p.Prime]
    (hpS : p ∈ S) (hp : p ≠ ℓ) :
    (restriction _ hB (decompositionGroup p (ι p)) 1).hom c = 0 := by
  have h := hc.2.1 p hp
  rw [if_pos hpS] at h
  exact h

end Rat

namespace Rat

/-- The places `ι p = IsAlgClosed.lift : ℚ̄ → ℚ̄_p` (helper for the degenerate witness). -/
def placesLift (p : ℕ) [Fact p.Prime] : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p :=
  IsAlgClosed.lift

/-- Degenerate witness: `Q = ∅`, `ξ_Q = 1`, for `ρ = 1 : G_ℚ → GL_2(ℤ_2)`.
Catalogue: nt-def-taylor-wiles-deformation-character-q. -/
def taylorWilesDeformationCharacter_empty :
    TaylorWilesDeformationCharacter placesLift ∅
      (1 : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 2) ℤ_[2]) fun _ ↦ 1 where
  localChar q _ hq := absurd hq (Finset.notMem_empty q)
  toMonoidHom := 1
  isDiagonal q _ hq := absurd hq (Finset.notMem_empty q)
  residue_frob q _ hq := absurd hq (Finset.notMem_empty q)
  unramified _ _ _ _ _ := rfl
  eq_on_inertia q _ hq := absurd hq (Finset.notMem_empty q)
  continuous_localChar q _ hq := absurd hq (Finset.notMem_empty q)
  continuous_toMonoidHom := @continuous_const _ _ _ (maximalIdeal ℤ_[2]).adicTopology 1

end Rat

namespace TypeSigmaSanity

open Rat (placesLift)
open scoped Valued

section RootsOfUnity

variable {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime]

/-- A root of unity in `ℚ̄_p` has norm `1`. -/
theorem norm_eq_one_of_pow_eq_one {ω : PadicAlgCl p} {N : ℕ} (hN : N ≠ 0) (h : ω ^ N = 1) :
    ‖ω‖ = 1 := by
  have := congrArg norm h
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).mp this

/-- `‖ω^i - 1‖ ≤ ‖ω - 1‖` for `‖ω‖ ≤ 1`. -/
theorem norm_pow_sub_one_le {ω : PadicAlgCl p} (hω : ‖ω‖ ≤ 1) (i : ℕ) :
    ‖ω ^ i - 1‖ ≤ ‖ω - 1‖ := by
  rw [← mul_geom_sum, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦ ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hω

/-- An `ℓ`-th root of unity congruent to `1` modulo `𝔪_{ℚ̄_p}`, `p ≠ ℓ`, is `1`. -/
theorem eq_one_of_pow_prime {ω : PadicAlgCl p} (hpℓ : p ≠ ℓ) (hω : ω ^ ℓ = 1)
    (h : ‖ω - 1‖ < 1) : ω = 1 := by
  by_contra hne
  have hℓ0 : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
  have hn1 : ‖ω‖ ≤ 1 := (norm_eq_one_of_pow_eq_one hℓ0 hω).le
  have hsum : ∑ i ∈ Finset.range ℓ, ω ^ i = 0 := by
    have := geom_sum_mul ω ℓ
    rw [hω, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)
  have hle : ‖∑ i ∈ Finset.range ℓ, (ω ^ i - 1)‖ ≤ ‖ω - 1‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun i _ ↦ norm_pow_sub_one_le hn1 i
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    zero_sub, norm_neg] at hle
  have h1 : ‖(ℓ : PadicAlgCl p)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends,
      Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes (Fact.out) (Fact.out)).mpr hpℓ
  linarith

/-- An `ℓ^n`-th root of unity congruent to `1` modulo `𝔪_{ℚ̄_p}`, `p ≠ ℓ`, is `1`. -/
theorem eq_one_of_pow_prime_pow {ω : PadicAlgCl p} (hpℓ : p ≠ ℓ) (n : ℕ) (hω : ω ^ ℓ ^ n = 1)
    (h : ‖ω - 1‖ < 1) : ω = 1 := by
  induction n generalizing ω with
  | zero => simpa using hω
  | succ n ih =>
    have hℓ0 : ℓ ^ (n + 1) ≠ 0 := pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero
    have hn1 : ‖ω‖ ≤ 1 := (norm_eq_one_of_pow_eq_one hℓ0 hω).le
    refine eq_one_of_pow_prime hpℓ (ih ?_ ((norm_pow_sub_one_le hn1 ℓ).trans_lt h)) h
    rw [← pow_mul, ← pow_succ']
    exact hω

/-- Elements of `𝔪_{ℚ̄_p}` have norm `< 1`. -/
theorem norm_lt_one_of_mem_maximalIdeal {x : 𝒪[PadicAlgCl p]} (hx : x ∈ maximalIdeal _) :
    ‖(x : PadicAlgCl p)‖ < 1 := by
  have hx1 : ‖(x : PadicAlgCl p)‖ ≤ 1 := by
    have h : ‖(x : PadicAlgCl p)‖₊ ≤ 1 := x.2
    exact_mod_cast h
  refine lt_of_le_of_ne hx1 fun heq ↦ ?_
  have hx0 : (x : PadicAlgCl p) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at heq; exact zero_ne_one heq
  have hy : ‖(x : PadicAlgCl p)⁻¹‖₊ ≤ 1 := by
    rw [nnnorm_inv, ← NNReal.coe_le_coe, NNReal.coe_inv, coe_nnnorm, heq, inv_one,
      NNReal.coe_one]
  let y : 𝒪[PadicAlgCl p] := ⟨(x : PadicAlgCl p)⁻¹, hy⟩
  have hxy : x * y = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
  exact (mem_maximalIdeal _).mp hx ⟨⟨x, y, hxy, by rw [mul_comm]; exact hxy⟩, rfl⟩

/-- Two `ℓ^n`-th roots of unity of `ℚ̄_p`, `p ≠ ℓ`, congruent modulo `𝔪_{ℚ̄_p}`, are equal. -/
theorem eq_of_norm_sub_lt (hpℓ : p ≠ ℓ) (n : ℕ) {u w : PadicAlgCl p} (hu : u ^ ℓ ^ n = 1)
    (hw : w ^ ℓ ^ n = 1) (h : ‖w - u‖ < 1) : w = u := by
  have hℓn : ℓ ^ n ≠ 0 := pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero
  have hu1 : ‖u‖ = 1 := norm_eq_one_of_pow_eq_one hℓn hu
  have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu1; exact zero_ne_one hu1
  have hω : (w * u⁻¹) ^ ℓ ^ n = 1 := by rw [mul_pow, hw, inv_pow, hu, inv_one, mul_one]
  have hωn : ‖w * u⁻¹ - 1‖ < 1 := by
    rwa [show w * u⁻¹ - 1 = (w - u) * u⁻¹ by field_simp, norm_mul, norm_inv, hu1,
      inv_one, mul_one]
  have := eq_one_of_pow_prime_pow hpℓ n hω hωn
  rwa [mul_inv_eq_one₀ hu0] at this

/-- A root of unity of `ℚ̄_p`, seen in `𝒪_{ℚ̄_p}`. -/
def integerOfPowEqOne {u : PadicAlgCl p} {N : ℕ} (hN : N ≠ 0) (hu : u ^ N = 1) :
    𝒪[PadicAlgCl p] :=
  ⟨u, show ‖u‖₊ ≤ 1 by
    rw [← NNReal.coe_le_coe, coe_nnnorm, norm_eq_one_of_pow_eq_one hN hu, NNReal.coe_one]⟩

/-- `σ ∈ I_p`, `p ≠ ℓ`, fixes every `ℓ^n`-th root of unity. -/
theorem fix_of_mem_inertiaGroup (hpℓ : p ≠ ℓ) {σ : Gal(AlgebraicClosure ℚ/ℚ)}
    (hσ : σ ∈ Rat.inertiaGroup p (placesLift p)) (n : ℕ) (t : AlgebraicClosure ℚ)
    (ht : t ^ ℓ ^ n = 1) : σ t = t := by
  obtain ⟨τ, hτ, e⟩ := hσ
  apply (placesLift p).toRingHom.injective
  change placesLift p (σ t) = placesLift p t
  rw [e]
  set u := placesLift p t
  have hu : u ^ ℓ ^ n = 1 := by rw [← map_pow, ht, map_one]
  let x := integerOfPowEqOne (pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero) hu
  have hτ' : τ ∈ (maximalIdeal 𝒪[PadicAlgCl p]).inertia Gal(PadicAlgCl p/ℚ_[p]) := hτ
  have hm : τ • x - x ∈ maximalIdeal 𝒪[PadicAlgCl p] := AddSubgroup.mem_inertia.mp hτ' x
  have hlt := norm_lt_one_of_mem_maximalIdeal hm
  rw [AddSubgroupClass.coe_sub] at hlt
  have h3 : ((τ • x : 𝒪[PadicAlgCl p]) : PadicAlgCl p) = τ u := rfl
  rw [h3] at hlt
  exact eq_of_norm_sub_lt hpℓ n hu (by rw [← map_pow, hu, map_one]) hlt

/-- A Frobenius lift `σ` at `p ≠ ℓ` acts on the `ℓ^n`-th roots of unity by `t ↦ t^p`: in the
residue field `σ` is `x ↦ x^p`, and distinct `ℓ^n`-th roots of unity stay distinct mod `𝔪`. -/
theorem apply_eq_pow_of_mem_frobeniusSet (hpℓ : p ≠ ℓ) {σ : Gal(AlgebraicClosure ℚ/ℚ)}
    (hσ : σ ∈ Rat.frobeniusSet p (placesLift p)) (n : ℕ) (t : AlgebraicClosure ℚ)
    (ht : t ^ ℓ ^ n = 1) : σ t = t ^ p := by
  obtain ⟨τ, hτ, e⟩ := hσ
  apply (placesLift p).toRingHom.injective
  change placesLift p (σ t) = placesLift p (t ^ p)
  rw [e, map_pow]
  set u := placesLift p t
  have hu : u ^ ℓ ^ n = 1 := by rw [← map_pow, ht, map_one]
  have hℓn : ℓ ^ n ≠ 0 := pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero
  let x := integerOfPowEqOne hℓn hu
  have hres : residue _ (τ • x) = residue _ (x ^ p) := by
    rw [IsLocalRing.ResidueField.residue_smul, map_pow]
    exact hτ (residue _ x)
  have hm : τ • x - x ^ p ∈ maximalIdeal 𝒪[PadicAlgCl p] := Ideal.Quotient.eq.mp hres
  have hlt := norm_lt_one_of_mem_maximalIdeal hm
  rw [AddSubgroupClass.coe_sub] at hlt
  have h3 : ((τ • x : 𝒪[PadicAlgCl p]) : PadicAlgCl p) = τ u := rfl
  have h4 : ((x ^ p : 𝒪[PadicAlgCl p]) : PadicAlgCl p) = u ^ p := rfl
  rw [h3, h4] at hlt
  refine eq_of_norm_sub_lt hpℓ n ?_ (by rw [← map_pow, hu, map_one]) hlt
  rw [← pow_mul, mul_comm, pow_mul, hu, one_pow]

end RootsOfUnity

open IntermediateField in
/-- The elements of `Gal(L/F)` fixing every `n`-th root of unity contain an open subgroup
(the fixer of `F(ζ_n)`). -/
theorem exists_isOpen_fix_pow_eq_one (F L : Type) [Field F] [Field L] [Algebra F L] (n : ℕ)
    [NeZero n] [HasEnoughRootsOfUnity L n] :
    ∃ H : Subgroup Gal(L/F), IsOpen (H : Set Gal(L/F)) ∧
      ∀ σ ∈ H, ∀ t : L, t ^ n = 1 → σ t = t := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L n
  have : FiniteDimensional F F⟮ζ⟯ :=
    adjoin.finiteDimensional ((hζ.isIntegral (Nat.pos_of_neZero n)).tower_top)
  refine ⟨F⟮ζ⟯.fixingSubgroup, F⟮ζ⟯.fixingSubgroup_isOpen, fun σ hσ t ht ↦ ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one ht
  exact hσ ⟨ζ ^ i, pow_mem (mem_adjoin_simple_self F ζ) _⟩

open scoped Pointwise in
/-- A function on a topological group invariant under right translation by an open subgroup is
continuous (it is locally constant). -/
theorem continuous_of_mul_right_eq {G X : Type} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [TopologicalSpace X] (f : G → X) (H : Subgroup G)
    (hH : IsOpen (H : Set G)) (hf : ∀ g, ∀ h ∈ H, f (g * h) = f g) : Continuous f := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open f).2 fun g ↦
    ⟨g • (H : Set G), hH.leftCoset g, ⟨1, H.one_mem, mul_one g⟩, ?_⟩)
  rintro _ ⟨h, hh, rfl⟩
  exact hf g h hh

/-- For `u ∈ (ℤ/n)^×` some `σ ∈ G_ℚ` acts on `μ_n` by `t ↦ t^u` (the lift to `ℚ̄` of
`ζ_n ↦ ζ_n^u ∈ Gal(ℚ(ζ_n)/ℚ)`, `Φ_n` being irreducible over `ℚ`). -/
theorem exists_gal_pow (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) :
    ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), ∀ t : AlgebraicClosure ℚ, t ^ n = 1 →
      σ t = t ^ (u : ZMod n).val := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) n
  obtain ⟨K, hK⟩ : ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ),
      IsCyclotomicExtension {n} ℚ K := ⟨_, hζ.intermediateField_adjoin_isCyclotomicExtension ℚ⟩
  have : Normal ℚ (AlgebraicClosure ℚ) := IsAlgClosure.normal ℚ _
  have hirr := Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_neZero n)
  set τ : Gal(K/ℚ) := (IsCyclotomicExtension.autEquivPow K hirr).symm u
  have hμ := IsCyclotomicExtension.zeta_spec n ℚ K
  have hτ : τ (IsCyclotomicExtension.zeta n ℚ K) =
      IsCyclotomicExtension.zeta n ℚ K ^ (u : ZMod n).val := by
    rw [← hμ.autToPow_spec ℚ τ]
    have h := (IsCyclotomicExtension.autEquivPow K hirr).apply_symm_apply u
    rw [IsCyclotomicExtension.autEquivPow_apply] at h
    have h' : hμ.autToPow ℚ τ = u := h
    rw [h']
  have hm := hμ.map_of_injective (algebraMap K (AlgebraicClosure ℚ)).injective
  refine ⟨τ.liftNormal (AlgebraicClosure ℚ), fun t ht ↦ ?_⟩
  obtain ⟨i, -, rfl⟩ := hm.eq_pow_of_pow_eq_one ht
  rw [map_pow, AlgEquiv.liftNormal_commutes, hτ, map_pow, ← pow_mul, ← pow_mul, mul_comm]

/-- The mod-`n` cyclotomic character `G_ℚ → (ℤ/n)^×` is `a` at `σ` when `σ t = t^a` on `μ_n`. -/
theorem modularCyclotomicCharacter_eq (n : ℕ) [NeZero n] {σ : Gal(AlgebraicClosure ℚ/ℚ)}
    (a : ZMod n) (h : ∀ t : AlgebraicClosure ℚ, t ^ n = 1 → σ t = t ^ a.val) :
    (modularCyclotomicCharacter (AlgebraicClosure ℚ)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ n)
      (MulSemiringAction.toRingAut Gal(AlgebraicClosure ℚ/ℚ) _ σ) : ZMod n) = a := by
  refine (modularCyclotomicCharacter.unique (hc := fun t ht ↦ ?_) ..).symm
  exact h _ (by rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ht, Units.val_one])

/-- `7` is prime. -/
theorem fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- `3` is prime. -/
theorem fact_prime_three : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- `1 < 9`: `ℤ/9` is nontrivial. -/
theorem fact_one_lt_nine : Fact (1 < 9) := ⟨by norm_num⟩

attribute [local instance] fact_prime_seven fact_prime_three fact_one_lt_nine

/-- `ℤ/9` is a local ring, with residue field `𝔽_3`. -/
theorem isLocalRing_zmod_nine : IsLocalRing (ZMod 9) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ by
    have h : ∀ a : ZMod 9, (∃ b, a * b = 1) ∨ ∃ b, (1 - a) * b = 1 := by decide
    rcases h a with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact Or.inl (IsUnit.of_mul_eq_one _ hb)
    · exact Or.inr (IsUnit.of_mul_eq_one _ hb)

attribute [local instance] isLocalRing_zmod_nine

/-- The values of the cubic character `(ℤ/7)^× → μ_3(ℤ/9) = {1, 4, 7}`, `3 ↦ 4`. -/
def cubeTable (x : ZMod 7) : ZMod 9 :=
  if x = 1 ∨ x = 6 then 1 else if x = 3 ∨ x = 4 then 4 else if x = 0 then 0 else 7

/-- The cubic character `(ℤ/7)^× → (ℤ/9)^×`, `3 ↦ 4`. -/
def cubeChar : (ZMod 7)ˣ →* (ZMod 9)ˣ where
  toFun u := ⟨cubeTable u, cubeTable ↑u⁻¹,
    (by have h : ∀ x y : ZMod 7, x * y = 1 → cubeTable x * cubeTable y = 1 := by decide
        exact h _ _ u.mul_inv),
    (by have h : ∀ x y : ZMod 7, y * x = 1 → cubeTable x * cubeTable y = 1 := by decide
        exact h _ _ u.mul_inv)⟩
  map_one' := Units.ext (by decide)
  map_mul' u v := Units.ext (by
    have h : ∀ x y : ZMod 7, x ≠ 0 → y ≠ 0 → cubeTable (x * y) = cubeTable x * cubeTable y := by
      decide
    exact h _ _ u.ne_zero v.ne_zero)

/-- `ψ : Δ_7 → (ℤ/9)^×` for `ℓ = 3`, induced by `cubeChar`. -/
def cubeCharΔ : Rat.taylorWilesGroup 3 7 →* (ZMod 9)ˣ :=
  QuotientGroup.lift _ cubeChar (by
    have h : ∀ x : ZMod 7, x ≠ 0 → cubeTable x ^ 3 = 1 := by decide
    rintro _ ⟨y, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow,
      show 3 ^ (7 - 1) = 3 * 243 by norm_num, pow_mul]
    have h3 : cubeChar y ^ 3 = 1 :=
      Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h _ y.ne_zero)
    rw [h3, one_pow])

/-- `ξ_Q = ψ ∘ χ_7 : G_ℚ → Δ_7 → μ_3(ℤ/9)`, the cubic character of conductor `7`, factoring
through the Taylor–Wiles character `χ_Q` for `ℓ = 3`, `Q = {7}`.
Catalogue: nt-def-taylor-wiles-deformation-character-q. -/
def xiQ : Gal(AlgebraicClosure ℚ/ℚ) →* (ZMod 9)ˣ :=
  cubeCharΔ.comp (Rat.taylorWilesCharacter 3 7)

/-- `ξ_Q(σ) = 1` when `σ` fixes `μ_7`. -/
theorem xiQ_eq_one_of_fix {σ : Gal(AlgebraicClosure ℚ/ℚ)}
    (h : ∀ t : AlgebraicClosure ℚ, t ^ 7 = 1 → σ t = t) : xiQ σ = 1 := by
  rw [xiQ, MonoidHom.comp_apply, Rat.taylorWilesCharacter_eq_one 7 σ h, map_one]

/-- Every value of `ξ_Q` is `≡ 1 mod 3`: `ξ̄_Q = 1`.
Catalogue: nt-def-taylor-wiles-deformation-character-q. -/
theorem residue_xiQ (σ : Gal(AlgebraicClosure ℚ/ℚ)) :
    residue (ZMod 9) (xiQ σ : ZMod 9) = 1 := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Rat.taylorWilesCharacter 3 7 σ)
  have hx : (xiQ σ : ZMod 9) = cubeTable a := by
    rw [xiQ, MonoidHom.comp_apply, ← ha, cubeCharΔ, QuotientGroup.lift_mk]
    rfl
  have h : ∀ x : ZMod 7, x ≠ 0 → (cubeTable x - 1) ^ 2 = 0 := by decide
  rw [hx, ← map_one (residue (ZMod 9))]
  refine Ideal.Quotient.eq.mpr ((mem_maximalIdeal _).mpr fun hu ↦ ?_)
  have h0 := (hu.pow 2)
  rw [h _ a.ne_zero, isUnit_zero_iff] at h0
  exact absurd h0 (by decide)

/-- `ξ_Q` is unramified at every `p ≠ 7`.
Catalogue: nt-def-taylor-wiles-deformation-character-q. -/
theorem xiQ_eq_one_of_mem_inertiaGroup {p : ℕ} [Fact p.Prime] (hp : p ≠ 7)
    {σ : Gal(AlgebraicClosure ℚ/ℚ)} (hσ : σ ∈ Rat.inertiaGroup p (placesLift p)) : xiQ σ = 1 :=
  xiQ_eq_one_of_fix fun t ht ↦ fix_of_mem_inertiaGroup (ℓ := 7) hp hσ 1 t (by rwa [pow_one])

/-- `ξ_Q` is nontrivial: for `σ` acting on `μ_7` by `t ↦ t^3`, `ξ_Q(σ) = ψ(3) = 4 ≠ 1`.
Catalogue: nt-def-taylor-wiles-deformation-character-q. -/
theorem xiQ_ne_one : xiQ ≠ 1 := by
  set u : (ZMod 7)ˣ := ZMod.unitOfCoprime 3 (by norm_num)
  obtain ⟨σ, hσ⟩ := exists_gal_pow 7 u
  have hu := Units.ext (modularCyclotomicCharacter_eq 7 (u : ZMod 7) hσ)
  have hx : (xiQ σ : ZMod 9) = 4 := by
    simp only [xiQ, Rat.taylorWilesCharacter, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
    rw [hu, cubeCharΔ, QuotientGroup.lift_mk]
    rfl
  intro h
  rw [h, MonoidHom.one_apply, Units.val_one] at hx
  exact absurd hx (by decide)

/-- `(ℤ/4)^× ≅ {±1} ⊂ (ℤ/9)^×`. -/
def signChar : (ZMod 4)ˣ →* (ZMod 9)ˣ where
  toFun u := if (u : ZMod 4) = 1 then 1 else -1
  map_one' := by decide
  map_mul' := by decide

/-- `η : G_ℚ → {±1} ⊂ (ℤ/9)^×`, the quadratic character of `ℚ(√-1)`: the mod-`4` cyclotomic
character followed by `(ℤ/4)^× ≅ {±1}`.
Catalogue: nt-def-taylor-wiles-deformation-character-q. -/
def eta : Gal(AlgebraicClosure ℚ/ℚ) →* (ZMod 9)ˣ :=
  signChar.comp ((modularCyclotomicCharacter (AlgebraicClosure ℚ)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ 4)).comp (MulSemiringAction.toRingAut _ _))

/-- `η(σ) = 1` when `σ` fixes `μ_4`. -/
theorem eta_eq_one_of_fix {σ : Gal(AlgebraicClosure ℚ/ℚ)}
    (h : ∀ t : AlgebraicClosure ℚ, t ^ 4 = 1 → σ t = t) : eta σ = 1 := by
  have h1 := modularCyclotomicCharacter_eq 4 (σ := σ) 1 fun t ht ↦ by
    rw [ZMod.val_one'' (by norm_num), pow_one]
    exact h t ht
  simp only [eta, MonoidHom.comp_apply, signChar, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [if_pos h1]

/-- `η(σ) = -1` when `σ` acts on `μ_4` by `t ↦ t^3`. -/
theorem eta_eq_neg_one_of_pow {σ : Gal(AlgebraicClosure ℚ/ℚ)}
    (h : ∀ t : AlgebraicClosure ℚ, t ^ 4 = 1 → σ t = t ^ 3) : eta σ = -1 := by
  have h3 := modularCyclotomicCharacter_eq 4 (σ := σ) 3 fun t ht ↦ h t ht
  simp only [eta, MonoidHom.comp_apply, signChar, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [h3, if_neg (by decide)]

/-- `(u, v) ↦ diag(u, v)`, `Rˣ × Rˣ → GL_2(R)`. -/
def diagHom (R : Type) [CommRing R] : Rˣ × Rˣ →* GL (Fin 2) R where
  toFun u := ⟨diagonal ![(u.1 : R), (u.2 : R)], diagonal ![((u.1⁻¹ : Rˣ) : R), ((u.2⁻¹ : Rˣ) : R)],
    by rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp,
    by rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- `ρ = diag(ξ_Q, η) : G_ℚ → GL_2(ℤ/9)`.
Catalogue: nt-def-taylor-wiles-deformation-character-q. -/
def twRep : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 2) (ZMod 9) :=
  (diagHom (ZMod 9)).comp (xiQ.prod eta)

/-- `ρ(σ) = diag(ξ_Q(σ), η(σ))`. -/
theorem twRep_val (σ : Gal(AlgebraicClosure ℚ/ℚ)) :
    (twRep σ : Matrix (Fin 2) (Fin 2) (ZMod 9)) =
      diagonal ![(xiQ σ : ZMod 9), (eta σ : ZMod 9)] := rfl

/-- `ρ̄ = ρ mod 3 : G_ℚ → GL_2(𝔽_3)` (`𝔽_3 = ResidueField (ℤ/9)`).
Catalogue: nt-def-taylor-wiles-deformation-character-q. -/
def twRepBar : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 2) (ResidueField (ZMod 9)) :=
  (Matrix.GeneralLinearGroup.map (residue (ZMod 9))).comp twRep

/-- `ρ̄(σ) = diag(ξ̄_Q(σ), η̄(σ)) = diag(1, η̄(σ))`. -/
theorem twRepBar_val (σ : Gal(AlgebraicClosure ℚ/ℚ)) :
    (twRepBar σ : Matrix (Fin 2) (Fin 2) (ResidueField (ZMod 9))) =
      diagonal ![1, residue (ZMod 9) (eta σ : ZMod 9)] := by
  ext i j
  rw [twRepBar, MonoidHom.comp_apply, Matrix.GeneralLinearGroup.map_apply, twRep_val]
  fin_cases i <;> fin_cases j <;> simp [residue_xiQ]

/-- `ρ̄` is unramified at `7`: `ξ̄_Q = 1`, and `η` is unramified away from `2`.
Catalogue: nt-def-taylor-wiles-deformation-character-q. -/
theorem twRepBar_eq_one_of_mem_inertiaGroup {σ : Gal(AlgebraicClosure ℚ/ℚ)}
    (hσ : σ ∈ Rat.inertiaGroup 7 (placesLift 7)) : twRepBar σ = 1 := by
  have he : eta σ = 1 := eta_eq_one_of_fix fun t ht ↦
    fix_of_mem_inertiaGroup (ℓ := 2) (by norm_num) hσ 2 t (by norm_num [ht])
  ext1
  rw [twRepBar_val, he, Units.val_one, map_one, Units.val_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `1 ≠ -1` in the residue field `𝔽_3` of `ℤ/9`.
Catalogue: nt-def-taylor-wiles-deformation-character-q. -/
theorem one_ne_neg_one_residueField : (1 : ResidueField (ZMod 9)) ≠ -1 := by
  intro h
  have h2 : residue (ZMod 9) 2 = 0 := by
    rw [show (2 : ZMod 9) = 1 + 1 by rfl, map_add, map_one]
    nth_rw 1 [h]
    exact neg_add_cancel 1
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff] at h2
  exact h2 (IsUnit.of_mul_eq_one (5 : ZMod 9) (by decide))

/-- For every Frobenius lift `σ` at `7`, `ρ̄(σ) = diag(1, -1)`: `ξ̄_Q = 1`, and `σ` acts on `μ_4`
by `t ↦ t^7 = t^3`, so `η(σ) = -1`. The eigenvalues `1 ≠ -1` of `ρ̄(Frob_7)` are distinct.
Catalogue: nt-def-taylor-wiles-deformation-character-q. -/
theorem twRepBar_frob {σ : Gal(AlgebraicClosure ℚ/ℚ)}
    (hσ : σ ∈ Rat.frobeniusSet 7 (placesLift 7)) :
    (twRepBar σ : Matrix (Fin 2) (Fin 2) (ResidueField (ZMod 9))) = diagonal ![1, -1] := by
  have he : eta σ = -1 := eta_eq_neg_one_of_pow fun t ht ↦ by
    rw [apply_eq_pow_of_mem_frobeniusSet (ℓ := 2) (by norm_num) hσ 2 t (by norm_num [ht]),
      show 7 = 4 + 3 by rfl, pow_add, ht, one_mul]
  rw [twRepBar_val, he, Units.val_neg, Units.val_one, map_neg, map_one]

/-- `7` is a Taylor–Wiles prime for `ρ̄ = diag(ξ̄_Q, η̄)` (`ℓ = 3`) as soon as a Frobenius lift at
`7` exists (the surjectivity of `PadicAlgCl.residueRep`, not proved here): `7 ≡ 1 mod 3`, `ρ̄`
is unramified at `7`, and `ρ̄(Frob_7) = diag(1, -1)` with `1 ≠ -1` in `𝔽_3`.
Catalogue: nt-def-taylor-wiles-deformation-character-q. -/
theorem isTaylorWilesPrime_seven (h : (Rat.frobeniusSet 7 (placesLift 7)).Nonempty) :
    Rat.IsTaylorWilesPrime 3 placesLift twRepBar 7 := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨inferInstance, by decide, fun _ hτ ↦ twRepBar_eq_one_of_mem_inertiaGroup hτ, σ, hσ,
    1, -1, one_ne_neg_one_residueField, ?_, ?_⟩ <;>
  rw [twRepBar_frob hσ]
  · rw [trace_fin_two, diagonal_apply_eq, diagonal_apply_eq]
    rfl
  · rw [det_diagonal, Fin.prod_univ_two]
    rfl

/-- An example of `Rat.TaylorWilesDeformationCharacter` at a Taylor–Wiles prime: `ℓ = 3`,
`Q = {7}` (`7 ≡ 1 mod 3`), `R = ℤ/9`, `ρ = diag(ξ_Q, η)` with `ξ_Q = ψ ∘ χ_7` the cubic
character of conductor `7` (nontrivial, `xiQ_ne_one`) and `η` the quadratic character of
`ℚ(√-1)`; `ρ̄ = diag(1, η̄)` is unramified at `7` and `ρ̄(Frob_7) = diag(1, -1)` has distinct
eigenvalues (`twRepBar_eq_one_of_mem_inertiaGroup`, `twRepBar_frob`). `α_7 = 1`,
`ξ_{7,Q} = ξ_Q ∘ r_7`, and `g = 1` diagonalises `ρ|_{G_7} = diag(ξ_{7,Q}, η ∘ r_7)`.
Catalogue: nt-def-taylor-wiles-deformation-character-q. -/
def taylorWilesDeformationCharacter_seven :
    Rat.TaylorWilesDeformationCharacter placesLift ({7} : Finset ℕ) twRep fun _ ↦ 1 where
  localChar q _ _ := xiQ.comp (Rat.localRestriction q (placesLift q))
  toMonoidHom := xiQ
  isDiagonal q _ _ := ⟨1, fun σ ↦ eta (Rat.localRestriction q (placesLift q) σ), fun σ ↦ by
    rw [inv_one, one_mul, mul_one, twRep_val]
    rfl⟩
  residue_frob q _ _ σ _ := residue_xiQ _
  unramified p _ hp σ hσ := xiQ_eq_one_of_mem_inertiaGroup (by simpa using hp) hσ
  eq_on_inertia _ _ _ _ _ := rfl
  continuous_localChar q _ _ := by
    let _ : TopologicalSpace (ZMod 9) := (maximalIdeal (ZMod 9)).adicTopology
    show Continuous _
    obtain ⟨H, hH, hfix⟩ := exists_isOpen_fix_pow_eq_one ℚ_[q] (PadicAlgCl q) 7
    refine continuous_of_mul_right_eq _ H hH fun g h hh ↦ ?_
    have h1 : xiQ (Rat.localRestriction q (placesLift q) h) = 1 := xiQ_eq_one_of_fix fun t ht ↦ by
      apply (placesLift q).toRingHom.injective
      change placesLift q (Rat.localRestriction q (placesLift q) h t) = placesLift q t
      rw [Rat.localRestriction_commutes]
      exact hfix h hh _ (by rw [← map_pow, ht, map_one])
    simp only [MonoidHom.comp_apply, map_mul, h1, mul_one]
  continuous_toMonoidHom := by
    let _ : TopologicalSpace (ZMod 9) := (maximalIdeal (ZMod 9)).adicTopology
    show Continuous _
    obtain ⟨H, hH, hfix⟩ := exists_isOpen_fix_pow_eq_one ℚ (AlgebraicClosure ℚ) 7
    refine continuous_of_mul_right_eq _ H hH fun g h hh ↦ ?_
    simp only [map_mul, xiQ_eq_one_of_fix (hfix h hh), mul_one]

/-- `ρ = 1 ⊕ ξ_Q : G_ℚ → GL_2(ℤ/9)`, with trivial reduction `ρ̄ = 1`. -/
def oneXiRep : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 2) (ZMod 9) :=
  (diagHom (ZMod 9)).comp ((1 : Gal(AlgebraicClosure ℚ/ℚ) →* (ZMod 9)ˣ).prod xiQ)

/-- `(0, 1; 1, 0) ∈ GL_2(ℤ/9)`. -/
def swapGL : GL (Fin 2) (ZMod 9) :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [one_fin_two], by simp [one_fin_two]⟩

/-- Away from a Taylor–Wiles prime `ξ_Q` is not unique: for `ρ = 1 ⊕ ξ_Q`, whose reduction is
trivial (so `α_7 = 1` is a double eigenvalue of `ρ̄(Frob_7)`), both `ξ_Q` and `1` satisfy every
law with `α_7 = 1`, and `ξ_Q ≠ 1`.
Catalogue: nt-def-taylor-wiles-deformation-character-q. -/
theorem exists_ne_of_oneXiRep :
    ∃ T T' : Rat.TaylorWilesDeformationCharacter placesLift ({7} : Finset ℕ) oneXiRep
      fun _ ↦ 1, T.toMonoidHom ≠ T'.toMonoidHom := by
  refine ⟨{ localChar q _ _ := xiQ.comp (Rat.localRestriction q (placesLift q))
            toMonoidHom := xiQ
            isDiagonal q _ _ := ⟨swapGL, fun _ ↦ 1, fun σ ↦ by
              rw [Units.val_mul, Units.val_mul]
              change !![0, 1; 1, 0] * diagonal ![1, _] * !![0, 1; 1, 0] = _
              rw [diagonal_vec2, diagonal_vec2]
              simp⟩
            residue_frob q _ _ σ _ := residue_xiQ _
            unramified p _ hp σ hσ := xiQ_eq_one_of_mem_inertiaGroup (by simpa using hp) hσ
            eq_on_inertia _ _ _ _ _ := rfl
            continuous_localChar q _ hq :=
              taylorWilesDeformationCharacter_seven.continuous_localChar q hq
            continuous_toMonoidHom :=
              taylorWilesDeformationCharacter_seven.continuous_toMonoidHom },
    { localChar _ _ _ := 1
      toMonoidHom := 1
      isDiagonal q _ _ := ⟨1, fun σ ↦ xiQ (Rat.localRestriction q (placesLift q) σ), fun σ ↦ by
        rw [inv_one, one_mul, mul_one]
        rfl⟩
      residue_frob _ _ _ _ _ := by rw [MonoidHom.one_apply, Units.val_one, map_one]
      unramified _ _ _ _ _ := rfl
      eq_on_inertia _ _ _ _ _ := rfl
      continuous_localChar _ _ _ :=
        @continuous_const _ _ _ (maximalIdeal (ZMod 9)).adicTopology 1
      continuous_toMonoidHom := @continuous_const _ _ _ (maximalIdeal (ZMod 9)).adicTopology 1 },
    xiQ_ne_one⟩

end TypeSigmaSanity

namespace TypeSigmaSanity

namespace OneCyc

section Plumbing

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- On `ℤ_ℓ` the `𝔪`-adic topology is the `ℓ`-adic (metric) topology. -/
theorem adicTopology_padicInt :
    (maximalIdeal ℤ_[ℓ]).adicTopology = (inferInstance : TopologicalSpace ℤ_[ℓ]) := by
  have key : ∀ n : ℕ, ((maximalIdeal ℤ_[ℓ] ^ n : Ideal ℤ_[ℓ]) : Set ℤ_[ℓ]) =
      Metric.closedBall 0 ((ℓ : ℝ) ^ (-(n : ℤ))) := by
    intro n; ext x
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, SetLike.mem_coe,
      ← PadicInt.norm_le_pow_iff_mem_span_pow, Metric.mem_closedBall, dist_zero_right]
  have hadic : IsAdic (maximalIdeal ℤ_[ℓ]) := by
    rw [isAdic_iff]
    refine ⟨fun n ↦ ?_, fun s hs ↦ ?_⟩
    · rw [key]
      exact IsUltrametricDist.isOpen_closedBall _
        (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero))
    · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
      obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt ℓ hε
      exact ⟨n, (key n).symm ▸ (Metric.closedBall_subset_ball hn).trans hball⟩
  exact hadic.symm

/-- `{x | x 0 = 0}` is closed in `ℤ_ℓ²` for the `𝔪`-adic topology. -/
theorem isClosed_padicInt : letI : TopologicalSpace ℤ_[ℓ] := (maximalIdeal ℤ_[ℓ]).adicTopology
    IsClosed {x : Fin 2 → ℤ_[ℓ] | x 0 = 0} := by
  rw [adicTopology_padicInt]
  exact isClosed_eq (continuous_apply 0) continuous_const

/-- `{x | x 0 = 0}` is closed in `𝔽_ℓ²` for the (discrete) `𝔪`-adic topology. -/
theorem isClosed_residueField :
    letI : TopologicalSpace (ResidueField ℤ_[ℓ]) := (maximalIdeal _).adicTopology
    IsClosed {x : Fin 2 → ResidueField ℤ_[ℓ] | x 0 = 0} := by
  have hbot : (maximalIdeal (ResidueField ℤ_[ℓ])).adicTopology = ⊥ := by
    let _ : TopologicalSpace (ResidueField ℤ_[ℓ]) := ⊥
    have : DiscreteTopology (ResidueField ℤ_[ℓ]) := ⟨rfl⟩
    rw [maximalIdeal_eq_bot]
    exact (is_bot_adic_iff.mpr this).symm
  rw [hbot]
  let _ : TopologicalSpace (ResidueField ℤ_[ℓ]) := ⊥
  have : DiscreteTopology (ResidueField ℤ_[ℓ]) := ⟨rfl⟩
  exact isClosed_discrete _

/-- `ℤ_ℓ` is an object of `C_{ℤ_ℓ}`. -/
theorem isCompleteLocalNoetherian_padicInt : Algebra.IsCompleteLocalNoetherian ℤ_[ℓ] ℤ_[ℓ] where
  isLocalRing := inferInstance
  isNoetherianRing := inferInstance
  isAdicComplete := inferInstance
  surjective_residue y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨a, rfl⟩

end Plumbing

/-- `u ↦ diag(1, u)`, `Rˣ → GL_2(R)`. -/
def diagOneHom (R : Type) [CommRing R] : Rˣ →* GL (Fin 2) R where
  toFun u := ⟨diagonal ![1, (u : R)], diagonal ![1, ((u⁻¹ : Rˣ) : R)],
    by rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp,
    by rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The `ℓ`-adic cyclotomic character `ε : G_ℚ → ℤ_ℓ^×`. -/
abbrev cyc : Gal(AlgebraicClosure ℚ/ℚ) →* ℤ_[ℓ]ˣ :=
  (cyclotomicCharacter (AlgebraicClosure ℚ) ℓ).comp (MulSemiringAction.toRingAut _ _)

/-- `ρ_R = 1 ⊕ ε_R : G_ℚ → GL_2(R)`, `σ ↦ diag(1, ε(σ))` with `ε` pushed to `R`. -/
def rep (R : Type) [CommRing R] [Algebra ℤ_[ℓ] R] : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 2) R :=
  (diagOneHom R).comp ((Units.map (algebraMap ℤ_[ℓ] R).toMonoidHom).comp (cyc ℓ))

theorem rep_val (R : Type) [CommRing R] [Algebra ℤ_[ℓ] R] (σ : Gal(AlgebraicClosure ℚ/ℚ)) :
    (rep ℓ R σ : Matrix (Fin 2) (Fin 2) R) =
      diagonal ![1, algebraMap ℤ_[ℓ] R (cyc ℓ σ : ℤ_[ℓ])] := rfl

/-- `ε(r(σ)) = ε_{ℚ_ℓ}(σ)` for `σ ∈ G_{ℚ_ℓ}`.
Catalogue: nt-def-semi-stable-galois-representation. -/
theorem cyc_localRestriction (σ : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) :
    cyc ℓ (Rat.localRestriction ℓ (Rat.placesLift ℓ) σ) =
      cyclotomicCharacter (PadicAlgCl ℓ) ℓ (MulSemiringAction.toRingAut _ _ σ) := by
  ext1
  refine PadicInt.ext_of_toZModPow.mp fun n ↦ ?_
  rw [MonoidHom.comp_apply, cyclotomicCharacter.toZModPow, cyclotomicCharacter.toZModPow]
  refine (modularCyclotomicCharacter.unique (hc := fun t ht ↦ ?_) ..).symm
  apply (Rat.placesLift ℓ).toRingHom.injective
  have ht' : Units.map (Rat.placesLift ℓ).toRingHom.toMonoidHom t ∈ rootsOfUnity (ℓ ^ n) _ := by
    rw [mem_rootsOfUnity] at ht ⊢
    rw [← map_pow, ht, map_one]
  have h := modularCyclotomicCharacter.spec (PadicAlgCl ℓ)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (PadicAlgCl ℓ) (ℓ ^ n))
    (MulSemiringAction.toRingAut _ _ σ) ht'
  change Rat.placesLift ℓ (Rat.localRestriction ℓ (Rat.placesLift ℓ) σ t) =
    Rat.placesLift ℓ (t ^ _)
  rw [Rat.localRestriction_commutes, map_pow]
  exact h

/-- `ε` is unramified at `p ≠ ℓ`: trivial on `I_p`. -/
theorem cyc_eq_one_of_mem_inertiaGroup {p : ℕ} [Fact p.Prime] (hpℓ : p ≠ ℓ)
    {σ : Gal(AlgebraicClosure ℚ/ℚ)} (hσ : σ ∈ Rat.inertiaGroup p (Rat.placesLift p)) :
    cyc ℓ σ = 1 := by
  have hfix : ∀ n, ∀ t : AlgebraicClosure ℚ, t ^ ℓ ^ n = 1 → σ t = t :=
    fun n t ht ↦ fix_of_mem_inertiaGroup hpℓ hσ n t ht
  ext1
  refine PadicInt.ext_of_toZModPow.mp fun n ↦ ?_
  rw [MonoidHom.comp_apply, cyclotomicCharacter.toZModPow, Units.val_one, map_one]
  refine (modularCyclotomicCharacter.unique (hc := fun t ht ↦ ?_) ..).symm
  rw [mem_rootsOfUnity] at ht
  have ht' : (t : AlgebraicClosure ℚ) ^ ℓ ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, ht]; rfl
  change σ t = _
  rw [hfix n _ ht']
  rcases n with _ | n
  · rw [pow_zero, pow_one] at ht'
    rw [ht', one_pow]
  · rw [ZMod.val_one'' (Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : ℓ.Prime).one_lt).ne',
      pow_one]

/-- `ρ_R` is trivial on `I_p`, `p ≠ ℓ`. -/
theorem rep_eq_one_of_mem_inertiaGroup (R : Type) [CommRing R] [Algebra ℤ_[ℓ] R] {p : ℕ}
    [Fact p.Prime] (hpℓ : p ≠ ℓ) {σ : Gal(AlgebraicClosure ℚ/ℚ)}
    (hσ : σ ∈ Rat.inertiaGroup p (Rat.placesLift p)) : rep ℓ R σ = 1 := by
  rw [rep, MonoidHom.comp_apply, MonoidHom.comp_apply, cyc_eq_one_of_mem_inertiaGroup ℓ hpℓ hσ,
    map_one, map_one]

/-- `ρ_R|_{G_ℓ}` is semi-stable (ordinary: `N = R e₂`, `I_ℓ` acting by `ε` on `N`, trivially on
`R² / N`) with `det = ε` on `I_ℓ`.
Catalogue: nt-def-semi-stable-galois-representation. -/
theorem isSemistableRep_rep (R : Type) [CommRing R] [IsLocalRing R] [Algebra ℤ_[ℓ] R]
    (hN : letI : TopologicalSpace R := (maximalIdeal R).adicTopology
      IsClosed {x : Fin 2 → R | x 0 = 0}) :
    PadicAlgCl.IsSemistableRep ((Units.map (algebraMap ℤ_[ℓ] ℤ_[ℓ]).toMonoidHom).comp
      ((cyclotomicCharacter (PadicAlgCl ℓ) ℓ).comp
        (MulSemiringAction.toRingAut Gal(PadicAlgCl ℓ/ℚ_[ℓ]) (PadicAlgCl ℓ))))
      ((rep ℓ R).comp (Rat.localRestriction ℓ (Rat.placesLift ℓ))) := by
  have hdiag : ∀ σ (x : Fin 2 → R), toRepresentation ℤ_[ℓ]
      ((rep ℓ R).comp (Rat.localRestriction ℓ (Rat.placesLift ℓ))) σ x =
      ![x 0, algebraMap ℤ_[ℓ] R (cyclotomicCharacter (PadicAlgCl ℓ) ℓ
        (MulSemiringAction.toRingAut _ _ σ) : ℤ_[ℓ]) * x 1] := by
    intro σ x
    ext i
    fin_cases i <;>
      simp [toRepresentation, rep_val, mulVec_diagonal, cyc_localRestriction]
  refine ⟨fun σ _ ↦ ?_, Or.inr ⟨LinearMap.ker (LinearMap.proj 0), hN, ?_, ?_, ?_⟩⟩
  · ext1
    simp [val_det_apply, rep_val, det_diagonal, Fin.prod_univ_two, cyc_localRestriction]
  · intro σ x hx
    rw [LinearMap.mem_ker, LinearMap.proj_apply] at hx ⊢
    rw [hdiag]
    simpa using hx
  · intro σ _ x hx
    rw [LinearMap.mem_ker, LinearMap.proj_apply] at hx
    rw [hdiag]
    ext i
    fin_cases i
    · simp [hx]
    · simp [Algebra.smul_def]
  · intro σ _ x
    rw [LinearMap.mem_ker, LinearMap.proj_apply, Pi.sub_apply, hdiag]
    simp

/-- `ρ̄ = 1 ⊕ ε̄` is semi-stable.
Catalogue: nt-def-semi-stable-galois-representation. -/
theorem isSemistableResidual_rep :
    Rat.IsSemistableResidual ℓ Rat.placesLift (rep ℓ (ResidueField ℤ_[ℓ])) where
  semistable := isSemistableRep_rep ℓ _ (isClosed_residueField ℓ)
  card_inertia_dvd p _ hp := by
    rw [(Subgroup.map_eq_bot_iff _).mpr fun σ hσ ↦
      rep_eq_one_of_mem_inertiaGroup ℓ _ hp hσ, Subgroup.card_bot]
    exact one_dvd _

/-- `ρ = 1 ⊕ ε : G_ℚ → GL_2(ℤ_ℓ)` is a lifting of `ρ̄ = 1 ⊕ ε̄` of type `{ℓ}`.
Catalogue: nt-def-deformation-of-type-wiles. -/
theorem isLiftingOfTypeSigma_rep :
    Rat.IsLiftingOfTypeSigma ℓ Rat.placesLift (rep ℓ (ResidueField ℤ_[ℓ])) {ℓ} (rep ℓ ℤ_[ℓ]) where
  isCompleteLocalNoetherian := isCompleteLocalNoetherian_padicInt ℓ
  continuous := by
    rw [adicTopology_padicInt]
    have hc := cyclotomicCharacter.continuous ℓ ℚ (AlgebraicClosure ℚ)
    refine Continuous.matrix_diagonal (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_const
    · exact Units.continuous_val.comp hc
  reduction g i j a ha := by
    have h : (rep ℓ (ResidueField ℤ_[ℓ]) g).val i j =
        residue ℤ_[ℓ] ((rep ℓ ℤ_[ℓ] g).val i j) := by
      fin_cases i <;> fin_cases j <;> simp [rep_val]
    rw [h] at ha
    exact Ideal.Quotient.eq.mp ha.symm
  det_eq g := by
    ext1
    simp [val_det_apply, rep_val, det_diagonal, Fin.prod_univ_two]
  semistable := isSemistableRep_rep ℓ _ (isClosed_padicInt ℓ)
  good h := absurd (Finset.mem_singleton_self ℓ) h
  unramified p _ _ hp _ σ hσ := rep_eq_one_of_mem_inertiaGroup ℓ _ hp hσ
  unipotent p _ _ hp := ⟨1, fun σ hσ ↦ by simp [rep_eq_one_of_mem_inertiaGroup ℓ _ hp hσ]⟩

/-- The residual model is not trivial: `ρ̄ = 1 ⊕ ε̄ ≠ 1` over `𝔽_3` (`ε̄(σ) = -1` for `σ` acting
on `μ_3` by `t ↦ t^{-1}`). -/
theorem rep_residueField_three_ne_one : rep 3 (ResidueField ℤ_[3]) ≠ 1 := by
  obtain ⟨σ, hσ⟩ := exists_gal_pow (3 ^ 1) (-1)
  have hc : ((-1 : (ZMod (3 ^ 1))ˣ) : ZMod (3 ^ 1)) = modularCyclotomicCharacter
      (AlgebraicClosure ℚ) (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ (3 ^ 1))
      (MulSemiringAction.toRingAut Gal(AlgebraicClosure ℚ/ℚ) _ σ) := by
    refine modularCyclotomicCharacter.unique (hc := fun t ht ↦ ?_) ..
    have ht' : (t : AlgebraicClosure ℚ) ^ 3 ^ 1 = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ht, Units.val_one]
    exact hσ _ ht'
  have h1 : PadicInt.toZModPow 1 (cyc 3 σ : ℤ_[3]) =
      ((-1 : (ZMod (3 ^ 1))ˣ) : ZMod (3 ^ 1)) := by
    rw [MonoidHom.comp_apply, cyclotomicCharacter.toZModPow]
    exact hc.symm
  intro h
  have h11 := congrArg (fun f ↦ (f σ : Matrix (Fin 2) (Fin 2) (ResidueField ℤ_[3])) 1 1) h
  simp only [rep_val, MonoidHom.one_apply, Units.val_one] at h11
  have h11' : residue ℤ_[3] (cyc 3 σ : ℤ_[3]) = residue ℤ_[3] 1 := by
    simpa using h11
  have hker : maximalIdeal ℤ_[3] = RingHom.ker (PadicInt.toZModPow (p := 3) 1) := by
    rw [PadicInt.ker_toZModPow, pow_one, PadicInt.maximalIdeal_eq_span_p]
  have hm := Ideal.Quotient.eq.mp h11'
  rw [hker, RingHom.mem_ker, map_sub, h1, map_one] at hm
  exact absurd hm (by decide)

end OneCyc

/-- MODEL of `Rat.IsSemistableResidual`: `ρ̄ = 1 ⊕ ε̄ : G_ℚ → GL_2(𝔽_3)` (`k = ResidueField ℤ_3`),
the reduction of `ℤ_3 ⊕ ℤ_3(1)`: ordinary at `3`, unramified at every `p ≠ 3`, nontrivial
(`OneCyc.rep_residueField_three_ne_one`).
Catalogue: nt-def-semi-stable-galois-representation. -/
theorem isSemistableResidual_prepWitness :
    Rat.IsSemistableResidual 3 Rat.placesLift (OneCyc.rep 3 (ResidueField ℤ_[3])) :=
  OneCyc.isSemistableResidual_rep 3

/-- MODEL of `Rat.IsLiftingOfTypeSigma`: `ρ = 1 ⊕ ε : G_ℚ → GL_2(ℤ_3)`, the `3`-adic Tate module
of `μ_{3^∞} × ℚ_3/ℤ_3`, a lifting of `ρ̄ = 1 ⊕ ε̄ ≠ 1` of type `Σ = {3}` (`R = O = ℤ_3`).
Witness: uncited.
Catalogue: nt-def-deformation-of-type-wiles. -/
theorem isLiftingOfTypeSigma_prepWitness :
    Rat.IsLiftingOfTypeSigma 3 Rat.placesLift (OneCyc.rep 3 (ResidueField ℤ_[3])) {3}
      (OneCyc.rep 3 ℤ_[3]) :=
  OneCyc.isLiftingOfTypeSigma_rep 3

end TypeSigmaSanity

