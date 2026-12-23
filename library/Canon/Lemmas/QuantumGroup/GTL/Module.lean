/-
The quantum loop algebra acting on a module over the Yangian.
-/
import Canon.Lemmas.QuantumGroup.GTL.Action
import Canon.Lemmas.QuantumGroup.GTL.Generation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# The loop algebra on a module

`GTL.gtlHom` is the action of the quantum loop algebra on the space of a finite-dimensional
module over the Yangian whose currents have, node by node, poles in non-congruent sets.  It is natural, its
values are operators of the Yangian, and it reaches all of them when the zeros are non-congruent
with the poles.
-/

noncomputable section

open Finset CategoryTheory
open scoped Real Matrix.Norms.Operator ModuleCat

namespace QuantumGroup.GTL

open Yangian

universe u v

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ}
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V]
  {U : Type v} [AddCommGroup U] [Module ℂ U] [Module (Yangian C ħ) U]
  [IsScalarTower ℂ (Yangian C ħ) U]
  {S : I → Set ℂ} {c : Bool → I → ℂ}

variable (C ħ) in
/-- The currents of each node on the module have a bound for their poles inside `S i`. -/
def HasBoundIn (V : Type v) [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
    [IsScalarTower ℂ (Yangian C ħ) V] (S : I → Set ℂ) : Prop :=
  ∃ (P : I → Finset ℂ) (K : ℕ),
    IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) P K ∧
      ∀ i, (P i : Set ℂ) ⊆ S i

/-- Currents with poles in `S` have a bound in `S`. -/
theorem hasBoundIn [Fintype I] [FiniteDimensional ℂ V]
    (h : ∀ s i, RationalSeries.poles (xOp C ħ V s i) ⊆ S i) : HasBoundIn C ħ V S := by
  obtain ⟨P, K, hP, he⟩ := exists_isPoleBound
    (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V)
  exact ⟨P, K, hP, fun i => (he i).symm ▸ Set.iUnion_subset fun s => h s i⟩

/-- A subset of a non-congruent set is non-congruent. -/
theorem isNonCongruent_mono {S T : Set ℂ} (hS : Complex.IsNonCongruent S) (h : T ⊆ S) :
    Complex.IsNonCongruent T := fun a ha b hb => hS a (h ha) b (h hb)

/-- The space `V` with the loop algebra acting through `f`. -/
def twist (f : QuantumAffine C q →ₐ[ℂ] Module.End ℂ V) : ModuleCat.{v} (QuantumAffine C q) :=
  letI : Module (QuantumAffine C q) V := Module.compHom V f.toRingHom
  ModuleCat.of (QuantumAffine C q) V

/-- The identification of `V` with the space of `twist f`. -/
def twistEquiv (f : QuantumAffine C q →ₐ[ℂ] Module.End ℂ V) : V ≃ₗ[ℂ] twist f where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r v := by
    change r • v = f (algebraMap ℂ (QuantumAffine C q) r) v
    rw [f.commutes]
    rfl

/-- The action on `twist f`. -/
theorem twistEquiv_symm_smul (f : QuantumAffine C q →ₐ[ℂ] Module.End ℂ V)
    (a : QuantumAffine C q) (v : V) :
    (twistEquiv f).symm (a • twistEquiv f v) = f a v :=
  rfl

variable (hS : ∀ i, Complex.IsNonCongruent (S i)) (hq : (q : ℂ) = Complex.exp (π * Complex.I * ħ))
  (hħ : ∀ r : ℚ, ħ ≠ r) (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)

include hS hq hħ hc

/-- Some homomorphism is the action given by the formulas. -/
theorem exists_gtlHom [FiniteDimensional ℂ V] (hV : HasBoundIn C ħ V S) :
    ∃ f : QuantumAffine C q →ₐ[ℂ] Module.End ℂ V,
      @IsGTLAction I C ħ V _ _ _ _ (twist f) _ _ q _ c (twistEquiv f) ∧
      ∀ (W : ModuleCat.{v} (QuantumAffine C q)) (e : V ≃ₗ[ℂ] W),
        @IsGTLAction I C ħ V _ _ _ _ W _ _ q _ c e → ∀ a v, e.symm (a • e v) = f a v := by
  classical
  obtain ⟨P, K, hP, hPS⟩ := hV
  set b := Module.finBasis ℂ V
  set π' := (Matrix.toLinAlgEquiv b).toAlgHom
  set ρ : Yangian C ħ →ₐ[ℂ] Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lsmul ℂ ℂ V)
  have hπ : ∀ y, π' (ρ y) = Algebra.lsmul ℂ ℂ V y := fun y =>
    Matrix.toLinAlgEquiv_toMatrixAlgEquiv b _
  have hρ : IsPoleBound ρ P K := fun s i =>
    (hP s i).map (LinearMap.toMatrixAlgEquiv b).toAlgHom.toLinearMap
  have := FiniteDimensional.complete ℂ
    (Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ)
  have hnc := fun i => isNonCongruent_mono (hS i) (hPS i)
  exact ⟨π'.comp (loopHom hρ hnc hq hħ hc),
    isGTLAction_of_loopHom hρ hnc hq hħ hc hπ (fun a v => rfl),
    fun W e he => eq_loopHom_of_isGTLAction hρ hnc hq hħ hc hπ he⟩

/-- The action of the quantum loop algebra given by the formulas. -/
def gtlHom [FiniteDimensional ℂ V] (hV : HasBoundIn C ħ V S) :
    QuantumAffine C q →ₐ[ℂ] Module.End ℂ V :=
  (exists_gtlHom hS hq hħ hc hV).choose

/-- It is given by the formulas. -/
theorem isGTLAction_gtlHom [FiniteDimensional ℂ V] (hV : HasBoundIn C ħ V S) :
    IsGTLAction (q := q) C ħ c (twistEquiv (gtlHom hS hq hħ hc hV)) :=
  (exists_gtlHom hS hq hħ hc hV).choose_spec.1

/-- An action given by the formulas is that of `gtlHom`. -/
theorem eq_gtlHom [FiniteDimensional ℂ V] (hV : HasBoundIn C ħ V S)
    (W : ModuleCat.{v} (QuantumAffine C q)) (e : V ≃ₗ[ℂ] W)
    (he : IsGTLAction (q := q) C ħ c e) (a : QuantumAffine C q) (v : V) :
    e.symm (a • e v) = gtlHom hS hq hħ hc hV a v :=
  (exists_gtlHom hS hq hħ hc hV).choose_spec.2 W e he a v

/-- Through any representation above the module, `loopHom` gives `gtlHom`. -/
theorem map_loopHom [FiniteDimensional ℂ V] (hV : HasBoundIn C ħ V S) {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [FiniteDimensional ℂ A] [CompleteSpace A] {ρ : Yangian C ħ →ₐ[ℂ] A}
    {P : I → Finset ℂ} {K : ℕ} (h : IsPoleBound ρ P K)
    (hP : ∀ i, Complex.IsNonCongruent (P i : Set ℂ)) {π' : A →ₐ[ℂ] Module.End ℂ V}
    (hπ : ∀ y, π' (ρ y) = Algebra.lsmul ℂ ℂ V y) (a : QuantumAffine C q) :
    π' (loopHom h hP hq hħ hc a) = gtlHom hS hq hħ hc hV a :=
  LinearMap.ext fun v => eq_gtlHom hS hq hħ hc hV _ (twistEquiv (π'.comp (loopHom h hP hq hħ hc)))
    (isGTLAction_of_loopHom h hP hq hħ hc hπ fun _ _ => rfl) a v

omit hq hħ hc in
/-- Two modules have a common representation. -/
theorem exists_common [FiniteDimensional ℂ V] [FiniteDimensional ℂ U]
    (hV : HasBoundIn C ħ V S) (hU : HasBoundIn C ħ U S) :
    ∃ (n m : ℕ) (ρ : Yangian C ħ →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ × Matrix (Fin m) (Fin m) ℂ)
      (π₁ : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Module.End ℂ V)
      (π₂ : Matrix (Fin m) (Fin m) ℂ ≃ₐ[ℂ] Module.End ℂ U) (P : I → Finset ℂ) (K : ℕ),
      IsPoleBound ρ P K ∧ (∀ i, (P i : Set ℂ) ⊆ S i) ∧
      (∀ i, Complex.IsNonCongruent (P i : Set ℂ)) ∧
      (∀ y, π₁ (ρ y).1 = Algebra.lsmul ℂ ℂ V y) ∧ ∀ y, π₂ (ρ y).2 = Algebra.lsmul ℂ ℂ U y := by
  classical
  obtain ⟨P, K, hP, hPS⟩ := hV
  obtain ⟨Q, L, hQ, hQS⟩ := hU
  set b := Module.finBasis ℂ V
  set b' := Module.finBasis ℂ U
  have hsub : ∀ i, ((P i ∪ Q i : Finset ℂ) : Set ℂ) ⊆ S i := fun i => by
    simpa using ⟨hPS i, hQS i⟩
  refine ⟨_, _, ((LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lsmul ℂ ℂ V)).prod
      ((LinearMap.toMatrixAlgEquiv b').toAlgHom.comp (Algebra.lsmul ℂ ℂ U)),
    Matrix.toLinAlgEquiv b, Matrix.toLinAlgEquiv b', fun i => P i ∪ Q i, max K L,
    fun s i f => ?_, hsub, fun i => isNonCongruent_mono (hS i) (hsub i),
    fun y => Matrix.toLinAlgEquiv_toMatrixAlgEquiv b _,
    fun y => Matrix.toLinAlgEquiv_toMatrixAlgEquiv b' _⟩
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_zero, ← LinearMap.fst_apply (R := ℂ), map_evalSeq]
    exact ((hP s i).mono subset_union_left (le_max_left _ _)).map
      (LinearMap.toMatrixAlgEquiv b).toLinearMap f
  · rw [Prod.snd_zero, ← LinearMap.snd_apply (R := ℂ), map_evalSeq]
    exact ((hQ s i).mono subset_union_right (le_max_right _ _)).map
      (LinearMap.toMatrixAlgEquiv b').toLinearMap f

/-- **Naturality.** -/
theorem gtlHom_natural [FiniteDimensional ℂ V] [FiniteDimensional ℂ U]
    (hV : HasBoundIn C ħ V S) (hU : HasBoundIn C ħ U S) {g : V →ₗ[ℂ] U}
    (hg : ∀ (y : Yangian C ħ) v, g (y • v) = y • g v) (a : QuantumAffine C q) (v : V) :
    g (gtlHom hS hq hħ hc hV a v) = gtlHom hS hq hħ hc hU a (g v) := by
  obtain ⟨n, m, ρ, π₁, π₂, P, K, h, -, hnc, h₁, h₂⟩ := exists_common hS hV hU
  have := FiniteDimensional.complete ℂ (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin m) (Fin m) ℂ)
  obtain ⟨y, hy⟩ := loopHom_mem_range h hnc hq hħ hc a
  rw [← map_loopHom hS hq hħ hc hV h hnc (π' := π₁.toAlgHom.comp (AlgHom.fst ℂ _ _)) h₁ a,
    ← map_loopHom hS hq hħ hc hU h hnc (π' := π₂.toAlgHom.comp (AlgHom.snd ℂ _ _)) h₂ a, ← hy]
  simp [h₁, h₂, hg]

omit hS in
/-- **The values of the action reach the image of the Yangian** when the points where some
`ξ_i(u)` is no unit are non-congruent with the poles. -/
theorem range_loopHom {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A]
    [CompleteSpace A] {ρ : Yangian C ħ →ₐ[ℂ] A} {P Q : I → Finset ℂ} {K : ℕ}
    (h : IsPoleBound ρ P K) (hP : ∀ i, Complex.IsNonCongruent (P i : Set ℂ))
    (hQ : ∀ i, Complex.IsNonCongruent (Q i : Set ℂ)) (hPQ : ∀ i, P i ⊆ Q i)
    (hunit : ∀ i, ∀ u ∉ Q i, IsUnit (xiCartan ρ P K i u)) :
    (loopHom h hP hq hħ hc).range = ρ.range := by
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨a, rfl⟩ := hx
    exact loopHom_mem_range h hP hq hħ hc a
  set T := (loopHom h hP hq hħ hc).range
  have hψ : ∀ i n, (loopPsi ρ P K true i n : A) ∈ T := fun i n => by
    refine ⟨QuantumAffine.phi C q 1 i (((1 : ℤˣ) : ℤ) * n), ?_⟩
    exact (loopHom_phi h hP hq hħ hc 1 i n).trans (by simp [signBool])
  have hc0 : ∀ s i, c s i ≠ 0 := by
    intro s i h0
    have hG : Complex.Gamma (ħ * C.d i) ≠ 0 := Complex.Gamma_ne_zero fun m hm => by
      refine hħ (-(m : ℚ) / C.d i) ?_
      push_cast
      rw [eq_div_iff (Nat.cast_ne_zero.2 (C.d_pos i).ne')]
      exact hm
    refine mul_ne_zero (Nat.cast_ne_zero.2 (C.d_pos i).ne') (pow_ne_zero 2 hG) ((hc i).symm.trans ?_)
    cases s <;> simp [h0]
  have hX : ∀ s i k, loopX ρ P K c s i k ∈ T := fun s i k => by
    refine ⟨QuantumAffine.x C q (if s then 1 else -1) i k, ?_⟩
    exact (loopHom_x h hP hq hħ hc _ i k).trans (by cases s <;> simp [signBool])
  rintro _ ⟨y, rfl⟩
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (Rel C ħ) y
  induction w using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 g =>
    rcases g with ⟨s, i, r⟩ | ⟨i, r⟩
    · exact h.xSeq_mem hQ hPQ hunit hħ hψ hc0 hX s i r
    · exact h.xiSeq_mem hQ hPQ hunit hħ hψ i r
  | mul a b ha hb =>
    simp only [map_mul] at ha hb ⊢
    exact T.mul_mem ha hb
  | add a b ha hb =>
    simp only [map_add] at ha hb ⊢
    exact T.add_mem ha hb

end QuantumGroup.GTL
