/-
The divided powers of the quantum groups at the vertices on the values of quantum Frobenius.
-/
import Canon.Lemmas.ChainFactorization.Quiver.FramedEmbedding
import Canon.Lemmas.Supplements.QuantumQuiver.DividedPowerAction
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.LoopEquivariant
import Canon.QuantumGroup.QuantumQuiver.FrobeniusEmbedding

/-!
# Divided powers on the values of quantum Frobenius

At a primitive root of unity of odd order `ℓ > 1` the divided powers `E_p^(n)` and `F_p^(n)` at a
vertex act on the values of the quantum Frobenius embedding of a quiver as `e_p^(n/ℓ)` and
`f_p^(n/ℓ)` on the functions, if `ℓ` divides `n`, and as zero otherwise.  This does not use that
quantum Frobenius of `GL_N` exists.

## Main results

* `Supplements.act_E_frobeniusEmbedding`, `Supplements.act_F_frobeniusEmbedding`,
  `Supplements.act_K_frobeniusEmbedding`: the action of the generators.
-/

noncomputable section

universe u v

namespace Supplements

open QuantumGroup SourceTargetQuiver QuiverFrobenius ReductiveDatum

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ}
  {A : Type*} [Ring A] [Algebra ℂ A] {ρ : QuantumGlModuleAlgebra q d A}

/-- The Lie algebra acts by derivations. -/
theorem act_ι_mul {N : ℕ} {Z : Type*} [Ring Z] [Algebra ℂ Z]
    (σ : Bialgebra.ModuleAlgebra ℂ ((gl N).envelopingAlgebra ℂ) Z) (x : (gl N).lieAlgebra ℂ)
    (a b : Z) : σ.act (envelopingAlgebra.ι _ ℂ x) (a * b) =
      σ.act (envelopingAlgebra.ι _ ℂ x) a * b + a * σ.act (envelopingAlgebra.ι _ ℂ x) b := by
  rw [σ.act_mul, envelopingAlgebra.comul_ι, TensorProduct.add_tmul]
  simp [TensorProduct.tensorTensorTensorComm]

omit [DecidableEq Q.I₀] in
/-- A step that vanishes. -/
theorem commStep_zero {r c : Q.I₀} (M : Matrix (Fin (d r)) (Fin (d c)) A) :
    commStep (0 : Matrix _ _ ℂ) (0 : Matrix _ _ ℂ) M = 0 := by
  simp [commStep]

/-- The coordinates lie in the subalgebra on which divided powers act through quantum Frobenius. -/
theorem gen_mem_frobeniusSubalgebra {Z : Type*} [Ring Z] [Algebra ℂ Z] {G : Q.MatrixFamily d Z}
    {σ : GlModuleAlgebra d Z} {φ : Z →ₐ[ℂ] A} (hφ : ∀ x, ActsBySteps ρ ℓ ((G x).map φ))
    (hℓ : ℓ ≠ 0) {w : Q.I₀} {h : ((Fin (d w) → ℤ) →+ ℤ) → ℕ → VertexUq d q w} {u : ℕ → ℕ → ℂ}
    {lft rgt : ((Fin (d w) → ℤ) →+ ℤ) → ℕ → ℕ → ((Fin (d w) → ℤ) →+ ℤ)}
    {S : ∀ v, Matrix (Fin (d v)) (Fin (d v)) ℂ} (hS : IsStepFamily d q w A ℓ h u lft rgt S)
    (g : (gl (d w)).lieAlgebra ℂ) (hg : ∀ x, (G x).map ((σ.atVertex w).act
      (envelopingAlgebra.ι _ ℂ g)) = commStep (S _) (S _) (G x)) (x i j) :
    G x i j ∈ frobeniusSubalgebra hS.family (ρ.atVertex w) hℓ φ (act_ι_mul (σ.atVertex w) g) := by
  intro ν n
  refine (congrFun (congrFun (hφ x w h u lft rgt S hS ν n) i) j).trans ?_
  rw [frobeniusStep, frobeniusPower]
  split_ifs
  · rw [← AlgHom.coe_toLinearMap, ← map_dividedStep,
      ← map_inv_factorial_pow _ _ _ _ _ (hg x)]
    simp
  · rfl

/-- A subalgebra of a localisation that contains generators of the ring and the inverses of its
elements is everything. -/
theorem mem_of_isLocalization {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    [Algebra R S] [IsScalarTower ℂ R S] (M : Submonoid R) [IsLocalization M S] {T : Subalgebra ℂ S}
    {s : Set R} (hs : Algebra.adjoin ℂ s = ⊤) (h : ∀ r ∈ s, algebraMap R S r ∈ T)
    (hinv : ∀ x ∈ T, ∀ y, x * y = 1 → y ∈ T) (z : S) : z ∈ T := by
  have hT : (IsScalarTower.toAlgHom ℂ R S).range ≤ T := by
    rw [← Algebra.map_top, ← hs, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨r, hr, rfl⟩
    exact h r hr
  obtain ⟨⟨r, m⟩, hz⟩ := IsLocalization.surj M z
  obtain ⟨y, hy⟩ := (IsLocalization.map_units S m).exists_right_inv
  have e : z = algebraMap R S r * y := by rw [← hz, mul_assoc, hy, mul_one]
  exact e ▸ mul_mem (hT ⟨r, rfl⟩) (hinv _ (hT ⟨m, rfl⟩) y hy)

variable [Fintype Q.I₁] {φ : FramedCoordinateRing ℂ Q d →ₐ[ℂ] A}

/-- **Divided powers on the functions**: along a step family the quantum group at a vertex acts on
the values of `φ` as the divided powers of the element `g` of the Lie algebra on the functions. -/
theorem act_eq_frobeniusPower
    (hφ : ∀ x, ActsBySteps ρ ℓ ((FramedCoordinateRing.gen ℂ Q d x).map φ)) (hℓ : ℓ ≠ 0) {w : Q.I₀}
    {h : ((Fin (d w) → ℤ) →+ ℤ) → ℕ → VertexUq d q w} {u : ℕ → ℕ → ℂ}
    {lft rgt : ((Fin (d w) → ℤ) →+ ℤ) → ℕ → ℕ → ((Fin (d w) → ℤ) →+ ℤ)}
    {S : ∀ v, Matrix (Fin (d v)) (Fin (d v)) ℂ} (hS : IsStepFamily d q w A ℓ h u lft rgt S)
    (g : (gl (d w)).lieAlgebra ℂ) (hg : ∀ x, (FramedCoordinateRing.gen ℂ Q d x).map
      (((FramedCoordinateRing.action Q d).atVertex w).act (envelopingAlgebra.ι _ ℂ g)) =
        commStep (S _) (S _) (FramedCoordinateRing.gen ℂ Q d x)) (ν n z) :
    (ρ.atVertex w).act (h ν n) (φ z) = frobeniusPower ℓ φ
      (((FramedCoordinateRing.action Q d).atVertex w).act (envelopingAlgebra.ι _ ℂ g)) n z := by
  refine mem_of_isLocalization (R := MvPolynomial (Q.Entry d) ℂ)
    (S := Localization.Away (framedDeterminant ℂ Q d))
    (Submonoid.powers (framedDeterminant ℂ Q d)) (T := frobeniusSubalgebra hS.family
      (ρ.atVertex w) hℓ φ (act_ι_mul ((FramedCoordinateRing.action Q d).atVertex w) g))
    MvPolynomial.adjoin_range_X ?_ (fun x hx y hxy => ?_) z ν n
  · rintro _ ⟨e, rfl⟩
    exact gen_mem_frobeniusSubalgebra hφ hℓ hS g hg e.1 e.2.1 e.2.2
  · exact mem_frobeniusSubalgebra_of_mul_eq_one _ _ hℓ _ hx hxy ((mul_comm y x).trans hxy)

variable [LinearOrder Q.I₁] (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)

/-- The same for the quantum Frobenius embedding. -/
theorem act_frobeniusEmbedding {w : Q.I₀} {h : ((Fin (d w) → ℤ) →+ ℤ) → ℕ → VertexUq d q w}
    {u : ℕ → ℕ → ℂ} {lft rgt : ((Fin (d w) → ℤ) →+ ℤ) → ℕ → ℕ → ((Fin (d w) → ℤ) →+ ℤ)}
    {S : ∀ v, Matrix (Fin (d v)) (Fin (d v)) ℂ}
    (hS : IsStepFamily d q w (LocalizedQuantumQuiverAlgebra q Q d) ℓ h u lft rgt S)
    (g : (gl (d w)).lieAlgebra ℂ) (hg : ∀ x, (FramedCoordinateRing.gen ℂ Q d x).map
      (((FramedCoordinateRing.action Q d).atVertex w).act (envelopingAlgebra.ι _ ℂ g)) =
        commStep (S _) (S _) (FramedCoordinateRing.gen ℂ Q d x)) (ν n z) :
    ((DetLocalizedQuantumQuiverAlgebra.action Q d q).atVertex w).act (h ν n)
        (frobeniusEmbedding Q d hℓ hℓ1 hq z) = frobeniusPower ℓ (frobeniusEmbedding Q d hℓ hℓ1 hq)
      (((FramedCoordinateRing.action Q d).atVertex w).act (envelopingAlgebra.ι _ ℂ g)) n z := by
  let L := DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d
  let ρ := DetLocalizedQuantumQuiverAlgebra.action Q d q
  have hρ : IsStandardAction (LocalizedQuantumQuiverAlgebra.gen q Q d) (ρ.congr L.symm) :=
    (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q).congr L.symm fun x i j =>
      L.symm_apply_eq.2 (DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q Q d x i j).symm
  have key := congrArg L (act_eq_frobeniusPower (ρ := ρ.congr L.symm)
    (φ := L.symm.toAlgHom.comp (frobeniusEmbedding Q d hℓ hℓ1 hq)) (fun x => by
      convert actsBySteps_frobMatrix hℓ hℓ1 hq hρ x using 1
      exact Matrix.ext fun i j => L.symm_apply_eq.2 (frobeniusEmbedding_gen hℓ hℓ1 hq x i j))
    hℓ.pos.ne' hS g hg ν n z)
  refine Eq.trans ?_ (key.trans ?_)
  · exact ((congrArg L (congrModuleAlgebra_apply (ρ.atVertex w) L.symm _ _)).trans
      (L.apply_symm_apply _)).symm
  · rw [frobeniusPower, frobeniusPower]
    split_ifs
    · exact L.apply_symm_apply _
    · exact map_zero L

/-- **The divided powers `E_p^(n)`** act on the values of quantum Frobenius as `e_p^(n/ℓ)` on the
functions if `ℓ` divides `n`, and as zero otherwise. -/
theorem act_E_frobeniusEmbedding (w : Q.I₀) (p n z) :
    ((DetLocalizedQuantumQuiverAlgebra.action Q d q).atVertex w).act
        (RestrictedUq.E (gl (d w)).latticeDatum ℂ q p n) (frobeniusEmbedding Q d hℓ hℓ1 hq z) =
      if ℓ ∣ n then frobeniusEmbedding Q d hℓ hℓ1 hq (((FramedCoordinateRing.action Q d).atVertex
        w).act (envelopingAlgebra.E (gl (d w)) ℂ p (n / ℓ)) z) else 0 := by
  have hq' : q ^ ℓ = 1 := Units.ext (by simpa using hq.pow_eq_one)
  have e := act_frobeniusEmbedding hℓ hℓ1 hq (isStepFamily_E hℓ hq' p) (lieAlgebra.e _ ℂ p)
    (fun x => natural_act_e isNaturalAction_framedAction w x p) 0 n z
  rw [RestrictedUq.K_zero, one_mul] at e
  rw [e, frobeniusPower]
  split_ifs <;> simp [envelopingAlgebra.E]

/-- **The divided powers `F_p^(n)`** act on the values of quantum Frobenius as `f_p^(n/ℓ)` on the
functions if `ℓ` divides `n`, and as zero otherwise. -/
theorem act_F_frobeniusEmbedding (w : Q.I₀) (p n z) :
    ((DetLocalizedQuantumQuiverAlgebra.action Q d q).atVertex w).act
        (RestrictedUq.F (gl (d w)).latticeDatum ℂ q p n) (frobeniusEmbedding Q d hℓ hℓ1 hq z) =
      if ℓ ∣ n then frobeniusEmbedding Q d hℓ hℓ1 hq (((FramedCoordinateRing.action Q d).atVertex
        w).act (envelopingAlgebra.F (gl (d w)) ℂ p (n / ℓ)) z) else 0 := by
  have hq' : q ^ ℓ = 1 := Units.ext (by simpa using hq.pow_eq_one)
  have e := act_frobeniusEmbedding hℓ hℓ1 hq (isStepFamily_F hℓ hq' p) (lieAlgebra.f _ ℂ p)
    (fun x => natural_act_f isNaturalAction_framedAction w x p) 0 n z
  rw [RestrictedUq.K_zero, mul_one] at e
  rw [e, frobeniusPower]
  split_ifs <;> simp [envelopingAlgebra.F]

/-- **The torus fixes the values of quantum Frobenius.** -/
theorem act_K_frobeniusEmbedding (w : Q.I₀) (μ z) :
    ((DetLocalizedQuantumQuiverAlgebra.action Q d q).atVertex w).act
        (RestrictedUq.K (gl (d w)).latticeDatum ℂ q μ) (frobeniusEmbedding Q d hℓ hℓ1 hq z) =
      frobeniusEmbedding Q d hℓ hℓ1 hq z := by
  have e := act_frobeniusEmbedding hℓ hℓ1 hq
    (isStepFamily_K hℓ.pos.ne' (Units.ext (by simpa using hq.pow_eq_one))) (w := w) 0 (fun x => by
      have h0 : envelopingAlgebra.ι (gl (d w)) ℂ 0 = 0 :=
        map_zero (envelopingAlgebra.ιLinear (gl (d w)) ℂ)
      rw [h0, map_zero]
      exact (commStep_zero _).symm) μ 0 z
  rwa [frobeniusPower_zero, torusFamily, if_pos rfl] at e

end Supplements

end
