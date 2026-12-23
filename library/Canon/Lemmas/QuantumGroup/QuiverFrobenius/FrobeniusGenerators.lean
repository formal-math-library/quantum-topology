/-
The steps of the Frobenius embedding at a vertex and the classical side of its equivariance.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Equivariant
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.FrobeniusVertexValues
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardActionVertex

/-!
# Steps at a vertex

Along one of three families at a vertex `w` — `K_ν` alone, `K_ν E_p^(n)` and `F_p^(n) K_ν` — the
`ℓ`-th powers of the coefficients at every vertex have step values.  The natural action of
`e_p`, `f_p` on a matrix of coordinates is `commStep` by the same steps, so a homomorphism is
equivariant once the quantum group acts on the images by `frobeniusStep`.

* `QuantumGroup.QuiverFrobenius.vertexStep`: the step at a vertex.
* `QuantumGroup.QuiverFrobenius.IsStepFamily`: the step values at all vertices, with the three
  families `isStepFamily_K`, `isStepFamily_E`, `isStepFamily_F`.
* `QuantumGroup.QuiverFrobenius.isRestrictedEquivariant_of_steps`: equivariance.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver WithConv Coalgebra

namespace QuantumGroup.QuiverFrobenius

open ReductiveDatum

section Vertices

variable {V : Type*} [DecidableEq V] (d : V → ℕ) (q : ℂˣ) (w : V)

/-- The elementary matrix at `(a, b)` at the vertex `w`, and `0` elsewhere. -/
def vertexStep (a b : ℕ) (r : V) : Matrix (Fin (d r)) (Fin (d r)) ℂ :=
  Matrix.of fun l i => if r = w ∧ (l : ℕ) = a ∧ (i : ℕ) = b then 1 else 0

theorem vertexStep_mul_self {a b : ℕ} (hab : a ≠ b) (r : V) :
    vertexStep d w a b r * vertexStep d w a b r = 0 := by
  ext l i
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun e _ => ?_
  simp only [vertexStep, of_apply]
  split_ifs with h₁ h₂ <;> simp
  exact hab (h₂.2.1.symm.trans h₁.2.2)

theorem vertexStep_ne {a b : ℕ} {r : V} (h : r ≠ w) : vertexStep d w a b r = 0 := by
  ext l i
  simp [vertexStep, h]

theorem vertexStep_high_low (p : Fin (d w - 1)) :
    vertexStep d w (p + 1) p w = single (highIdx p) (lowIdx p) 1 := by
  ext l i
  simp [vertexStep, single_apply, highIdx, lowIdx, Fin.ext_iff, eq_comm]

theorem vertexStep_low_high (p : Fin (d w - 1)) :
    vertexStep d w p (p + 1) w = single (lowIdx p) (highIdx p) 1 := by
  ext l i
  simp [vertexStep, single_apply, highIdx, lowIdx, Fin.ext_iff, eq_comm]

/-- A divided power family at `w` along which the powers of the coefficients at every vertex have
step values `Q`, and opposite ones for the duals. -/
structure IsStepFamily (A : Type*) [Ring A] [Algebra ℂ A] (ℓ : ℕ) {ι : Type*}
    (h : ι → ℕ → VertexUq d q w) (u : ℕ → ℕ → ℂ) (l r : ι → ℕ → ℕ → ι)
    (S : ∀ v, Matrix (Fin (d v)) (Fin (d v)) ℂ) : Prop where
  family : IsDividedPowerFamily ℓ h u l r
  row : ∀ v, HasStepValues ℓ h (S v) ((rowCoeff A (vertexRep d q w v)).map (· ^ ℓ))
  col : ∀ v, HasStepValues ℓ h (-S v) ((colCoeff A (dualVertexRep d q w v)).map (· ^ ℓ))
  sq_zero : ∀ v, S v * S v = 0

variable {d q w} {A : Type*} [Ring A] [Algebra ℂ A] {ℓ : ℕ}

theorem one_map_pow {R : Type*} [Semiring R] {m : Type*} [DecidableEq m] (hℓ : ℓ ≠ 0) :
    (1 : Matrix m m R).map (· ^ ℓ) = 1 := by
  ext i j
  rcases eq_or_ne i j with rfl | h <;> simp [*]

/-- The powers of the coefficients at another vertex have the zero step. -/
theorem hasStepValues_ne {ι : Type*} {h : ι → ℕ → VertexUq d q w} {u : ℕ → ℕ → ℂ}
    {l r : ι → ℕ → ℕ → ι} (hh : IsDividedPowerFamily ℓ h u l r) (hℓ : ℓ ≠ 0) {v : V}
    (hv : v ≠ w) :
    HasStepValues ℓ h 0 ((rowCoeff A (vertexRep d q w v)).map (· ^ ℓ)) ∧
      HasStepValues ℓ h 0 ((colCoeff A (dualVertexRep d q w v)).map (· ^ ℓ)) := by
  rw [vertexRep_ne d q hv, dualVertexRep_ne d q hv, rowCoeff_scalarRep, colCoeff_scalarRep,
    one_map_pow hℓ]
  exact ⟨hasStepValues_one hh, hasStepValues_one hh⟩

theorem isStepFamily_E (hℓ : Odd ℓ) (hq : q ^ ℓ = 1) (p : Fin (d w - 1)) :
    IsStepFamily d q w A ℓ
      (fun ν n => RestrictedUq.K (gl (d w)).latticeDatum ℂ q ν *
        RestrictedUq.E (gl (d w)).latticeDatum ℂ q p n)
      (fun s t => ((q⁻¹ : ℂˣ) : ℂ) ^ (s * t)) (fun ν _ _ => ν)
      (fun ν s _ => ν + s • (gl (d w)).latticeDatum.root p) (vertexStep d w (p + 1) p) where
  family := isDividedPowerFamily_E hq p
  sq_zero v := vertexStep_mul_self d w (Nat.succ_ne_self _) v
  row v := by
    rcases eq_or_ne v w with rfl | hv
    · rw [vertexRep_self, vertexStep_high_low]
      exact hasStepValues_vector_E p hℓ.pos.ne' hq
    · rw [vertexStep_ne d w hv]
      exact (hasStepValues_ne (isDividedPowerFamily_E hq p) hℓ.pos.ne' hv).1
  col v := by
    rcases eq_or_ne v w with rfl | hv
    · rw [dualVertexRep_self, vertexStep_high_low]
      exact hasStepValues_dual_E p hℓ hq
    · rw [vertexStep_ne d w hv, neg_zero]
      exact (hasStepValues_ne (isDividedPowerFamily_E hq p) hℓ.pos.ne' hv).2

theorem isStepFamily_F (hℓ : Odd ℓ) (hq : q ^ ℓ = 1) (p : Fin (d w - 1)) :
    IsStepFamily d q w A ℓ
      (fun ν n => RestrictedUq.F (gl (d w)).latticeDatum ℂ q p n *
        RestrictedUq.K (gl (d w)).latticeDatum ℂ q ν)
      (fun s t => (q : ℂ) ^ (s * t))
      (fun ν _ t => t • -(gl (d w)).latticeDatum.root p + ν) (fun ν _ _ => ν)
      (vertexStep d w p (p + 1)) where
  family := isDividedPowerFamily_F hq p
  sq_zero v := vertexStep_mul_self d w (Nat.succ_ne_self _).symm v
  row v := by
    rcases eq_or_ne v w with rfl | hv
    · rw [vertexRep_self, vertexStep_low_high]
      exact hasStepValues_vector_F p hℓ.pos.ne' hq
    · rw [vertexStep_ne d w hv]
      exact (hasStepValues_ne (isDividedPowerFamily_F hq p) hℓ.pos.ne' hv).1
  col v := by
    rcases eq_or_ne v w with rfl | hv
    · rw [dualVertexRep_self, vertexStep_low_high]
      exact hasStepValues_dual_F p hℓ hq
    · rw [vertexStep_ne d w hv, neg_zero]
      exact (hasStepValues_ne (isDividedPowerFamily_F hq p) hℓ.pos.ne' hv).2

/-- The family of the elements `K_ν`, extended by zero. -/
def torusFamily (n : ℕ) (q : ℂˣ) (ν : (Fin n → ℤ) →+ ℤ) (e : ℕ) :
    RestrictedUq (gl n).latticeDatum ℂ q :=
  if e = 0 then RestrictedUq.K (gl n).latticeDatum ℂ q ν else 0

theorem isDividedPowerFamily_K (n : ℕ) :
    IsDividedPowerFamily ℓ (torusFamily n q) (fun _ _ => (1 : ℂ)) (fun ν _ _ => ν)
      (fun ν _ _ => ν) where
  comul_eq ν e := by
    rcases eq_or_ne e 0 with rfl | he
    · simp [torusFamily]
    · rw [Finset.sum_eq_zero fun p hp => ?_]
      · simp [torusFamily, he]
      · have := Finset.mem_antidiagonal.1 hp
        rcases eq_or_ne p.1 0 with h1 | h1
        · simp [torusFamily, show p.2 ≠ 0 by omega]
        · simp [torusFamily, h1]
  counit_eq ν e := by
    rcases eq_or_ne e 0 with rfl | he <;> simp [torusFamily, *]
  coeff_eq_one _ _ _ := rfl
  left_zero _ _ := rfl
  right_zero _ _ := rfl

theorem isStepFamily_K (hℓ : ℓ ≠ 0) (hq : q ^ ℓ = 1) :
    IsStepFamily d q w A ℓ (torusFamily (d w) q) (fun _ _ => 1) (fun ν _ _ => ν)
      (fun ν _ _ => ν) fun _ => 0 := by
  have key : ∀ {v : V} (ρ : VertexUq d q w →ₐ[ℂ] Matrix (Fin (d v)) (Fin (d v)) ℂ)
      (e : ((Fin (d w) → ℤ) →+ ℤ) → Fin (d v) → ℤ),
      (∀ ν, ρ (RestrictedUq.K _ ℂ q ν) = diagonal fun i => ((q ^ e ν i : ℂˣ) : ℂ)) →
      ∀ x y ν n, ((formHom ((entryLinearMap ℂ ℂ x y).comp ρ.toLinearMap) :
          WithConv (VertexUq d q w →ₗ[ℂ] A)) ^ ℓ).ofConv (torusFamily (d w) q ν n) =
        (if n = 0 then (1 : Matrix (Fin (d v)) (Fin (d v)) ℂ) else 0) x y • (1 : A) :=
    fun {v} ρ e hρ x y ν n => by
      have hf : ∀ ν n, ((entryLinearMap ℂ ℂ x y).comp ρ.toLinearMap) (torusFamily (d w) q ν n) =
          if n = 0 then (if x = y then ((q ^ e ν x : ℂˣ) : ℂ) else 0) else 0 := fun ν n => by
        rcases eq_or_ne n 0 with rfl | hn
        · rcases eq_or_ne x y with rfl | hxy <;> simp [torusFamily, *]
        · simp [torusFamily, hn]
      rw [(isDividedPowerFamily_K (ℓ := ℓ) (d w)).formHom_pow_apply _ _ 0 hf
        (fun ν n => by by_cases hxy : x = y <;> simp [hxy, pow_succ']) ℓ ν n, mul_zero]
      congr 1
      rcases eq_or_ne n 0 with rfl | hn
      · by_cases hxy : x = y
        · subst hxy
          rw [if_pos rfl, if_pos rfl, if_pos rfl, Matrix.one_apply_eq]
          exact zpow_pow_eq_one hq _
        · simp [hxy, hℓ]
      · simp [hn]
  refine ⟨isDividedPowerFamily_K _, fun v ν n i j => ?_, fun v ν n i j => ?_, fun v => by simp⟩
  · rw [Matrix.map_apply, rowCoeff_apply,
      key (vertexRep d q w v) (fun ν i => if h : v = w then
        ν (Pi.single (Fin.cast (congrArg d h) i) 1) else 0) (fun ν => ?_)]
    · congr 1
      by_cases hn : n = 0 <;> simp [hn, Matrix.one_apply, eq_comm]
    · rw [vertexRep_K]
      congr 1
      funext i
      split_ifs <;> simp
  · rw [Matrix.map_apply, colCoeff_apply,
      key (dualVertexRep d q w v) (fun ν i => if h : v = w then
        -ν (Pi.single (Fin.cast (congrArg d h) i) 1) else 0) (fun ν => ?_)]
    · congr 1
      by_cases hn : n = 0 <;> simp [hn]
    · rw [dualVertexRep_K]
      congr 1
      funext i
      split_ifs <;> simp

end Vertices

section Classical

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ} {q : ℂˣ}
  {Z : Type*} [Ring Z] [Algebra ℂ Z] {G : Q.MatrixFamily d Z} {σ : GlModuleAlgebra d Z}

theorem sum_vertexStep_smul {w r : Q.I₀} {M : Type*} [AddCommMonoid M] [Module ℂ M] (a b : ℕ)
    (i : Fin (d r)) (f : Fin (d r) → M) :
    ∑ e, vertexStep d w a b r i e • f e =
      if r = w ∧ (i : ℕ) = a then ∑ e : Fin (d r), (if (e : ℕ) = b then f e else 0) else 0 := by
  split_ifs with h
  · exact Finset.sum_congr rfl fun e _ => by simp [vertexStep, h]
  · exact Finset.sum_eq_zero fun e _ => by
      have : vertexStep d w a b r i e = 0 := if_neg fun h' => h ⟨h'.1, h'.2.1⟩
      rw [this, zero_smul]

theorem sum_smul_vertexStep {w r : Q.I₀} {M : Type*} [AddCommMonoid M] [Module ℂ M] (a b : ℕ)
    (j : Fin (d r)) (f : Fin (d r) → M) :
    ∑ e, vertexStep d w a b r e j • f e =
      if r = w ∧ (j : ℕ) = b then ∑ e : Fin (d r), (if (e : ℕ) = a then f e else 0) else 0 := by
  split_ifs with h
  · exact Finset.sum_congr rfl fun e _ => by simp [vertexStep, h]
  · exact Finset.sum_eq_zero fun e _ => by
      have : vertexStep d w a b r e j = 0 := if_neg fun h' => h ⟨h'.1, h'.2.2⟩
      rw [this, zero_smul]

theorem sum_ite_val_eq {n : ℕ} {M : Type*} [AddCommMonoid M] {b : ℕ} (hb : b < n)
    (f : Fin n → M) : ∑ e : Fin n, (if (e : ℕ) = b then f e else 0) = f ⟨b, hb⟩ := by
  rw [Fintype.sum_eq_single ⟨b, hb⟩ fun e he => if_neg fun h => he (Fin.ext h)]
  simp

theorem natural_act_e (hσ : IsNaturalAction G σ) (w : Q.I₀) (x : Q.I₁ ⊕ Q.I₁)
    (p : Fin (d w - 1)) :
    (G x).map ((σ.atVertex w).act (envelopingAlgebra.ι _ ℂ (lieAlgebra.e (gl (d w)) ℂ p))) =
      commStep (vertexStep d w (p + 1) p _) (vertexStep d w (p + 1) p _) (G x) := by
  ext i j
  simp only [Matrix.map_apply, hσ.act_e, commStep, Matrix.sub_apply, Matrix.mul_apply,
    ← Algebra.smul_def, ← Algebra.commutes, sum_vertexStep_smul, sum_smul_vertexStep]
  congr 1
  · by_cases h : Q.doubledSource x = w ∧ (i : ℕ) = p + 1
    · rw [dif_pos h, if_pos h, sum_ite_val_eq]
    · rw [dif_neg h, if_neg h]
  · by_cases h : Q.doubledTarget x = w ∧ (j : ℕ) = p
    · rw [dif_pos h, if_pos h, sum_ite_val_eq]
    · rw [dif_neg h, if_neg h]

theorem natural_act_f (hσ : IsNaturalAction G σ) (w : Q.I₀) (x : Q.I₁ ⊕ Q.I₁)
    (p : Fin (d w - 1)) :
    (G x).map ((σ.atVertex w).act (envelopingAlgebra.ι _ ℂ (lieAlgebra.f (gl (d w)) ℂ p))) =
      commStep (vertexStep d w p (p + 1) _) (vertexStep d w p (p + 1) _) (G x) := by
  ext i j
  simp only [Matrix.map_apply, hσ.act_f, commStep, Matrix.sub_apply, Matrix.mul_apply,
    ← Algebra.smul_def, ← Algebra.commutes, sum_vertexStep_smul, sum_smul_vertexStep]
  congr 1
  · by_cases h : Q.doubledSource x = w ∧ (i : ℕ) = p
    · rw [dif_pos h, if_pos h, sum_ite_val_eq]
    · rw [dif_neg h, if_neg h]
  · by_cases h : Q.doubledTarget x = w ∧ (j : ℕ) = p + 1
    · rw [dif_pos h, if_pos h, sum_ite_val_eq]
    · rw [dif_neg h, if_neg h]

theorem map_inv_factorial_pow {H : Type*} [Ring H] [Algebra ℂ H]
    (act : H →ₐ[ℂ] Module.End ℂ Z) {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix m n Z) (S : Matrix m m ℂ) (S' : Matrix n n ℂ) (g : H)
    (hM : M.map (act g) = commStep S S' M) (k : ℕ) :
    M.map (act ((k.factorial : ℂ)⁻¹ • g ^ k)) = dividedStep S S' M k := by
  have h : ∀ k, M.map ((act g ^ k) : Module.End ℂ Z) = (commStep S S')^[k] M := fun k => by
    induction k with
    | zero => ext i j; simp
    | succ k ih =>
      have e : M.map ((act g ^ (k + 1)) : Module.End ℂ Z) =
          (M.map (act g)).map ((act g ^ k) : Module.End ℂ Z) := by
        ext i j
        simp [pow_succ]
      rw [e, hM, map_commStep, ih, Function.iterate_succ_apply']
  ext i j
  simp [dividedStep, ← h]

variable {A : Type*} [Ring A] [Algebra ℂ A] {ℓ : ℕ}

/-- **Equivariance holds once the generators of the quantum group act on the images of the
coordinate functions by the divided powers of the steps.** -/
theorem isRestrictedEquivariant_of_steps
    {σ : GlModuleAlgebra d (QuiverCoordinateRing ℂ Q d)}
    (hσ : IsNaturalAction (QuiverCoordinateRing.gen ℂ Q d) σ) (ρ : QuantumGlModuleAlgebra q d A)
    (φ : QuiverCoordinateRing ℂ Q d →ₐ[ℂ] A)
    (hFr : ∀ w, (gl (d w)).IsQuantumFrobenius q ((gl (d w)).restrictedFrobenius q))
    (hord : orderOf q = ℓ)
    (hK : ∀ w μ x i j, (ρ.atVertex w).act (RestrictedUq.K (gl (d w)).latticeDatum ℂ q μ)
      (φ (QuiverCoordinateRing.gen ℂ Q d x i j)) = φ (QuiverCoordinateRing.gen ℂ Q d x i j))
    (hE : ∀ w p n x i j, (ρ.atVertex w).act (RestrictedUq.E (gl (d w)).latticeDatum ℂ q p n)
      (φ (QuiverCoordinateRing.gen ℂ Q d x i j)) =
        frobeniusStep ℓ (vertexStep d w (p + 1) p _) (vertexStep d w (p + 1) p _)
          ((QuiverCoordinateRing.gen ℂ Q d x).map φ) n i j)
    (hF : ∀ w p n x i j, (ρ.atVertex w).act (RestrictedUq.F (gl (d w)).latticeDatum ℂ q p n)
      (φ (QuiverCoordinateRing.gen ℂ Q d x i j)) =
        frobeniusStep ℓ (vertexStep d w p (p + 1) _) (vertexStep d w p (p + 1) _)
          ((QuiverCoordinateRing.gen ℂ Q d x).map φ) n i j) :
    IsRestrictedEquivariant σ ρ φ := by
  refine isRestrictedEquivariant_of_generators hσ ρ φ (fun w μ x i j => ?_)
    (fun w p n x i j => ?_) fun w p n x i j => ?_
  · rw [hK, map_K_eq_one, map_one, Module.End.one_apply]
  · rw [hE, (hFr w).1, hord, frobeniusStep]
    by_cases hd : ℓ ∣ n
    · rw [if_pos hd, if_pos hd, ← AlgHom.coe_toLinearMap, ← map_dividedStep,
        ← map_inv_factorial_pow _ _ _ _ _ (natural_act_e hσ w x p)]
      rfl
    · rw [if_neg hd, if_neg hd]
      simp
  · rw [hF, (hFr w).2, hord, frobeniusStep]
    by_cases hd : ℓ ∣ n
    · rw [if_pos hd, if_pos hd, ← AlgHom.coe_toLinearMap, ← map_dividedStep,
        ← map_inv_factorial_pow _ _ _ _ _ (natural_act_f hσ w x p)]
      rfl
    · rw [if_neg hd, if_neg hd]
      simp

end Classical

end QuantumGroup.QuiverFrobenius

end
