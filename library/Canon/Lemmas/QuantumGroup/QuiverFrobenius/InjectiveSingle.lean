/-
Injectivity of the Frobenius map of a quiver with one arrow.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.InjectiveSingleEdge
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.LoopModel
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Assembly

/-!
# One arrow

The algebra of one edge between spaces of dimensions `N` and `N` is a model for a loop, so if the
`ℓ`-th powers of the generators are independent for every edge, the Frobenius map is injective
for every quiver with one arrow.

* `QuantumGroup.QuiverFrobenius.injective_single`: that conclusion.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver

namespace QuantumGroup.QuiverFrobenius

variable {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (h1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)

include hℓ h1 hq

/-- An edge between spaces of dimension `N` as a model of a loop. -/
theorem exists_squareModel {N : ℕ} (hP : PowersIndependent q oneArrow ![N, N] ℓ) :
    ∃ (X D Y : Matrix (Fin N) (Fin N) (LocalizedQuantumQuiverAlgebra q oneArrow ![N, N]))
      (χ : MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) ℂ →ₐ[ℂ]
        LocalizedQuantumQuiverAlgebra q oneArrow ![N, N]),
      IsEdgePair q X D ∧ (1 + ((q : ℂ) - ↑q⁻¹) • (X * D)) * Y = 1 ∧
      Y * (1 + ((q : ℂ) - ↑q⁻¹) • (X * D)) = 1 ∧
      (∀ i j, χ (MvPolynomial.X (.inl (i, j))) = X i j ^ ℓ) ∧
      (∀ i j, χ (MvPolynomial.X (.inr (i, j))) = D i j ^ ℓ) ∧ Function.Injective χ := by
  let G := LocalizedQuantumQuiverAlgebra.gen q oneArrow ![N, N]
  have hne : ∀ e : oneArrow.I₁, oneArrow.s e ≠ oneArrow.t e :=
    fun _ => show (0 : Fin 2) ≠ 1 by decide
  have hG := isLocalizedFamily_gen (q := q) (Q := oneArrow) (d := ![N, N])
  have hcen : ∀ x i j, G x i j ^ ℓ ∈
      Subalgebra.center ℂ (LocalizedQuantumQuiverAlgebra q oneArrow ![N, N]) := fun x i j => by
    rw [Subalgebra.mem_center_iff]
    intro a
    refine (commute_apply_of_gen (AlgHom.id ℂ _) (fun y b c => ?_) a).symm.eq
    exact commute_pow_sameArrow hℓ h1 hq hG.toIsQuiverFamily (hne _) (Subsingleton.elim _ _)
      i j b c
  let P : MvPolynomial (oneArrow.Entry ![N, N]) ℂ →ₐ[ℂ]
      LocalizedQuantumQuiverAlgebra q oneArrow ![N, N] := centralLift (Q := oneArrow) (fun x => Matrix.of fun i j => G x i j ^ ℓ) hcen
  have hPinj : Function.Injective P := hP P fun z => centralLift_gen _ hcen z.1 z.2.1 z.2.2
  let ρ : (Fin N × Fin N) ⊕ (Fin N × Fin N) → oneArrow.Entry ![N, N] :=
    Sum.elim (fun p => ⟨.inl 0, p⟩) fun p => ⟨.inr 0, p⟩
  have hρ : Function.Injective ρ := by
    rintro (p | p) (r | r) h
    · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    · exact absurd (congrArg Sigma.fst h) Sum.inl_ne_inr
    · exact absurd (congrArg Sigma.fst h) Sum.inr_ne_inl
    · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  have h₁ := hG.source_mul 0
  have h₂ := hG.mul_source 0
  rw [sourceFactor, dif_neg (hne 0)] at h₁ h₂
  exact ⟨G (.inl 0), G (.inr 0), genSourceInv q oneArrow ![N, N] 0,
    P.comp (MvPolynomial.rename ρ), hG.edge 0 (hne 0), h₁, h₂,
    fun i j => by
      rw [AlgHom.comp_apply, MvPolynomial.rename_X]
      exact centralLift_gen _ hcen (.inl 0) i j,
    fun i j => by
      rw [AlgHom.comp_apply, MvPolynomial.rename_X]
      exact centralLift_gen _ hcen (.inr 0) i j,
    hPinj.comp (MvPolynomial.rename_injective ρ hρ)⟩

/-- **The Frobenius map of a quiver with one arrow is injective if powers are independent for
every edge.** -/
theorem injective_single (hP : ∀ N M, PowersIndependent q oneArrow ![N, M] ℓ)
    (Q : SourceTargetQuiver.{u, v}) [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Unique Q.I₁]
    (d : Q.I₀ → ℕ) (φ : MvPolynomial (Q.Entry d) ℂ →ₐ[ℂ] LocalizedQuantumQuiverAlgebra q Q d)
    (hφ : IsFrobeniusHom ℓ (fun N => reflectionCoeff q N ℓ) φ) : Function.Injective φ := by
  by_cases he : Q.s default = Q.t default
  · obtain ⟨X, D, Y, χ, hp, h₁, h₂, hX, hD, hχ⟩ :=
      exists_squareModel hℓ h1 hq (hP (d (Q.s default)) (d (Q.s default)))
    exact injective_loop_of_edgeModel hℓ h1 hq default he hp h₁ h₂ χ hX hD hχ φ hφ
  · have hne : ∀ e, Q.s e ≠ Q.t e := fun e => Unique.eq_default e ▸ he
    refine injective_of_powersIndependent hne (fun e => ?_)
      (powersIndependent_of_oneArrow hne (N := d (Q.s default)) (M := d (Q.t default))
        (fun e => by rw [Unique.eq_default e]) (fun e => by rw [Unique.eq_default e]) (hP _ _)) φ hφ
    refine (pow_two_ne_one hℓ h1 hq).1 ?_
    rw [sub_eq_zero] at e
    rw [pow_two]
    nth_rw 2 [e]
    exact q.mul_inv

end QuantumGroup.QuiverFrobenius

end
