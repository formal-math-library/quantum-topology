import Canon.NumberTheory.ModularForms.AdelicLevel
import Canon.NumberTheory.ModularForms.EisensteinSeries.DirichletCharacter
import Canon.NumberTheory.ModularForms.HeckeAlgebra.WeightTwo
import Canon.NumberTheory.ModularForms.Hecke.LevelN
import Canon.NumberTheory.ModularForms.ModularCurve.Analytic
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.RingTheory.TensorProduct.Basic

open scoped MatrixGroups ModularForm TensorProduct Pointwise
open UpperHalfPlane CongruenceSubgroup ConjAct

noncomputable section

namespace CongruenceSubgroup

/-- `Γ_H(N) ⊇ Γ₁(N)` has finite index for `N ≥ 1`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, Lemma 4.30, p. 136, prose statement.
Catalogue: nt-def-hecke-ring-t-z-t-o-for-1-m-and-the-intermediate-modular-curv. -/
instance instFiniteIndexGammaH (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    (GammaH N H).FiniteIndex :=
  Subgroup.finiteIndex_of_le (H := Gamma1 N) (by
    rintro _ ⟨γ, -, rfl⟩
    refine ⟨γ.1, ?_, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap]
    convert H.one_mem
    exact Units.ext (Gamma1_mem'.1 γ.2))

/-- `Γ₁(N, M) = Γ₁(N) ∩ Γ₀(M)`: `(a b; c d)` with `a ≡ d ≡ 1`, `c ≡ 0 mod N`, `c ≡ 0 mod M`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 135, prose.
Catalogue: nt-def-mixed-congruence-subgroup-1-n-m-and-its-modular-curves. -/
def Gamma1Gamma0 (N M : ℕ) : Subgroup SL(2, ℤ) :=
  Gamma1 N ⊓ Gamma0 M

end CongruenceSubgroup

/-- The open modular curve `Y₁(N, M) = Γ₁(N, M) \ ℍ`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 135, prose.
Catalogue: nt-def-mixed-congruence-subgroup-1-n-m-and-its-modular-curves. -/
abbrev ModularCurve.Y1Gamma0 (N M : ℕ) : Type := YOf (Gamma1Gamma0 N M)

/-- The compactified modular curve `X₁(N, M) = Γ₁(N, M) \ ℍ*`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 135, prose.
Catalogue: nt-def-mixed-congruence-subgroup-1-n-m-and-its-modular-curves. -/
abbrev ModularCurve.X1Gamma0 (N M : ℕ) : Type := XOf (Gamma1Gamma0 N M)

/-- `X_H(M) = Γ_H(M) \ ℍ*`, between `X₁(M) = X_⊥(M)` and `X₀(M) = X_⊤(M)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, Lemma 4.30, p. 136, prose statement.
Catalogue: nt-def-hecke-ring-t-z-t-o-for-1-m-and-the-intermediate-modular-curv. -/
abbrev ModularCurve.XH (M : ℕ) (H : Subgroup (ZMod M)ˣ) : Type := XOf (GammaH M H)

namespace ModularForm

/-- `[Γ g Γ] f = Σᵢ f ∣[k] g γᵢ`, `γᵢ ∈ (g⁻¹Γg ∩ Γ) \ Γ`, on `M_k(Γ)`, `g ∈ GL(2, ℚ)`, `det g > 0`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.3, p. 119, prose.
Catalogue: nt-con-the-full-hecke-ring-t-acting-on-m-2. -/
def heckeDoubleCoset (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℤ) (g₀ : GL (Fin 2) ℚ)
    (hdet : 0 < (g₀.map (Rat.castHom ℝ)).det.val) : Module.End ℂ (ModularForm Γ k) :=
  let g : GL (Fin 2) ℝ := g₀.map (Rat.castHom ℝ)
  have hg : 0 < g.det.val := hdet
  haveI : (toConjAct g⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ))).IsFiniteRelIndex Γ := by
    have h := Subgroup.IsArithmetic.conj (Γ : Subgroup (GL (Fin 2) ℝ)) g₀⁻¹
    rw [map_inv] at h
    exact ⟨(h.is_commensurable.trans (Subgroup.IsArithmetic.is_commensurable
      (𝒢 := (Γ : Subgroup (GL (Fin 2) ℝ)))).symm).1⟩
  { toFun f := ModularForm.trace _ (ModularForm.translate f g)
    map_add' f f' := by
      ext z
      simp only [ModularForm.coe_trace, Finset.sum_apply, FunLike.coe_add, Pi.add_apply,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      induction q using Quotient.inductionOn with
      | h r =>
        change ((⇑(f + f') ∣[k] g) ∣[k] (_ : GL (Fin 2) ℝ)) z =
          ((⇑f ∣[k] g) ∣[k] (_ : GL (Fin 2) ℝ)) z + ((⇑f' ∣[k] g) ∣[k] (_ : GL (Fin 2) ℝ)) z
        simp only [FunLike.coe_add, SlashAction.add_slash, Pi.add_apply]
    map_smul' c f := by
      ext z
      simp only [ModularForm.coe_trace, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        RingHom.id_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      induction q using Quotient.inductionOn with
      | h r =>
        obtain ⟨_, γ, -, rfl⟩ := r
        change ((⇑(c • f) ∣[k] g) ∣[k] (_ : GL (Fin 2) ℝ)) z =
          c • ((⇑f ∣[k] g) ∣[k] (_ : GL (Fin 2) ℝ)) z
        simp only [FunLike.coe_smul, ModularForm.smul_slash, σ, hg, map_inv,
          Matrix.SpecialLinearGroup.det_mapGL, inv_one, Units.val_one,
          zero_lt_one, ↓reduceIte, ContinuousAlgEquiv.refl_apply, Pi.smul_apply, smul_eq_mul] }

/-- The diamond operator `⟨d⟩`, `d ∈ (ℤ/Nℤ)ˣ`, on `M_k(Γ_H(N))`: `[Γ γ_d Γ]` for
`γ_d = diamondMatrix N d ∈ Γ₀(N)` with lower-right entry `≡ d mod N`, i.e. `f ↦ f ∣[k] γ_d`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.3, p. 119, prose.
Catalogue: nt-con-the-full-hecke-ring-t-acting-on-m-2. -/
def diamondOp (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (k : ℤ) (d : (ZMod N)ˣ) :
    Module.End ℂ (ModularForm (GammaH N H) k) :=
  heckeDoubleCoset (GammaH N H) k (Matrix.SpecialLinearGroup.mapGL ℚ (diamondMatrix N d)) (by
    rw [show Rat.castHom ℝ = algebraMap ℚ ℝ from RingHom.ext_rat _ _,
      Matrix.SpecialLinearGroup.map_mapGL, Matrix.SpecialLinearGroup.det_mapGL, Units.val_one]
    exact one_pos)

/-- The Hecke operator `T_p = [Γ diag(1, p) Γ]` on `M_k(Γ_H(N))`, `p` prime.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.3, p. 119, prose.
Catalogue: nt-con-the-full-hecke-ring-t-acting-on-m-2. -/
def heckeTp (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (k : ℤ) (p : ℕ) :
    Module.End ℂ (ModularForm (GammaH N H) k) :=
  heckeDoubleCoset (GammaH N H) k (CuspForm.heckeDiag 1 p) (by
    suffices ∀ a d : ℕ, 0 < ((CuspForm.heckeDiag a d).map (Rat.castHom ℝ)).det.val from this 1 p
    intro a d
    simp only [CuspForm.heckeDiag]
    split_ifs with h
    · simp only [map_one, Units.val_one, zero_lt_one]
    · simp only [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_map_apply,
        Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Rat.coe_castHom, Matrix.det_fin_two,
        Fin.isValue, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one, Rat.cast_natCast, Rat.cast_zero, mul_zero,
        sub_zero]
      exact_mod_cast Nat.pos_of_ne_zero h)

/-- The full Hecke ring `T̃_ℤ ⊆ End(M₂(Γ_H(N)))`: the subring generated by the diamond operators
`⟨d⟩`, `d ∈ (ℤ/Nℤ)ˣ`, and the `T_p`, `p ∤ N`. For `H = ⊥` it is `T̃_ℤ` of `M₂(Γ₁(N))`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.3, p. 119, prose.
Catalogue: nt-con-the-full-hecke-ring-t-acting-on-m-2. -/
def fullHeckeRing (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    Subalgebra ℤ (Module.End ℂ (ModularForm (GammaH N H) 2)) :=
  Algebra.adjoin ℤ (Set.range (diamondOp N H 2) ∪ heckeTp N H 2 '' {p | p.Prime ∧ ¬ p ∣ N})

/-- `M₂(Γ_H(N), ℤ)`: forms with integral `q`-expansion at `∞`; `M₂(Γ, A) = A ⊗[ℤ] M₂(Γ, ℤ)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.3, p. 120, prose.
Catalogue: nt-not-m-2-a-t-a-and-the-preimage-m-of-a-maximal-ideal. -/
def integralForms (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    AddSubgroup (ModularForm (GammaH N H) 2) :=
  (PowerSeries.map (Int.castRingHom ℂ)).range.toAddSubgroup.comap (qExpansionAddHom one_pos (by
    have hT : ModularGroup.T ∈ GammaH N H := by
      refine ⟨⟨ModularGroup.T, by
        rw [Gamma0_mem]
        simp only [ModularGroup.T, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Int.cast_zero]⟩,
        ?_, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap]
      convert H.one_mem
      exact Units.ext (by
        simp only [Gamma0Map, Fin.isValue, ModularGroup.T, MonoidHom.coe_toHomUnits,
          MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one, Units.val_one])
    rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem hT]
    exact AddSubgroup.mem_zmultiples 1) 2)

/-- A maximal ideal `𝔫` of `T̃_A` is Eisenstein if it contains `T_p - p - 1` for every prime
`p ≡ 1 mod N` (so that `p ∤ N` and `T_p ∈ T̃_ℤ`).
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.3, p. 120, prose (unnumbered).
Catalogue: nt-def-eisenstein-ideal. -/
def IsEisensteinIdeal (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (A : Type*) [CommRing A]
    (n : Ideal (A ⊗[ℤ] fullHeckeRing N H)) : Prop :=
  n.IsMaximal ∧ ∀ p : ℕ, p.Prime → p ≡ 1 [MOD N] → ∀ t : fullHeckeRing N H,
    (t : Module.End ℂ (ModularForm (GammaH N H) 2)) = heckeTp N H 2 p →
      (1 : A) ⊗ₜ[ℤ] t - ((p + 1 : ℕ) : A ⊗[ℤ] fullHeckeRing N H) ∈ n

/-- The Eisenstein subspace `G₂(Γ) = E₂(Γ₁(N)) ∩ M₂(Γ)`, `Γ₁(N) ≤ Γ`, complement of `S₂(Γ)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.3, p. 119, prose.
Catalogue: nt-con-eisenstein-subspace-of-modular-forms. -/
def eisensteinSubspaceOf (N : ℕ) (Γ : Subgroup SL(2, ℤ)) (_hΓ : Gamma1 N ≤ Γ) :
    Submodule ℂ (ModularForm Γ 2) where
  carrier := {f | ∃ g ∈ eisensteinSubspace N 2, ⇑g = ⇑f}
  zero_mem' := ⟨0, Submodule.zero_mem _, by simp only [FunLike.coe_zero]⟩
  add_mem' := by
    rintro f f' ⟨g, hg, hgf⟩ ⟨g', hg', hgf'⟩
    exact ⟨g + g', Submodule.add_mem _ hg hg', by simp only [FunLike.coe_add, hgf, hgf']⟩
  smul_mem' c := by
    rintro f ⟨g, hg, hgf⟩
    exact ⟨c • g, Submodule.smul_mem _ c hg, by simp only [FunLike.coe_smul, hgf]⟩

end ModularForm

/-- `L_p(Sym² f, s) = ((1 - α²x)(1 - αβx)(1 - β²x))⁻¹`, `x = p^{-s}`, `α + β = a_p(f)`, `αβ = δ_p p`
(`δ_p = 0` iff `p ∣ N`), i.e. `((1 - δ_p p x)(1 - (a_p² - 2δ_p p) x + δ_p p² x²))⁻¹`, `f ∈ S₂`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 125, prose (§4.4).
Catalogue: nt-def-symmetric-square-l-function. -/
def CuspForm.symSquareEulerFactor (N : ℕ) (f : CuspForm (Gamma0 N) 2) (p : ℕ) (s : ℂ) : ℂ :=
  let a := (qExpansion 1 f).coeff p
  let e : ℂ := if p ∣ N then 0 else p
  let x := (p : ℂ) ^ (-s)
  ((1 - e * x) * (1 - (a ^ 2 - 2 * e) * x + e ^ 2 * x ^ 2))⁻¹

open scoped Classical in
/-- The symmetric square L-function `L(Sym² f, s)` of a newform `f ∈ S₂(Γ₀(N))` of level `N`: the
product `∏_p L_p(Sym² f, s)` where it converges, for `Re s > 2`, and its analytic continuation
elsewhere, which is an entire function.

For any `f ∈ S₂(Γ₀(N))` it is the meromorphic continuation of the product to `ℂ`, in meromorphic
normal form, if there is one that is holomorphic for `Re s > 2`. Only if there is none is it the
product at every `s`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 125, prose (§4.4).
Catalogue: nt-def-symmetric-square-l-function. -/
def CuspForm.symSquareLFunction (N : ℕ) (f : CuspForm (Gamma0 N) 2) : ℂ → ℂ :=
  if h : ∃ F : ℂ → ℂ, MeromorphicOn F Set.univ ∧ ∀ s : ℂ, 2 < s.re →
      AnalyticAt ℂ F s ∧ F s = ∏' p : Nat.Primes, symSquareEulerFactor N f p s then
    toMeromorphicNFOn h.choose Set.univ
  else fun s => ∏' p : Nat.Primes, symSquareEulerFactor N f p s
