/-
The semi-invariants of gl_d on the fibres of the multiplicative moment map are those of GL_d.
-/
import Canon.Lemmas.FurtherTheorems.OpenCell.GlGenerators
import Canon.Lemmas.ShortProofs.QuiverReduction.ChangeOfBasis
import Canon.Lemmas.ShortProofs.QuiverReduction.LocusTwist
import Canon.Lemmas.ShortProofs.QuiverReduction.SemiInvariantImage
import Canon.QuantumGroup.QuantumQuiver.Reduction.Variety

/-!
# Semi-invariants of the group `GL_d`

The semi-invariants of the functions on a fibre of the moment map are defined by conditions on the
Lie algebra of `GL_d`.  They are the functions that every element of the group multiplies by the
character.  One-parameter subgroups of the simple roots and of diagonal matrices generate the group,
and for each of them the condition of the group is that of the Lie algebra, by the derivative of a
polynomial or a Laurent polynomial in the parameter.

## Main results

* `QuantumGroup.GlModuleAlgebra.mem_semiInvariants_iff_generalLinearGroup`: the semi-invariants.
* `QuantumGroup.GlModuleAlgebra.mem_semiInvariantAlgebra_iff_generalLinearGroup`: their algebra.
-/

noncomputable section

universe u v

open QuantumGroup SourceTargetQuiver QuiverFrobenius ReductiveDatum FramedLocusRing
open FurtherTheorems.PuncturedSurface.OpenCell (diagonalUnit generalLinearGroup_induction)
open scoped Polynomial

namespace ShortProofs.QuiverReduction

section Characters

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- A combination of different characters with values in an algebra vanishes only if its
coefficients do. -/
theorem eq_zero_of_forall_character {G ι : Type*} [Monoid G] {χ : ι → G →* ℂ}
    (hχ : Function.Injective χ) {f : ι →₀ R} (h : ∀ s, (f.sum fun n r => χ n s • r) = 0) :
    f = 0 := by
  ext n
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l => ?_
  have hf := linearIndependent_iff.1 ((linearIndependent_monoidHom G ℂ).comp χ hχ)
    (f.mapRange l (map_zero l)) (funext fun s => ?_)
  · simpa using DFunLike.congr_fun hf n
  · have e := congrArg l (h s)
    rw [map_finsuppSum, map_zero] at e
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp), Finsupp.sum,
      Finset.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) e
    simp [mul_comm]

/-- The derivative of a polynomial vanishes exactly when its values at all complex numbers are
equal. -/
theorem derivative_eq_zero_iff (u : R[X]) :
    Polynomial.derivative u = 0 ↔
      ∀ s : ℂ, u.eval (algebraMap ℂ R s) = u.eval (algebraMap ℂ R 0) := by
  constructor
  · intro h s
    have : IsAddTorsionFree R := Module.isTorsionFree_nat_iff_isAddTorsionFree.1
      (Module.IsTorsionFree.trans_faithfulSMul ℕ ℂ R)
    rw [Polynomial.eq_C_of_derivative_eq_zero h]
    simp
  · intro h
    have hχ : Function.Injective fun n : ℕ => powMonoidHom (α := ℂ) n := fun m n hmn =>
      Nat.pow_right_injective le_rfl (by
        have e : (2 : ℂ) ^ m = 2 ^ n := DFunLike.congr_fun hmn 2
        exact_mod_cast e)
    set v := u - Polynomial.C (u.eval (algebraMap ℂ R 0)) with hv
    have hv0 : v.toFinsupp.coeff = 0 := eq_zero_of_forall_character hχ fun s => by
      have e : v.eval (algebraMap ℂ R s) = 0 := by
        rw [hv, Polynomial.eval_sub, Polynomial.eval_C, h s, sub_self]
      rw [Polynomial.eval_eq_sum] at e
      refine Eq.trans (Finset.sum_congr rfl fun n _ => ?_) e
      rw [Polynomial.toFinsupp_apply]
      change s ^ n • v.coeff n = v.coeff n * algebraMap ℂ R s ^ n
      rw [Algebra.smul_def, mul_comm, map_pow]
    have e : u = Polynomial.C (u.eval (algebraMap ℂ R 0)) :=
      sub_eq_zero.1 (Polynomial.ext fun n => by
        rw [← hv, ← Polynomial.toFinsupp_apply, hv0]
        rfl)
    rw [e, Polynomial.derivative_C]

/-- The derivation of the degree multiplies a Laurent polynomial by `n` exactly when its value at
every number `s` is `s ^ n` times that at one. -/
theorem degreeScale_eq_smul_iff (n : ℤ) (u : AddMonoidAlgebra R ℤ) :
    degreeScale (AddMonoidHom.id ℤ) u = (n : ℂ) • u ↔ ∀ s : ℂˣ,
      (u.coeff.sum fun k r => ((s ^ k : ℂˣ) : ℂ) • r) =
        ((s ^ n : ℂˣ) : ℂ) • u.coeff.sum fun _ r => r := by
  have key : (∃ r, u = AddMonoidAlgebra.single n r) ↔ ∀ s : ℂˣ,
      (u.coeff.sum fun k r => ((s ^ k : ℂˣ) : ℂ) • r) =
        ((s ^ n : ℂˣ) : ℂ) • u.coeff.sum fun _ r => r := by
    constructor
    · rintro ⟨r, rfl⟩ s
      rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index rfl]
    · intro h
      refine ⟨u.coeff.sum fun _ r => r, ?_⟩
      have hχ : Function.Injective fun k : ℤ => (Units.coeHom ℂ).comp (zpowGroupHom k) :=
        fun k l hkl => zpow_right_injective₀ (a := (2 : ℝ)) (by norm_num) (by norm_num) (by
          have e : ((2 : ℂ) ^ k) = 2 ^ l := by
            simpa using DFunLike.congr_fun hkl (Units.mk0 (2 : ℂ) two_ne_zero)
          exact Complex.ofReal_injective (by push_cast; exact e))
      refine sub_eq_zero.1 (AddMonoidAlgebra.coeff_injective
        (eq_zero_of_forall_character hχ fun s => ?_))
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sum_sub_index (fun _ _ _ => smul_sub _ _ _),
        AddMonoidAlgebra.coeff_single]
      refine sub_eq_zero.2 ((h s).trans ?_)
      rw [Finsupp.sum_single_index (by simp)]
      rfl
  rw [← key]
  constructor
  · intro h
    refine ⟨u.coeff n, AddMonoidAlgebra.coeff_injective (Finsupp.ext fun k => ?_)⟩
    have e : ((k : ℂ) - n) • u.coeff k = 0 := by
      rw [sub_smul, sub_eq_zero]
      simpa [coeff_degreeScale] using congrArg (fun f => f.coeff k) h
    by_cases hk : k = n
    · rw [hk, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hk]
      exact (smul_eq_zero.1 e).resolve_left (sub_ne_zero.2 (by exact_mod_cast hk))
  · rintro ⟨r, rfl⟩
    exact degreeScale_single _ _ _

end Characters

section OneParameter

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₁] {d : Q.I₀ → ℕ}
  {B : Type*} [CommRing B] [Algebra ℂ B] {φ ψ : FramedLocusRing ℂ Q d →ₐ[ℂ] B}
  {P P' : ∀ v, Matrix (Fin (d v)) (Fin (d v)) B}

/-- The derivative of a function at the points of a family of changes of basis whose logarithmic
derivative is the transpose of an element of the Lie algebra. -/
theorem derivation_conj {D : Derivation ℂ B B} (hφ : ∀ z, D (φ z) = 0) (hP : ∀ v, P v * P' v = 1)
    (h : ∀ a, (gen ℂ Q d a).map ψ =
      P (Q.doubledSource a) * (gen ℂ Q d a).map φ * P' (Q.doubledTarget a))
    (w : Q.I₀) (x : (gl (d w)).lieAlgebra ℂ)
    (hD : ∀ v, (P v).map D =
      (actingFamily w (lieVectorRep (d w) x) v).transpose.map (algebraMap ℂ B) * P v)
    (z : FramedLocusRing ℂ Q d) :
    D (ψ z) = ψ (((FramedLocusRing.action Q d).atVertex w).act (envelopingAlgebra.ι _ ℂ x) z) := by
  let L := Localization.Away (locusDeterminant ℂ Q d)
  let M := actingFamily w (lieVectorRep (d w) x)
  let G : Q.MatrixFamily d B := fun a => (gen ℂ Q d a).map ψ
  have hP' : ∀ v, (P' v).map D = -(P' v * (M v).transpose.map (algebraMap ℂ B)) := by
    intro v
    have e := congrArg (fun N => N.map D * P' v) (mul_eq_one_comm.1 (hP v))
    simp only [map_derivation_mul, hD, map_derivation_one, Matrix.zero_mul, Matrix.add_mul,
      Matrix.mul_assoc, hP, Matrix.mul_one] at e
    exact eq_neg_of_add_eq_zero_left e
  have hG : ∀ a, (G a).map D = (M (Q.doubledSource a)).transpose.map (algebraMap ℂ B) * G a -
      G a * (M (Q.doubledTarget a)).transpose.map (algebraMap ℂ B) := fun a => by
    have e : G a = P (Q.doubledSource a) * (gen ℂ Q d a).map φ * P' (Q.doubledTarget a) := h a
    have h0 : ((gen ℂ Q d a).map φ).map D = 0 := Matrix.ext fun i j => hφ _
    rw [e, map_derivation_mul, map_derivation_mul, h0, hD, hP']
    simp only [Matrix.mul_zero, add_zero, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
    rfl
  have hψ : ∀ p, ψ (toLocus p) = familyEval G p := fun p => by
    have e : (ψ.comp toLocus : MvPolynomial (Q.Entry d) ℂ →ₐ[ℂ] B) = familyEval G :=
      MvPolynomial.algHom_ext fun e => (familyEval_X G e).symm
    exact DFunLike.congr_fun e p
  refine (intertwine_localization (L := L) (Submonoid.powers (locusDeterminant ℂ Q d)) ψ
    (locusDerivation w x) D (fun p => ?_) z).symm.trans
      (congrArg ψ (derivationAct_ι (A := L) _ (locusDerivation w) x z).symm)
  refine (congrArg ψ (localizedDerivation_algebraMap (L := L) _ _ p)).trans
    ((hψ _).trans (Eq.trans ?_ (congrArg D (hψ p).symm)))
  exact familyEval_familyDerivation hG p

variable [LinearOrder Q.I₁] {ξ : Q.I₀ → ℂ}

/-- The fibres of the moment map over scalar matrices are stable under changes of basis. -/
theorem conj_eq_zero (hφ : ∀ z ∈ fibreIdeal ℂ Q d ξ, φ z = 0) (hP : ∀ v, P v * P' v = 1)
    (h : ∀ a, (gen ℂ Q d a).map ψ =
      P (Q.doubledSource a) * (gen ℂ Q d a).map φ * P' (Q.doubledTarget a))
    {z : FramedLocusRing ℂ Q d} (hz : z ∈ fibreIdeal ℂ Q d ξ) : ψ z = 0 := by
  refine (Ideal.span_le (I := RingHom.ker ψ)).2 ?_ hz
  rintro _ ⟨v, i, j, rfl⟩
  have hsub (χ : FramedLocusRing ℂ Q d →ₐ[ℂ] B) : (momentMap ℂ Q d v - ξ v • 1).map χ =
      (momentMap ℂ Q d v).map χ - ξ v • 1 := by
    rw [Matrix.map_sub _ (map_sub χ), Matrix.map_smul _ _ (map_smul χ _),
      Matrix.map_one _ (map_zero χ) (map_one χ)]
  have h0 : (momentMap ℂ Q d v).map φ = ξ v • 1 := sub_eq_zero.1 ((hsub φ).symm.trans
    (Matrix.ext fun i j => hφ _ (Ideal.subset_span ⟨v, i, j, rfl⟩)))
  have h1 : (momentMap ℂ Q d v - ξ v • 1).map ψ = 0 := by
    rw [hsub, map_momentMap_conj hP h, h0, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP,
      sub_self]
  exact congrFun (congrFun h1 i) j

/-- **The conditions of the Lie algebra and of the group agree on a one-parameter subgroup.** -/
theorem act_sub_smul_mem_iff {K : Type*} {D : Derivation ℂ B B}
    {ι : FramedLocusRing ℂ Q d ⧸ fibreIdeal ℂ Q d ξ →ₐ[ℂ] B}
    {e : K → B →ₐ[ℂ] FramedLocusRing ℂ Q d ⧸ fibreIdeal ℂ Q d ξ}
    (he : ∀ s r, e s (ι r) = r) (hι : ∀ r, D (ι r) = 0) {o : K} {χ : K → ℂ} {c : ℂ}
    (hB : ∀ u, D u = c • u ↔ ∀ s, e s u = χ s • e o u) {w : Q.I₀} {x : (gl (d w)).lieAlgebra ℂ}
    {g : GL (Fin (d w)) B} {M : K → GL (Fin (d w)) ℂ}
    (hg : g.1.map D = g.1 * (lieVectorRep (d w) x).map (algebraMap ℂ B))
    (hM : ∀ s, g.1.map (e s) = (M s).1.map (algebraMap ℂ _)) (ho : M o = 1)
    (z : FramedLocusRing ℂ Q d) :
    ((FramedLocusRing.action Q d).atVertex w).act (envelopingAlgebra.ι _ ℂ x) z - c • z ∈
        fibreIdeal ℂ Q d ξ ↔
      ∀ s, changeBasis (Pi.mulSingle w (M s)) z - χ s • z ∈ fibreIdeal ℂ Q d ξ := by
  let π := Ideal.Quotient.mkₐ ℂ (fibreIdeal ℂ Q d ξ)
  let h : ∀ v, GL (Fin (d v)) B := Pi.mulSingle w g
  have hP (v) : (h v).1.transpose * (h v)⁻¹.1.transpose = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]
  obtain ⟨ψ, hψ⟩ := exists_conj hP (ι.comp π)
  have hI : ∀ z ∈ fibreIdeal ℂ Q d ξ, ψ z = 0 := fun z hz => conj_eq_zero (φ := ι.comp π)
    (fun z hz => (congrArg ι (Ideal.Quotient.eq_zero_iff_mem.2 hz)).trans (map_zero ι)) hP hψ hz
  have hD := derivation_conj (D := D) (φ := ι.comp π) (fun z => hι _) hP hψ w x fun v => by
    rcases eq_or_ne v w with rfl | hv
    · simp [h, hg, actingFamily, vertexMatrix_self, Matrix.transpose_map]
    · rw [show h v = 1 from Pi.mulSingle_eq_of_ne hv _]
      simp [actingFamily, vertexMatrix_of_ne hv, map_derivation_one]
  have hs : ∀ s z, e s (ψ z) = π (changeBasis (Pi.mulSingle w (M s)) z) := fun s => by
    let h' : ∀ v, GL (Fin (d v)) ℂ := Pi.mulSingle w (M s)
    have key (v) : Matrix.GeneralLinearGroup.map (e s).toRingHom (h v) =
        Matrix.GeneralLinearGroup.map (algebraMap ℂ _) (h' v) := by
      rcases eq_or_ne v w with rfl | hv
      · rw [show h v = g from Pi.mulSingle_eq_same .., show h' v = M s from Pi.mulSingle_eq_same ..]
        exact Units.ext (hM s)
      · rw [show h v = 1 from Pi.mulSingle_eq_of_ne hv _, show h' v = 1 from
          Pi.mulSingle_eq_of_ne hv _, map_one, map_one]
    refine DFunLike.congr_fun (algHom_ext fun a => ?_ : (e s).comp ψ = π.comp (changeBasis h'))
    have e1 {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) :
        (constTranspose (Q := Q) (d := d) N).map π = N.transpose.map (algebraMap ℂ _) :=
      Matrix.ext fun _ _ => π.commutes _
    have e2 : ((gen ℂ Q d a).map (ι.comp π)).map (e s) = (gen ℂ Q d a).map π :=
      Matrix.ext fun _ _ => he s _
    have e3 := congrArg (fun N => N.map (e s)) (hψ a)
    have e4 := congrArg (fun N => N.map π) (map_changeBasis h' a)
    simp only [Matrix.map_mul (f := e s), Matrix.map_mul (f := π), e1, e2] at e3 e4
    exact (e3.trans (congrArg₂ (fun X Y => X * (gen ℂ Q d a).map π * Y)
      (congrArg (fun u => u.1.transpose) (key (Q.doubledSource a)))
        (congrArg (fun u => u⁻¹.1.transpose) (key (Q.doubledTarget a))))).trans e4.symm
  have hψo : ∀ z, e o (ψ z) = π z := fun z => by
    rw [hs, ho, Pi.mulSingle_one, changeBasis_one, AlgHom.id_apply]
  constructor
  · intro hz s
    have e1 : D (ψ z) = c • ψ z := by
      rw [hD, ← sub_eq_zero, ← map_smul, ← map_sub]
      exact hI _ hz
    refine Ideal.Quotient.eq.1 ((hs s z).symm.trans ?_)
    rw [(hB _).1 e1 s, hψo]
    rfl
  · intro h
    have e1 : D (ψ z) = c • ψ z := (hB _).2 fun s => by
      rw [hs, hψo]
      exact Ideal.Quotient.eq.2 (h s)
    refine Ideal.Quotient.eq_zero_iff_mem.1 (?_ : π _ = 0)
    rw [← hψo, map_sub, map_sub, ← hD, e1, map_smul, map_smul, map_smul, sub_self]

/-- The elementary matrix with the entry `s` at `(i, j)`, as an invertible matrix. -/
def transvectionUnit {N : ℕ} {S : Type*} [CommRing S] {i j : Fin N} (hij : i ≠ j) (s : S) :
    GL (Fin N) S where
  val := Matrix.transvection i j s
  inv := Matrix.transvection i j (-s)
  val_inv := by
    rw [Matrix.transvection_mul_transvection_same _ _ hij, add_neg_cancel, Matrix.transvection_zero]
  inv_val := by
    rw [Matrix.transvection_mul_transvection_same _ _ hij, neg_add_cancel, Matrix.transvection_zero]

/-- An element of the Lie algebra given by a matrix unit off the diagonal kills a class on the fibre
exactly when the elementary matrices of this unit fix it. -/
theorem act_mem_iff_transvection {w : Q.I₀} {x : (gl (d w)).lieAlgebra ℂ} {i j : Fin (d w)}
    (hij : i ≠ j) (hx : lieVectorRep (d w) x = Matrix.single i j 1) (z : FramedLocusRing ℂ Q d) :
    ((FramedLocusRing.action Q d).atVertex w).act (envelopingAlgebra.ι _ ℂ x) z ∈
        fibreIdeal ℂ Q d ξ ↔
      ∀ s : ℂ, changeBasis (Pi.mulSingle w (transvectionUnit hij s)) z - z ∈
        fibreIdeal ℂ Q d ξ := by
  let R := FramedLocusRing ℂ Q d ⧸ fibreIdeal ℂ Q d ξ
  have key := act_sub_smul_mem_iff (ξ := ξ)
    (D := (Polynomial.derivative' (R := R)).restrictScalars ℂ)
    (ι := IsScalarTower.toAlgHom ℂ R R[X])
    (e := fun s : ℂ => (Polynomial.aeval (algebraMap ℂ R s)).restrictScalars ℂ)
    (fun s r => Polynomial.aeval_C _ _) (fun r => Polynomial.derivative_C) (o := 0)
    (χ := fun _ => 1) (c := 0) (fun u => by
      simp only [zero_smul, one_smul]
      exact derivative_eq_zero_iff u) (w := w) (x := x) (g := transvectionUnit hij Polynomial.X)
    (M := transvectionUnit hij) (by
      rw [hx, Matrix.map_single _ _ _ (algebraMap ℂ R[X]), map_one]
      change (Matrix.transvection i j Polynomial.X).map _ = Matrix.transvection i j Polynomial.X * _
      rw [Matrix.transvection, Matrix.map_add _ (map_add _), map_derivation_one, zero_add,
        Matrix.add_mul, Matrix.one_mul, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, add_zero]
      refine (Matrix.map_single _ _ _ (Polynomial.derivative' (R := R))).trans ?_
      exact congrArg (Matrix.single i j) Polynomial.derivative_X) (fun s => by
      change (1 + Matrix.single i j Polynomial.X).map _ = (1 + Matrix.single i j s).map _
      rw [Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _),
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.map_single, Matrix.map_single]
      exact congrArg (1 + Matrix.single i j ·) (Polynomial.aeval_X _))
    (Units.ext (Matrix.transvection_zero _ _)) z
  simpa only [zero_smul, sub_zero, one_smul] using key

/-- The derivation of the Laurent polynomials that multiplies each term by its degree. -/
def degreeDerivation (R : Type*) [CommRing R] [Algebra ℂ R] :
    Derivation ℂ (AddMonoidAlgebra R ℤ) (AddMonoidAlgebra R ℤ) :=
  Derivation.mk' (degreeScale (AddMonoidHom.id ℤ)) fun a b => by
    rw [degreeScale_mul, smul_eq_mul, smul_eq_mul]
    ring

/-- The value of a Laurent polynomial at a number. -/
def laurentEval {R : Type*} [CommRing R] [Algebra ℂ R] (s : ℂˣ) : AddMonoidAlgebra R ℤ →ₐ[ℂ] R :=
  (AddMonoidAlgebra.lift R R ℤ (((algebraMap ℂ R).toMonoidHom.comp (Units.coeHom ℂ)).comp
    (zpowersHom ℂˣ s))).restrictScalars ℂ

theorem laurentEval_apply {R : Type*} [CommRing R] [Algebra ℂ R] (s : ℂˣ)
    (u : AddMonoidAlgebra R ℤ) :
    laurentEval s u = u.coeff.sum fun k r => ((s ^ k : ℂˣ) : ℂ) • r := by
  refine (AddMonoidAlgebra.lift_apply _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
  exact (mul_comm _ _).trans (Algebra.smul_def _ _).symm

/-- The action of a coweight `μ` multiplies a class on the fibre by `n` exactly when the diagonal
matrices `s ^ μ` multiply it by `s ^ n`. -/
theorem act_h_sub_smul_mem_iff (w : Q.I₀) (μ : (Fin (d w) → ℤ) →+ ℤ) (n : ℤ)
    (z : FramedLocusRing ℂ Q d) :
    ((FramedLocusRing.action Q d).atVertex w).act
        (envelopingAlgebra.ι _ ℂ (lieAlgebra.h (gl (d w)) ℂ μ)) z - (n : ℂ) • z ∈
          fibreIdeal ℂ Q d ξ ↔
      ∀ s : ℂˣ, changeBasis (Pi.mulSingle w (diagonalUnit fun i => s ^ μ (Pi.single i 1))) z -
        ((s ^ n : ℂˣ) : ℂ) • z ∈ fibreIdeal ℂ Q d ξ := by
  let R := FramedLocusRing ℂ Q d ⧸ fibreIdeal ℂ Q d ξ
  let T : Multiplicative ℤ →* (AddMonoidAlgebra R ℤ)ˣ := (AddMonoidAlgebra.of R ℤ).toHomUnits
  exact act_sub_smul_mem_iff (ξ := ξ) (D := degreeDerivation R)
    (ι := IsScalarTower.toAlgHom ℂ R (AddMonoidAlgebra R ℤ)) (e := laurentEval)
    (fun s r => AlgHom.commutes (AddMonoidAlgebra.lift R R ℤ _) r)
    (fun r => (degreeScale_single _ _ _).trans (by simp)) (o := 1)
    (χ := fun s => ((s ^ n : ℂˣ) : ℂ)) (c := n) (fun u => by
      refine (degreeScale_eq_smul_iff n u).trans (forall_congr' fun s => ?_)
      rw [laurentEval_apply, laurentEval_apply]
      simp) (w := w) (x := lieAlgebra.h (gl (d w)) ℂ μ)
    (g := diagonalUnit fun i => T (.ofAdd (μ (Pi.single i 1))))
    (M := fun s => diagonalUnit fun i => s ^ μ (Pi.single i 1)) (by
      rw [lieVectorRep_h]
      change (Matrix.diagonal fun i => AddMonoidAlgebra.single (μ (Pi.single i 1)) (1 : R)).map
        (degreeDerivation R) = (Matrix.diagonal fun i =>
          AddMonoidAlgebra.single (μ (Pi.single i 1)) (1 : R)) *
            (Matrix.diagonal fun i => (μ (Pi.single i 1) : ℂ)).map _
      rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _),
        Matrix.diagonal_mul_diagonal]
      exact congrArg Matrix.diagonal (funext fun i => (degreeScale_single _ _ _).trans
        ((Algebra.smul_def _ _).trans (mul_comm _ _))))
    (fun s => by
      change (Matrix.diagonal fun i => AddMonoidAlgebra.single (μ (Pi.single i 1)) (1 : R)).map _ =
        (Matrix.diagonal fun i => ((s ^ μ (Pi.single i 1) : ℂˣ) : ℂ)).map _
      rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _)]
      exact congrArg Matrix.diagonal (funext fun i => by
        rw [laurentEval_apply, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp),
          Algebra.algebraMap_eq_smul_one]))
    ((congrArg diagonalUnit (funext fun i => one_zpow _)).trans (map_one _)) z

end OneParameter

section Group

variable {Q : SourceTargetQuiver.{u, v}} [Fintype Q.I₀] [DecidableEq Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {ξ : Q.I₀ → ℂ} {θ : Q.I₀ → ℤ} {m : ℕ}

omit [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] in
/-- The character `θ ^ m` at a change of basis at one vertex. -/
theorem prod_det_mulSingle [DecidableEq Q.I₀] (w : Q.I₀) (g : GL (Fin (d w)) ℂ) :
    ∏ v, ((Pi.mulSingle w g : ∀ v, GL (Fin (d v)) ℂ) v).1.det ^ (m * θ v) =
      g.1.det ^ (m * θ w) := by
  rw [Fintype.prod_eq_single w fun v hv => by rw [Pi.mulSingle_eq_of_ne hv]; simp,
    Pi.mulSingle_eq_same]

/-- The changes of basis that multiply the class of `z` on a fibre by the character `θ ^ m`. -/
def scalingSubmonoid (ξ : Q.I₀ → ℂ) (θ : Q.I₀ → ℤ) (m : ℕ) (z : FramedLocusRing ℂ Q d) :
    Submonoid (∀ v, GL (Fin (d v)) ℂ) where
  carrier := {h | changeBasis h z - (∏ v, (h v).1.det ^ (m * θ v)) • z ∈ fibreIdeal ℂ Q d ξ}
  one_mem' := by simp [changeBasis_one]
  mul_mem' {a b} ha hb := by
    have e : changeBasis (a * b) z - (∏ v, ((a * b) v).1.det ^ (m * θ v)) • z =
        changeBasis a (changeBasis b z - (∏ v, (b v).1.det ^ (m * θ v)) • z) +
          (∏ v, (b v).1.det ^ (m * θ v)) •
            (changeBasis a z - (∏ v, (a v).1.det ^ (m * θ v)) • z) := by
      rw [changeBasis_mul, AlgHom.comp_apply, map_sub, map_smul, smul_sub, sub_add_sub_cancel,
        smul_smul, ← Finset.prod_mul_distrib]
      simp [mul_zpow, mul_comm]
    simp only [Set.mem_ofPred] at ha hb ⊢
    rw [e]
    exact add_mem (changeBasis_mem_fibreIdeal a hb) (Submodule.smul_of_tower_mem _ _ ha)

end Group

end ShortProofs.QuiverReduction

namespace QuantumGroup.GlModuleAlgebra

open ShortProofs.QuiverReduction

variable {Q : SourceTargetQuiver.{u, v}} [Fintype Q.I₀] [DecidableEq Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

/-- **The semi-invariants are those of the group `GL_d`.**  A function `z` on `M_fr(Q, d)°` is a
semi-invariant of weight `θ ^ m` on the fibre of the moment map over `ξ` exactly when every element
`h` of `GL_d` multiplies its class on the fibre by the character `∏ det (h v) ^ (m θ_v)`. -/
theorem mem_semiInvariants_iff_generalLinearGroup (ξ : Q.I₀ → ℂ) (θ : Q.I₀ → ℤ) (m : ℕ)
    (z : FramedLocusRing ℂ Q d) :
    z ∈ (FramedLocusRing.action Q d).semiInvariants (fibreIdeal ℂ Q d ξ) θ m ↔
      ∀ h : ∀ v, GL (Fin (d v)) ℂ,
        changeBasis h z - (∏ v, (h v).1.det ^ (m * θ v)) • z ∈ fibreIdeal ℂ Q d ξ := by
  have hne (w : Q.I₀) (p : Fin (d w - 1)) : lowIndex (d w) p ≠ highIndex (d w) p := by
    simp [Fin.ext_iff]
  have he (w : Q.I₀) (p : Fin (d w - 1)) :=
    act_mem_iff_transvection (ξ := ξ) (hne w p) (lieVectorRep_e (d w) p) z
  have hf (w : Q.I₀) (p : Fin (d w - 1)) :=
    act_mem_iff_transvection (ξ := ξ) (hne w p).symm (lieVectorRep_f (d w) p) z
  have hh (w : Q.I₀) (μ : (Fin (d w) → ℤ) →+ ℤ) :=
    act_h_sub_smul_mem_iff (ξ := ξ) w μ (m * μ fun _ => θ w) z
  have hdet {w : Q.I₀} {i j : Fin (d w)} (hij : i ≠ j) (s : ℂ) :
      ∏ v, ((Pi.mulSingle w (transvectionUnit hij s) : ∀ v, GL (Fin (d v)) ℂ) v).1.det ^
        (m * θ v) = 1 := by
    rw [prod_det_mulSingle]
    exact (congrArg (· ^ _) (Matrix.det_transvection_of_ne _ _ hij s)).trans (one_zpow _)
  have hμ (w : Q.I₀) (μ : (Fin (d w) → ℤ) →+ ℤ) (s : ℂˣ) :
      ∏ v, ((Pi.mulSingle w (diagonalUnit fun i => s ^ μ (Pi.single i 1)) :
        ∀ v, GL (Fin (d v)) ℂ) v).1.det ^ (m * θ v) =
          ((s ^ (m * μ fun _ => θ w) : ℂˣ) : ℂ) := by
    have e1 : (μ fun _ => θ w) = (∑ i, μ (Pi.single i 1)) * θ w := by
      rw [mul_comm, ← map_sum, Finset.univ_sum_single, ← smul_eq_mul, ← map_zsmul]
      simp [Pi.smul_def]
    have e2 : ∏ i, s ^ μ (Pi.single i 1) = s ^ ∑ i, μ (Pi.single i 1) :=
      (map_prod (zpowersHom ℂˣ s) (fun i => .ofAdd (μ (Pi.single i 1))) Finset.univ).symm.trans
        (congrArg (zpowersHom ℂˣ s) (ofAdd_sum _ _).symm)
    rw [prod_det_mulSingle]
    change (Matrix.diagonal fun i => ((s ^ μ (Pi.single i 1) : ℂˣ) : ℂ)).det ^ (m * θ w) = _
    rw [Matrix.det_diagonal, ← Units.coe_prod, e2, ← Units.val_zpow_eq_zpow_val, ← zpow_mul, e1]
    congr 2
    ring
  have hcast (w : Q.I₀) (μ : (Fin (d w) → ℤ) →+ ℤ) :
      (((m : ℤ) * μ fun _ => θ w : ℤ) : ℂ) = (m : ℂ) * (μ fun _ => θ w : ℤ) := by push_cast; rfl
  have hmem {w : Q.I₀} {g : GL (Fin (d w)) ℂ} {c : ℂ}
      (hc : ∏ v, ((Pi.mulSingle w g : ∀ v, GL (Fin (d v)) ℂ) v).1.det ^ (m * θ v) = c)
      (hg : changeBasis (Pi.mulSingle w g) z - c • z ∈ fibreIdeal ℂ Q d ξ) :
      Pi.mulSingle w g ∈ scalingSubmonoid ξ θ m z := by
    subst hc
    exact hg
  constructor
  · intro hz h
    suffices h ∈ scalingSubmonoid ξ θ m z from this
    refine Submonoid.pi_mem_of_mulSingle_mem _ fun w => ?_
    refine generalLinearGroup_induction ((scalingSubmonoid ξ θ m z).comap
      (MonoidHom.mulSingle (fun v => GL (Fin (d v)) ℂ) w)) (fun i s g hg => ?_)
        (fun p s g hg => ?_) (fun p s g hg => ?_) (h w)
    · let μ := Pi.evalAddMonoidHom (fun _ : Fin (d w) => ℤ) i
      obtain rfl : g = diagonalUnit fun k => s ^ μ (Pi.single k 1) := by
        refine Units.ext (hg.trans (congrArg Matrix.diagonal (funext fun k => ?_)))
        change _ = ((s ^ (Pi.single k 1 : Fin (d w) → ℤ) i : ℂˣ) : ℂ)
        rcases eq_or_ne k i with rfl | hk
        · simp
        · simp [hk, hk.symm]
      exact hmem (hμ w μ s) ((hh w μ).1 (by rw [hcast]; exact (hz w).1 μ) s)
    · obtain rfl : g = transvectionUnit (hne w p) s := Units.ext hg
      exact hmem (hdet _ s) (by rw [one_smul]; exact (he w p).1 ((hz w).2 p).1 s)
    · obtain rfl : g = transvectionUnit (hne w p).symm s := Units.ext hg
      exact hmem (hdet _ s) (by rw [one_smul]; exact (hf w p).1 ((hz w).2 p).2 s)
  · refine fun hz w => ⟨fun μ => ?_, fun p => ⟨(he w p).2 fun s => ?_, (hf w p).2 fun s => ?_⟩⟩
    · rw [← hcast]
      exact (hh w μ).2 fun s => hμ w μ s ▸ hz _
    · simpa only [hdet, one_smul] using hz (Pi.mulSingle w (transvectionUnit (hne w p) s))
    · simpa only [hdet, one_smul] using hz (Pi.mulSingle w (transvectionUnit (hne w p).symm s))

/-- **The graded algebra `S = ⊕ₘ (Z / I ⊗ ℂ_(θ^(-m)))^G`**, `Z / I` being the functions on the fibre
of the moment map over `ξ`: a polynomial `p` over `Z / I` is in `S` exactly when every element `h`
of `GL_d` multiplies its coefficient in each degree `m` by the character `∏ det (h v) ^ (m θ_v)`. -/
theorem mem_semiInvariantAlgebra_iff_generalLinearGroup (ξ : Q.I₀ → ℂ) (θ : Q.I₀ → ℤ)
    (p : (FramedLocusRing ℂ Q d ⧸ fibreIdeal ℂ Q d ξ)[X]) :
    p ∈ (FramedLocusRing.action Q d).semiInvariantAlgebra (fibreIdeal ℂ Q d ξ) θ ↔
      ∀ (h : ∀ v, GL (Fin (d v)) ℂ) (m : ℕ) (z : FramedLocusRing ℂ Q d),
        Ideal.Quotient.mk _ z = p.coeff m →
          Ideal.Quotient.mk _ (changeBasis h z) = (∏ v, (h v).1.det ^ (m * θ v)) • p.coeff m := by
  constructor
  · intro hp h m z hz
    obtain ⟨y, hy, hym⟩ := hp m
    have e1 := Ideal.Quotient.eq.2 ((mem_semiInvariants_iff_generalLinearGroup ξ θ m y).1 hy h)
    have e2 := Ideal.Quotient.eq.2 (map_sub (changeBasis h) z y ▸
      changeBasis_mem_fibreIdeal h (Ideal.Quotient.eq.1 (hz.trans hym.symm)))
    rw [← hym]
    exact e2.trans e1
  · intro h m
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (p.coeff m)
    refine ⟨z, (mem_semiInvariants_iff_generalLinearGroup ξ θ m z).2 fun g => ?_, hz⟩
    exact Ideal.Quotient.eq.1 ((h g m z hz).trans (hz ▸ rfl))

end QuantumGroup.GlModuleAlgebra

end
