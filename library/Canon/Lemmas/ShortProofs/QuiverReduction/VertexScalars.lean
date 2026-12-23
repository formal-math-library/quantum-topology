/-
The degrees in D_q(Mat(Q, d))° are the weights of the scalars at the vertices.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.DegreeParts

/-!
# The scalars at the vertices act on `D_q(Mat(Q, d))°`

The group `GL_d` acts on the matrices of the arrows by change of basis.  The scalars at the vertices
are its centre.  They act by automorphisms of `D_q(Mat(Q, d))°`, and the parts of the grading are
the weight spaces of this torus.

## Main results

* `ShortProofs.QuiverReduction.exists_scalars_mem_degreePart_iff`: the degrees are the weights.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver QuiverFrobenius

namespace ShortProofs.QuiverReduction

variable {k : Type*} [Field k] [Infinite k] {q : kˣ} {Q : SourceTargetQuiver} [DecidableEq Q.I₀]
  [Fintype Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

/-- Different tuples of integers are different characters of the torus. -/
theorem eq_of_forall_prod_zpow_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {x y : ι → ℤ}
    (h : ∀ t : ι → kˣ, ∏ i, t i ^ x i = ∏ i, t i ^ y i) : x = y := by
  funext i
  by_contra hi
  obtain ⟨a, ha⟩ : ∃ a : k, a ^ ((x i - y i).natAbs + 1) ≠ a := by
    by_contra! h'
    have h0 : (Polynomial.X ^ ((x i - y i).natAbs + 1) : Polynomial k) = Polynomial.X :=
      Polynomial.funext fun a => by simpa using h' a
    have := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at this
    omega
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  let s := Units.mk0 a ha0
  have hs : s ^ x i = s ^ y i := by
    simpa [Pi.mulSingle_apply, apply_ite (· ^ _)] using h (Pi.mulSingle i s)
  have hn : s ^ (x i - y i).natAbs = 1 := by
    rw [pow_natAbs_eq_one, zpow_sub, hs, mul_inv_cancel]
  refine ha ?_
  rw [pow_succ, show a ^ (x i - y i).natAbs = 1 from congrArg Units.val hn, one_mul]

/-- **The grading of `D_q(Mat(Q, d))°` is that by the scalars at the vertices.**  These scalars, the
centre of `GL_d`, act on the algebra by change of basis, and the part of degree `δ` is their weight
space of weight `δ`. -/
theorem exists_scalars_mem_degreePart_iff :
    ∃ θ : (Q.I₀ → kˣ) → (DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[k]
        DetLocalizedQuantumQuiverAlgebra q Q d),
      (∀ t x i j, θ t (DetLocalizedQuantumQuiverAlgebra.gen q Q d x i j) =
        (t (Q.doubledSource x) / t (Q.doubledTarget x)) •
          DetLocalizedQuantumQuiverAlgebra.gen q Q d x i j) ∧
      ∀ δ z, z ∈ DetLocalizedQuantumQuiverAlgebra.degreePart Q d q δ ↔
        ∀ t, θ t z = (∏ v, t v ^ δ v) • z := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_isGrading (q := q) (Q := Q) (d := d)
  let A := DetLocalizedQuantumQuiverAlgebra q Q d
  let c (t : Q.I₀ → kˣ) : Multiplicative (Q.I₀ → ℤ) →* A :=
    { toFun := fun δ => algebraMap k A (∏ v, t v ^ δ.toAdd v : kˣ)
      map_one' := by simp
      map_mul' := fun δ γ => by simp [zpow_add, Finset.prod_mul_distrib] }
  have hc (t x δ) : Commute (AlgHom.id k A x) (c t δ) :=
    (Algebra.commutes ((∏ v, t v ^ δ.toAdd v : kˣ) : k) x).symm
  let θ (t : Q.I₀ → kˣ) : A →ₐ[k] A :=
    (AddMonoidAlgebra.liftNCAlgHom (AlgHom.id k A) (c t) (hc t)).comp Φ
  have hθ (t δ z) (hz : z ∈ DetLocalizedQuantumQuiverAlgebra.degreePart Q d q δ) :
      θ t z = (∏ v, t v ^ δ v) • z := by
    rw [AlgHom.comp_apply, hΦ δ z hz, AddMonoidAlgebra.coe_liftNCAlgHom,
      AddMonoidAlgebra.liftNC_single]
    exact (hc t z (.ofAdd δ)).eq.trans (Algebra.smul_def ((∏ v, t v ^ δ v : kˣ) : k) z).symm
  have hs (t : Q.I₀ → kˣ) (a : Q.I₀) : ∏ v, t v ^ (Pi.single a 1 : Q.I₀ → ℤ) v = t a := by
    rw [Fintype.prod_eq_single a fun v hv => by rw [Pi.single_eq_of_ne hv, zpow_zero],
      Pi.single_eq_same, zpow_one]
  have hcancel {a b : k} {x : A} (hx : x ≠ 0) (h : a • x = b • x) : a = b := by
    by_contra hab
    have hu := (IsUnit.mk0 (a - b) (sub_ne_zero.2 hab)).map (algebraMap k A)
    rw [Algebra.smul_def, Algebra.smul_def] at h
    exact hx (hu.mul_right_eq_zero.1 (by rw [map_sub, sub_mul, h, sub_self]))
  refine ⟨θ, fun t x i j => (hθ t _ _ (gen_mem_degreePart x i j)).trans ?_,
    fun δ z => ⟨fun hz t => hθ t δ z hz, fun hz => ?_⟩⟩
  · simp only [Pi.sub_apply, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib, hs,
      div_eq_mul_inv]
  · have hΦθ (t γ) : (Φ (θ t z)).coeff γ = (∏ v, t v ^ γ v) • (Φ z).coeff γ := by
      clear hz
      have hz : z ∈ ⨆ δ, DetLocalizedQuantumQuiverAlgebra.degreePart Q d q δ := by
        rw [iSup_degreePart]
        exact Submodule.mem_top
      induction hz using Submodule.iSup_induction' with
      | mem δ a ha =>
        rw [hθ t δ a ha, Units.smul_def, map_smul, hΦ δ a ha, AddMonoidAlgebra.coeff_smul,
          AddMonoidAlgebra.coeff_single, Finsupp.smul_apply]
        by_cases h : δ = γ
        · rw [h, Units.smul_def]
        · rw [Finsupp.single_eq_of_ne (Ne.symm h), smul_zero, smul_zero]
      | zero => simp
      | add a b _ _ ha hb =>
        rw [map_add, map_add, map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, Finsupp.add_apply, ha, hb, smul_add]
    have h0 (γ) (hγ : γ ≠ δ) : (Φ z).coeff γ = 0 := by
      by_contra h
      refine hγ (eq_of_forall_prod_zpow_eq fun t => Units.ext (hcancel h ?_))
      refine (hΦθ t γ).symm.trans ?_
      rw [hz t, Units.smul_def, map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
    have h1 : (Φ z).coeff = Finsupp.single δ ((Φ z).coeff δ) := Finsupp.ext fun γ => by
      by_cases h : γ = δ
      · rw [h, Finsupp.single_eq_same]
      · rw [h0 γ h, Finsupp.single_eq_of_ne h]
    have h2 := sum_coeff hΦ z
    rw [h1, Finsupp.sum_single_index rfl] at h2
    exact h2 ▸ coeff_mem_degreePart hΦ z δ

end ShortProofs.QuiverReduction
