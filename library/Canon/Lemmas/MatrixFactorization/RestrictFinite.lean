/-
Finite-dimensional cohomology of a restricted graded factorization.
-/
import Canon.Lemmas.MatrixFactorization.NullHomotopy
import Canon.MatrixFactorization.Restrict
import Canon.MatrixFactorization.CohomologyFunctor
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Finsupp.Interval
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Finite cohomology of a restricted factorization

A graded factorization `M` of finite rank over `ℚ[x_i : i ∈ ι]`, restricted to the variables in
the image of an injection `f : κ → ι`, has infinite rank as soon as a variable lies outside that
image.  If, modulo the variables in the image, some power of every other variable is
null-homotopic on `M`, the restriction still has finite-dimensional cohomology, which vanishes in
all but finitely many degrees.

Modulo the variables in the image of `f` the restricted factorization is the free module with
basis `M.Gen` over the polynomial ring in the remaining variables, which is Noetherian: the
cocycles form a finitely generated submodule, and a monomial containing a null-homotopic power
of a variable takes cocycles to coboundaries.

## Main results

* `MatrixFactorization.exists_fg_le_ker_of_nullHomotopic`: the Noetherian argument.
* `MatrixFactorization.GradedFactorization.finite_cohomology_restrict`: the cohomology of the
  restriction is finite-dimensional in every parity and degree.
* `MatrixFactorization.GradedFactorization.exists_finset_subsingleton_cohomology_restrict`: it
  vanishes outside a finite set of degrees.
* `MatrixFactorization.GradedFactorization.finite_directSum_cohomology_restrict`: the sum of
  the cohomology over all parities and degrees is finite-dimensional.
-/

open CategoryTheory
open scoped DirectSum

namespace MatrixFactorization

section Core

variable {G σ : Type}

/-- Multiplication by `x_i ^ e` on the vector space with basis the monomials in the variables `σ`
times the elements of `G`. -/
noncomputable def monomialShift (G : Type) {σ : Type} (i : σ) (e : ℕ) :
    (G × (σ →₀ ℕ) →₀ ℚ) →ₗ[ℚ] (G × (σ →₀ ℕ) →₀ ℚ) :=
  Finsupp.lmapDomain ℚ ℚ fun x => (x.1, x.2 + Finsupp.single i e)

/-- The vector space with basis the monomials in the variables `σ` times the elements of `G`, as
the free module on `G` over the polynomial ring in the variables `σ`. -/
noncomputable def polyCoordinates (G σ : Type) :
    (G × (σ →₀ ℕ) →₀ ℚ) ≃ₗ[ℚ] (G →₀ MvPolynomial σ ℚ) :=
  (Finsupp.curryLinearEquiv ℚ).trans
    (Finsupp.mapRange.linearEquiv (MvPolynomial.basisMonomials σ ℚ).repr.symm)

/-- The polynomial coordinates of a monomial times a basis element. -/
theorem polyCoordinates_single (g : G) (m : σ →₀ ℕ) (c : ℚ) :
    polyCoordinates G σ (Finsupp.single (g, m) c)
      = Finsupp.single g (MvPolynomial.monomial m c) := by
  simp [polyCoordinates, MvPolynomial.basisMonomials]
  rfl

/-- In polynomial coordinates the shift is multiplication by `x_i ^ e`. -/
theorem polyCoordinates_monomialShift (i : σ) (e : ℕ) (v : G × (σ →₀ ℕ) →₀ ℚ) :
    polyCoordinates G σ (monomialShift G i e v)
      = (MvPolynomial.X i ^ e : MvPolynomial σ ℚ) • polyCoordinates G σ v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | single x c =>
    obtain ⟨g, m⟩ := x
    rw [monomialShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      polyCoordinates_single, polyCoordinates_single, Finsupp.smul_single, smul_eq_mul,
      MvPolynomial.monomial_add_single, mul_comm]

/-- An additive map between modules over a polynomial ring with rational coefficients that
commutes with the rational scalars and with the multiplication by every variable is linear. -/
theorem map_mvPolynomial_smul {M N : Type} [AddCommGroup M] [Module (MvPolynomial σ ℚ) M]
    [Module ℚ M] [IsScalarTower ℚ (MvPolynomial σ ℚ) M]
    [AddCommGroup N] [Module (MvPolynomial σ ℚ) N] [Module ℚ N]
    [IsScalarTower ℚ (MvPolynomial σ ℚ) N] (φ : M →ₗ[ℚ] N)
    (hφ : ∀ i x, φ ((MvPolynomial.X i : MvPolynomial σ ℚ) • x)
      = (MvPolynomial.X i : MvPolynomial σ ℚ) • φ x)
    (p : MvPolynomial σ ℚ) (x : M) : φ (p • x) = p • φ x := by
  induction p using MvPolynomial.induction_on generalizing x with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, algebraMap_smul, algebraMap_smul, map_smul]
  | add p q hp hq => rw [add_smul, add_smul, map_add, hp, hq]
  | mul_X p i hp => rw [mul_smul, mul_smul, hp, hφ]

/-- **Noetherian core.**  Let `D` be an endomorphism of the vector space with basis the monomials
in finitely many variables times the elements of a finite set, commuting with the multiplication
by every variable.  If for every variable some power of it is null-homotopic with respect to `D`,
then the kernel of `D` is spanned, modulo the image of `D`, by finitely many of its elements. -/
theorem exists_fg_le_ker_of_nullHomotopic [Finite G] [Finite σ]
    (D : (G × (σ →₀ ℕ) →₀ ℚ) →ₗ[ℚ] (G × (σ →₀ ℕ) →₀ ℚ))
    (hD : ∀ i, D ∘ₗ monomialShift G i 1 = monomialShift G i 1 ∘ₗ D)
    (hh : ∀ i, ∃ (N : ℕ) (h : (G × (σ →₀ ℕ) →₀ ℚ) →ₗ[ℚ] (G × (σ →₀ ℕ) →₀ ℚ)),
      monomialShift G i N = h ∘ₗ D + D ∘ₗ h) :
    ∃ W : Submodule ℚ (G × (σ →₀ ℕ) →₀ ℚ), W.FG ∧ W ≤ LinearMap.ker D ∧
      LinearMap.ker D ≤ W ⊔ LinearMap.range D := by
  classical
  choose N h hh using hh
  let Φ := polyCoordinates G σ
  let D' : (G →₀ MvPolynomial σ ℚ) →ₗ[ℚ] (G →₀ MvPolynomial σ ℚ) :=
    Φ.toLinearMap ∘ₗ D ∘ₗ Φ.symm.toLinearMap
  have hD'apply : ∀ x, D' x = Φ (D (Φ.symm x)) := fun x => rfl
  have hD' : ∀ i x, D' ((MvPolynomial.X i : MvPolynomial σ ℚ) • x)
      = (MvPolynomial.X i : MvPolynomial σ ℚ) • D' x := by
    intro i x
    have h1 : (MvPolynomial.X i : MvPolynomial σ ℚ) • x
        = Φ (monomialShift G i 1 (Φ.symm x)) := by
      rw [polyCoordinates_monomialShift, pow_one, LinearEquiv.apply_symm_apply]
    have h2 := LinearMap.congr_fun (hD i) (Φ.symm x)
    simp only [LinearMap.comp_apply] at h2
    rw [hD'apply, hD'apply, h1, LinearEquiv.symm_apply_apply, h2, polyCoordinates_monomialShift,
      pow_one]
  let DS : (G →₀ MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (G →₀ MvPolynomial σ ℚ) :=
    { toFun := D'
      map_add' := D'.map_add
      map_smul' := fun p x => map_mvPolynomial_smul D' hD' p x }
  have hDS : ∀ x, DS x = Φ (D (Φ.symm x)) := fun x => rfl
  have hzero : ∀ y, DS y = 0 → D (Φ.symm y) = 0 := by
    intro y hy
    apply Φ.injective
    rw [← hDS, hy, map_zero]
  obtain ⟨F, hF⟩ := IsNoetherian.noetherian (LinearMap.ker DS)
  let c : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm N
  let B : Set (G →₀ MvPolynomial σ ℚ) :=
    (fun p : (G →₀ MvPolynomial σ ℚ) × (σ →₀ ℕ) => MvPolynomial.monomial p.2 (1 : ℚ) • p.1) ''
      ((F : Set (G →₀ MvPolynomial σ ℚ)) ×ˢ Set.Iic c)
  have hBfin : B.Finite := (F.finite_toSet.prod (Set.finite_Iic c)).image _
  have hFker : ∀ y ∈ F, y ∈ LinearMap.ker DS := fun y hy => hF ▸ Submodule.subset_span hy
  have hBker : ∀ b ∈ B, b ∈ LinearMap.ker DS := by
    rintro _ ⟨⟨y, m⟩, ⟨hy, -⟩, rfl⟩
    exact Submodule.smul_mem _ _ (hFker y hy)
  have hrange : ∀ i, ∀ y ∈ LinearMap.ker DS,
      (MvPolynomial.X i ^ N i : MvPolynomial σ ℚ) • y ∈ LinearMap.range DS := by
    intro i y hy
    refine ⟨Φ (h i (Φ.symm y)), ?_⟩
    have h1 : (MvPolynomial.X i ^ N i : MvPolynomial σ ℚ) • y
        = Φ (monomialShift G i (N i) (Φ.symm y)) := by
      rw [polyCoordinates_monomialShift, LinearEquiv.apply_symm_apply]
    rw [h1, hh i, hDS, LinearEquiv.symm_apply_apply]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hzero y hy, map_zero, zero_add]
  let P : Submodule ℚ (G →₀ MvPolynomial σ ℚ) :=
    Submodule.span ℚ B ⊔ (LinearMap.range DS).restrictScalars ℚ
  have hP : ∀ y ∈ F, ∀ p : MvPolynomial σ ℚ, p • y ∈ P := by
    intro y hy p
    induction p using MvPolynomial.induction_on' with
    | monomial m a =>
      have e : MvPolynomial.monomial m a = a • MvPolynomial.monomial m (1 : ℚ) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [e, smul_assoc]
      refine P.smul_mem a ?_
      by_cases hm : m ≤ c
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨(y, m), ⟨hy, hm⟩, rfl⟩)
      · rw [Finsupp.le_def] at hm
        obtain ⟨i, hi⟩ := not_forall.mp hm
        have hc : c i = N i := rfl
        have hi' : Finsupp.single i (N i) ≤ m := by
          rw [Finsupp.single_le_iff]
          omega
        have e2 : MvPolynomial.monomial m (1 : ℚ)
            = MvPolynomial.monomial (m - Finsupp.single i (N i)) 1 * MvPolynomial.X i ^ N i := by
          rw [← MvPolynomial.monomial_add_single, tsub_add_cancel_of_le hi']
        rw [e2, mul_smul]
        exact Submodule.mem_sup_right
          ((LinearMap.range DS).smul_mem _ (hrange i y (hFker y hy)))
    | add p q hp hq =>
      rw [add_smul]
      exact P.add_mem hp hq
  have hker : ∀ x ∈ LinearMap.ker DS, x ∈ P := by
    intro x hx
    rw [← hF, Submodule.mem_span_finset] at hx
    obtain ⟨f, -, rfl⟩ := hx
    exact P.sum_mem fun y hy => hP y hy (f y)
  refine ⟨(Submodule.span ℚ B).map Φ.symm.toLinearMap, (Submodule.fg_span hBfin).map _, ?_, ?_⟩
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    intro b hb
    exact hzero b (hBker b hb)
  · intro x hx
    have hx' : Φ x ∈ LinearMap.ker DS := by
      rw [LinearMap.mem_ker, hDS, LinearEquiv.symm_apply_apply, LinearMap.mem_ker.mp hx, map_zero]
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hker _ hx')
    obtain ⟨z, rfl⟩ := hv
    refine Submodule.mem_sup.mpr
      ⟨Φ.symm u, Submodule.mem_map_of_mem hu, D (Φ.symm z), ⟨_, rfl⟩, ?_⟩
    apply Φ.injective
    rw [map_add, LinearEquiv.apply_symm_apply, ← huv, hDS]

end Core

section Bridge

variable {ι κ : Type} {f : κ → ι} {N : Type} [AddCommGroup N] [Module (MvPolynomial ι ℚ) N]
  {G : Type}

/-- Modulo the variables in the image of `f`, the multiplication by a power of a variable outside
that image shifts the monomials. -/
theorem reduce_restrictLinearMap_X_pow_smul (hf : Function.Injective f)
    (b : Module.Basis G (MvPolynomial ι ℚ) N) (i : {i // i ∉ Set.range f}) (e : ℕ) :
    reduce (restrictBasis hf b) (restrictBasis hf b)
        (restrictLinearMap f ((MvPolynomial.X (i : ι) ^ e : MvPolynomial ι ℚ) •
          (LinearMap.id : N →ₗ[MvPolynomial ι ℚ] N)))
      = monomialShift G i e := by
  classical
  refine Finsupp.lhom_ext fun x r => ?_
  obtain ⟨g, m⟩ := x
  ext ⟨g', m'⟩
  rw [← Finsupp.smul_single_one, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
    reduce_single, restrictBasis_repr_restrictLinearMap, monomialShift, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.single_apply]
  simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  congr 1
  by_cases hg : g = g'
  · subst hg
    simp only [if_true, mul_one, Prod.mk.injEq, true_and]
    by_cases hm : m ≤ m'
    · rw [if_pos hm, MvPolynomial.constantCoeff_eq, MatrixFactorization.coeff_splitVariables,
        Finsupp.mapDomain_zero, add_zero, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.coeff_monomial]
      have key : Finsupp.single (i : ι) e = (m' - m).mapDomain Subtype.val
          ↔ m + Finsupp.single i e = m' := by
        rw [← Finsupp.mapDomain_single (f := (Subtype.val : {i // i ∉ Set.range f} → ι))]
        constructor
        · intro h
          rw [Finsupp.mapDomain_injective Subtype.val_injective h, add_tsub_cancel_of_le hm]
        · intro h
          rw [← h, add_tsub_cancel_left]
      simp only [key]
    · rw [if_neg hm, map_zero, if_neg]
      intro h
      exact hm (h ▸ le_self_add)
  · simp [hg]

/-- Modulo the variables in the image of `f`, the multiplication by a polynomial in the ideal
that these variables generate is zero. -/
theorem reduce_restrictLinearMap_smul_of_mem_span (hf : Function.Injective f)
    (b : Module.Basis G (MvPolynomial ι ℚ) N) {q : MvPolynomial ι ℚ}
    (hq : q ∈ Ideal.span (Set.range fun k => (MvPolynomial.X (f k) : MvPolynomial ι ℚ))) :
    reduce (restrictBasis hf b) (restrictBasis hf b)
        (restrictLinearMap f (q • (LinearMap.id : N →ₗ[MvPolynomial ι ℚ] N))) = 0 := by
  have hzero : reduce (restrictBasis hf b) (restrictBasis hf b)
      (0 : RestrictVariables f N →ₗ[MvPolynomial κ ℚ] RestrictVariables f N) = 0 := by
    have := reduce_sub (restrictBasis hf b) (restrictBasis hf b)
      (0 : RestrictVariables f N →ₗ[MvPolynomial κ ℚ] RestrictVariables f N) 0
    rwa [sub_zero, sub_self] at this
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨k, rfl⟩ := hq
    refine Finsupp.lhom_ext fun x r => ?_
    ext y
    have e : restrictLinearMap f ((MvPolynomial.X (f k) : MvPolynomial ι ℚ) •
        (LinearMap.id : N →ₗ[MvPolynomial ι ℚ] N)) (restrictBasis hf b x)
        = (MvPolynomial.X k : MvPolynomial κ ℚ) • restrictBasis hf b x := by
      show (MvPolynomial.X (f k) : MvPolynomial ι ℚ) • (show N from restrictBasis hf b x)
        = MvPolynomial.rename f (MvPolynomial.X k : MvPolynomial κ ℚ) •
          (show N from restrictBasis hf b x)
      rw [MvPolynomial.rename_X]
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, reduce_single, e, map_smul,
      Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, MvPolynomial.constantCoeff_X,
      zero_mul, mul_zero]
    rfl
  | zero =>
    rw [zero_smul]
    exact hzero
  | add p q _ _ hp hq =>
    have e : restrictLinearMap f ((p + q) • (LinearMap.id : N →ₗ[MvPolynomial ι ℚ] N))
        = restrictLinearMap f (p • (LinearMap.id : N →ₗ[MvPolynomial ι ℚ] N))
          + restrictLinearMap f (q • (LinearMap.id : N →ₗ[MvPolynomial ι ℚ] N)) :=
      LinearMap.ext fun x => add_smul p q (show N from x)
    rw [e, reduce_add, hp, hq, add_zero]
  | smul r q _ hq =>
    have e : restrictLinearMap f ((r • q) • (LinearMap.id : N →ₗ[MvPolynomial ι ℚ] N))
        = restrictLinearMap f (r • (LinearMap.id : N →ₗ[MvPolynomial ι ℚ] N)) ∘ₗ
          restrictLinearMap f (q • (LinearMap.id : N →ₗ[MvPolynomial ι ℚ] N)) :=
      LinearMap.ext fun x => smul_assoc r q (show N from x)
    rw [e, reduce_comp (restrictBasis hf b) (restrictBasis hf b) (restrictBasis hf b), hq,
      LinearMap.comp_zero]

end Bridge

namespace GradedFactorization

variable {ι κ : Type} {n : ℕ} {w : MvPolynomial κ ℚ}

open Classical in
/-- The projection of `M / 𝔪M` onto its part of parity `ε` and degree `j`. -/
noncomputable def partProj (N : GradedFactorization κ n w) (ε : ZMod 2) (j : ℤ) :
    (N.Gen →₀ ℚ) →ₗ[ℚ] (N.Gen →₀ ℚ) :=
  (Finsupp.supported ℚ ℚ {g | N.parity g = ε ∧ N.deg g = j}).subtype ∘ₗ
    Finsupp.restrictDom ℚ ℚ {g | N.parity g = ε ∧ N.deg g = j}

/-- The projection onto the part of parity `ε` and degree `j` takes its values in that part. -/
theorem partProj_mem (N : GradedFactorization κ n w) (ε : ZMod 2) (j : ℤ) (x : N.Gen →₀ ℚ) :
    N.partProj ε j x ∈ N.homogeneousPart ε j := by
  classical
  exact (Finsupp.restrictDom ℚ ℚ {g | N.parity g = ε ∧ N.deg g = j} x).2

/-- The projection onto the part of parity `ε` and degree `j` fixes that part. -/
theorem partProj_of_mem (N : GradedFactorization κ n w) {ε : ZMod 2} {j : ℤ} {x : N.Gen →₀ ℚ}
    (hx : x ∈ N.homogeneousPart ε j) : N.partProj ε j x = x := by
  classical
  exact congrArg Subtype.val (LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype
    (M := ℚ) (R := ℚ) {g | N.parity g = ε ∧ N.deg g = j}) ⟨x, hx⟩)

/-- The projection onto the part of parity `ε` and degree `j` kills the other parts. -/
theorem partProj_of_mem_of_ne (N : GradedFactorization κ n w) {ε ε' : ZMod 2} {j j' : ℤ}
    {x : N.Gen →₀ ℚ} (hx : x ∈ N.homogeneousPart ε' j') (hne : ¬(ε' = ε ∧ j' = j)) :
    N.partProj ε j x = 0 := by
  classical
  show Finsupp.filter _ x = 0
  rw [Finsupp.filter_eq_zero_iff]
  intro g hg
  by_contra hxg
  have := (Finsupp.mem_supported ℚ x).mp hx (Finsupp.mem_support_iff.mpr hxg)
  exact hne ⟨this.1.symm.trans hg.1, this.2.symm.trans hg.2⟩

/-- The reduced differential takes the part of parity `ε` and degree `j` of an element to the
part of parity `ε + 1` and degree `j + n + 1` of its image. -/
theorem dBar_partProj (N : GradedFactorization κ n w) (ε : ZMod 2) (j : ℤ) (x : N.Gen →₀ ℚ) :
    N.dBar (N.partProj ε j x) = N.partProj (ε + 1) (j + (n + 1)) (N.dBar x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g c =>
    have hg : Finsupp.single g c ∈ N.homogeneousPart (N.parity g) (N.deg g) :=
      Finsupp.single_mem_supported ℚ c ⟨rfl, rfl⟩
    have hd : N.dBar (Finsupp.single g c)
        ∈ N.homogeneousPart (N.parity g + 1) (N.deg g + (n + 1)) :=
      reduce_mem_supported N.d_graded (N.parity g) (N.deg g) _ hg
    by_cases h : N.parity g = ε ∧ N.deg g = j
    · obtain ⟨rfl, rfl⟩ := h
      rw [partProj_of_mem N hg, partProj_of_mem N hd]
    · rw [partProj_of_mem_of_ne N hg h, map_zero, partProj_of_mem_of_ne N hd]
      rintro ⟨h1, h2⟩
      exact h ⟨add_right_cancel h1, by omega⟩

/-- If the cocycles are spanned by a subspace `W` modulo the coboundaries, then every cocycle of
parity `ε` and degree `j` is the part of that parity and degree of an element of `W`, up to a
coboundary. -/
theorem exists_partProj_add_dBar (N : GradedFactorization κ n w)
    {W : Submodule ℚ (N.Gen →₀ ℚ)} (h2 : LinearMap.ker N.dBar ≤ W ⊔ LinearMap.range N.dBar)
    (ε : ZMod 2) (j : ℤ) {x : N.Gen →₀ ℚ}
    (hx : x ∈ LinearMap.ker N.dBar ⊓ N.homogeneousPart ε j) :
    ∃ u ∈ W, ∃ z, x = N.partProj ε j u + N.dBar z := by
  obtain ⟨u, hu, v, ⟨z, rfl⟩, huv⟩ := Submodule.mem_sup.mp (h2 hx.1)
  refine ⟨u, hu, N.partProj (ε - 1) (j - (n + 1)) z, ?_⟩
  rw [dBar_partProj, sub_add_cancel, sub_add_cancel, ← map_add, huv, partProj_of_mem N hx.2]

/-- If the cocycles of a graded factorization are spanned, modulo the coboundaries, by a
finite-dimensional space of cocycles, then its cohomology in every parity and degree is
finite-dimensional. -/
theorem finite_cohomology_of_fg (N : GradedFactorization κ n w)
    {W : Submodule ℚ (N.Gen →₀ ℚ)} (hW : W.FG) (h1 : W ≤ LinearMap.ker N.dBar)
    (h2 : LinearMap.ker N.dBar ≤ W ⊔ LinearMap.range N.dBar) (ε : ZMod 2) (j : ℤ) :
    Module.Finite ℚ (N.cohomology ε j) := by
  have : Module.Finite ℚ W := Module.Finite.iff_fg.mpr hW
  let φ : W →ₗ[ℚ] ↥(LinearMap.ker N.dBar ⊓ N.homogeneousPart ε j) :=
    LinearMap.codRestrict _ (N.partProj ε j ∘ₗ W.subtype) fun u => by
      refine ⟨?_, N.partProj_mem ε j _⟩
      show N.dBar (N.partProj ε j (u : N.Gen →₀ ℚ)) = 0
      rw [dBar_partProj, LinearMap.mem_ker.mp (h1 u.2), map_zero]
  refine Module.Finite.of_surjective (N.cohomologyClass ε j ∘ₗ φ) fun y => ?_
  obtain ⟨x, rfl⟩ := N.cohomologyClass_surjective ε j y
  obtain ⟨u, hu, z, hz⟩ := N.exists_partProj_add_dBar h2 ε j x.2
  refine ⟨⟨u, hu⟩, ?_⟩
  rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, cohomologyClass_eq_zero_iff]
  refine ⟨-z, ?_⟩
  rw [map_neg]
  show -N.dBar z = N.partProj ε j u - (x : N.Gen →₀ ℚ)
  rw [hz]
  abel

/-- If the cocycles of a graded factorization are spanned, modulo the coboundaries, by a
finite-dimensional space, then its cohomology vanishes in all but finitely many degrees. -/
theorem exists_finset_subsingleton_cohomology (N : GradedFactorization κ n w)
    {W : Submodule ℚ (N.Gen →₀ ℚ)} (hW : W.FG)
    (h2 : LinearMap.ker N.dBar ≤ W ⊔ LinearMap.range N.dBar) :
    ∃ J : Finset ℤ, ∀ (ε : ZMod 2) (j : ℤ), j ∉ J → Subsingleton (N.cohomology ε j) := by
  classical
  obtain ⟨T, rfl⟩ := hW
  refine ⟨T.biUnion fun t => t.support.image N.deg, fun ε j hj => ?_⟩
  have hz : ∀ u ∈ Submodule.span ℚ (T : Set (N.Gen →₀ ℚ)), N.partProj ε j u = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem t ht =>
      show Finsupp.filter _ t = 0
      rw [Finsupp.filter_eq_zero_iff]
      intro g hg
      by_contra hne
      exact hj (Finset.mem_biUnion.mpr
        ⟨t, ht, Finset.mem_image.mpr ⟨g, Finsupp.mem_support_iff.mpr hne, hg.2⟩⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, hx, smul_zero]
  have h0 : ∀ y : N.cohomology ε j, y = 0 := by
    intro y
    obtain ⟨x, rfl⟩ := N.cohomologyClass_surjective ε j y
    rw [cohomologyClass_eq_zero_iff]
    obtain ⟨u, hu, z, hxz⟩ := N.exists_partProj_add_dBar h2 ε j x.2
    exact ⟨z, by rw [hxz, hz u hu, zero_add]⟩
  exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

/-- Let `M` be a graded factorization of finite rank over a polynomial ring, of a potential in the
variables in the image of `f`, with finitely many variables outside that image.  If for every
variable outside the image some power of it is null-homotopic on `M` modulo the variables in the
image, then the cocycles of the restriction of `M` modulo the variables are spanned, modulo the
coboundaries, by finitely many cocycles. -/
theorem exists_fg_le_ker_dBar_restrict (f : κ → ι) (hf : Function.Injective f)
    (M : GradedFactorization ι n (MvPolynomial.rename f w)) [Finite M.Gen]
    [Finite {i // i ∉ Set.range f}]
    (hM : ∀ i, i ∉ Set.range f → ∃ N : ℕ, (MvPolynomial.X i ^ N : MvPolynomial ι ℚ)
      ∈ M.nullHomotopicIdeal ⊔ Ideal.span (Set.range fun k => (MvPolynomial.X (f k) : _))) :
    ∃ W : Submodule ℚ ((M.restrict f hf).Gen →₀ ℚ), W.FG ∧
      W ≤ LinearMap.ker (M.restrict f hf).dBar ∧
      LinearMap.ker (M.restrict f hf).dBar ≤ W ⊔ LinearMap.range (M.restrict f hf).dBar := by
  have hd : (M.restrict f hf).dBar = reduce (restrictBasis hf M.basis) (restrictBasis hf M.basis)
      (restrictLinearMap f M.d) := rfl
  refine exists_fg_le_ker_of_nullHomotopic (G := M.Gen) (M.restrict f hf).dBar (fun i => ?_)
    (fun i => ?_)
  · rw [hd, ← reduce_restrictLinearMap_X_pow_smul hf M.basis i 1, ← reduce_comp, ← reduce_comp]
    congr 1
    refine LinearMap.ext fun x => ?_
    exact M.d.map_smul (MvPolynomial.X (i : ι) ^ 1) x
  · obtain ⟨N, hN⟩ := hM i i.2
    obtain ⟨p, ⟨h, hh⟩, q, hq, hpq⟩ := Submodule.mem_sup.mp hN
    have e : p • (LinearMap.id : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier)
        = h ∘ₗ M.d + M.d ∘ₗ h :=
      LinearMap.ext fun x => ((hh x).symm.trans (add_comm _ _))
    refine ⟨N, reduce (restrictBasis hf M.basis) (restrictBasis hf M.basis)
      (restrictLinearMap f h), ?_⟩
    have e' : restrictLinearMap f ((MvPolynomial.X (i : ι) ^ N : MvPolynomial ι ℚ) •
        (LinearMap.id : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier))
        = restrictLinearMap f (h ∘ₗ M.d + M.d ∘ₗ h) + restrictLinearMap f
          (q • (LinearMap.id : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier)) := by
      rw [← e, ← hpq, add_smul]
      rfl
    rw [hd, ← reduce_restrictLinearMap_X_pow_smul hf M.basis i N, e', reduce_add,
      reduce_restrictLinearMap_smul_of_mem_span hf M.basis hq, add_zero, ← reduce_comp,
      ← reduce_comp, ← reduce_add]
    rfl

/-- **Finite cohomology of a restriction.**  Let `M` be a graded factorization of finite rank
over a polynomial ring, of a potential in the variables in the image of `f`, with finitely many
variables outside that image.  If for every variable outside the image some power of it is
null-homotopic on `M` modulo the variables in the image, then the restriction of `M` to the
variables in the image of `f`, a factorization of infinite rank in general, has
finite-dimensional cohomology in every parity and degree. -/
theorem finite_cohomology_restrict (f : κ → ι) (hf : Function.Injective f)
    (M : GradedFactorization ι n (MvPolynomial.rename f w)) [Finite M.Gen]
    [Finite {i // i ∉ Set.range f}]
    (hM : ∀ i, i ∉ Set.range f → ∃ N : ℕ, (MvPolynomial.X i ^ N : MvPolynomial ι ℚ)
      ∈ M.nullHomotopicIdeal ⊔ Ideal.span (Set.range fun k => (MvPolynomial.X (f k) : _)))
    (ε : ZMod 2) (j : ℤ) :
    Module.Finite ℚ ((M.restrict f hf).cohomology ε j) := by
  obtain ⟨W, hW, h1, h2⟩ := exists_fg_le_ker_dBar_restrict f hf M hM
  exact (M.restrict f hf).finite_cohomology_of_fg hW h1 h2 ε j

/-- Under the hypotheses of `finite_cohomology_restrict`, the cohomology of the restriction
vanishes in all but finitely many degrees. -/
theorem exists_finset_subsingleton_cohomology_restrict (f : κ → ι)
    (hf : Function.Injective f) (M : GradedFactorization ι n (MvPolynomial.rename f w))
    [Finite M.Gen] [Finite {i // i ∉ Set.range f}]
    (hM : ∀ i, i ∉ Set.range f → ∃ N : ℕ, (MvPolynomial.X i ^ N : MvPolynomial ι ℚ)
      ∈ M.nullHomotopicIdeal ⊔ Ideal.span (Set.range fun k => (MvPolynomial.X (f k) : _))) :
    ∃ J : Finset ℤ, ∀ (ε : ZMod 2) (j : ℤ), j ∉ J →
      Subsingleton ((M.restrict f hf).cohomology ε j) := by
  obtain ⟨W, hW, -, h2⟩ := exists_fg_le_ker_dBar_restrict f hf M hM
  exact (M.restrict f hf).exists_finset_subsingleton_cohomology hW h2

/-- A direct sum of finite-dimensional rational vector spaces, all but finitely many of which
are zero, is finite-dimensional. -/
theorem _root_.MatrixFactorization.finite_directSum_of_subsingleton {α : Type} [DecidableEq α]
    (V : α → Type) [∀ a, AddCommGroup (V a)] [∀ a, Module ℚ (V a)] (S : Finset α)
    (hV : ∀ a, Module.Finite ℚ (V a)) (hS : ∀ a, a ∉ S → Subsingleton (V a)) :
    Module.Finite ℚ (⨁ a, V a) := by
  have hfin : Module.Finite ℚ (∀ a : S, V a.1) := Module.Finite.pi
  refine Module.Finite.of_surjective
    (∑ a : S, (DirectSum.lof ℚ α V a.1) ∘ₗ LinearMap.proj a :
      (∀ a : S, V a.1) →ₗ[ℚ] ⨁ a, V a) fun y => ?_
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of a x =>
    by_cases ha : a ∈ S
    · refine ⟨Pi.single (⟨a, ha⟩ : S) x, ?_⟩
      rw [LinearMap.sum_apply, Finset.sum_eq_single (⟨a, ha⟩ : S)]
      · simp [DirectSum.lof_eq_of]
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have := hS a ha
      refine ⟨0, ?_⟩
      rw [map_zero, Subsingleton.elim x 0, map_zero]
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ _ _⟩

/-- Under the hypotheses of `finite_cohomology_restrict`, the cohomology of the restriction, the
direct sum of its parts of all parities and degrees, is finite-dimensional. -/
theorem finite_directSum_cohomology_restrict (f : κ → ι) (hf : Function.Injective f)
    (M : GradedFactorization ι n (MvPolynomial.rename f w)) [Finite M.Gen]
    [Finite {i // i ∉ Set.range f}]
    (hM : ∀ i, i ∉ Set.range f → ∃ N : ℕ, (MvPolynomial.X i ^ N : MvPolynomial ι ℚ)
      ∈ M.nullHomotopicIdeal ⊔ Ideal.span (Set.range fun k => (MvPolynomial.X (f k) : _))) :
    Module.Finite ℚ (⨁ p : ZMod 2 × ℤ, (M.restrict f hf).cohomology p.1 p.2) := by
  obtain ⟨J, hJ⟩ := exists_finset_subsingleton_cohomology_restrict f hf M hM
  exact finite_directSum_of_subsingleton _ (Finset.univ ×ˢ J)
    (fun p => finite_cohomology_restrict f hf M hM p.1 p.2)
    (fun p hp => hJ p.1 p.2 fun hj => hp (Finset.mem_product.2 ⟨Finset.mem_univ _, hj⟩))

end GradedFactorization

end MatrixFactorization
