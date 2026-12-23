import Canon.NumberTheory.Automorphic.Whittaker.Global
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

open MeasureTheory Filter Matrix.GeneralLinearGroup RestrictedProduct AutomorphicForm.GLTwo
open scoped RestrictedProduct

noncomputable section

namespace WhittakerGlobalSanity

section General

variable {V : Type*} (K : V → Type*) [∀ v, Field (K v)] {C : V → Type*}
  [∀ v, SetLike (C v) (K v)] [∀ v, SubringClass (C v) (K v)] (O : ∀ v, C v)
  {ι : Type*} {p : ι → V}

/-- Degenerate: if every local space `W_v` is `0` (and there is a place), `W(π, ψ) = 0`: a product
`∏_v φ_v(g_v)` with a zero factor and finitely many factors `≠ 1` vanishes.
Catalogue: nt-def-factorizable-whittaker-function. -/
theorem whittakerSpace_bot [Nonempty ι]
    (φ0 : ∀ i, (⊥ : Submodule ℂ (GL (Fin 2) (K (p i)) → ℂ))) :
    whittakerSpace K O (p := p) (fun _ => ⊥) φ0 = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro φ ⟨x, hfin, rfl⟩
  funext g
  obtain ⟨i⟩ := ‹Nonempty ι›
  simp only [factorizedFunction, Pi.zero_apply]
  exact finprod_eq_zero _ i (by simp only [(Submodule.mem_bot ℂ).1 (x.1 i).2, Pi.zero_apply])
    (hfin g)

/-- `∏_v φ_v(g_v)` is the finite product over any `T` off which `φ_v(g_v) = 1`.
Catalogue: nt-con-the-factorizable-global-whittaker-function-v-built-from-norm. -/
theorem factorizedFunction_eq_prod (φ : ∀ i, GL (Fin 2) (K (p i)) → ℂ)
    (g : GL (Fin 2) (Πʳ v, [K v, O v])) (T : Finset ι)
    (hT : ∀ i ∉ T, φ i (map (evalRingHom K (p i)) g) = 1) :
    factorizedFunction K O p φ g = ∏ i ∈ T, φ i (map (evalRingHom K (p i)) g) :=
  finprod_eq_prod_of_mulSupport_subset _ fun i hi =>
    Finset.mem_coe.2 (Classical.byContradiction fun h => hi (hT i h))

/-- `⊗φ_v ↦ ∏_v φ_v`: a pure tensor goes to the function `g ↦ ∏_v φ_v(g_v)`.
Catalogue: nt-con-the-factorizable-global-whittaker-function-v-built-from-norm. -/
theorem whittakerProductMap_tprod (W : ∀ i, Submodule ℂ (GL (Fin 2) (K (p i)) → ℂ))
    (φ0 : ∀ i, W i) (h : ∀ g : GL (Fin 2) (Πʳ v, [K v, O v]), ∀ᶠ i in cofinite,
      (φ0 i : GL (Fin 2) (K (p i)) → ℂ) (map (evalRingHom K (p i)) g) = 1)
    (x : RestrictedTensorProduct.Tuple φ0) :
    whittakerProductMap K O W φ0 h (RestrictedTensorProduct.tprod ℂ φ0 x) =
      factorizedFunction K O p fun i => x.1 i := by
  simp only [whittakerProductMap, RestrictedTensorProduct.lift_tprod]
  rfl

/-- Degenerate: with no places `∏_v φ_v(g_v)` is the empty product, the constant `1`.
Catalogue: nt-con-the-factorizable-global-whittaker-function-v-built-from-norm. -/
theorem factorizedFunction_of_isEmpty [IsEmpty ι] (φ : ∀ i, GL (Fin 2) (K (p i)) → ℂ) :
    factorizedFunction K O p φ = fun _ => 1 := by
  funext g
  simp only [factorizedFunction, finprod_of_isEmpty]

/-- Degenerate `S = V`: `Ĝ_S = 1` and `W(π, ψ)` contains the constant `1` (the empty product).
Catalogue: nt-def-the-space-w-of-functions-on-s-attached-to-v-s-v. -/
theorem one_mem_whittakerSpaceAway_univ
    (W : ∀ v : {v // v ∉ (Set.univ : Set V)}, Submodule ℂ (GL (Fin 2) (K v) → ℂ))
    (φ0 : ∀ v, W v) : (fun _ => 1) ∈ whittakerSpaceAway K O Set.univ W φ0 := by
  have : IsEmpty {v : V // v ∉ (Set.univ : Set V)} := ⟨fun v => v.2 (Set.mem_univ _)⟩
  refine Submodule.mem_map.2 ⟨fun _ => 1, Submodule.subset_span
    ⟨⟨fun v => φ0 v, Filter.Eventually.of_forall fun v => isEmptyElim v⟩,
      fun _ => Set.toFinite _, ?_⟩, rfl⟩
  funext g
  simp only [factorizedFunction, finprod_of_isEmpty]

variable [DecidableEq V]

/-- Degenerate: the trivial character `ψ = 1` of `A` restricts to `ψ_v = 1` at every place.
Catalogue: nt-def-l-function-of-an-automorphic-representation-of-gl-2. -/
theorem localAddChar_one (v : V) : localAddChar K O 1 v = 1 := by
  ext x
  simp only [localAddChar, AddChar.coe_mk, AddChar.one_apply]

/-- `ψ_v(x) ψ_w(y) = ψ(x at v + y at w)`: `ψ_v` is the restriction of `ψ` to `F_v ⊆ A`.
Catalogue: nt-def-l-function-of-an-automorphic-representation-of-gl-2. -/
theorem localAddChar_mul (ψ : AddChar (Πʳ v, [K v, O v]) ℂ) (v w : V) (x : K v) (y : K w) :
    localAddChar K O ψ v x * localAddChar K O ψ w y =
      ψ (RestrictedProduct.single (ι := V) (G := K) O v x +
        RestrictedProduct.single (ι := V) (G := K) O w y) := by
  rw [AddChar.map_add_eq_mul]; rfl

/-- `ε(s, π)` is the finite product over any `T` off which `ε(s, π_v, ψ_v) = 1`.
Catalogue: nt-def-l-function-of-an-automorphic-representation-of-gl-2. -/
theorem globalEpsilonFactor_eq_prod (εloc : ∀ v, AddChar (K v) ℂ → ℂ → ℂ)
    (ψ : AddChar (Πʳ v, [K v, O v]) ℂ) (s : ℂ) (T : Finset V)
    (hT : ∀ v ∉ T, εloc v (localAddChar K O ψ v) s = 1) :
    globalEpsilonFactor K O εloc ψ s = ∏ v ∈ T, εloc v (localAddChar K O ψ v) s :=
  finprod_eq_prod_of_mulSupport_subset _ fun v hv =>
    Finset.mem_coe.2 (Classical.byContradiction fun h => hv (hT v h))

end General

/-- The Euler product `∏_p (1 - p^{-s})⁻¹` of the local factors of `ζ` is `ζ(s)`,
`Re s > 1`.
Catalogue: nt-def-l-function-of-an-automorphic-representation-of-gl-2. -/
theorem globalLFunction_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    globalLFunction (fun (q : Nat.Primes) s => (1 - (q : ℂ) ^ (-s))⁻¹) s = riemannZeta s :=
  riemannZeta_eulerProduct_tprod hs

/-- The completions `K_v = ℚ`. -/
abbrev K2 (_ : Fin 2) : Type := ℚ

/-- The subrings `O_v = ℚ` (every tuple is restricted). -/
abbrev O2 (_ : Fin 2) : Subring ℚ := ⊤

/-- `W_v`: all functions on `GL(2, ℚ)`. -/
abbrev Wtop (i : Fin 2) : Submodule ℂ (GL (Fin 2) (K2 i) → ℂ) := ⊤

/-- `φ_v^0 = 1`. -/
def one2 (i : Fin 2) : Wtop i := ⟨1, Submodule.mem_top⟩

/-- `φ_v(h) = h₀₀`. -/
def entry (i : Fin 2) : Wtop i :=
  ⟨fun h => ((h : Matrix (Fin 2) (Fin 2) ℚ) 0 0 : ℂ), Submodule.mem_top⟩

/-- Concrete: `g ↦ (g_0)₀₀ (g_1)₀₀` is factorizable, hence in `W(π, ψ)` (not a multiple of the
distinguished product `∏ φ_v^0 = 1`).
Catalogue: nt-def-factorizable-whittaker-function. -/
theorem entryProduct_mem_whittakerSpace :
    (fun g : GL (Fin 2) (Πʳ v, [K2 v, O2 v]) =>
      (((map (evalRingHom K2 0) g : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 0 : ℂ) *
        (((map (evalRingHom K2 1) g : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 0 : ℂ)) ∈
      whittakerSpace K2 O2 (p := id) Wtop one2 := by
  refine Submodule.subset_span
    ⟨⟨entry, by rw [Filter.cofinite_eq_bot]; exact Filter.eventually_bot⟩,
    fun g => Set.toFinite _, ?_⟩
  funext g
  simp only [factorizedFunction]
  rw [finprod_eq_prod_of_fintype, Fin.prod_univ_two]
  rfl

/-- Functions on `Ĝ_S` do not see the places of `S`: for `S = {0}`, `g ↦ (g_0)₀₀` lies in `W(π, ψ)`
(it is the constant `1 = ∏_{v ∉ S} φ_v^0(g_v)`, as `g_0 = 1` on `Ĝ_S`).
Catalogue: nt-def-the-space-w-of-functions-on-s-attached-to-v-s-v. -/
theorem component_mem_whittakerSpaceAway :
    ∃ f ∈ whittakerSpaceAway K2 O2 {0} (fun v => Wtop v) (fun v => one2 v), ∀ g,
      f g = (((map (evalRingHom K2 0) g.1 : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 0 : ℂ) :=
    by
  refine ⟨_, ⟨factorizedFunction K2 O2 Subtype.val fun _ => 1, Submodule.subset_span
    ⟨⟨fun v => one2 v, Filter.Eventually.of_forall fun _ => rfl⟩,
      fun g => Set.finite_empty.subset fun i hi => (hi rfl).elim, rfl⟩, rfl⟩, fun g => ?_⟩
  have hg : map (evalRingHom K2 0) g.1 = 1 :=
    MonoidHom.mem_ker.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 g.2 0) (by simp))
  simp [LinearMap.funLeft_apply, factorizedFunction, hg]

section Coefficient

variable {A : Type*} [CommRing A] (F : Type*) [Field F] [Algebra F A]
  [MeasurableSpace A] (dx : Measure (A ⧸ (algebraMap F A).range.toAddSubgroup))

/-- A `ψ`-equivariant `φ` (`φ(n(x) g) = ψ(x) φ(g)`) is its own `ψ`-Fourier coefficient.
Catalogue: nt-def-whittaker-fourier-coefficient-of-an-automorphic-form. -/
theorem whittakerCoeff_of_equivariant [IsFiniteMeasure dx] [NeZero dx] (ψ : AddChar A ℂ)
    (φ : GL (Fin 2) A → ℂ) (hφ : ∀ x g, φ (upperRightHom x * g) = ψ x * φ g) (g : GL (Fin 2) A) :
    whittakerCoeff F dx ψ φ g = φ g := by
  have key : ∀ y : A, ψ y * φ g * ψ (-y) = φ g := fun y => by
    rw [mul_right_comm, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul]
  simp only [whittakerCoeff, hφ, key, average_const]

/-- For `ψ = 1` the coefficient is the constant term: it vanishes on cuspidal `φ`.
Catalogue: nt-def-whittaker-fourier-coefficient-of-an-automorphic-form. -/
theorem whittakerCoeff_one_of_cuspidal (φ : GL (Fin 2) A → ℂ) (hφ : φ ∈ cuspidal F dx)
    (g : GL (Fin 2) A) : whittakerCoeff F dx 1 φ g = 0 := by
  simp only [whittakerCoeff, AddChar.one_apply, mul_one]
  rw [average_eq, (hφ g).2, smul_zero]

end Coefficient

/-- Points of `ℝ^×` are measurable. -/
instance : MeasurableSingletonClass ℝˣ :=
  ⟨fun x => MeasurableSpace.measurableSet_comap.2
    ⟨{(x : ℝ)}, measurableSet_singleton _, Set.ext fun y => by simp [Units.val_inj]⟩⟩

/-- `|·| : ℝ^× → ℝ≥0`. -/
def absR : ℝˣ →* NNReal := (nnnormHom : ℝ →*₀ NNReal).toMonoidHom.comp (Units.coeHom ℝ)

/-- `4 ∈ ℝ^×`. -/
def four : ℝˣ := Units.mk0 4 (by norm_num)

/-- `Ψ(1, 3/2, h ↦ h₀₀)` against `δ_4` is `4 · |4|^{3/2 - 1/2} = 16`.
Catalogue: nt-con-global-zeta-integral-jacquet-langlands-integral-representati. -/
theorem zetaIntegral_dirac :
    zetaIntegral absR (Measure.dirac four) (fun h => ((h : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ)) 1
      (3 / 2) = 16 := by
  rw [zetaIntegral, integral_dirac, show (3 / 2 : ℂ) - 1 / 2 = 1 by norm_num, Complex.cpow_one]
  norm_num [absR, four, diagLeftUnit]

/-- `Ψ̃(1, 3/2, 1)` against `δ_4` with `η(a) = a` is `η(4)⁻¹ |4| = 1`.
Catalogue: nt-con-global-zeta-integral-jacquet-langlands-integral-representati. -/
theorem twistedZetaIntegral_dirac :
    twistedZetaIntegral absR (Measure.dirac four) (Units.map (algebraMap ℝ ℂ).toMonoidHom)
      (fun _ => 1) 1 (3 / 2) = 1 := by
  rw [twistedZetaIntegral, integral_dirac, show (3 / 2 : ℂ) - 1 / 2 = 1 by norm_num,
    Complex.cpow_one]
  norm_num [absR, four]

/-- Agreement: for `η = 1` the twisted integral is `Ψ`.
Catalogue: nt-con-global-zeta-integral-jacquet-langlands-integral-representati. -/
theorem twistedZetaIntegral_one {A : Type*} [CommRing A] (absI : Aˣ →* NNReal)
    [MeasurableSpace Aˣ] (da : Measure Aˣ) (φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) (s : ℂ) :
    twistedZetaIntegral absI da 1 φ g s = zetaIntegral absI da φ g s := by
  simp only [twistedZetaIntegral, zetaIntegral, MonoidHom.one_apply, Units.val_one, mul_one]

/-- Degenerate: the zeta integral of the zero function is `0`.
Catalogue: nt-con-global-zeta-integral-jacquet-langlands-integral-representati. -/
theorem zetaIntegral_zero {A : Type*} [CommRing A] (absI : Aˣ →* NNReal) [MeasurableSpace Aˣ]
    (da : Measure Aˣ) (g : GL (Fin 2) A) (s : ℂ) : zetaIntegral absI da 0 g s = 0 := by
  simp only [zetaIntegral, Pi.zero_apply, zero_mul, integral_zero]

section Theta

variable {V : Type*} (K : V → Type*) [∀ v, Field (K v)] {C : V → Type*}
  [∀ v, SetLike (C v) (K v)] [∀ v, SubringClass (C v) (K v)] (O : ∀ v, C v) [DecidableEq V]
  (F : Type*) [Field F] [Algebra F (Πʳ v, [K v, O v])] [∀ v, TopologicalSpace (K v)]
  [∀ v, IsLocalRing (O v)] (E : V → Type*) [∀ v, AddCommGroup (E v)] [∀ v, Module ℂ (E v)]
  (H : V → Type*) [∀ v, NonUnitalSemiring (H v)] [∀ v, Module ℂ (H v)]
  [∀ v, IsScalarTower ℂ (H v) (H v)] [∀ v, SMulCommClass ℂ (H v) (H v)] (εH : ∀ v, H v)
  [Fact (∀ᶠ v in cofinite, IsIdempotentElem (εH v))] [∀ v, TopologicalSpace (H v)]
  (P : ∀ v, H v → Prop) (B : ∀ v, Submodule ℂ (H v)) (Sa : Set V)
  (z : ∀ v, (K v)ˣ → H v →ₗ[ℂ] H v)
  (PS : ∀ v, (H v →ₙₐ[ℂ] Module.End ℂ (E v)) → ((K v)ˣ →* ℂˣ) → ((K v)ˣ →* ℂˣ) → Prop)
  (absv : ∀ v, AbsoluteValue (K v) ℝ) (ϖ : ∀ v, (K v)ˣ)

/-- Degenerate `S = ∅`: then `D = 0` (`S` contains the divisors of `D`).
Catalogue: nt-con-generalized-data-d-s-a-for-the-generalized-theta-series-cons. -/
theorem thetaData_D_eq_zero (d : GeneralizedThetaData K O F E H εH P B Sa z PS absv ϖ)
    (hS : d.S = ∅) : d.D = 0 := by
  have h := d.support_subset
  rw [hS, Finset.subset_empty, Finsupp.support_eq_empty] at h
  exact h

/-- Degenerate `S = ∅`: (2) makes `α ↦ a_α` invariant under `F^×` (`β_S = 1`, `ε(1) = 1`).
Catalogue: nt-con-generalized-data-d-s-a-for-the-generalized-theta-series-cons. -/
theorem thetaData_a_mul (d : GeneralizedThetaData K O F E H εH P B Sa z PS absv ϖ) (hS : d.S = ∅)
    (α β : Fˣ) : d.a (α * β) = d.a α := by
  have hnot : ∀ v, v ∉ (d.S : Set V) := fun v => by simp [hS]
  have h1 : ((unitsRestrict K O (d.S : Set V) (Units.map (algebraMap F _).toMonoidHom β) :
      (Πʳ v, [K v, O v])ˣ) : Πʳ v, [K v, O v]) = 1 :=
    Subtype.ext <| funext fun v => if_neg (hnot v)
  have hmem : Units.map (algebraMap F (Πʳ v, [K v, O v])).toMonoidHom β ∈
      unitsCongruenceSubgroup K O 0 d.S :=
    Subgroup.mem_iInf.2 fun v => Subgroup.mem_iInf.2 fun hv => (hnot v hv).elim
  have hdiag : ((1 : productGamma0 K O d.D d.S).1 : Matrix (Fin 2) (Fin 2) (Πʳ v, [K v, O v])) =
      Matrix.diagonal ![(unitsRestrict K O (d.S : Set V)
        (Units.map (algebraMap F _).toMonoidHom β) : Πʳ v, [K v, O v]), 1] := by
    rw [h1]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have := (d.mul α β 1 hmem hdiag).1
  rwa [map_one, Units.val_one, one_mul] at this

/-- (2) at `β = -1`, a unit everywhere: `a_{-α} = ε(diag(-1, 1)) a_α`; fails if (2) were asked for
`β ≡ 1 mod D` only.
Catalogue: nt-con-generalized-data-d-s-a-for-the-generalized-theta-series-cons. -/
theorem thetaData_a_neg (d : GeneralizedThetaData K O F E H εH P B Sa z PS absv ϖ) (α : Fˣ)
    (h : productGamma0 K O d.D d.S) (hh : (h.1 : Matrix (Fin 2) (Fin 2) (Πʳ v, [K v, O v])) =
      Matrix.diagonal ![(unitsRestrict K O (d.S : Set V) (-1) : Πʳ v, [K v, O v]), 1]) :
    d.a (-α) = d.ε h * d.a α := by
  have h1 : Units.map (algebraMap F (Πʳ v, [K v, O v])).toMonoidHom (-1) = -1 :=
    Units.ext (by simp)
  have hmem : Units.map (algebraMap F (Πʳ v, [K v, O v])).toMonoidHom (-1) ∈
      unitsCongruenceSubgroup K O 0 d.S := by
    rw [h1]
    have (v : V) : Subsingleton (O v ⧸ IsLocalRing.maximalIdeal (O v) ^ (0 : V →₀ ℕ) v) :=
      Ideal.Quotient.subsingleton_iff.2 ((pow_zero _).trans Ideal.one_eq_top)
    exact Subgroup.mem_iInf.2 fun v => Subgroup.mem_iInf.2 fun _ =>
      ⟨-1, Units.ext (Subsingleton.elim _ _), Units.ext (by simp)⟩
  have := (d.mul α (-1) h hmem (by rw [h1]; exact hh)).1
  rwa [mul_neg_one] at this

/-- Non-instance: over infinitely many places, no data exist with every `E_v` finite-dimensional
((7) fails at a place outside the finite `S`).
Catalogue: nt-con-generalized-data-d-s-a-for-the-generalized-theta-series-cons. -/
theorem thetaData_isEmpty [Infinite V] [∀ v, FiniteDimensional ℂ (E v)] :
    IsEmpty (GeneralizedThetaData K O F E H εH P B Sa z PS absv ϖ) :=
  ⟨fun d => let ⟨v, hv⟩ := Infinite.exists_notMem_finset d.S; d.infinite_dim ⟨v, hv⟩ inferInstance⟩

end Theta

namespace DegenerateTheta

/-- `K_v = ℂ`. -/
abbrev Kc (_ : Unit) : Type := ℂ

/-- `O_v = ℂ`. -/
abbrev Oc (_ : Unit) : Subring ℂ := ⊤

instance (v : Unit) : IsLocalRing (Oc v) :=
  IsLocalRing.of_surjective' (Subring.topEquiv (R := ℂ)).symm.toRingHom
    (Subring.topEquiv (R := ℂ)).symm.surjective

/-- `A = Πʳ_v [K_v, O_v] = ℂ`. -/
abbrev Ac : Type := Πʳ v, [Kc v, Oc v]

/-- `ℚ → A`. -/
def ratHom : ℚ →+* Ac where
  toFun α := ⟨fun _ => (α : ℂ), Filter.Eventually.of_forall fun _ => Subring.mem_top _⟩
  map_one' := Subtype.ext (funext fun _ => Rat.cast_one)
  map_mul' a b := Subtype.ext (funext fun _ => Rat.cast_mul a b)
  map_zero' := Subtype.ext (funext fun _ => Rat.cast_zero)
  map_add' a b := Subtype.ext (funext fun _ => Rat.cast_add a b)

instance : Algebra ℚ Ac := ratHom.toAlgebra

/-- `ψ(x) = e(Im x)`, trivial on `ℚ`. -/
def psiC : AddChar Ac ℂ where
  toFun x := Complex.exp (((2 * Real.pi * (x ()).im : ℝ) : ℂ) * Complex.I)
  map_zero_eq_one' := by simp [RestrictedProduct.zero_apply]
  map_add_eq_mul' x y := by
    rw [← Complex.exp_add, RestrictedProduct.add_apply, Complex.add_im]
    push_cast; ring_nf

theorem psiC_spec : psiC ≠ 1 ∧ Continuous psiC ∧ (∀ x, ‖psiC x‖ = 1) ∧
    ∀ α : ℚ, psiC (algebraMap ℚ Ac α) = 1 := by
  refine ⟨fun h => ?_, ?_, fun x => Complex.norm_exp_ofReal_mul_I _, fun α => ?_⟩
  · let x : Ac := ⟨fun _ => Complex.I / 2, Filter.Eventually.of_forall fun _ => Subring.mem_top _⟩
    have h1 : psiC x = 1 := by rw [h, AddChar.one_apply]
    have h2 : psiC x = Complex.exp (Real.pi * Complex.I) := by
      change Complex.exp (((2 * Real.pi * (Complex.I / 2).im : ℝ) : ℂ) * Complex.I) = _
      congr 1; simp; ring
    rw [h2, Complex.exp_pi_mul_I] at h1
    norm_num at h1
  · have he : Continuous fun x : Ac => x () := RestrictedProduct.continuous_eval ()
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (Complex.continuous_im.comp he))).mul continuous_const)
  · change Complex.exp (((2 * Real.pi * ((α : ℂ)).im : ℝ) : ℂ) * Complex.I) = 1
    simp

/-- `H_v = ℂ`, `ε_v = 1`. -/
abbrev Hc (_ : Unit) : Type := ℂ

/-- `ε_v = 1`. -/
def εc (v : Unit) : Hc v := 1

instance : Fact (∀ᶠ v in Filter.cofinite, IsIdempotentElem (εc v)) :=
  ⟨Filter.Eventually.of_forall fun _ => IsIdempotentElem.one⟩

/-- The places off `S = V`: none. -/
abbrev Off : Type := {v : Unit // v ∉ (Finset.univ : Finset Unit)}

instance : IsEmpty Off := ⟨fun v => v.2 (Finset.mem_univ _)⟩

/-- `π = ⊗_{v ∈ ∅} π_v`. -/
def repData : GlobalHeckeAlgebra.LocalRepData (H := fun v : Off => Hc v) (fun v => εc v)
    fun v : Off => Kc v where
  rep v := isEmptyElim v
  vec v := isEmptyElim v
  rep_vec := Filter.Eventually.of_forall fun v => isEmptyElim v
  vec_ne_zero := Filter.Eventually.of_forall fun v => isEmptyElim v
  finrank_range := Filter.Eventually.of_forall fun v => isEmptyElim v

/-- The unique restricted tuple. -/
def t0 : RestrictedTensorProduct.Tuple repData.vec :=
  ⟨repData.vec, Filter.Eventually.of_forall fun v => isEmptyElim v⟩

theorem tensor_eq_smul (w : RestrictedTensorProduct ℂ (fun v : Off => Kc v) repData.vec) :
    ∃ c : ℂ, w = c • RestrictedTensorProduct.tprod ℂ repData.vec t0 := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  refine ⟨f t0, ?_⟩
  have hf : f = Finsupp.single t0 (f t0) := by
    ext x; rw [Subsingleton.elim x t0, Finsupp.single_eq_same]
  change _ = f t0 • Submodule.Quotient.mk (Finsupp.single t0 1)
  calc Submodule.Quotient.mk f = Submodule.Quotient.mk (f t0 • Finsupp.single t0 (1 : ℂ)) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one, ← hf]
    _ = _ := Submodule.Quotient.mk_smul _ _ _

theorem tprod_ne_zero : RestrictedTensorProduct.tprod ℂ repData.vec t0 ≠ 0 := by
  intro h
  have := congrArg (RestrictedTensorProduct.lift
    { toFun := fun _ => (1 : ℂ), map_relation' := fun _ _ _ μ _ _ _ _ => isEmptyElim μ }) h
  rw [RestrictedTensorProduct.lift_tprod, map_zero] at this
  exact one_ne_zero this

theorem tensorRep_apply (x : RestrictedTensorProduct.Tuple fun v : Off => εc v) :
    repData.tensorRep (RestrictedTensorProduct.tprod ℂ _ x)
      (RestrictedTensorProduct.tprod ℂ repData.vec t0) =
      RestrictedTensorProduct.tprod ℂ repData.vec t0 := by
  change RestrictedTensorProduct.actionₗ repData.rep repData.rep_vec _ _ = _
  simp only [RestrictedTensorProduct.actionₗ, RestrictedTensorProduct.map₂,
    RestrictedTensorProduct.map₂Aux, RestrictedTensorProduct.lift_tprod,
    RestrictedMultilinearMap.coe_mk]
  exact congrArg _ (Subsingleton.elim _ _)

open Classical in
/-- An absolute value on `K_v = ℂ` (no finite place lies off `S`, so it is never read). -/
def absC (_ : Unit) : AbsoluteValue ℂ ℝ := AbsoluteValue.trivial

/-- Degenerate theta data with one place and `S = V`: `H_S` and `π` are `ℂ`, conditions (3),
(5)–(7) are empty, `a = â = 0`, `ε = ε̂ = η = 1`, `D = 0`, `ψ(x) = e(Im x)` on `A = ℂ`, `F = ℚ`.
Catalogue: nt-con-generalized-data-d-s-a-for-the-generalized-theta-series-cons. -/
def thetaDatumAllS : GeneralizedThetaData Kc Oc ℚ Kc Hc εc (fun _ _ => True) (fun _ => ⊤) ∅
    (fun _ _ => LinearMap.id) (fun _ _ _ _ => True) absC
    (fun _ => 1) where
  D := 0
  S := Finset.univ
  support_subset := Finset.subset_univ _
  disjoint_arch := Set.disjoint_empty _
  ψ := psiC
  ψ_spec := psiC_spec
  ε := 1
  εhat := 1
  ε_spec := fun _ _ => ⟨rfl, rfl⟩
  a := 0
  ahat := 0
  bdd := ⟨0, fun _ => by simp⟩
  π := repData
  irreducible := by
    refine ⟨nontrivial_of_ne _ 0 tprod_ne_zero, fun U _ => ?_⟩
    rcases eq_or_ne U ⊥ with h | h
    · exact Or.inl h
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨c, rfl⟩ := tensor_eq_smul u
    have hc : c ≠ 0 := fun hc => hu0 (by rw [hc, zero_smul])
    have ht := U.smul_mem c⁻¹ hu
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at ht
    refine Or.inr (eq_top_iff.2 fun w _ => ?_)
    obtain ⟨c', rfl⟩ := tensor_eq_smul w
    exact U.smul_mem c' ht
  admissible := by
    have hfin : Module.Finite ℂ (RestrictedTensorProduct ℂ (fun v : Off => Kc v) repData.vec) :=
      Module.Finite.of_surjective (LinearMap.toSpanSingleton ℂ _
        (RestrictedTensorProduct.tprod ℂ repData.vec t0)) fun w =>
          let ⟨c, hc⟩ := tensor_eq_smul w; ⟨c, hc.symm⟩
    let x0 : RestrictedTensorProduct.Tuple fun v : Off => εc v :=
      ⟨fun v => εc v, Filter.Eventually.of_forall fun _ => rfl⟩
    refine ⟨fun w => ?_, fun ξ _ => inferInstance, fun v₀ => isEmptyElim v₀⟩
    obtain ⟨c, rfl⟩ := tensor_eq_smul w
    refine Submodule.smul_mem _ c (Submodule.subset_span ⟨_, Submodule.subset_span
      ⟨x0, fun _ => Submodule.mem_top, rfl⟩, _, tensorRep_apply x0⟩)
  η := ⟨1, fun _ => rfl⟩
  swap := fun _ _ _ _ _ _ => rfl
  mul := fun _ _ _ _ _ => by simp
  conductor := fun _ h => absurd h (by simp)
  central_mem := fun _ _ _ _ _ _ _ _ => rfl
  central := fun v => isEmptyElim v
  uniformizer := fun v hv => absurd (Finset.mem_univ v) hv
  absv_uniformizer := fun v hv => absurd (Finset.mem_univ v) hv
  bound := ⟨0, fun v => isEmptyElim v⟩
  infinite_dim := fun v => isEmptyElim v

end DegenerateTheta

namespace EmptyTheta

open RestrictedTensorProduct DegenerateTheta

/-- `E_v = ℂ^(ℕ)`. -/
abbrev Ev : Type := ℕ →₀ ℂ

/-- `H_v = End_ℂ(E_v)`. -/
abbrev Hv : Type := Module.End ℂ Ev

/-- The discrete topology on `H_v`. -/
local instance topHv : TopologicalSpace Hv := ⊥

local instance discreteTopology_Hv : DiscreteTopology Hv := ⟨rfl⟩

/-- The family `v ↦ E_v`. -/
abbrev Efam (_ : Unit) : Type := Ev

/-- The family `v ↦ H_v`. -/
abbrev Hfam (_ : Unit) : Type := Hv

/-- The rank-one projection `ε_v = δ_0 ⊗ δ_0^*` onto `ℂ e_v`. -/
def proj0 : Hv := Finsupp.lsingle 0 ∘ₗ Finsupp.lapply 0

theorem proj0_apply (y : Ev) : proj0 y = Finsupp.single 0 (y 0) := rfl

theorem proj0_idem : IsIdempotentElem proj0 :=
  LinearMap.ext fun y => by simp [proj0_apply]

/-- `ε_v`. -/
def εfam (_ : Unit) : Hfam () := proj0

instance : Fact (∀ᶠ v in cofinite, IsIdempotentElem (εfam v)) :=
  ⟨Eventually.of_forall fun _ => proj0_idem⟩

/-- The places off `S = ∅`: the one place. -/
abbrev Off : Type := {v : Unit // v ∉ (∅ : Finset Unit)}

/-- The place. -/
def o0 : Off := ⟨(), Finset.notMem_empty _⟩

theorem eventually_off (p : Off → Prop) : ∀ᶠ v in cofinite, p v := by
  rw [Filter.cofinite_eq_bot]; exact Filter.eventually_bot

section OnePlace

variable {X : Type*} [AddCommGroup X] [Module ℂ X] (e : Off → X)

/-- The tuple with value `y` at the place. -/
def tup (y : X) : Tuple e := ⟨fun _ => y, eventually_off _⟩

omit [AddCommGroup X] [Module ℂ X] in
theorem tup_eq (t : Tuple e) : t = tup e (t.1 o0) :=
  Subtype.ext (funext fun i => by rw [Subsingleton.elim i o0]; rfl)

/-- `y ↦ ⊗ y`, `X → ⊗_{e} X`. -/
def tl : X →ₗ[ℂ] RestrictedTensorProduct ℂ (fun _ : Off => X) e where
  toFun y := tprod ℂ e (tup e y)
  map_add' y y' := by
    have := (tprod ℂ e).map_relation (tup e (y + y')) (tup e y) (tup e y') o0 1 1
      (fun i hi => absurd (Subsingleton.elim i o0) hi) (by simp [tup])
    simpa using this
  map_smul' c y := by
    have := (tprod ℂ e).map_relation (tup e (c • y)) (tup e y) (tup e y) o0 c 0
      (fun i hi => absurd (Subsingleton.elim i o0) hi) (by simp [tup])
    simpa using this

/-- Evaluation at the place, `⊗_{e} X → X`. -/
def ev : RestrictedTensorProduct ℂ (fun _ : Off => X) e →ₗ[ℂ] X :=
  lift ⟨fun x => x.1 o0, fun x y z μ a b _ hμ => by
    rw [Subsingleton.elim μ o0] at hμ; exact hμ⟩

theorem ev_tl (y : X) : ev e (tl e y) = y := by
  simp only [ev, tl, LinearMap.coe_mk, AddHom.coe_mk, lift_tprod,
    RestrictedMultilinearMap.coe_mk]
  rfl

theorem tprod_eq_tl (t : Tuple e) : tprod ℂ e t = tl e (t.1 o0) := by
  conv_lhs => rw [tup_eq e t]
  rfl

theorem exists_tl (w : RestrictedTensorProduct ℂ (fun _ : Off => X) e) : ∃ y, tl e y = w := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, by rw [map_zero]; rfl⟩
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩
  | single t c =>
    refine ⟨c • t.1 o0, ?_⟩
    rw [map_smul, ← tprod_eq_tl, ← Finsupp.smul_single_one, Submodule.Quotient.mk_smul]
    rfl

end OnePlace

/-- `π = ⊗_{v ∉ ∅} π_v`, `π_v` the defining representation, `e_v = δ_0`. -/
def repData : GlobalHeckeAlgebra.LocalRepData (H := fun v : Off => Hfam v.1) (fun v => εfam v.1)
    fun v : Off => Efam v.1 where
  rep _ := NonUnitalAlgHom.id ℂ Hv
  vec _ := Finsupp.single 0 1
  rep_vec := Eventually.of_forall fun _ => by
    change proj0 (Finsupp.single 0 1) = _
    simp [proj0_apply]
  vec_ne_zero := Eventually.of_forall fun _ => Finsupp.single_ne_zero.2 one_ne_zero
  finrank_range := Eventually.of_forall fun _ => by
    change Module.finrank ℂ (LinearMap.range proj0) = 1
    have : LinearMap.range proj0 = ℂ ∙ (Finsupp.single 0 1 : Ev) := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_span_singleton, proj0_apply]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨x 0, by simp⟩
      · rintro ⟨c, rfl⟩; exact ⟨Finsupp.single 0 c, by simp⟩
    rw [this, finrank_span_singleton (Finsupp.single_ne_zero.2 one_ne_zero)]

/-- The global space `⊗_{e} E_v`. -/
abbrev Wsp : Type := RestrictedTensorProduct ℂ (fun v : Off => Efam v.1) repData.vec

theorem tensorRep_tl (x : Tuple fun v : Off => εfam v.1) (y : Ev) :
    repData.tensorRep (tprod ℂ _ x) (tl repData.vec y) = tl repData.vec (x.1 o0 y) := by
  change RestrictedTensorProduct.actionₗ repData.rep repData.rep_vec _ _ = _
  simp only [RestrictedTensorProduct.actionₗ, RestrictedTensorProduct.map₂,
    RestrictedTensorProduct.map₂Aux, tl, LinearMap.coe_mk, AddHom.coe_mk,
    RestrictedTensorProduct.lift_tprod, RestrictedMultilinearMap.coe_mk]
  exact congrArg _ (Subtype.ext (funext fun i => by rw [Subsingleton.elim i o0]; rfl))

theorem tl_ne_zero {y : Ev} (hy : y ≠ 0) : tl repData.vec y ≠ 0 := fun h =>
  hy (by rw [← ev_tl repData.vec y, h, map_zero])

/-- A linear map `E_v → E_v` sending `y ≠ 0` to `y'`. -/
theorem exists_map (y y' : Ev) (hy : y ≠ 0) : ∃ f : Hv, f y = y' := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ Ev, φ y ≠ 0 := by
    by_contra! h
    exact hy ((Module.forall_dual_apply_eq_zero_iff ℂ y).1 h)
  exact ⟨(φ y)⁻¹ • LinearMap.smulRight φ y', by simp [smul_smul, inv_mul_cancel₀ hφ]⟩

theorem Ev_not_finiteDimensional : ¬ FiniteDimensional ℂ Ev := fun _ => by
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℂ) (ι := ℕ))
  exact not_finite ℕ

/-- Generalized theta-series data with `S = ∅`, `D = 0`, `a_α = â_α = 1`, `ε = ε̂ = η = 1` over
one archimedean place (`K_v = O_v = ℂ`, `F = ℚ`, `ψ(x) = e(Im x)`): `π = π_v` is the defining
representation of `H_v = End_ℂ(ℂ^(ℕ))` on `ℂ^(ℕ)`, `ε_v` the projection onto `δ_0`, irreducible,
admissible (elementary idempotents: the finite-rank idempotents) and infinite-dimensional.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §11 (data for Lemma 11.4, the case
`S = ∅`), p. 191.
Catalogue: nt-con-generalized-data-d-s-a-for-the-generalized-theta-series-cons. -/
def thetaDatumEmptyS : GeneralizedThetaData Kc Oc ℚ Efam Hfam εfam
    (fun _ f => IsIdempotentElem f ∧ FiniteDimensional ℂ (LinearMap.range f)) (fun _ => ⊤)
    Set.univ (fun _ _ => LinearMap.id) (fun _ _ _ _ => True) absC (fun _ => 1) where
  D := 0
  S := ∅
  support_subset := by simp
  disjoint_arch := by simp
  ψ := psiC
  ψ_spec := psiC_spec
  ε := 1
  εhat := 1
  ε_spec := fun _ _ => ⟨rfl, rfl⟩
  a := fun _ => 1
  ahat := fun _ => 1
  bdd := ⟨1, fun _ => by simp⟩
  π := repData
  irreducible := by
    refine ⟨nontrivial_of_ne _ 0 (tl_ne_zero (y := Finsupp.single 0 1)
      (Finsupp.single_ne_zero.2 one_ne_zero)),
      fun U hU => ?_⟩
    rcases eq_or_ne U ⊥ with h | h
    · exact Or.inl h
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨y, rfl⟩ := exists_tl repData.vec u
    have hy : y ≠ 0 := fun hy => hu0 (by rw [hy, map_zero])
    refine Or.inr (eq_top_iff.2 fun w _ => ?_)
    obtain ⟨y', rfl⟩ := exists_tl repData.vec w
    obtain ⟨f, hf⟩ := exists_map y y' hy
    have := hU (tprod ℂ _ (tup (fun v : Off => εfam v.1) f)) _ hu
    rw [tensorRep_tl] at this
    exact hf ▸ this
  admissible := by
    refine ⟨fun w => ?_, ?_, fun v₀ _ x _ w φ => continuous_of_discreteTopology⟩
    · obtain ⟨y, rfl⟩ := exists_tl repData.vec w
      refine Submodule.subset_span ⟨_, Submodule.subset_span
        ⟨tup (fun v : Off => εfam v.1) (1 : Hv), fun _ => Submodule.mem_top, rfl⟩, _,
        tensorRep_tl _ y⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hfd := (hx o0).2
      have : LinearMap.range (repData.tensorRep (tprod ℂ _ x)) =
          (LinearMap.range (x.1 o0 : Hv)).map (tl repData.vec) := by
        ext w
        simp only [LinearMap.mem_range, Submodule.mem_map]
        constructor
        · rintro ⟨w', rfl⟩
          obtain ⟨y, rfl⟩ := exists_tl repData.vec w'
          exact ⟨_, ⟨y, rfl⟩, (tensorRep_tl x y).symm⟩
        · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
          exact ⟨tl repData.vec y, tensorRep_tl x y⟩
      rw [this]
      infer_instance
  η := ⟨1, fun _ => rfl⟩
  swap := fun _ _ _ _ _ _ => rfl
  mul := fun _ _ _ _ _ => by simp
  conductor := fun _ _ v hv => absurd hv (Finset.notMem_empty v)
  central_mem := fun v hv => absurd hv (Finset.notMem_empty v)
  central := fun _ _ _ _ _ f => by simp
  uniformizer := fun v _ hv => absurd (Set.mem_univ v) hv
  absv_uniformizer := fun v _ hv => absurd (Set.mem_univ v) hv
  bound := ⟨0, fun v hv => absurd (Set.mem_univ v.1) hv⟩
  infinite_dim := fun _ => Ev_not_finiteDimensional

/-- `GeneralizedThetaData` is inhabited by the `S = ∅` datum. -/
theorem generalizedThetaData_nonempty : Nonempty (GeneralizedThetaData Kc Oc ℚ Efam Hfam εfam
    (fun _ f => IsIdempotentElem f ∧ FiniteDimensional ℂ (LinearMap.range f)) (fun _ => ⊤)
    Set.univ (fun _ _ => LinearMap.id) (fun _ _ _ _ => True) absC (fun _ => 1)) :=
  ⟨thetaDatumEmptyS⟩

end EmptyTheta

end WhittakerGlobalSanity
