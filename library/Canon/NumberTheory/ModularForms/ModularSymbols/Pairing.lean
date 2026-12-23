import Canon.NumberTheory.ModularForms.ModularSymbols.HeckeOperator
import Canon.NumberTheory.ModularForms.Nebentypus
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Matrix MvPolynomial CongruenceSubgroup
open scoped MatrixGroups TensorProduct ComplexConjugate UpperHalfPlane ModularForm

noncomputable section

/-- The free abelian group `B` on the `{α}`, `α ∈ ℙ¹(ℚ)`, with `GL(2, ℚ)` acting: `g {α} = {g α}`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.4, unnumbered.
Catalogue: nt-def-weight-k-boundary-symbols-b-k. -/
def ModularSymbols.boundaryRep : Representation ℤ (GL (Fin 2) ℚ) (OnePoint ℚ →₀ ℤ) where
  toFun g := Finsupp.lmapDomain ℤ ℤ (g • ·)
  map_one' := by
    ext
    simp only [one_smul, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Module.End.one_apply]
  map_mul' g h := by
    ext
    simp only [mul_smul, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Module.End.mul_apply]

/-- The boundary `M₂ → B`, `{α, β} ↦ {β} - {α}` (it kills 3-term relations and torsion).
See more: Stein, *Modular Forms: A Computational Approach*, §8.4, unnumbered.
Catalogue: nt-con-boundary-map-on-modular-symbols. -/
def ModularSymbols.toBoundary : ModularSymbols →ₗ[ℤ] (OnePoint ℚ →₀ ℤ) :=
  let d₀ : (OnePoint ℚ × OnePoint ℚ →₀ ℤ) →ₗ[ℤ] (OnePoint ℚ →₀ ℤ) :=
    Finsupp.linearCombination ℤ fun p => Finsupp.single p.2 1 - Finsupp.single p.1 1
  let d₁ := threeTermRelations.liftQ d₀ (Submodule.span_le.2 (by
    rintro _ ⟨⟨a, b, c⟩, rfl⟩
    exact LinearMap.mem_ker.2 (by
      simp only [d₀, map_add, Finsupp.linearCombination_single, one_smul]; abel)))
  (Submodule.torsion ℤ _).liftQ d₁ fun x hx => by
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
    exact LinearMap.mem_ker.2 ((smul_eq_zero_iff_right (nonZeroDivisors.coe_ne_zero a)).1
      ((d₁.map_smul (a : ℤ) x).symm.trans ((congrArg d₁ ha).trans (map_zero d₁))))

/-- `∫_α^{i∞} F(z) z^j dz`, along `z = α + i t`, `t ∈ (0, ∞)`; it is `0` for `α = ∞`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.5, (8.5.2).
Catalogue: nt-def-period-pairing-2. -/
def ModularSymbols.periodIntegral (F : ℍ → ℂ) (j : ℕ) (α : OnePoint ℚ) : ℂ :=
  α.elim 0 fun a => ∫ t in Set.Ioi (0 : ℝ),
    F (UpperHalfPlane.ofComplex ((a : ℂ) + Complex.I * t)) * ((a : ℂ) + Complex.I * t) ^ j *
      Complex.I

/-- `∫_α^{i∞} F(z) z̄^j dz̄`, along `z = α + i t`, `t ∈ (0, ∞)` (so `dz̄ = -i dt`); `0` for `α = ∞`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.5, (8.5.2).
Catalogue: nt-def-period-pairing-2. -/
def ModularSymbols.conjPeriodIntegral (F : ℍ → ℂ) (j : ℕ) (α : OnePoint ℚ) : ℂ :=
  α.elim 0 fun a => ∫ t in Set.Ioi (0 : ℝ),
    F (UpperHalfPlane.ofComplex ((a : ℂ) + Complex.I * t)) * ((a : ℂ) - Complex.I * t) ^ j *
      -Complex.I

/-- `B_k = ℤ[X,Y]_{k-2} ⊗ B`, the weight-`k` boundary symbols `P {α}`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.4, unnumbered.
Catalogue: nt-def-weight-k-boundary-symbols-b-k. -/
abbrev WeightBoundarySymbols (k : ℕ) : Type :=
  homogeneousSubmodule (Fin 2) ℤ (k - 2) ⊗[ℤ] (OnePoint ℚ →₀ ℤ)

/-- The left action of `SL(2, ℤ)` on `B_k`, `g (P {α}) = (g P) {g α}`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.4, unnumbered.
Catalogue: nt-def-weight-k-boundary-symbols-b-k. -/
def WeightBoundarySymbols.rep (k : ℕ) : Representation ℤ SL(2, ℤ) (WeightBoundarySymbols k) :=
  Representation.tprod (ModularSymbols.polyRep ℤ (k - 2))
    (ModularSymbols.boundaryRep.comp (SpecialLinearGroup.mapGL ℚ))

/-- `B_k(Γ)`: `B_k` modulo the `x - g x` (`g ∈ Γ`), i.e. the `Γ`-coinvariants, then modulo torsion.
See more: Stein, *Modular Forms: A Computational Approach*, §8.4, unnumbered.
Catalogue: nt-def-boundary-symbols-b-k-gamma. -/
abbrev SubgroupBoundarySymbols (k : ℕ) (Γ : Subgroup SL(2, ℤ)) : Type :=
  Representation.Coinvariants ((WeightBoundarySymbols.rep k).comp Γ.subtype) ⧸
    Submodule.torsion ℤ (Representation.Coinvariants ((WeightBoundarySymbols.rep k).comp Γ.subtype))

/-- The boundary `M_k → B_k`, `P {α, β} ↦ P {β} - P {α}`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.4, unnumbered.
Catalogue: nt-con-boundary-map-on-modular-symbols. -/
def WeightModularSymbols.boundary (k : ℕ) : WeightModularSymbols k →ₗ[ℤ] WeightBoundarySymbols k :=
  LinearMap.lTensor _ ModularSymbols.toBoundary

/-- The boundary map `b : M_k(Γ) → B_k(Γ)`, the linear extension of `P {α, β} ↦ P {β} - P {α}`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.4, unnumbered.
Catalogue: nt-con-boundary-map-on-modular-symbols. -/
def SubgroupModularSymbols.boundary (k : ℕ) (Γ : Subgroup SL(2, ℤ)) :
    SubgroupModularSymbols k Γ →ₗ[ℤ] SubgroupBoundarySymbols k Γ :=
  have hb (g : GL (Fin 2) ℚ) : ModularSymbols.toBoundary ∘ₗ ModularSymbols.glRep g =
      ModularSymbols.boundaryRep g ∘ₗ ModularSymbols.toBoundary :=
    Submodule.linearMap_qext _ (Submodule.linearMap_qext _ (Finsupp.lhom_ext fun p n => by
      simp only [ModularSymbols.toBoundary, ModularSymbols.glRep, Representation.quotient,
        ModularSymbols.boundaryRep, ModularSymbols.freeRep_apply, MonoidHom.coe_mk, OneHom.coe_mk,
        LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      change Finsupp.linearCombination ℤ (fun p : OnePoint ℚ × OnePoint ℚ =>
          Finsupp.single p.2 1 - Finsupp.single p.1 1) (Finsupp.single (g • p) n) =
        Finsupp.mapDomain (g • ·) (Finsupp.linearCombination ℤ (fun p : OnePoint ℚ × OnePoint ℚ =>
          Finsupp.single p.2 1 - Finsupp.single p.1 1) (Finsupp.single p n))
      simp only [Finsupp.linearCombination_single, Prod.smul_snd, Prod.smul_fst,
        Finsupp.mapDomain_smul, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]))
  let F := Representation.Coinvariants.map ((WeightModularSymbols.rep k).comp Γ.subtype)
    ((WeightBoundarySymbols.rep k).comp Γ.subtype)
    ⟨WeightModularSymbols.boundary k, fun g => TensorProduct.ext' fun P x => by
      change ModularSymbols.polyRep ℤ (k - 2) g P ⊗ₜ ModularSymbols.toBoundary
          (ModularSymbols.glRep (SpecialLinearGroup.mapGL ℚ (g : SL(2, ℤ))) x) =
        ModularSymbols.polyRep ℤ (k - 2) g P ⊗ₜ ModularSymbols.boundaryRep
          (SpecialLinearGroup.mapGL ℚ (g : SL(2, ℤ))) (ModularSymbols.toBoundary x)
      rw [← LinearMap.comp_apply, hb, LinearMap.comp_apply]⟩
  Submodule.mapQ _ _ F fun x hx => by
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
    exact Submodule.mem_comap.2 ((Submodule.mem_torsion_iff _).2
      ⟨a, (F.map_smul (a : ℤ) x).symm.trans ((congrArg F ha).trans (map_zero F))⟩)

/-- `S_k(Γ) = ker(b : M_k(Γ) → B_k(Γ))`, the cuspidal modular symbols.
See more: Stein, *Modular Forms: A Computational Approach*, §8.4, unnumbered.
Catalogue: nt-def-cuspidal-modular-symbols-2. -/
def SubgroupModularSymbols.cuspidal (k : ℕ) (Γ : Subgroup SL(2, ℤ)) :
    Submodule ℤ (SubgroupModularSymbols k Γ) :=
  LinearMap.ker (boundary k Γ)

/-- `S̄_k(Γ) = {f̄ : f ∈ S_k(Γ)}` (`Γ ⊆ SL(2, ℝ)`), the antiholomorphic cusp forms, in `ℍ → ℂ`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.5, (8.5.1).
Catalogue: nt-def-antiholomorphic-cusp-form. -/
def CuspForm.antiholomorphicSpace (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne] (k : ℤ) :
    Submodule ℂ (ℍ → ℂ) where
  carrier := {g | ∃ f : CuspForm Γ k, g = conj ∘ ⇑f}
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f + g, funext fun τ => by
      simp only [Pi.add_apply, Function.comp_apply, FunLike.coe_add, map_add]⟩
  zero_mem' := ⟨0, funext fun τ => by
    simp only [Pi.zero_apply, FunLike.coe_zero, Function.comp_apply, map_zero]⟩
  smul_mem' := by
    rintro c _ ⟨f, rfl⟩
    exact ⟨conj c • f, funext fun τ => by
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, FunLike.coe_smul, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply]⟩

/-- `B_k → ℂ`, `P {α} ↦ ∫_α^{i∞} F₁(z) P(z, 1) dz + ∫_α^{i∞} F₂(z) P(z̄, 1) dz̄`, via monomials.
See more: Stein, *Modular Forms: A Computational Approach*, §8.5, (8.5.2).
Catalogue: nt-def-period-pairing-2. -/
def WeightBoundarySymbols.period (k : ℕ) (F₁ F₂ : ℍ → ℂ) : WeightBoundarySymbols k →ₗ[ℤ] ℂ :=
  TensorProduct.lift (Finsupp.linearCombination ℤ fun α =>
    (basisMonomials (Fin 2) ℤ).constr ℤ (fun m => ModularSymbols.periodIntegral F₁ (m 0) α +
      ModularSymbols.conjPeriodIntegral F₂ (m 0) α) ∘ₗ
        (homogeneousSubmodule (Fin 2) ℤ (k - 2)).subtype).flip

/-- `⟨(F₁, F₂), P {α, β}⟩ = ∫_α^β F₁(z) P(z, 1) dz + ∫_α^β F₂(z) P(z̄, 1) dz̄` (`α → i∞ → β`).
See more: Stein, *Modular Forms: A Computational Approach*, §8.5, (8.5.2).
Catalogue: nt-def-period-pairing-2. -/
def WeightModularSymbols.period (k : ℕ) (F₁ F₂ : ℍ → ℂ) : WeightModularSymbols k →ₗ[ℤ] ℂ :=
  -(WeightBoundarySymbols.period k F₁ F₂ ∘ₗ WeightModularSymbols.boundary k)

/-- The integration pairing `(S_k(Γ) ⊕ S̄_k(Γ)) × M_k(Γ) → ℂ`; `h` is its `Γ`-invariance on `M_k`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.5, (8.5.2).
Catalogue: nt-def-period-pairing-2. -/
def SubgroupModularSymbols.periodPairing (k : ℕ) (Γ : Subgroup SL(2, ℤ))
    (f₁ : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) (f₂ : CuspForm.antiholomorphicSpace Γ k)
    (h : ∀ γ : Γ, WeightModularSymbols.period k f₁ f₂ ∘ₗ
      (WeightModularSymbols.rep k).comp Γ.subtype γ = WeightModularSymbols.period k f₁ f₂) :
    SubgroupModularSymbols k Γ →ₗ[ℤ] ℂ :=
  let φ := Representation.Coinvariants.lift _ _ h
  (Submodule.torsion ℤ _).liftQ φ fun x hx => by
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
    exact LinearMap.mem_ker.2 ((smul_eq_zero_iff_right (nonZeroDivisors.coe_ne_zero a)).1
      ((φ.map_smul (a : ℤ) x).symm.trans ((congrArg φ ha).trans (map_zero φ))))

/-- The critical integers of a weight-`k` cusp form: the `j ∈ ℤ` with `1 ≤ j ≤ k - 1`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.5, p. 138, unnumbered.
Catalogue: nt-def-critical-integer. -/
def ModularForm.criticalIntegers (k : ℤ) : Finset ℤ := Finset.Icc 1 (k - 1)

/-- `R_n ⊆ Δ_n` finite, a set of representatives: each `δ ∈ Δ_n` lies in `Γ₁(N) r` for one `r`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.5, unnumbered, p. 139.
Catalogue: nt-def-hecke-operator-9. -/
structure CongruenceSubgroup.Gamma1HeckeReps (N n : ℕ) where
  reps : Finset (GL (Fin 2) ℚ)
  subset : ↑reps ⊆ gamma1HeckeSetGL N n
  existsUnique : ∀ δ ∈ gamma1HeckeSetGL N n,
    ∃! r, r ∈ reps ∧ ∃ γ ∈ Gamma1 N, δ = SpecialLinearGroup.mapGL ℚ γ * r

/-- `T_n f = ∑_{γ ∈ R_n} f ∣[k] γ`, `f ∣[k] γ = det(γ)^{k-1} (cz + d)^{-k} f(γ z)`, on `ℍ → ℂ`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.5, unnumbered, p. 139.
Catalogue: nt-def-hecke-operator-9. -/
def ModularForm.gamma1Hecke {N n : ℕ} (R : Gamma1HeckeReps N n) (k : ℤ) (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ r ∈ R.reps, f ∣[k] Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) r

/-- `f[γ]'_k(z) = det(γ)^{k-1} (c z̄ + d)^{-k} f(γ z)` (`= conj (f̄ ∣[k] γ)` for `det γ > 0`).
See more: Stein, *Modular Forms: A Computational Approach*, §8.5, unnumbered, p. 139.
Catalogue: nt-def-hecke-operator-9. -/
def ModularForm.conjSlash (k : ℤ) (γ : GL (Fin 2) ℝ) (f : ℍ → ℂ) : ℍ → ℂ := fun τ =>
  f (γ • τ) * ((|γ.det.val| : ℝ) : ℂ) ^ (k - 1) * conj (UpperHalfPlane.denom γ τ) ^ (-k)

/-- `T_n f = ∑_{γ ∈ R_n} f[γ]''_k` on `S̄_k(Γ₁(N))`, on functions `ℍ → ℂ`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.5, unnumbered, p. 139.
Catalogue: nt-def-hecke-operator-9. -/
def ModularForm.gamma1HeckeConj {N n : ℕ} (R : Gamma1HeckeReps N n) (k : ℤ) (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ r ∈ R.reps, conjSlash k (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) r) f
