import Canon.NumberTheory.ModularForms.ModularSymbols.Algorithm

open Matrix MvPolynomial CongruenceSubgroup ExtendedUpperHalfPlane
open scoped MatrixGroups TensorProduct UpperHalfPlane

noncomputable section

local notation "ℍ*" => ExtendedUpperHalfPlane

namespace ExtendedModularSymbols

/-- The 3-term relations `{w, y} + {y, z} + {z, w}` (`w, y, z ∈ ℍ*`) in `ℤ[ℍ* × ℍ*]`.
See more: Stein, *Modular Forms: A Computational Approach*, Definition 10.3, p. 179.
Catalogue: nt-def-extended-modular-symbols-mk. -/
def threeTermRelations : Submodule ℤ (ℍ* × ℍ* →₀ ℤ) :=
  Submodule.span ℤ (Set.range fun t : ℍ* × ℍ* × ℍ* =>
    Finsupp.single (t.1, t.2.1) 1 + Finsupp.single (t.2.1, t.2.2) 1 + Finsupp.single (t.2.2, t.1) 1)

/-- `SL(2, ℤ)` acting on `ℤ[ℍ* × ℍ*]`, `g (w, z) = (g w, g z)` (linear fractional maps).
See more: Stein, *Modular Forms: A Computational Approach*, §10.3, p. 179, prose after Def. 10.3.
Catalogue: nt-def-extended-modular-symbols-for-a-group-mk-gamma. -/
def freeRep : Representation ℤ SL(2, ℤ) (ℍ* × ℍ* →₀ ℤ) where
  toFun g := Finsupp.lmapDomain ℤ ℤ (g • ·)
  map_one' := by
    ext
    simp only [one_smul, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Module.End.one_apply]
  map_mul' g h := by
    ext
    simp only [mul_smul, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Module.End.mul_apply]

end ExtendedModularSymbols

/-- `𝕄₂`: the free abelian group on the `{w, z}`, `w, z ∈ ℍ*`, modulo 3-term relations and torsion.
See more: Stein, *Modular Forms: A Computational Approach*, Definition 10.3, p. 179.
Catalogue: nt-def-extended-modular-symbols-mk. -/
abbrev ExtendedModularSymbols : Type :=
  ((ℍ* × ℍ* →₀ ℤ) ⧸ ExtendedModularSymbols.threeTermRelations) ⧸
    Submodule.torsion ℤ ((ℍ* × ℍ* →₀ ℤ) ⧸ ExtendedModularSymbols.threeTermRelations)

namespace ExtendedModularSymbols

/-- The extended modular symbol `{w, z} ∈ 𝕄₂`, `w, z ∈ ℍ*`.
See more: Stein, *Modular Forms: A Computational Approach*, Definition 10.3, p. 179.
Catalogue: nt-def-extended-modular-symbols-mk. -/
def symbol (w z : ℍ*) : ExtendedModularSymbols :=
  Submodule.Quotient.mk (Submodule.Quotient.mk (Finsupp.single (w, z) 1))

/-- The action of `SL(2, ℤ)` on `𝕄₂`, `g {w, z} = {g w, g z}`.
See more: Stein, *Modular Forms: A Computational Approach*, §10.3, p. 179, prose after Def. 10.3.
Catalogue: nt-def-extended-modular-symbols-for-a-group-mk-gamma. -/
def rep : Representation ℤ SL(2, ℤ) ExtendedModularSymbols :=
  let Q := freeRep.quotient threeTermRelations fun g => Submodule.span_le.2 (by
    rintro _ ⟨⟨a, b, c⟩, rfl⟩
    refine Submodule.mem_comap.2 ?_
    simp only [freeRep, MonoidHom.coe_mk, OneHom.coe_mk, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_add, Finsupp.mapDomain_single, Prod.smul_mk]
    exact Submodule.subset_span ⟨(_, _, _), rfl⟩)
  Q.quotient (Submodule.torsion ℤ _) fun g x hx => by
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
    rw [Submonoid.smul_def] at ha
    exact Submodule.mem_comap.2 ((Submodule.mem_torsion_iff _).2
      ⟨a, by rw [Submonoid.smul_def, ← map_smul (Q g) (a : ℤ) x, ha, map_zero]⟩)

/-- The boundary `𝕄₂ → ℤ[ℍ*]`, `{w, z} ↦ [z] - [w]` (it kills 3-term relations and torsion).
See more: Stein, *Modular Forms: A Computational Approach*, §10.3, (10.3.1), p. 179.
Catalogue: nt-def-period-pairing. -/
def toBoundary : ExtendedModularSymbols →ₗ[ℤ] (ℍ* →₀ ℤ) :=
  let d₀ : (ℍ* × ℍ* →₀ ℤ) →ₗ[ℤ] (ℍ* →₀ ℤ) :=
    Finsupp.linearCombination ℤ fun p => Finsupp.single p.2 1 - Finsupp.single p.1 1
  let d₁ := threeTermRelations.liftQ d₀ (Submodule.span_le.2 (by
    rintro _ ⟨⟨a, b, c⟩, rfl⟩
    exact LinearMap.mem_ker.2 (by
      simp only [d₀, map_add, Finsupp.linearCombination_single, one_smul]; abel)))
  (Submodule.torsion ℤ _).liftQ d₁ fun x hx => by
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
    exact LinearMap.mem_ker.2 ((smul_eq_zero_iff_right (nonZeroDivisors.coe_ne_zero a)).1
      ((d₁.map_smul (a : ℤ) x).symm.trans ((congrArg d₁ ha).trans (map_zero d₁))))

/-- `∫_w^{i∞} F₁(z) z^j dz + ∫_w^{i∞} F₂(z) z̄^j dz̄`, `w ∈ ℍ*`, along `z = w + i t`, `t > 0`
(at cusps Canon's `ModularSymbols.periodIntegral`, `conjPeriodIntegral`).
See more: Stein, *Modular Forms: A Computational Approach*, §10.3, (10.3.1), p. 179.
Catalogue: nt-def-period-pairing. -/
def periodIntegral (F₁ F₂ : ℍ → ℂ) (j : ℕ) : ℍ* → ℂ :=
  Sum.elim (α := ℍ) (β := OnePoint ℚ)
    (fun w => (∫ t in Set.Ioi (0 : ℝ), F₁ (UpperHalfPlane.ofComplex ((w : ℂ) + Complex.I * t)) *
        ((w : ℂ) + Complex.I * t) ^ j * Complex.I) +
      ∫ t in Set.Ioi (0 : ℝ), F₂ (UpperHalfPlane.ofComplex ((w : ℂ) + Complex.I * t)) *
        ((starRingEnd ℂ) (w : ℂ) - Complex.I * t) ^ j * -Complex.I)
    fun α => ModularSymbols.periodIntegral F₁ j α + ModularSymbols.conjPeriodIntegral F₂ j α

end ExtendedModularSymbols

/-- `𝕄_k = ℤ[X,Y]_{k-2} ⊗ 𝕄₂`, sums of `P {w, z}`, `P` homogeneous of degree `k - 2`, `w, z ∈ ℍ*`.
See more: Stein, *Modular Forms: A Computational Approach*, Definition 10.3, p. 179.
Catalogue: nt-def-extended-modular-symbols-mk. -/
abbrev WeightExtendedModularSymbols (k : ℕ) : Type :=
  homogeneousSubmodule (Fin 2) ℤ (k - 2) ⊗[ℤ] ExtendedModularSymbols

/-- The action of `SL(2, ℤ)` on `𝕄_k`, `g (P {w, z}) = (g P) {g w, g z}`.
See more: Stein, *Modular Forms: A Computational Approach*, §10.3, p. 179, prose after Def. 10.3.
Catalogue: nt-def-extended-modular-symbols-for-a-group-mk-gamma. -/
def WeightExtendedModularSymbols.rep (k : ℕ) :
    Representation ℤ SL(2, ℤ) (WeightExtendedModularSymbols k) :=
  Representation.tprod (ModularSymbols.polyRep ℤ (k - 2)) ExtendedModularSymbols.rep

/-- `𝕄_k(Γ) = (𝕄_k / ⟨γ x - x⟩) / tor`, the `Γ`-coinvariants modulo torsion, for any `Γ ≤ SL(2, ℤ)`.
See more: Stein, *Modular Forms: A Computational Approach*, §10.3, p. 179, prose after Def. 10.3.
Catalogue: nt-def-extended-modular-symbols-for-a-group-mk-gamma. -/
abbrev SubgroupExtendedModularSymbols (k : ℕ) (Γ : Subgroup SL(2, ℤ)) : Type :=
  Representation.Coinvariants ((WeightExtendedModularSymbols.rep k).comp Γ.subtype) ⧸
    Submodule.torsion ℤ
      (Representation.Coinvariants ((WeightExtendedModularSymbols.rep k).comp Γ.subtype))

/-- The class map `𝕄_k → 𝕄_k(Γ)`, `x ↦ [x]` (the source writes the class `x`, with `Γ` understood).
See more: Stein, *Modular Forms: A Computational Approach*, §10.3, p. 179, prose after Def. 10.3.
Catalogue: nt-def-extended-modular-symbols-for-a-group-mk-gamma. -/
def SubgroupExtendedModularSymbols.mk (k : ℕ) (Γ : Subgroup SL(2, ℤ)) :
    WeightExtendedModularSymbols k →ₗ[ℤ] SubgroupExtendedModularSymbols k Γ :=
  Submodule.mkQ _ ∘ₗ
    Representation.Coinvariants.mk ((WeightExtendedModularSymbols.rep k).comp Γ.subtype)

/-- `M₂ → 𝕄₂`, `{α, β} ↦ {α, β}`, reading the cusps `α, β ∈ ℙ¹(ℚ)` as points of `ℍ*`.
See more: Stein, *Modular Forms: A Computational Approach*, §10.3, pp. 179–180, unnumbered, prose.
Catalogue: nt-con-the-natural-map-iota-from-ordinary-to-extended-modular-symbo. -/
def ModularSymbols.toExtended : ModularSymbols →ₗ[ℤ] ExtendedModularSymbols :=
  let F := Finsupp.lmapDomain ℤ ℤ (Prod.map cusp cusp)
  let F₁ := ModularSymbols.threeTermRelations.mapQ ExtendedModularSymbols.threeTermRelations F
    (Submodule.span_le.2 (by
      rintro _ ⟨⟨a, b, c⟩, rfl⟩
      refine Submodule.mem_comap.2 ?_
      simp only [F, Finsupp.lmapDomain_apply, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
        Prod.map_apply]
      exact Submodule.subset_span ⟨(_, _, _), rfl⟩))
  (Submodule.torsion ℤ _).mapQ (Submodule.torsion ℤ _) F₁ fun x hx => by
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
    rw [Submonoid.smul_def] at ha
    exact Submodule.mem_comap.2 ((Submodule.mem_torsion_iff _).2
      ⟨a, by rw [Submonoid.smul_def, ← map_smul F₁ (a : ℤ) x, ha, map_zero]⟩)

/-- The natural map `ι : M_k(Γ) → 𝕄_k(Γ)`, `P {α, β} ↦ P {α, β}` (`α, β` cusps).
See more: Stein, *Modular Forms: A Computational Approach*, §10.3, pp. 179–180, unnumbered, prose.
Catalogue: nt-con-the-natural-map-iota-from-ordinary-to-extended-modular-symbo. -/
def SubgroupModularSymbols.toExtended (k : ℕ) (Γ : Subgroup SL(2, ℤ)) :
    SubgroupModularSymbols k Γ →ₗ[ℤ] SubgroupExtendedModularSymbols k Γ :=
  have hι (g : SL(2, ℤ)) : ModularSymbols.toExtended ∘ₗ
      ModularSymbols.glRep (SpecialLinearGroup.mapGL ℚ g) =
        ExtendedModularSymbols.rep g ∘ₗ ModularSymbols.toExtended :=
    Submodule.linearMap_qext _ (Submodule.linearMap_qext _ (Finsupp.lhom_ext fun p n => by
      change (Submodule.Quotient.mk (Submodule.Quotient.mk (Finsupp.mapDomain (Prod.map cusp cusp)
        (Finsupp.mapDomain (SpecialLinearGroup.mapGL ℚ g • ·) (Finsupp.single p n)))) :
          ExtendedModularSymbols) = Submodule.Quotient.mk (Submodule.Quotient.mk
            (ExtendedModularSymbols.freeRep g
              (Finsupp.mapDomain (Prod.map cusp cusp) (.single p n))))
      simp only [Finsupp.mapDomain_single, ExtendedModularSymbols.freeRep, MonoidHom.coe_mk,
        OneHom.coe_mk, Finsupp.lmapDomain_apply]
      rfl))
  let F := Representation.Coinvariants.map ((WeightModularSymbols.rep k).comp Γ.subtype)
    ((WeightExtendedModularSymbols.rep k).comp Γ.subtype)
    ⟨LinearMap.lTensor _ ModularSymbols.toExtended, fun g => TensorProduct.ext' fun P x => by
      change ModularSymbols.polyRep ℤ (k - 2) g P ⊗ₜ ModularSymbols.toExtended
          (ModularSymbols.glRep (SpecialLinearGroup.mapGL ℚ (g : SL(2, ℤ))) x) =
        ModularSymbols.polyRep ℤ (k - 2) g P ⊗ₜ ExtendedModularSymbols.rep (g : SL(2, ℤ))
          (ModularSymbols.toExtended x)
      rw [← LinearMap.comp_apply, hι, LinearMap.comp_apply]⟩
  Submodule.mapQ _ _ F fun x hx => by
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
    exact Submodule.mem_comap.2 ((Submodule.mem_torsion_iff _).2
      ⟨a, (F.map_smul (a : ℤ) x).symm.trans ((congrArg F ha).trans (map_zero F))⟩)

/-- `⟨(F₁, F₂), P {w, z}⟩ = ∫_w^z F₁(z) P(z, 1) dz + ∫_w^z F₂(z) P(z̄, 1) dz̄` (`w → i∞ → z`).
See more: Stein, *Modular Forms: A Computational Approach*, §10.3, (10.3.1), p. 179.
Catalogue: nt-def-period-pairing. -/
def WeightExtendedModularSymbols.period (k : ℕ) (F₁ F₂ : ℍ → ℂ) :
    WeightExtendedModularSymbols k →ₗ[ℤ] ℂ :=
  -(TensorProduct.lift (Finsupp.linearCombination ℤ fun w =>
    (basisMonomials (Fin 2) ℤ).constr ℤ
      (fun m => ExtendedModularSymbols.periodIntegral F₁ F₂ (m 0) w) ∘ₗ
        (homogeneousSubmodule (Fin 2) ℤ (k - 2)).subtype).flip ∘ₗ
    LinearMap.lTensor _ ExtendedModularSymbols.toBoundary)

/-- The pairing `(S_k(Γ) ⊕ S̄_k(Γ)) × 𝕄_k(Γ) → ℂ`; `h` is its `Γ`-invariance on `𝕄_k`.
See more: Stein, *Modular Forms: A Computational Approach*, §10.3, (10.3.1), p. 179.
Catalogue: nt-def-period-pairing. -/
def SubgroupExtendedModularSymbols.periodPairing (k : ℕ) (Γ : Subgroup SL(2, ℤ))
    (f₁ : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) (f₂ : CuspForm.antiholomorphicSpace Γ k)
    (h : ∀ γ : Γ, WeightExtendedModularSymbols.period k f₁ f₂ ∘ₗ
      (WeightExtendedModularSymbols.rep k).comp Γ.subtype γ =
        WeightExtendedModularSymbols.period k f₁ f₂) :
    SubgroupExtendedModularSymbols k Γ →ₗ[ℤ] ℂ :=
  let φ := Representation.Coinvariants.lift _ _ h
  (Submodule.torsion ℤ _).liftQ φ fun x hx => by
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
    exact LinearMap.mem_ker.2 ((smul_eq_zero_iff_right (nonZeroDivisors.coe_ne_zero a)).1
      ((φ.map_smul (a : ℤ) x).symm.trans ((congrArg φ ha).trans (map_zero φ))))

namespace ModularForm

/-- `g ↦ ⟨g, x⟩` (`g ∈ V_f`, `x ∈ M_k`) is `ℂ`-linear and `Γ`-invariant (theorems for newforms).
See more: Stein, *Modular Forms: A Computational Approach*, §10.2, p. 178, unnumbered, prose.
Catalogue: nt-def-period-map. -/
structure PeriodLaws (k : ℕ) (Γ : Subgroup SL(2, ℤ)) {N : ℕ+} (f : ModularForm (Gamma1 N) k) :
    Prop where
  /-- `g ↦ ⟨g, x⟩` is `ℂ`-linear on `V_f`. -/
  linear (x : WeightModularSymbols k) : IsLinearMap ℂ fun g : galoisConjugateSpan f =>
    WeightModularSymbols.period k ⇑g.1 0 x
  /-- `⟨g, γ x⟩ = ⟨g, x⟩` for `γ ∈ Γ`. -/
  invariant (γ : Γ) (x : WeightModularSymbols k) (g : galoisConjugateSpan f) :
    WeightModularSymbols.period k ⇑g.1 0
      (WeightModularSymbols.rep k γ x) = WeightModularSymbols.period k ⇑g.1 0 x

/-- The period map `Φ_f : M_k(Γ) → V_f* = Hom_ℂ(V_f, ℂ)`, `x ↦ (g ↦ ⟨g, x⟩)`.
See more: Stein, *Modular Forms: A Computational Approach*, §10.2, p. 178, unnumbered, prose.
Catalogue: nt-def-period-map. -/
def periodMap (k : ℕ) (Γ : Subgroup SL(2, ℤ)) {N : ℕ+} (f : ModularForm (Gamma1 N) k)
    (hf : PeriodLaws k Γ f) :
    SubgroupModularSymbols k Γ →ₗ[ℤ] Module.Dual ℂ (galoisConjugateSpan f) :=
  let φ : WeightModularSymbols k →ₗ[ℤ] Module.Dual ℂ (galoisConjugateSpan f) :=
    { toFun := fun x => IsLinearMap.mk' _ (hf.linear x)
      map_add' := fun x y => LinearMap.ext fun g =>
        (WeightModularSymbols.period k ⇑g.1 0).map_add x y
      map_smul' := fun n x => LinearMap.ext fun g =>
        map_zsmul (WeightModularSymbols.period k ⇑g.1 0) n x }
  let ψ := Representation.Coinvariants.lift _ φ fun γ =>
    LinearMap.ext fun x => LinearMap.ext fun g => hf.invariant γ x g
  (Submodule.torsion ℤ _).liftQ ψ fun x hx => by
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
    rw [Submonoid.smul_def] at ha
    have e : ((a : ℤ) : ℂ) • ψ x = 0 := by
      rw [Int.cast_smul_eq_zsmul ℂ, ← map_zsmul ψ, ha, map_zero]
    exact LinearMap.mem_ker.2 ((smul_eq_zero.1 e).resolve_left
      (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero a)))

/-- `Θ` is a rational period mapping for `f`: a `ℚ`-linear `M_k(Γ; ℚ) → V` with the kernel of `Φ_f`.
See more: Stein, *Modular Forms: A Computational Approach*, §10.6, pp. 185–186, unnumbered.
Catalogue: nt-def-rational-period-mapping-theta-f. -/
def IsRationalPeriodMap {k : ℕ} {Γ : Subgroup SL(2, ℤ)} {N : ℕ+} {f : ModularForm (Gamma1 N) k}
    (hf : PeriodLaws k Γ f) {V : Type*} [AddCommGroup V] [Module ℚ V]
    (Θ : SubgroupModularSymbols.OverRing k Γ ℚ →ₗ[ℚ] V) : Prop :=
  LinearMap.ker Θ = LinearMap.ker ((periodMap k Γ f hf).liftBaseChange ℚ)

/-- Stein's output for `Φ` in the basis dual to `g₁, …, g_d` at `x₁, …, x_d`:
`inl i ↦ 2 Re(⟨gⱼ, xᵢ⟩)ⱼ = i_f(vᵢ + η vᵢ)`, `inr i ↦ 2i Im(⟨gⱼ, xᵢ⟩)ⱼ = i_f(vᵢ - η vᵢ)`,
`vᵢ = Θ_f(xᵢ)`.
See more: Stein, *Modular Forms: A Computational Approach*, §10.6, p. 186, unnumbered.
Catalogue: nt-con-computing-phi-f-via-a-dual-eigenbasis-and-real-imaginary-par. -/
def periodRealImagParts {M V : Type*} [AddCommGroup M] [AddCommGroup V] [Module ℂ V] {d : ℕ}
    (Φ : M →ₗ[ℤ] Module.Dual ℂ V) (g : Fin d → V) (x : Fin d → M) : Fin d ⊕ Fin d → Fin d → ℂ :=
  Sum.elim (fun i j => 2 * ((Φ (x i) (g j)).re : ℂ)) fun i j => 2 * Complex.I * (Φ (x i) (g j)).im

/-- `A_f(ℂ) = V_f* / Φ_f(S_k(Γ; ℤ))`, the complex torus of `f` (its algebraic structure not built).
See more: Stein, *Modular Forms: A Computational Approach*, §10.2, p. 178, unnumbered, prose.
Catalogue: nt-def-modular-abelian-variety-2. -/
abbrev ModularAbelianVariety (k : ℕ) (Γ : Subgroup SL(2, ℤ)) {N : ℕ+}
    (f : ModularForm (Gamma1 N) k) (hf : PeriodLaws k Γ f) : Type :=
  Module.Dual ℂ (galoisConjugateSpan f) ⧸
    ((SubgroupModularSymbols.cuspidal k Γ).map (periodMap k Γ f hf)).toAddSubgroup

/-- The topology of `A_f(ℂ)`: the quotient of the module topology (`moduleTopology`) of `V_f*`.
See more: Stein, *Modular Forms: A Computational Approach*, §10.2, p. 178, unnumbered, prose.
Catalogue: nt-def-modular-abelian-variety-2. -/
instance ModularAbelianVariety.instTopologicalSpace (k : ℕ) (Γ : Subgroup SL(2, ℤ)) {N : ℕ+}
    (f : ModularForm (Gamma1 N) k) (hf : PeriodLaws k Γ f) :
    TopologicalSpace (ModularAbelianVariety k Γ f hf) :=
  letI := moduleTopology ℂ (Module.Dual ℂ (galoisConjugateSpan f))
  QuotientAddGroup.instTopologicalSpace _

end ModularForm

/-- `P(X, Y) = (c X² + (d - a) X Y - b Y²)^((k-2)/2)` for `γ = (a b; c d)`, of degree `k - 2` for
even `k ≥ 2` (the source's case, `γ ∈ Γ₀(N)`); it is fixed by `γ` (any `γ ∈ SL(2, ℤ)`).
See more: Stein, *Modular Forms: A Computational Approach*, §10.5, p. 184, prose after Prop. 10.8.
Catalogue: nt-con-explicit-polynomial-p-x-y-fixed-by-gamma-in-gamma0-n. -/
def ModularSymbols.fixedPolynomial (k : ℕ) (γ : SL(2, ℤ)) :
    homogeneousSubmodule (Fin 2) ℤ (2 * ((k - 2) / 2)) :=
  ⟨(C (γ 1 0) * X 0 ^ 2 + C (γ 1 1 - γ 0 0) * X 0 * X 1 + C (-γ 0 1) * X 1 ^ 2) ^ ((k - 2) / 2),
    (mem_homogeneousSubmodule _ _).2 ((((isHomogeneous_C_mul_X_pow _ 0 2).add
      ((isHomogeneous_C_mul_X _ 0).mul (isHomogeneous_X _ 1))).add
        (isHomogeneous_C_mul_X_pow _ 1 2)).pow _)⟩

/-- `P(X, Y) = (c X² + (d - a) X Y - b Y²)^((k-2)/2)` for `γ = (a b; c d)` and even `k`, as an
element of `ℤ[X,Y]_{k-2}` (the source's type; `fixedPolynomial k γ` with its degree `2·((k-2)/2)`
rewritten to `k - 2`), so that `P {α, γ α} ∈ M_k`; it is fixed by `γ` (any `γ ∈ SL(2, ℤ)`).
See more: Stein, *Modular Forms: A Computational Approach*, §10.5, p. 184, prose after Prop. 10.8.
Catalogue: nt-con-explicit-polynomial-p-x-y-fixed-by-gamma-in-gamma0-n. -/
def ModularSymbols.fixedPolynomialOfEven {k : ℕ} (hk : Even k) (γ : SL(2, ℤ)) :
    homogeneousSubmodule (Fin 2) ℤ (k - 2) :=
  ⟨fixedPolynomial k γ, (mem_homogeneousSubmodule _ _).2 <| by
    have hd : 2 * ((k - 2) / 2) = k - 2 := by obtain ⟨m, rfl⟩ := hk; omega
    have h := (mem_homogeneousSubmodule _ _).1 (fixedPolynomial k γ).2
    generalize (fixedPolynomial k γ : MvPolynomial (Fin 2) ℤ) = p at h ⊢
    rwa [hd] at h⟩
