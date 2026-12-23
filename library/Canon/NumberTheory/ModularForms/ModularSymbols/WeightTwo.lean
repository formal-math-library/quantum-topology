import Canon.NumberTheory.ModularForms.ModularCurve.Homology
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RepresentationTheory.Coinvariants

open Matrix CongruenceSubgroup ModularCurve CategoryTheory CategoryTheory.Limits AlgebraicTopology
open OnePoint ExtendedUpperHalfPlane
open scoped MatrixGroups TensorProduct UpperHalfPlane Simplicial

noncomputable section

/-- The submodule of the free abelian group on `ℙ¹(ℚ) × ℙ¹(ℚ)` spanned by the 3-term relations
`{α, β} + {β, γ} + {γ, α}` for `α, β, γ ∈ ℙ¹(ℚ)`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.2, unnumbered, p. 39.
Catalogue: nt-def-modular-symbols-2. -/
def ModularSymbols.threeTermRelations : Submodule ℤ (OnePoint ℚ × OnePoint ℚ →₀ ℤ) :=
  Submodule.span ℤ (Set.range fun t : OnePoint ℚ × OnePoint ℚ × OnePoint ℚ =>
    Finsupp.single (t.1, t.2.1) 1 + Finsupp.single (t.2.1, t.2.2) 1 +
      Finsupp.single (t.2.2, t.1) 1)

/-- The group `M₂` of weight-2 modular symbols: the free abelian group on the symbols `{α, β}`,
`α, β ∈ ℙ¹(ℚ)`, modulo the 3-term relations `{α, β} + {β, γ} + {γ, α} = 0`, modulo torsion.
See more: Stein, *Modular Forms: A Computational Approach*, §3.2, unnumbered, p. 39.
Catalogue: nt-def-modular-symbols-2. -/
abbrev ModularSymbols : Type :=
  ((OnePoint ℚ × OnePoint ℚ →₀ ℤ) ⧸ ModularSymbols.threeTermRelations) ⧸
    Submodule.torsion ℤ ((OnePoint ℚ × OnePoint ℚ →₀ ℤ) ⧸ ModularSymbols.threeTermRelations)

namespace ModularSymbols

/-- The modular symbol `{α, β} ∈ M₂`, thought of as the class of a path from `α` to `β` in `ℍ*`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.2, unnumbered, p. 39.
Catalogue: nt-def-modular-symbols-2. -/
def symbol (α β : OnePoint ℚ) : ModularSymbols :=
  Submodule.Quotient.mk (Submodule.Quotient.mk (Finsupp.single (α, β) 1))

/-- The action of `GL(2, ℚ)` on the free abelian group on `ℙ¹(ℚ) × ℙ¹(ℚ)`, `g (α, β) = (g α, g β)`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.2, unnumbered (p. 40).
Catalogue: nt-con-action-of-gl2-q-on-modular-symbols. -/
def freeRep : Representation ℤ (GL (Fin 2) ℚ) (OnePoint ℚ × OnePoint ℚ →₀ ℤ) where
  toFun g := Finsupp.lmapDomain ℤ ℤ (g • ·)
  map_one' := by
    ext
    simp only [one_smul, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Module.End.one_apply]
  map_mul' g h := by
    ext
    simp only [mul_smul, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Module.End.mul_apply]

/-- `freeRep g` is `Finsupp.lmapDomain` along `g • ·`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.2, unnumbered (p. 40).
Catalogue: nt-con-action-of-gl2-q-on-modular-symbols. -/
@[simp] lemma freeRep_apply (g : GL (Fin 2) ℚ) : freeRep g = Finsupp.lmapDomain ℤ ℤ (g • ·) := rfl

/-- The left action of `GL(2, ℚ)` on `M₂`, `g {α, β} = {g α, g β}`, with `g` acting on `ℙ¹(ℚ)` by
linear fractional transformations (Mathlib's `OnePoint.instGLAction`).
See more: Stein, *Modular Forms: A Computational Approach*, §3.2, unnumbered (p. 40).
Catalogue: nt-con-action-of-gl2-q-on-modular-symbols. -/
def glRep : Representation ℤ (GL (Fin 2) ℚ) ModularSymbols :=
  let Q := freeRep.quotient threeTermRelations fun g => Submodule.span_le.2 (by
    rintro _ ⟨⟨a, b, c⟩, rfl⟩
    exact Submodule.mem_comap.2 (Submodule.subset_span ⟨(g • a, g • b, g • c), by
      simp only [freeRep_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_add,
        Finsupp.mapDomain_single, Prod.smul_mk]⟩))
  Q.quotient (Submodule.torsion ℤ _) fun g x hx => by
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
    rw [Submonoid.smul_def] at ha
    exact Submodule.mem_comap.2 ((Submodule.mem_torsion_iff _).2
      ⟨a, by rw [Submonoid.smul_def, ← map_smul (Q g) (a : ℤ) x, ha, map_zero]⟩)

/-- The action of `Γ₀(N)` on `M₂`, through `Γ₀(N) ⊆ SL(2, ℤ) → GL(2, ℚ)`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.2, unnumbered (p. 40).
Catalogue: nt-def-space-of-modular-symbols-for-a-congruence-subgroup. -/
def gamma0Rep (N : ℕ) : Representation ℤ (Gamma0 N) ModularSymbols :=
  glRep.comp ((SpecialLinearGroup.mapGL ℚ).comp (Gamma0 N).subtype)

end ModularSymbols

/-- `M₂(Γ₀(N))`: the quotient of `M₂` by the span of the `x - g x` (`x ∈ M₂`, `g ∈ Γ₀(N)`), i.e.
the `Γ₀(N)`-coinvariants `Representation.Coinvariants`, modulo torsion.
See more: Stein, *Modular Forms: A Computational Approach*, §3.2, unnumbered (p. 40).
Catalogue: nt-def-space-of-modular-symbols-for-a-congruence-subgroup. -/
abbrev Gamma0ModularSymbols (N : ℕ) : Type :=
  (ModularSymbols.gamma0Rep N).Coinvariants ⧸
    Submodule.torsion ℤ (ModularSymbols.gamma0Rep N).Coinvariants

/-- `B₂(Γ₀(N))`: the free abelian group on the cusps `C(Γ₀(N)) = Γ₀(N) \ ℙ¹(ℚ)`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.2, unnumbered, p. 40.
Catalogue: nt-def-boundary-group-of-cusps-for-modular-symbols. -/
abbrev Gamma0BoundarySymbols (N : ℕ) : Type :=
  ModularGroup.Cusps (Gamma0 N) →₀ ℤ

namespace Gamma0ModularSymbols

/-- The class in `M₂(Γ₀(N))` of a modular symbol in `M₂`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.2, unnumbered (p. 40).
Catalogue: nt-def-space-of-modular-symbols-for-a-congruence-subgroup. -/
def mk (N : ℕ) : ModularSymbols →ₗ[ℤ] Gamma0ModularSymbols N :=
  (Submodule.torsion ℤ _).mkQ ∘ₗ Representation.Coinvariants.mk (ModularSymbols.gamma0Rep N)

/-- The boundary map `δ : M₂(Γ₀(N)) → B₂(Γ₀(N))`, `{α, β} ↦ {β} - {α}`, `{β}` the basis element
of the cusp `Γ₀(N) β`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.2, unnumbered, p. 40.
Catalogue: nt-con-boundary-map-on-modular-symbols-2. -/
def boundary (N : ℕ) : Gamma0ModularSymbols N →ₗ[ℤ] Gamma0BoundarySymbols N :=
  let d₀ : (OnePoint ℚ × OnePoint ℚ →₀ ℤ) →ₗ[ℤ] Gamma0BoundarySymbols N :=
    Finsupp.linearCombination ℤ fun p =>
      Finsupp.single (Quotient.mk _ p.2) 1 - Finsupp.single (Quotient.mk _ p.1) 1
  have tf : ∀ {M : Type} [AddCommGroup M] [Module ℤ M] (f : M →ₗ[ℤ] Gamma0BoundarySymbols N),
      Submodule.torsion ℤ M ≤ LinearMap.ker f := fun f x hx => by
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
    exact LinearMap.mem_ker.2 ((smul_eq_zero_iff_right (nonZeroDivisors.coe_ne_zero a)).1
      ((f.map_smul (a : ℤ) x).symm.trans ((congrArg f ha).trans (map_zero f))))
  have hc : ∀ (h : Gamma0 N) (α : OnePoint ℚ),
      (Quotient.mk _ (SpecialLinearGroup.mapGL ℚ (h : SL(2, ℤ)) • α) :
        ModularGroup.Cusps (Gamma0 N)) = Quotient.mk _ α := fun h α =>
    Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨h, rfl⟩))
  let d₁ := ModularSymbols.threeTermRelations.liftQ d₀ (Submodule.span_le.2 (by
    rintro _ ⟨⟨a, b, c⟩, rfl⟩
    exact LinearMap.mem_ker.2 (by
      simp only [d₀, map_add, Finsupp.linearCombination_single, one_smul]; abel)))
  let d₂ := (Submodule.torsion ℤ _).liftQ d₁ (tf d₁)
  (Submodule.torsion ℤ (ModularSymbols.gamma0Rep N).Coinvariants).liftQ
    (Representation.Coinvariants.lift (ModularSymbols.gamma0Rep N) d₂ fun g =>
    Submodule.linearMap_qext _ (Submodule.linearMap_qext _ (Finsupp.lhom_ext fun p n => by
      simp only [ModularSymbols.gamma0Rep, ModularSymbols.glRep, Representation.quotient,
        ModularSymbols.freeRep_apply, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.coe_comp,
        Subgroup.coe_subtype, Function.comp_apply, LinearMap.coe_comp, Submodule.mkQ_apply,
        Submodule.mapQ_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        Submodule.liftQ_apply, Submodule.liftQ_mkQ, d₂, d₁, d₀]
      change d₀ (.single (SpecialLinearGroup.mapGL ℚ (g : SL(2, ℤ)) • p) n) = d₀ (.single p n)
      simp only [d₀, Finsupp.linearCombination_single, Prod.smul_fst, Prod.smul_snd, hc])))
    (tf _)

/-- `S₂(Γ₀(N))`, the cuspidal modular symbols: the kernel of the boundary map `δ`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.2, unnumbered (kernel of delta).
Catalogue: nt-def-cuspidal-modular-symbols. -/
def cuspidal (N : ℕ) : Submodule ℤ (Gamma0ModularSymbols N) := LinearMap.ker (boundary N)

/-- The generator `[γ] = {γ(0), γ(∞)} ∈ M₂(Γ₀(N))` attached to `γ = (a b; c d) ∈ SL(2, ℤ)`, on
which `δ [γ] = {γ(∞)} - {γ(0)} = {a/c} - {b/d}` (`x/0 = ∞`).
See more: Stein, *Modular Forms: A Computational Approach*, §3.5, unnumbered, prose.
Catalogue: nt-con-formula-for-the-boundary-map-on-a-manin-symbol-generator. -/
def maninGenerator (N : ℕ) (γ : SL(2, ℤ)) : Gamma0ModularSymbols N :=
  mk N (ModularSymbols.symbol (γ • ((0 : ℚ) : OnePoint ℚ)) (γ • (∞ : OnePoint ℚ)))

/-- `M₂(Γ₀(N), R) = M₂(Γ₀(N)) ⊗_ℤ R` for a commutative ring `R` (written `R ⊗[ℤ] -`, an `R`-module).
See more: Stein, *Modular Forms: A Computational Approach*, §3.2, unnumbered (p. 40-41).
Catalogue: nt-con-base-change-of-modular-symbols. -/
abbrev OverRing (N : ℕ) (R : Type*) [CommRing R] : Type _ := R ⊗[ℤ] Gamma0ModularSymbols N

/-- `S₂(Γ₀(N), R) = S₂(Γ₀(N)) ⊗_ℤ R` (not in general a submodule of `M₂(Γ₀(N), R)`).
See more: Stein, *Modular Forms: A Computational Approach*, §3.2, unnumbered (p. 40-41).
Catalogue: nt-con-base-change-of-modular-symbols. -/
abbrev CuspidalOverRing (N : ℕ) (R : Type*) [CommRing R] : Type _ := R ⊗[ℤ] cuspidal N

/-- `M₂(Γ₀(N); ℚ)`, the modular symbols for `Γ₀(N)` with rational coefficients.
See more: Stein, *Modular Forms: A Computational Approach*, §3.6, unnumbered, prose.
Catalogue: nt-not-modular-symbols-and-cuspidal-modular-symbols-over-q. -/
abbrev OverRat (N : ℕ) : Type := OverRing N ℚ

/-- `S₂(Γ₀(N); ℚ)`, the cuspidal modular symbols for `Γ₀(N)` with rational coefficients.
See more: Stein, *Modular Forms: A Computational Approach*, §3.6, unnumbered, prose.
Catalogue: nt-not-modular-symbols-and-cuspidal-modular-symbols-over-q. -/
abbrev CuspidalOverRat (N : ℕ) : Type := CuspidalOverRing N ℚ

end Gamma0ModularSymbols

namespace ModularCurve

/-- The map `H₁(X₀(N), ℤ) → H₁(X₀(N), A; ℤ)` induced by `C_•(X₀(N)) → C_•(X₀(N)) / C_•(A)`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.2, (3.2.1).
Catalogue: nt-con-modular-symbol-to-homology-comparison-map. -/
def H1.toRelative (N : ℕ) (A : Set (X0 N)) : H1 N ⟶ relativeH1 N A :=
  HomologicalComplex.homologyMap (cokernel.π
    (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (.of ℤ ℤ)).map
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of A ⟶ TopCat.of (X0 N)))) 1

/-- The ray `τ_α` from `i` into the cusp `α`, as a path in `X₀(N)`: with `h = cuspMatrix α` the
matrix of step (1) of the width algorithm (`h ∞ = α`), `u ↦ h (h⁻¹ i + i u / (1 - u))` for `u < 1`
and the cusp `h ∞` for `u ≥ 1`, `u` clamped to `[0, 1]`. It is the image under `h` of the vertical
ray from `h⁻¹ i` up to `∞`, so it runs from `i` to `α`; here `h` is
`ModularGroup.cuspMatrix α`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.2, (3.2.1).
Catalogue: nt-con-modular-symbol-to-homology-comparison-map. -/
def cuspRay (N : ℕ) (α : OnePoint ℚ) : C(ℝ, X0 N) :=
  let h := ModularGroup.cuspMatrix α
  let v : ℝ → ℍ := fun r => ⟨((h⁻¹ • UpperHalfPlane.I : ℍ) : ℂ) + (max r 0 : ℝ) * Complex.I, by
    have := (h⁻¹ • UpperHalfPlane.I).im_pos
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, mul_one, UpperHalfPlane.coe_im]
    positivity⟩
  let s : ℝ → ℝ := fun u => max 0 (min u 1)
  ⟨fun u => Quotient.mk _ (if s u < 1 then ofUpperHalfPlane (h • v (s u / (1 - s u)))
    else cusp (h • ∞)), by
    have hι : Continuous (ofUpperHalfPlane : ℍ → ExtendedUpperHalfPlane) := by
      refine continuous_generateFrom_iff.mpr ?_
      rintro s (⟨U, hU, rfl⟩ | ⟨α, t, -, rfl⟩)
      · change IsOpen (Sum.inl ⁻¹' (Sum.inl '' U : Set (ℍ ⊕ OnePoint ℚ)))
        rwa [Set.preimage_image_eq _ Sum.inl_injective]
      · change IsOpen (Sum.inl ⁻¹' (insert (Sum.inr α)
          (Sum.inl '' UpperHalfPlane.horoball α t) : Set (ℍ ⊕ OnePoint ℚ)))
        rw [show (Sum.inl ⁻¹' (insert (Sum.inr α) (Sum.inl '' UpperHalfPlane.horoball α t) :
          Set (ℍ ⊕ OnePoint ℚ))) = UpperHalfPlane.horoball α t by ext; simp]
        cases α with
        | infty => exact isOpen_lt continuous_const UpperHalfPlane.continuous_im
        | coe q => exact isOpen_lt (continuous_dist.comp₂ UpperHalfPlane.continuous_coe
            continuous_const) continuous_const
    have hopen : ∀ (β : OnePoint ℚ) (t : ℝ), IsOpen (UpperHalfPlane.horoball β t) := by
      intro β t
      cases β with
      | infty => exact isOpen_lt continuous_const UpperHalfPlane.continuous_im
      | coe q => exact isOpen_lt (continuous_dist.comp₂ UpperHalfPlane.continuous_coe
          continuous_const) continuous_const
    have hball : ∀ {t : ℝ}, 0 < t → ∃ T : ℝ, 0 ≤ T ∧ ∀ w : ℍ, T < w.im →
        h • w ∈ UpperHalfPlane.horoball (h • (∞ : OnePoint ℚ)) t := by
      intro t ht
      have hinf : h • (∞ : OnePoint ℚ) = SpecialLinearGroup.mapGL ℚ h • (∞ : OnePoint ℚ) := rfl
      rw [hinf, smul_infty_eq_ite]
      by_cases hc : h 1 0 = 0
      · have hc' : (SpecialLinearGroup.mapGL ℚ h : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := by
          simp [hc]
        rw [if_pos hc']
        refine ⟨t, ht.le, fun w hw => ?_⟩
        change t < (h • w).im
        have hdet := h.det_coe
        rw [det_fin_two, hc, mul_zero, sub_zero] at hdet
        have hw' : ((h • w : ℍ) : ℂ) = ((h 0 0 : ℂ) * w + h 0 1) / (h 1 1 : ℂ) := by
          rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [hc]
        rw [← UpperHalfPlane.coe_im, hw']
        rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;>
          simp [ha, hd, hw, Complex.div_im]
      · have hc' : (SpecialLinearGroup.mapGL ℚ h : Matrix (Fin 2) (Fin 2) ℚ) 1 0 ≠ 0 := by
          simp [hc]
        rw [if_neg hc']
        have hcR : (h 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
        refine ⟨1 / (2 * t * (h 1 0 : ℝ) ^ 2), by positivity, fun w hw => ?_⟩
        have hdet := h.det_coe
        rw [det_fin_two] at hdet
        set a : ℝ := ((h 0 0 : ℤ) : ℝ)
        set b : ℝ := ((h 0 1 : ℤ) : ℝ)
        set c : ℝ := ((h 1 0 : ℤ) : ℝ)
        set d : ℝ := ((h 1 1 : ℤ) : ℝ)
        have hdetR : a * d - b * c = 1 := by
          simp only [a, b, c, d]; exact_mod_cast hdet
        have hv : (c : ℂ) * w + d ≠ 0 := by
          intro h0
          have := congrArg Complex.im h0
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, UpperHalfPlane.coe_im, Complex.zero_im] at this
          exact mul_ne_zero hcR w.im_pos.ne' this
        change dist ((h • w : ℍ) : ℂ) (((((h 0 0 : ℚ) / (h 1 0 : ℚ)) : ℚ) : ℂ) + t * Complex.I) < t
        have hq : ((((h 0 0 : ℚ) / (h 1 0 : ℚ)) : ℚ) : ℂ) = (a : ℂ) / c := by
          simp [a, c]
        have hx : ((h • w : ℍ) : ℂ) - ((((h 0 0 : ℚ) / (h 1 0 : ℚ)) : ℚ) + t * Complex.I) =
            -(1 + t * Complex.I * c * (c * w + d)) / (c * (c * w + d)) := by
          rw [UpperHalfPlane.coe_specialLinearGroup_apply, hq]
          have hc'' : (c : ℂ) ≠ 0 := by exact_mod_cast hcR
          simp only [algebraMap_int_eq, eq_intCast]
          change ((a : ℂ) * w + b) / ((c : ℂ) * w + d) - ((a : ℂ) / c + t * Complex.I) = _
          rw [eq_div_iff (mul_ne_zero hc'' hv), sub_mul]
          have e1 : ((a : ℂ) * w + b) / (c * w + d) * (c * (c * w + d)) = (a * w + b) * c := by
            rw [mul_left_comm, div_mul_cancel₀ _ hv, mul_comm]
          have e2 : ((a : ℂ) / c + t * Complex.I) * (c * (c * w + d)) =
              (a + t * Complex.I * c) * (c * w + d) := by
            field_simp
          rw [e1, e2]
          have : (a : ℂ) * d - b * c = 1 := by exact_mod_cast hdetR
          linear_combination (-1 : ℂ) * this
        rw [Complex.dist_eq, hx, norm_div, div_lt_iff₀ (norm_pos_iff.2 (mul_ne_zero
          (by exact_mod_cast hcR) hv)), norm_neg]
        rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, mul_pow,
          Complex.sq_norm]
        have hy := w.im_pos
        have key : 1 < 2 * t * c ^ 2 * w.im := by
          rw [div_lt_iff₀ (by positivity)] at hw; linarith
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, Complex.one_re, Complex.one_im]
        nlinarith [sq_nonneg (c * w.re + d), sq_nonneg c,
          mul_pos (mul_pos ht ht) (sq_pos_of_ne_zero hcR)]
    have hvim : ∀ r, (v r).im = (h⁻¹ • UpperHalfPlane.I).im + max r 0 := fun r => by
      change (((h⁻¹ • UpperHalfPlane.I : ℍ) : ℂ) + (max r 0 : ℝ) * Complex.I).im = _
      simp
    have hs : Continuous s := by fun_prop
    have hU : IsOpen {x | s x < 1} := isOpen_lt hs continuous_const
    have hq : ContinuousOn (fun x => s x / (1 - s x)) {x | s x < 1} :=
      hs.continuousOn.div (continuous_const.sub hs).continuousOn
        (fun x hx => sub_ne_zero.2 (ne_of_gt hx))
    have hf : ContinuousOn (fun x => h • v (s x / (1 - s x))) {x | s x < 1} := by
      refine (continuous_const_smul (h : GL (Fin 2) ℝ)).comp_continuousOn ?_
      refine UpperHalfPlane.isEmbedding_coe.continuousOn_iff.2 ?_
      exact continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn
        ((continuous_id.max continuous_const).comp_continuousOn hq)).mul continuousOn_const)
    refine continuous_quotient_mk'.comp (continuous_generateFrom_iff.mpr ?_)
    rintro _ (⟨U, hU', rfl⟩ | ⟨β, t, ht, rfl⟩)
    · have : (fun x => if s x < 1 then ofUpperHalfPlane (h • v (s x / (1 - s x)))
          else cusp (h • ∞)) ⁻¹' (Sum.inl '' U : Set (ℍ ⊕ OnePoint ℚ)) =
          {x | s x < 1} ∩ (fun x => h • v (s x / (1 - s x))) ⁻¹' U := by
        ext x
        change ((if s x < 1 then ofUpperHalfPlane (h • v (s x / (1 - s x)))
          else cusp (h • ∞) : ExtendedUpperHalfPlane) : ℍ ⊕ OnePoint ℚ) ∈
          (Sum.inl '' U : Set (ℍ ⊕ OnePoint ℚ)) ↔ s x < 1 ∧ h • v (s x / (1 - s x)) ∈ U
        by_cases h1 : s x < 1
        · rw [if_pos h1]; simp only [h1, true_and]; exact Sum.inl_injective.mem_set_image
        · rw [if_neg h1]; simp only [h1, false_and, iff_false]
          rintro ⟨z, -, hz⟩; exact Sum.inl_ne_inr hz
      rw [this]; exact hf.isOpen_inter_preimage hU hU'
    · have hO := hf.isOpen_inter_preimage hU (hopen β t)
      by_cases hβ : β = h • ∞
      · subst hβ
        obtain ⟨T, hT0, hT⟩ := hball ht
        have : (fun x => if s x < 1 then ofUpperHalfPlane (h • v (s x / (1 - s x)))
            else cusp (h • ∞)) ⁻¹' (insert (Sum.inr (h • ∞))
            (Sum.inl '' UpperHalfPlane.horoball (h • ∞) t) : Set (ℍ ⊕ OnePoint ℚ)) =
            ({x | s x < 1} ∩ (fun x => h • v (s x / (1 - s x))) ⁻¹'
              UpperHalfPlane.horoball (h • ∞) t) ∪ {x | T / (T + 1) < s x} := by
          ext x
          change ((if s x < 1 then ofUpperHalfPlane (h • v (s x / (1 - s x)))
            else cusp (h • ∞) : ExtendedUpperHalfPlane) : ℍ ⊕ OnePoint ℚ) ∈
            (insert (Sum.inr (h • ∞)) (Sum.inl '' UpperHalfPlane.horoball (h • ∞) t) :
              Set (ℍ ⊕ OnePoint ℚ)) ↔
            (s x < 1 ∧ h • v (s x / (1 - s x)) ∈ UpperHalfPlane.horoball (h • ∞) t) ∨
              T / (T + 1) < s x
          by_cases h1 : s x < 1
          · simp only [h1, if_true, true_and]
            constructor
            · rintro (h2 | ⟨z, hz, h2⟩)
              · exact absurd h2 (by simp [ofUpperHalfPlane])
              · left; cases h2; exact hz
            · rintro (h2 | h2)
              · exact Or.inr ⟨_, h2, rfl⟩
              · refine Or.inr ⟨_, hT _ ?_, rfl⟩
                rw [hvim]
                have h3 : T < s x / (1 - s x) := by
                  rw [lt_div_iff₀ (by linarith)]
                  rw [div_lt_iff₀ (by linarith)] at h2; nlinarith
                have := (h⁻¹ • UpperHalfPlane.I).im_pos
                linarith [le_max_left (s x / (1 - s x)) 0]
          · simp only [h1, if_false, false_and, false_or]
            refine ⟨fun _ => ?_, fun _ => Or.inl rfl⟩
            rw [div_lt_iff₀ (by linarith)]; nlinarith [not_lt.mp h1]
        rw [this]; exact hO.union (isOpen_lt continuous_const hs)
      · have : (fun x => if s x < 1 then ofUpperHalfPlane (h • v (s x / (1 - s x)))
            else cusp (h • ∞)) ⁻¹' (insert (Sum.inr β)
            (Sum.inl '' UpperHalfPlane.horoball β t) : Set (ℍ ⊕ OnePoint ℚ)) =
            {x | s x < 1} ∩ (fun x => h • v (s x / (1 - s x))) ⁻¹'
              UpperHalfPlane.horoball β t := by
          ext x
          change ((if s x < 1 then ofUpperHalfPlane (h • v (s x / (1 - s x)))
            else cusp (h • ∞) : ExtendedUpperHalfPlane) : ℍ ⊕ OnePoint ℚ) ∈
            (insert (Sum.inr β) (Sum.inl '' UpperHalfPlane.horoball β t) :
              Set (ℍ ⊕ OnePoint ℚ)) ↔
            s x < 1 ∧ h • v (s x / (1 - s x)) ∈ UpperHalfPlane.horoball β t
          by_cases h1 : s x < 1
          · simp only [h1, if_true, true_and]
            constructor
            · rintro (h2 | ⟨z, hz, h2⟩)
              · exact absurd h2 (by simp [ofUpperHalfPlane])
              · cases h2; exact hz
            · exact fun h2 => Or.inr ⟨_, h2, rfl⟩
          · simp only [h1, if_false, false_and, iff_false]
            rintro (h2 | ⟨z, -, h2⟩)
            · exact hβ (Sum.inr_injective h2).symm
            · exact Sum.inl_ne_inr h2
        rw [this]; exact hO⟩

/-- The class `ρ(β) - ρ(α) ∈ H₁(X₀(N), cusps; ℤ)` of the relative 1-cycle `τ_β - τ_α` (`τ` the rays
`cuspRay`): the path from the cusp `α` down to `i` and up to the cusp `β`. Each ray alone is not a
relative cycle (its end `i` is not a cusp), so the difference is taken on chains, where the two
copies of `i` cancel.
See more: Stein, *Modular Forms: A Computational Approach*, §3.2, (3.2.1).
Catalogue: nt-con-modular-symbol-to-homology-comparison-map. -/
def cuspPathClass (N : ℕ) (α β : OnePoint ℚ) : relativeH1 N (cusps N) :=
  let X := TopCat.toSSet.obj (TopCat.of (X0 N))
  let f := SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val,
    continuous_subtype_val⟩ : TopCat.of (cusps N) ⟶ TopCat.of (X0 N))) (ModuleCat.of ℤ ℤ)
  let σ : C(ℝ, X0 N) → X _⦋1⦌ := fun c => (TopCat.toSSetObjEquiv _ _).symm
    ⟨fun t => c (t 1), c.continuous.comp ((continuous_apply 1).comp continuous_subtype_val)⟩
  let x := (forget₂ (ModuleCat.{0} ℤ) Ab).map
      (X.ιChainComplex (R := ModuleCat.of ℤ ℤ) (σ (cuspRay N β))) (1 : ℤ) -
    (forget₂ (ModuleCat.{0} ℤ) Ab).map
      (X.ιChainComplex (R := ModuleCat.of ℤ ℤ) (σ (cuspRay N α))) (1 : ℤ)
  (forget₂ (ModuleCat.{0} ℤ) Ab).map ((cokernel f).homologyπ 1)
    ((cokernel f).cyclesMk ((forget₂ (ModuleCat.{0} ℤ) Ab).map ((cokernel.π f).f 1) x) 0
      (by simp) (by
        let pt : X0 N → X _⦋0⦌ := fun p =>
          (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const (stdSimplex ℝ (Fin 1)) p)
        have hδ : ∀ (c : C(ℝ, X0 N)) (i : Fin 2),
            X.δ i (σ c) = pt (c (if i = 0 then 1 else 0)) := by
          intro c i
          apply (TopCat.toSSetObjEquiv _ _).injective
          ext z
          rw [Equiv.apply_symm_apply]
          change c ((stdSimplex.map i.succAbove z : Fin 2 → ℝ) 1) = c _
          congr 1
          rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
          fin_cases i
          · simp [Fin.succAbove]; rfl
          · simp [Fin.succAbove]
        have hd : ∀ c : C(ℝ, X0 N), (forget₂ (ModuleCat.{0} ℤ) Ab).map
            ((X.chainComplex (ModuleCat.of ℤ ℤ)).d 1 0) ((forget₂ (ModuleCat.{0} ℤ) Ab).map
              (X.ιChainComplex (R := ModuleCat.of ℤ ℤ) (σ c)) (1 : ℤ)) =
            (forget₂ (ModuleCat.{0} ℤ) Ab).map
              (X.ιChainComplex (R := ModuleCat.of ℤ ℤ) (pt (c 1))) (1 : ℤ) -
            (forget₂ (ModuleCat.{0} ℤ) Ab).map
              (X.ιChainComplex (R := ModuleCat.of ℤ ℤ) (pt (c 0))) (1 : ℤ) := by
          intro c
          have := congrArg (fun g => (forget₂ (ModuleCat.{0} ℤ) Ab).map g (1 : ℤ))
            (X.ιChainComplex_d (R := ModuleCat.of ℤ ℤ) (n := 0) (σ c))
          simp only [Functor.map_comp, ConcreteCategory.comp_apply] at this
          rw [this, Fin.sum_univ_two, hδ, hδ]
          simp [sub_eq_add_neg]
        have hk : ∀ p ∈ cusps N, (forget₂ (ModuleCat.{0} ℤ) Ab).map ((cokernel.π f).f 0)
            ((forget₂ (ModuleCat.{0} ℤ) Ab).map
              (X.ιChainComplex (R := ModuleCat.of ℤ ℤ) (pt p)) (1 : ℤ)) = 0 := by
          intro p hp
          have h1 : X.ιChainComplex (R := ModuleCat.of ℤ ℤ) (pt p) =
              (TopCat.toSSet.obj (TopCat.of (cusps N))).ιChainComplex (R := ModuleCat.of ℤ ℤ)
                ((TopCat.toSSetObjEquiv _ _).symm
                  (ContinuousMap.const (stdSimplex ℝ (Fin 1)) ⟨p, hp⟩)) ≫ f.f 0 :=
            (SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (TopCat.ofHom
              ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (cusps N) ⟶ TopCat.of (X0 N)))
              (ModuleCat.of ℤ ℤ) ((TopCat.toSSetObjEquiv _ _).symm
                (ContinuousMap.const (stdSimplex ℝ (Fin 1)) ⟨p, hp⟩))).symm
          have h2 : f.f 0 ≫ (cokernel.π f).f 0 = 0 := by
            rw [← HomologicalComplex.comp_f, cokernel.condition, HomologicalComplex.zero_f]
          have h3 : X.ιChainComplex (R := ModuleCat.of ℤ ℤ) (pt p) ≫ (cokernel.π f).f 0 = 0 := by
            rw [h1]; erw [Category.assoc, h2, comp_zero]
          have := congrArg (fun g => (forget₂ (ModuleCat.{0} ℤ) Ab).map g (1 : ℤ)) h3
          simp only [Functor.map_comp, ConcreteCategory.comp_apply, Functor.map_zero] at this
          exact this
        have h0 : ∀ γ, cuspRay N γ 0 = Quotient.mk _ (ofUpperHalfPlane UpperHalfPlane.I) := by
          intro γ
          change Quotient.mk _ (if max 0 (min (0 : ℝ) 1) < 1 then _ else _) = _
          rw [if_pos (by norm_num)]
          congr 2
          convert smul_inv_smul (ModularGroup.cuspMatrix γ) UpperHalfPlane.I using 2
          ext
          simp
        have hend : ∀ γ, cuspRay N γ 1 ∈ cusps N := fun γ =>
          ⟨ModularGroup.cuspMatrix γ • ∞, by
            change _ = Quotient.mk _ (if max 0 (min (1 : ℝ) 1) < 1 then _ else _)
            rw [if_neg (by norm_num)]⟩
        have := congrArg (fun g => (forget₂ (ModuleCat.{0} ℤ) Ab).map g x)
          ((cokernel.π f).comm 1 0)
        refine this.trans ?_
        change (forget₂ (ModuleCat.{0} ℤ) Ab).map ((cokernel.π f).f 0)
          ((forget₂ (ModuleCat.{0} ℤ) Ab).map ((X.chainComplex (ModuleCat.of ℤ ℤ)).d 1 0) x) = 0
        simp only [x]
        rw [map_sub, hd, hd, h0 β, h0 α, sub_sub_sub_cancel_right]
        erw [map_sub, hk _ (hend β), hk _ (hend α), sub_zero]))

/-- The comparison map `φ : M₂(Γ₀(N)) → H₁(X₀(N), cusps; ℤ)`, sending `{α, β}` to the image in
`X₀(N)` of a path from `α` to `β` in `ℍ*`. The fields pin `φ` on every symbol: `φ {α, β}` is the
class `cuspPathClass N α β` of the path from `α` down to `i` and up to `β` along the rays
`cuspRay` (homotopic in `ℍ*`, rel end points, to the geodesic from `α` to `β`), and, on the
symbols `{α, γ α}`, `γ ∈ Γ₀(N)`, whose paths close up in `X₀(N)`, `φ` is the class
`[γ] = H1.ofGamma0 N γ`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.2, (3.2.1).
Catalogue: nt-con-modular-symbol-to-homology-comparison-map. -/
structure ComparisonMapData (N : ℕ) where
  /-- The homomorphism `φ`. -/
  toLinearMap : Gamma0ModularSymbols N →ₗ[ℤ] relativeH1 N (cusps N)
  /-- `φ {α, γ α} = [γ]` in `H₁(X₀(N), cusps; ℤ)` for `γ ∈ Γ₀(N)`. -/
  map_symbol_smul (γ : Gamma0 N) (α : OnePoint ℚ) :
    toLinearMap (Gamma0ModularSymbols.mk N (ModularSymbols.symbol α (γ • α))) =
      H1.toRelative N (cusps N) (H1.ofGamma0 N γ)
  /-- The path law: `φ {α, β} = ρ(β) - ρ(α)`, the class of the path `α → i → β` along the rays. -/
  map_symbol (α β : OnePoint ℚ) :
    toLinearMap (Gamma0ModularSymbols.mk N (ModularSymbols.symbol α β)) = cuspPathClass N α β

end ModularCurve
