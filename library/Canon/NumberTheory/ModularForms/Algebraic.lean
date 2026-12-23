import Canon.AlgebraicGeometry.EllipticCurve.Weierstrass.Universal
import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack.Presentation
import Canon.AlgebraicGeometry.Spectral.EllipticCurve.Preoriented
import Canon.NumberTheory.ModularForms.CongruenceSubgroups
import Canon.NumberTheory.ModularForms.LatticeTheta

noncomputable section

universe u

open CategoryTheory Limits
open scoped MonObj

namespace WeierstrassCurve

/-- `M_n = H⁰(G; A_{2n})`, the modular forms of weight `n` over `ℤ`: those `f ∈ ℤ[a₁, …, a₆]` with
`f(C • W) = u⁻ⁿ f(W)` for every ring `R`, Weierstrass curve `W / R` and coordinate change
`C = (u, r, s, t) ∈ G(R)`, i.e. the `G`-invariant sections `f uⁿ` of `A_{2n}` (`u` the invariant
differential). Defined for every `n ∈ ℤ`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §4.1, unnumbered.
Catalogue: ht-def-modular-forms-of-a-given-weight. -/
def integralModularForms (n : ℤ) : Submodule ℤ (MvPolynomial (Fin 5) ℤ) where
  carrier := {f | ∀ (R : Type) [CommRing R] (W : WeierstrassCurve R) (C : VariableChange R),
    classifyingHom (C • W) f = ↑(C.u⁻¹ ^ n) * classifyingHom W f}
  add_mem' := fun {f g} hf hg R _ W C => by
    rw [map_add, map_add, hf R W C, hg R W C, mul_add]
  zero_mem' := fun R _ W C => by rw [map_zero, map_zero, mul_zero]
  smul_mem' := fun c f hf R _ W C => by
    rw [map_zsmul, map_zsmul, hf R W C, mul_smul_comm]

/-- The ring of modular forms over `ℤ`, `H⁰(G; A_*) = ⨁ₙ M_n`, as the subring of
`ℤ[a₁, …, a₆]` spanned by the `M_n`: the weight-`n` piece is `integralModularForms n`
(topological degree `2n`). It is `ℤ[c₄, c₆, Δ]/(c₄³ - c₆² - 1728Δ)` (a theorem).
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.3, unnumbered (p. 296).
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, §9.3, unnumbered.
See more: Ando–Hopkins–Rezk, Multiplicative orientations of KO-theory and of tmf, §12, unnumbered.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §4.1, unnumbered.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, §0.1, unnumbered.
Catalogue: ht-def-ring-of-modular-forms-over-z. -/
def integralModularFormRing : Subalgebra ℤ (MvPolynomial (Fin 5) ℤ) :=
  (⨆ n, integralModularForms n).toSubalgebra
    (Submodule.mem_iSup_of_mem 0 fun R _ W C => by rw [map_one, map_one, zpow_zero, mul_one,
      Units.val_one])
    fun f g hf hg => by
      refine Submodule.iSup_induction _ (motive := fun f => f * g ∈ ⨆ n, integralModularForms n)
        hf (fun n f hf => ?_) (by rw [zero_mul]; exact zero_mem _)
        fun _ _ h₁ h₂ => by rw [add_mul]; exact add_mem h₁ h₂
      refine Submodule.iSup_induction _ (motive := fun g => f * g ∈ ⨆ n, integralModularForms n)
        hg (fun m g hg => ?_) (by rw [mul_zero]; exact zero_mem _)
        fun _ _ h₁ h₂ => by rw [mul_add]; exact add_mem h₁ h₂
      refine Submodule.mem_iSup_of_mem (n + m) fun R _ W C => ?_
      rw [map_mul, map_mul, hf R W C, hg R W C, zpow_add, Units.val_mul]
      ring

end WeierstrassCurve

namespace AlgebraicGeometry.EllipticCurve.Generalized

variable {R : CommRingCat.{u}}

/-- `Lie_C(S) = ker(C^sm(S[ε]) → C^sm(S))` for an `R`-algebra `S`, the maps
`Spec S[ε] → C^sm` over `Spec R` restricting along `ε ↦ 0` to the zero section of `C^sm`.
See more: Behrens, Topological modular and automorphic forms, §1.3, unnumbered (p. 8), eq. (1.3.1).
Catalogue: ht-def-modular-forms-algebro-geometric-definition-via-sections-of-a. -/
def lie (C : Generalized R) (S : Under R) :
    Set (Spec (.of (DualNumber S)) ⟶ C.smoothLocus.left) :=
  {x | x ≫ C.smoothLocus.hom = Spec.map (S.hom ≫ dualNumbersInl S.right) ∧
    Spec.map (dualNumbersFstHom S.right) ≫ x = Spec.map S.hom ≫ η[C.smoothLocus].left}

/-- `ω_C`, the invariant differentials of a generalized elliptic curve `C` (those of
its smooth locus `C^sm`): families `ℓ_S : Lie_C(S) → S`, `S`-homogeneous, additive for the sum
of tangent vectors through `S[ε₁, ε₂]`, natural in `S`, exactly as `EllipticCurve.hodge`.
See more: Behrens, Topological modular and automorphic forms, §1.3, unnumbered (p. 8), eq. (1.3.1).
Catalogue: ht-def-modular-forms-algebro-geometric-definition-via-sections-of-a. -/
def hodge (C : Generalized R) : Submodule R (∀ S : Under R, C.lie S → S) where
  carrier := {ℓ |
    (∀ (S : Under R) (s : S) (x y : C.lie S), y.1 = Spec.map (dualNumbersScaleHom s) ≫ x.1 →
      ℓ S y = s * ℓ S x) ∧
    (∀ (S : Under R) (z : Spec (dualNumbersPair S.right) ⟶ C.smoothLocus.left) (x y w : C.lie S),
      x.1 = Spec.map (dualNumbersPr₁ S.right) ≫ z → y.1 = Spec.map (dualNumbersPr₂ S.right) ≫ z →
      w.1 = Spec.map (dualNumbersAdd S.right) ≫ z → ℓ S w = ℓ S x + ℓ S y) ∧
    (∀ (S S' : Under R) (h : S ⟶ S') (x : C.lie S) (y : C.lie S'),
      y.1 = Spec.map (dualNumbersMap h.right) ≫ x.1 → ℓ S' y = h.right (ℓ S x))}
  zero_mem' := ⟨fun _ s _ _ _ => (mul_zero s).symm, fun _ _ _ _ _ _ _ _ => (add_zero 0).symm,
    fun _ _ h _ _ _ => (map_zero h.right.hom).symm⟩
  add_mem' := fun {a b} ha hb => ⟨fun S s x y h => by
      simp only [Pi.add_apply, ha.1 S s x y h, hb.1 S s x y h, mul_add],
    fun S z x y w h₁ h₂ h₃ => by
      simp only [Pi.add_apply, ha.2.1 S z x y w h₁ h₂ h₃, hb.2.1 S z x y w h₁ h₂ h₃]; ring,
    fun S S' h x y hy => by
      simp only [Pi.add_apply, ha.2.2 S S' h x y hy, hb.2.2 S S' h x y hy, map_add]⟩
  smul_mem' := fun c ℓ hℓ => ⟨fun S s x y h => by
      simp only [Pi.smul_apply, hℓ.1 S s x y h, mul_smul_comm],
    fun S z x y w h₁ h₂ h₃ => by
      simp only [Pi.smul_apply, hℓ.2.1 S z x y w h₁ h₂ h₃, smul_add],
    fun S S' h x y hy => by
      simp only [Pi.smul_apply, hℓ.2.2 S S' h x y hy, Algebra.smul_def]
      rw [map_mul]; congr 1; exact ((CommRingCat.toAlgHom h).commutes c).symm⟩

/-- A cartesian map `C' → C` of generalized elliptic curves over `R → R'`: maps of
curves and of smooth loci over `Spec R' → Spec R`, both squares pullbacks, compatible with
`C^sm ⊆ C` and with the zero sections (so `C' ≅ Spec R' ×_{Spec R} C`).
See more: Behrens, Topological modular and automorphic forms, §1.3, unnumbered (p. 8), eq. (1.3.1).
Catalogue: ht-def-modular-forms-algebro-geometric-definition-via-sections-of-a. -/
structure BaseChange {R' : CommRingCat.{u}} (C' : Generalized R') (C : Generalized R) where
  /-- The ring map `R → R'`. -/
  ring : R ⟶ R'
  /-- The map of curves `C' → C`. -/
  map : C'.curve.left ⟶ C.curve.left
  /-- The map of smooth loci `C'^sm → C^sm`. -/
  smoothMap : C'.smoothLocus.left ⟶ C.smoothLocus.left
  isPullback : IsPullback map C'.curve.hom C.curve.hom (Spec.map ring)
  isPullback_smooth : IsPullback smoothMap C'.smoothLocus.hom C.smoothLocus.hom (Spec.map ring)
  incl_comp : C'.incl.left ≫ map = smoothMap ≫ C.incl.left
  one_comp : η[C'.smoothLocus].left ≫ smoothMap = Spec.map ring ≫ η[C.smoothLocus].left

end AlgebraicGeometry.EllipticCurve.Generalized

namespace AlgebraicGeometry.EllipticCurve

/-- `MF_k = H⁰(M̄_ell, ω^{⊗k})`, integral modular forms of weight `k ∈ ℤ`, as rules: to each
`C ∈ M̄_ell(R)` (`compactifiedModuli`) and generator `ℓ` of `ω_C` an `f(C, ℓ) ∈ R`, with
`f(C, λℓ) = λ⁻ᵏ f(C, ℓ)` for `λ ∈ Rˣ` (the section is `f(C, ℓ) ℓ^{⊗k}`), and
`f(C', ℓ') = φ(f(C, ℓ))` along every cartesian `C' → C` over `φ : R → R'` with `ℓ'` the
pull-back of `ℓ`. These are the weight-`(-k)` functions on the `𝔾ₘ`-torsor `ω^×` over `M̄_ell`.
See more: Behrens, Topological modular and automorphic forms, §1.3, unnumbered (p. 8), eq. (1.3.1).
Catalogue: ht-def-modular-forms-algebro-geometric-definition-via-sections-of-a. -/
def modularForms (k : ℤ) : Submodule ℤ (∀ (R : CommRingCat.{u}) (C : compactifiedModuli R),
    {ℓ : C.of.obj.hodge // Function.Bijective fun r : R => r • ℓ} → R) where
  carrier := {f |
    (∀ (R : CommRingCat.{u}) (C : compactifiedModuli R) (ℓ ℓ' : {ℓ : C.of.obj.hodge //
        Function.Bijective fun r : R => r • ℓ}) (a : Rˣ),
      ℓ'.1 = (a : R) • ℓ.1 → f R C ℓ' = ↑(a ^ (-k)) * f R C ℓ) ∧
    (∀ (R R' : CommRingCat.{u}) (C : compactifiedModuli R) (C' : compactifiedModuli R')
        (b : C'.of.obj.BaseChange C.of.obj) ℓ ℓ',
      (∀ (S : Under R') (x : C'.of.obj.lie S) (y : C.of.obj.lie ((Under.map b.ring).obj S)),
        y.1 = x.1 ≫ b.smoothMap → ℓ'.1.1 S x = ℓ.1.1 _ y) → f R' C' ℓ' = b.ring (f R C ℓ))}
  zero_mem' := ⟨fun _ _ _ _ _ _ => by simp only [Pi.zero_apply, mul_zero],
    fun _ _ _ _ _ _ _ _ => by simp only [Pi.zero_apply, map_zero]⟩
  add_mem' := fun {f g} hf hg => ⟨fun R C ℓ ℓ' a h => by
      simp only [Pi.add_apply, hf.1 R C ℓ ℓ' a h, hg.1 R C ℓ ℓ' a h, mul_add],
    fun R R' C C' b ℓ ℓ' h => by
      simp only [Pi.add_apply, hf.2 R R' C C' b ℓ ℓ' h, hg.2 R R' C C' b ℓ ℓ' h, map_add]⟩
  smul_mem' := fun c f hf => ⟨fun R C ℓ ℓ' a h => by
      simp only [Pi.smul_apply, hf.1 R C ℓ ℓ' a h, mul_smul_comm],
    fun R R' C C' b ℓ ℓ' h => by
      simp only [Pi.smul_apply, hf.2 R R' C C' b ℓ ℓ' h, map_zsmul]⟩

end AlgebraicGeometry.EllipticCurve

namespace UpperHalfPlane

open scoped UpperHalfPlane

/-- The carrier of the complex elliptic curve `C_τ = ℂ ⧸ (ℤ + ℤτ)` of `τ ∈ ℍ`. Only the
topological group `ℂ ⧸ (ℤτ + ℤ)` (the lattice of `UpperHalfPlane.periodPair τ`) and its quotient
map `QuotientAddGroup.mk` from `ℂ` are declared. The complex structure is carried through the
quotient map only, so an isomorphism of `Torus` types or groups is not an isomorphism of curves
(as topological groups all `C_τ` are isomorphic); isomorphisms of curves are those induced by
`z ↦ αz`. The algebraic model of `C_τ` is `(periodPair τ).weierstrassCurve`. `SL(2, ℤ)` acts on
`ℍ` by Mathlib's `UpperHalfPlane.SLAction`, `(a b; c d) • τ = (aτ + b)/(cτ + d)`.
See more: Behrens, Topological modular and automorphic forms, §1.3, unnumbered (pp. 8-9).
Catalogue: ht-con-complex-elliptic-curve-c-z-z. -/
abbrev Torus (τ : ℍ) : Type :=
  (periodPair τ).Torus

end UpperHalfPlane

end
