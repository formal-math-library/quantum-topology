import Canon.NumberTheory.ModularForms.ModularGroup
import Canon.NumberTheory.ModularForms.UpperHalfPlane

open Matrix UpperHalfPlane
open scoped MatrixGroups Pointwise

noncomputable section

namespace PeriodPair

/-- An oriented basis of a lattice `Λ ⊂ ℂ`: a pair `L = (ω₁, ω₂)` of `ℝ`-linearly independent
complex numbers with `Λ = ℤ ω₁ + ℤ ω₂` and `Im (ω₁ / ω₂) > 0`. Then `z = ω₁ / ω₂` lies in `ℍ` and
the homothety by `ω₂⁻¹` carries `Λ` to `Λ_z = ℤ z + ℤ`.

See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.1,
unnumbered (p. 4).
Catalogue: nt-def-oriented-basis-of-a-lattice-and-homothety. -/
structure IsOrientedBasis (Λ : Submodule ℤ ℂ) (L : PeriodPair) : Prop where
  /-- `L` spans `Λ` over `ℤ`. -/
  lattice_eq : L.lattice = Λ
  /-- `L` is oriented: `Im (ω₁ / ω₂) > 0`. -/
  im_div_pos : 0 < (L.ω₁ / L.ω₂).im

/-- A function `F` on lattices in `ℂ` is of weight `k` (homogeneous of degree `-k` under
homotheties) if `F (c Λ) = c ^ (-k) F Λ` for every lattice `Λ` and every `c ∈ ℂˣ`. Lattice
functions are modelled as functions on `Submodule ℤ ℂ`; their values on submodules which are not
lattices are irrelevant and unconstrained. Weight `0` is homothety invariance. Milne normalises
the weight differently: what he calls weight `k` is weight `2k` here.

See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
equation (2) (p. 5).
Catalogue: nt-def-modular-transformation-law-weight-k-slash-invariance. -/
def IsLatticeFunctionOfWeight (k : ℤ) (F : Submodule ℤ ℂ → ℂ) : Prop :=
  ∀ (L : PeriodPair) (c : ℂˣ), F (c • L.lattice) = (c : ℂ) ^ (-k) * F L.lattice

end PeriodPair

namespace ModularGroup

/-- The moduli space `Γ₁ \ ℍ`: the quotient of the upper half-plane `ℍ` by the action of the
modular group `Γ₁ = SL(2, ℤ)` by Möbius transformations. Its points are the moduli of complex tori
`ℂ / Λ_z` (elliptic curves over `ℂ`) up to isomorphism, i.e. of lattices up to homothety, through
`ModularGroup.ModuliSpace.latticeClass`. Only this example of the general notion of a moduli space
(a variety whose points classify isomorphism classes of varieties of a fixed type) is realised.

See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.1,
unnumbered (p. 4).
Catalogue: nt-def-moduli-space. -/
abbrev ModuliSpace : Type := MulAction.orbitRel.Quotient SL(2, ℤ) ℍ

/-- The classifying map of the moduli space `Γ₁ \ ℍ`: the orbit `Γ₁ z` goes to the homothety class
of the lattice `Λ_z = ℤ z + ℤ`. It is well defined because `Λ_{γ z} = (c z + d)⁻¹ Λ_z` for
`γ = (a b; c d) ∈ SL(2, ℤ)`.

See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.1,
unnumbered (p. 4).
Catalogue: nt-def-moduli-space. -/
def ModuliSpace.latticeClass : ModuliSpace → MulAction.orbitRel.Quotient ℂˣ (Submodule ℤ ℂ) :=
  Quotient.map' (fun z : ℍ => (periodPair z).lattice) fun z w hzw => by
    have key : ∀ (γ : SL(2, ℤ)) (w : ℍ),
        ∃ c : ℂˣ, c • (periodPair w).lattice = (periodPair (γ • w)).lattice := by
      intro γ w
      have hd : denom γ w = (γ 1 0 : ℂ) * w + γ 1 1 := denom_apply γ w
      have hd0 : (γ 1 0 : ℂ) * w + γ 1 1 ≠ 0 := hd ▸ denom_ne_zero γ w
      have hγ : ((γ • w : ℍ) : ℂ) = ((γ 0 0 : ℂ) * w + γ 0 1) / ((γ 1 0 : ℂ) * w + γ 1 1) := by
        rw [coe_specialLinearGroup_apply]; simp
      have hdet : (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        have h := γ.det_coe
        rw [Matrix.det_fin_two] at h
        exact_mod_cast h
      set u := Units.mk0 _ hd0 with hu
      refine ⟨u⁻¹, ?_⟩
      rw [inv_smul_eq_iff]
      change Submodule.span ℤ {(w : ℂ), 1} = u • Submodule.span ℤ {((γ • w : ℍ) : ℂ), 1}
      have e : ((γ 1 0 : ℂ) * w + γ 1 1) * (((γ 0 0 : ℂ) * w + γ 0 1) / ((γ 1 0 : ℂ) * w + γ 1 1))
          = (γ 0 0 : ℂ) * w + γ 0 1 := by field_simp
      rw [Units.smul_def, Submodule.smul_span, Set.smul_set_insert, Set.smul_set_singleton,
        smul_eq_mul, smul_eq_mul, mul_one, hγ, hu, Units.val_mk0, e]
      apply le_antisymm <;>
        rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
        refine ⟨?_, ?_⟩
      · exact Submodule.mem_span_pair.2 ⟨γ 1 1, -γ 0 1, by
          simp only [zsmul_eq_mul, Int.cast_neg]; linear_combination (w : ℂ) * hdet⟩
      · exact Submodule.mem_span_pair.2 ⟨-γ 1 0, γ 0 0, by
          simp only [zsmul_eq_mul, Int.cast_neg]; linear_combination hdet⟩
      · exact Submodule.mem_span_pair.2 ⟨γ 0 0, γ 0 1, by simp [zsmul_eq_mul]⟩
      · exact Submodule.mem_span_pair.2 ⟨γ 1 0, γ 1 1, by simp [zsmul_eq_mul]⟩
    obtain ⟨γ, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hzw)
    obtain ⟨c, hc⟩ := key γ w
    exact MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨c, hc⟩)

/-- The modular function attached to a function `F` on lattices: its value at the point `Γ₁ z` of
`Γ₁ \ ℍ` is `F` at a lattice in the homothety class of `Λ_z`. When `F` is homothety invariant
(`PeriodPair.IsLatticeFunctionOfWeight 0 F`) this is `F (Λ_z)` for every `z` in the orbit, the
correspondence `f (z) = F (Λ_z)` of the source; for other `F` it depends on a choice.

See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.1,
unnumbered (p. 4).
Catalogue: nt-def-modular-function-6. -/
def ModuliSpace.ofLatticeFunction (F : Submodule ℤ ℂ → ℂ) (x : ModuliSpace) : ℂ :=
  F (Quotient.out (ModuliSpace.latticeClass x))

end ModularGroup
